//! Zero-float exact rational Bareiss LDL^T and SOS polynomial verifier
//! for chaotic ODE certificates (Lorenz-63 and Lorenz-84).
//!
//! Strictly zero floating-point types (`f32`/`f64`), zero `unsafe`, zero external crates.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process;
use std::time::Instant;

const BASE: u64 = 1_000_000_000;

#[derive(Clone, Debug, Eq, PartialEq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>, // little-endian base 10^9
}

impl BigInt {
    fn from_decimal_str(s: &str) -> Result<Self, String> {
        let mut neg = false;
        let mut rest = s;
        if let Some(r) = s.strip_prefix('-') {
            neg = true;
            rest = r;
        }
        if rest.is_empty() { return Err("empty int".into()); }
        let mut acc = Self::zero();
        for &b in rest.as_bytes() {
            if !b.is_ascii_digit() { return Err("bad digit".into()); }
            acc = acc.mul_u32(10).add(&Self::from_i64((b - b'0') as i64));
        }
        if acc.is_zero() { neg = false; }
        Ok(Self { neg, limbs: acc.limbs })
    }
    fn zero() -> Self {
        Self { neg: false, limbs: Vec::new() }
    }
    fn one() -> Self {
        Self { neg: false, limbs: vec![1] }
    }
    fn from_i64(mut v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag: u64 = if v == i64::MIN {
            (i64::MAX as u64) + 1
        } else {
            if neg { v = -v; }
            v as u64
        };
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE) as u32);
            mag /= BASE;
        }
        Self { neg, limbs }
    }
    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }
    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }
    fn abs_cmp(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }
    fn abs_add(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }
    // Assumes a >= b
    fn abs_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, limbs: self.limbs.clone() }
        }
    }
    fn abs(&self) -> Self {
        Self { neg: false, limbs: self.limbs.clone() }
    }
    fn add(&self, other: &Self) -> Self {
        if self.is_zero() { return other.clone(); }
        if other.is_zero() { return self.clone(); }
        if self.neg == other.neg {
            let mut res = Self { neg: self.neg, limbs: Self::abs_add(&self.limbs, &other.limbs) };
            res.normalize();
            res
        } else {
            match Self::abs_cmp(&self.limbs, &other.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut res = Self { neg: self.neg, limbs: Self::abs_sub(&self.limbs, &other.limbs) };
                    res.normalize();
                    res
                }
                Ordering::Less => {
                    let mut res = Self { neg: other.neg, limbs: Self::abs_sub(&other.limbs, &self.limbs) };
                    res.normalize();
                    res
                }
            }
        }
    }
    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &av) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &bv) in other.limbs.iter().enumerate() {
                let prod = (av as u64) * (bv as u64) + out[i + j] + carry;
                out[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            out[i + other.limbs.len()] += carry;
        }
        let mut limbs = Vec::with_capacity(out.len());
        let mut carry: u64 = 0;
        for v in out {
            let s = v + carry;
            limbs.push((s % BASE) as u32);
            carry = s / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
        let mut res = Self { neg: self.neg != other.neg, limbs };
        res.normalize();
        res
    }
    fn mul_u32(&self, k: u32) -> Self {
        if k == 0 || self.is_zero() {
            return Self::zero();
        }
        let mut limbs = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &av in &self.limbs {
            let p = (av as u64) * (k as u64) + carry;
            limbs.push((p % BASE) as u32);
            carry = p / BASE;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
        Self { neg: self.neg, limbs }
    }
    fn div_rem_abs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "division by zero");
        if Self::abs_cmp(a, b) == Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) { q.pop(); }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }
        // Knuth-style / binary-search per limb base 10^9
        let mut q = vec![0u32; a.len()];
        let mut rem = Vec::new();
        let b_obj = Self { neg: false, limbs: b.to_vec() };
        for i in (0..a.len()).rev() {
            if !rem.is_empty() || a[i] != 0 {
                rem.insert(0, a[i]);
            }
            if Self::abs_cmp(&rem, b) == Ordering::Less {
                continue;
            }
            let mut lo: u32 = 1;
            let mut hi: u32 = (BASE - 1) as u32;
            let mut best: u32 = 0;
            let rem_obj = Self { neg: false, limbs: rem.clone() };
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = b_obj.mul_u32(mid);
                if Self::abs_cmp(&prod.limbs, &rem_obj.limbs) != Ordering::Greater {
                    best = mid;
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            q[i] = best;
            let sub_val = b_obj.mul_u32(best);
            rem = Self::abs_sub(&rem, &sub_val.limbs);
        }
        while q.last() == Some(&0) { q.pop(); }
        (q, rem)
    }
    fn div_exact(&self, other: &Self) -> Self {
        let (q, r) = Self::div_rem_abs(&self.limbs, &other.limbs);
        assert!(r.is_empty(), "non-exact division");
        let mut res = Self { neg: self.neg != other.neg, limbs: q };
        res.normalize();
        res
    }
    fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = Self::div_rem_abs(&x.limbs, &y.limbs);
            x = y;
            y = Self { neg: false, limbs: r };
        }
        x
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.is_zero() && other.is_zero() {
            return Ordering::Equal;
        }
        if self.neg != other.neg {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        let ord = Self::abs_cmp(&self.limbs, &other.limbs);
        if self.neg { ord.reverse() } else { ord }
    }
}
impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BigRat {
    num: BigInt,
    den: BigInt, // always > 0
}

impl BigRat {
    fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }
    fn one() -> Self {
        Self { num: BigInt::one(), den: BigInt::one() }
    }
    fn from_i64(n: i64, d: i64) -> Self {
        Self::new(BigInt::from_i64(n), BigInt::from_i64(d))
    }
    fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "zero denominator");
        if num.is_zero() {
            return Self::zero();
        }
        if den.neg {
            num = num.neg();
            den = den.neg();
        }
        let g = BigInt::gcd(&num, &den);
        if g > BigInt::one() {
            num = num.div_exact(&g);
            den = den.div_exact(&g);
        }
        Self { num, den }
    }
    fn is_zero(&self) -> bool { self.num.is_zero() }
    fn is_pos(&self) -> bool { !self.num.is_zero() && !self.num.neg }
    fn neg(&self) -> Self { Self { num: self.num.neg(), den: self.den.clone() } }
    fn add(&self, o: &Self) -> Self {
        if self.is_zero() { return o.clone(); }
        if o.is_zero() { return self.clone(); }
        let num = self.num.mul(&o.den).add(&o.num.mul(&self.den));
        let den = self.den.mul(&o.den);
        Self::new(num, den)
    }
    fn sub(&self, o: &Self) -> Self { self.add(&o.neg()) }
    fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() { return Self::zero(); }
        Self::new(self.num.mul(&o.num), self.den.mul(&o.den))
    }

}

type Mon = [u8; 3];
type Poly = BTreeMap<Mon, BigRat>;

fn poly_add(a: &Poly, b: &Poly) -> Poly {
    let mut res = a.clone();
    for (m, c) in b {
        let nv = res.get(m).map_or_else(|| c.clone(), |x| x.add(c));
        if nv.is_zero() { res.remove(m); } else { res.insert(*m, nv); }
    }
    res
}

fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    let mut res = a.clone();
    for (m, c) in b {
        let nv = res.get(m).map_or_else(|| c.neg(), |x| x.sub(c));
        if nv.is_zero() { res.remove(m); } else { res.insert(*m, nv); }
    }
    res
}

fn poly_scale(a: &Poly, s: &BigRat) -> Poly {
    if s.is_zero() { return BTreeMap::new(); }
    a.iter().filter_map(|(m, c)| {
        let v = c.mul(s);
        if v.is_zero() { None } else { Some((*m, v)) }
    }).collect()
}

fn poly_mul(a: &Poly, b: &Poly) -> Poly {
    let mut res: Poly = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let m = [m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2]];
            let prod = c1.mul(c2);
            let nv = res.get(&m).map_or(prod.clone(), |x| x.add(&prod));
            if nv.is_zero() { res.remove(&m); } else { res.insert(m, nv); }
        }
    }
    res
}

fn lie_deriv(p: &Poly, f: &[Poly; 3]) -> Poly {
    let mut res = BTreeMap::new();
    for (m, c) in p {
        for i in 0..3 {
            if m[i] > 0 {
                let mut dm = *m;
                dm[i] -= 1;
                let mut term = BTreeMap::new();
                term.insert(dm, c.mul(&BigRat::from_i64(m[i] as i64, 1)));
                res = poly_add(&res, &poly_mul(&term, &f[i]));
            }
        }
    }
    res
}

fn jacobian(f: &[Poly; 3]) -> [[Poly; 3]; 3] {
    let mut j: [[Poly; 3]; 3] = Default::default();
    for i in 0..3 {
        for k in 0..3 {
            let mut p = BTreeMap::new();
            for (m, c) in &f[i] {
                if m[k] > 0 {
                    let mut dm = *m;
                    dm[k] -= 1;
                    let nv = c.mul(&BigRat::from_i64(m[k] as i64, 1));
                    let cur = p.get(&dm).map_or(nv.clone(), |x: &BigRat| x.add(&nv));
                    if cur.is_zero() { p.remove(&dm); } else { p.insert(dm, cur); }
                }
            }
            j[i][k] = p;
        }
    }
    j
}

/// Exact integer-preserving Bareiss LDL^T positivity check for symmetric Q over Q.
/// Clears common row/matrix denominator or uses exact BigRat Bareiss.
/// Checks: Q is symmetric, and all Bareiss pivots D_k > 0.
fn verify_bareiss_pd(q: &[Vec<BigRat>]) -> Result<Vec<BigRat>, String> {
    let n = q.len();
    for i in 0..n {
        if q[i].len() != n {
            return Err("non-square matrix".to_string());
        }
        for j in (i + 1)..n {
            if q[i][j] != q[j][i] {
                return Err(format!("matrix not symmetric at ({i},{j})"));
            }
        }
    }
    // Clear global denominator so Bareiss runs over exact BigInt!
    let mut lcm_den = BigInt::one();
    for row in q {
        for x in row {
            let g = BigInt::gcd(&lcm_den, &x.den);
            lcm_den = lcm_den.div_exact(&g).mul(&x.den);
        }
    }
    let mut a: Vec<Vec<BigInt>> = q.iter().map(|row| {
        row.iter().map(|x| x.num.mul(&lcm_den.div_exact(&x.den))).collect()
    }).collect();

    // Bareiss integer-preserving symmetric elimination:
    // a_new[i][j] = (a[k][k]*a[i][j] - a[i][k]*a[j][k]) / prev_pivot
    let mut prev = BigInt::one();
    let mut pivots = Vec::with_capacity(n);
    for k in 0..n {
        let piv = a[k][k].clone();
        if piv <= BigInt::zero() {
            return Err(format!("non-positive Bareiss pivot at k={k}"));
        }
        pivots.push(BigRat::new(piv.clone(), lcm_den.mul(&prev)));
        for i in (k + 1)..n {
            for j in i..n {
                let num = piv.mul(&a[i][j]).sub(&a[i][k].mul(&a[j][k]));
                let val = num.div_exact(&prev);
                a[i][j] = val.clone();
                a[j][i] = val;
            }
        }
        prev = piv;
    }
    Ok(pivots)
}

fn gram_poly(basis: &[Mon], q: &[Vec<BigRat>]) -> Poly {
    let mut res: Poly = BTreeMap::new();
    for (i, mi) in basis.iter().enumerate() {
        for (j, mj) in basis.iter().enumerate() {
            let c = &q[i][j];
            if !c.is_zero() {
                let m = [mi[0] + mj[0], mi[1] + mj[1], mi[2] + mj[2]];
                let nv = res.get(&m).map_or_else(|| c.clone(), |x| x.add(c));
                if nv.is_zero() { res.remove(&m); } else { res.insert(m, nv); }
            }
        }
    }
    res
}

// Minimal deterministic JSON parser (no external crates)
#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool,
    Int(BigInt),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}
impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && self.b[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }
    fn parse(&mut self) -> Result<Json, String> {
        self.skip_ws();
        if self.i >= self.b.len() { return Err("unexpected EOF".into()); }
        match self.b[self.i] {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Ok(Json::Str(self.parse_str()?)),
            b't' => { self.i += 4; Ok(Json::Bool) }
            b'f' => { self.i += 5; Ok(Json::Bool) }
            b'n' => { self.i += 4; Ok(Json::Null) }
            b'-' | b'0'..=b'9' => Ok(Json::Int(self.parse_int()?)),
            c => Err(format!("unexpected byte {}", c as char)),
        }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.i += 1;
        let start = self.i;
        while self.i < self.b.len() && self.b[self.i] != b'"' {
            if self.b[self.i] == b'\\' { self.i += 2; } else { self.i += 1; }
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|e| e.to_string())?.to_string();
        self.i += 1;
        Ok(s)
    }
    fn parse_int(&mut self) -> Result<BigInt, String> {
        let start = self.i;
        if self.b[self.i] == b'-' { self.i += 1; }
        while self.i < self.b.len() && self.b[self.i].is_ascii_digit() { self.i += 1; }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|e| e.to_string())?;
        BigInt::from_decimal_str(s)
    }
    fn parse_arr(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut out = Vec::new();
        loop {
            self.skip_ws();
            if self.b[self.i] == b']' { self.i += 1; return Ok(Json::Arr(out)); }
            out.push(self.parse()?);
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; }
        }
    }
    fn parse_obj(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut out = BTreeMap::new();
        loop {
            self.skip_ws();
            if self.b[self.i] == b'}' { self.i += 1; return Ok(Json::Obj(out)); }
            let k = self.parse_str()?;
            self.skip_ws();
            if self.b[self.i] != b':' { return Err("expected :".into()); }
            self.i += 1;
            let v = self.parse()?;
            out.insert(k, v);
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; }
        }
    }
}

fn as_obj(j: &Json) -> &BTreeMap<String, Json> {
    match j { Json::Obj(m) => m, _ => panic!("expected obj") }
}
fn as_arr(j: &Json) -> &[Json] {
    match j { Json::Arr(a) => a, _ => panic!("expected arr") }
}
fn as_str(j: &Json) -> &str {
    match j { Json::Str(s) => s, _ => panic!("expected str") }
}
fn as_bigint(j: &Json) -> BigInt {
    match j { Json::Int(v) => v.clone(), _ => panic!("expected int") }
}
fn as_u8(j: &Json) -> u8 {
    let b = as_bigint(j);
    assert!(!b.neg && b.limbs.len() <= 1);
    *b.limbs.first().unwrap_or(&0) as u8
}
fn parse_rat(j: &Json) -> BigRat {
    let a = as_arr(j);
    BigRat::new(as_bigint(&a[0]), as_bigint(&a[1]))
}
fn parse_mon(j: &Json) -> Mon {
    let a = as_arr(j);
    [as_u8(&a[0]), as_u8(&a[1]), as_u8(&a[2])]
}
fn parse_poly(j: &Json) -> Poly {
    let mut p = BTreeMap::new();
    for item in as_arr(j) {
        let pair = as_arr(item);
        let c = parse_rat(&pair[1]);
        if !c.is_zero() {
            p.insert(parse_mon(&pair[0]), c);
        }
    }
    p
}
fn parse_mat(j: &Json) -> Vec<Vec<BigRat>> {
    as_arr(j).iter().map(|r| as_arr(r).iter().map(parse_rat).collect()).collect()
}

fn get_vf(sys: &str) -> [Poly; 3] {
    let mut f: [Poly; 3] = Default::default();
    if sys == "lorenz63" {
        f[0].insert([1,0,0], BigRat::from_i64(-10, 1));
        f[0].insert([0,1,0], BigRat::from_i64(10, 1));
        f[1].insert([1,0,0], BigRat::from_i64(28, 1));
        f[1].insert([0,1,0], BigRat::from_i64(-1, 1));
        f[1].insert([1,0,1], BigRat::from_i64(-1, 1));
        f[2].insert([1,1,0], BigRat::from_i64(1, 1));
        f[2].insert([0,0,1], BigRat::from_i64(-8, 3));
    } else if sys == "lorenz84" {
        f[0].insert([0,2,0], BigRat::from_i64(-1, 1));
        f[0].insert([0,0,2], BigRat::from_i64(-1, 1));
        f[0].insert([1,0,0], BigRat::from_i64(-1, 4));
        f[0].insert([0,0,0], BigRat::from_i64(2, 1));
        f[1].insert([1,1,0], BigRat::from_i64(1, 1));
        f[1].insert([1,0,1], BigRat::from_i64(-4, 1));
        f[1].insert([0,1,0], BigRat::from_i64(-1, 1));
        f[1].insert([0,0,0], BigRat::from_i64(1, 1));
        f[2].insert([1,1,0], BigRat::from_i64(4, 1));
        f[2].insert([1,0,1], BigRat::from_i64(1, 1));
        f[2].insert([0,0,1], BigRat::from_i64(-1, 1));
    } else {
        panic!("unknown system {}", sys);
    }
    f
}

fn verify_absorbing(c: &BTreeMap<String, Json>) -> Result<Poly, String> {
    let sys = as_str(&c["system"]);
    let f = get_vf(sys);
    let alpha = parse_rat(&c["alpha"]);
    let r = parse_rat(&c["R"]);
    if !alpha.is_pos() || !r.is_pos() { return Err("alpha and R must be > 0".into()); }
    let v = parse_poly(&c["V"]);
    let basis1: Vec<Mon> = as_arr(&c["basis1"]).iter().map(parse_mon).collect();
    let q1 = parse_mat(&c["Q1"]);
    let basis2: Vec<Mon> = as_arr(&c["basis2"]).iter().map(parse_mon).collect();
    let q2 = parse_mat(&c["Q2"]);

    verify_bareiss_pd(&q1)?;
    verify_bareiss_pd(&q2)?;

    let mut const_ar = BTreeMap::new();
    const_ar.insert([0,0,0], alpha.mul(&r));
    let target1 = poly_sub(&const_ar, &poly_add(&lie_deriv(&v, &f), &poly_scale(&v, &alpha)));
    let sos1 = gram_poly(&basis1, &q1);
    if target1 != sos1 { return Err(format!("{sys} absorbing target1 != sos1")); }

    let mut norm2 = BTreeMap::new();
    norm2.insert([2,0,0], BigRat::one());
    norm2.insert([0,2,0], BigRat::one());
    norm2.insert([0,0,2], BigRat::one());
    let target2 = poly_sub(&v, &norm2);
    let sos2 = gram_poly(&basis2, &q2);
    if target2 != sos2 { return Err(format!("{sys} absorbing target2 != sos2")); }

    let mut g = BTreeMap::new();
    g.insert([0,0,0], r);
    Ok(poly_sub(&g, &v))
}

fn verify_time_avg(c: &BTreeMap<String, Json>) -> Result<(), String> {
    let sys = as_str(&c["system"]);
    let obs = as_str(&c["observable"]);
    let kind = as_str(&c["kind"]);
    let f = get_vf(sys);
    let bound = parse_rat(&c["bound"]);
    let phi = parse_poly(&c["phi"]);
    let v = parse_poly(&c["V"]);
    let basis: Vec<Mon> = as_arr(&c["basis"]).iter().map(parse_mon).collect();
    let q = parse_mat(&c["Q"]);

    verify_bareiss_pd(&q)?;

    let mut const_b = BTreeMap::new();
    const_b.insert([0,0,0], bound);
    let lfv = lie_deriv(&v, &f);
    let target = if kind == "upper" {
        poly_sub(&const_b, &poly_add(&phi, &lfv))
    } else {
        poly_sub(&phi, &poly_add(&const_b, &lfv))
    };
    let sos = gram_poly(&basis, &q);
    if target != sos {
        return Err(format!("{sys} {obs} ({kind}) target != sos"));
    }
    Ok(())
}

fn verify_lyapunov(c: &BTreeMap<String, Json>, g: &Poly) -> Result<(), String> {
    let sys = as_str(&c["system"]);
    let f = get_vf(sys);
    let j_f = jacobian(&f);
    let lam = parse_rat(&c["lambda"]);
    let m_obj = as_obj(&c["M"]);
    let mut m_mat: [[Poly; 3]; 3] = Default::default();
    for a in 0..3 {
        for b in a..3 {
            let key = format!("{a},{b}");
            let p = parse_poly(&m_obj[&key]);
            m_mat[a][b] = p.clone();
            m_mat[b][a] = p;
        }
    }
    let basis1: Vec<Mon> = as_arr(&c["basis1"]).iter().map(parse_mon).collect();
    let q1 = parse_mat(&c["Q1"]);
    let basis2: Vec<Mon> = as_arr(&c["basis2"]).iter().map(parse_mon).collect();
    let q2 = parse_mat(&c["Q2"]);
    let basism: Vec<Mon> = as_arr(&c["basisM"]).iter().map(parse_mon).collect();
    let qm = parse_mat(&c["QM"]);

    verify_bareiss_pd(&q1)?;
    verify_bareiss_pd(&q2)?;
    verify_bareiss_pd(&qm)?;

    let nb1 = basis1.len();
    let nb2 = basis2.len();
    let nbm = basism.len();
    let two_lam = lam.add(&lam);

    for a in 0..3 {
        for b in a..3 {
            // Check M - I == QM
            let mut m_ab = m_mat[a][b].clone();
            if a == b {
                let mut eye = BTreeMap::new();
                eye.insert([0,0,0], BigRat::one());
                m_ab = poly_sub(&m_ab, &eye);
            }
            let mut sos_m: Poly = BTreeMap::new();
            for i in 0..nbm {
                for j in 0..nbm {
                    let c_ij = &qm[a * nbm + i][b * nbm + j];
                    if !c_ij.is_zero() {
                        let mon = [basism[i][0] + basism[j][0], basism[i][1] + basism[j][1], basism[i][2] + basism[j][2]];
                        let nv = sos_m.get(&mon).map_or_else(|| c_ij.clone(), |x| x.add(c_ij));
                        if nv.is_zero() { sos_m.remove(&mon); } else { sos_m.insert(mon, nv); }
                    }
                }
            }
            if m_ab != sos_m { return Err(format!("{sys} lyap M-I mismatch at ({a},{b})")); }

            // Compute S_g(a,b) from Q2
            let mut sg_ab: Poly = BTreeMap::new();
            for i in 0..nb2 {
                for j in 0..nb2 {
                    let c_ij = &q2[a * nb2 + i][b * nb2 + j];
                    if !c_ij.is_zero() {
                        let mon = [basis2[i][0] + basis2[j][0], basis2[i][1] + basis2[j][1], basis2[i][2] + basis2[j][2]];
                        let nv = sg_ab.get(&mon).map_or_else(|| c_ij.clone(), |x| x.add(c_ij));
                        if nv.is_zero() { sg_ab.remove(&mon); } else { sg_ab.insert(mon, nv); }
                    }
                }
            }

            // Compute H(a,b) = 2*lam*M_ab - L_f M_ab - sum_k (J_{ka} M_{kb} + M_{ak} J_{kb}) - g * S_g(a,b)
            let mut h_ab = poly_sub(&poly_scale(&m_mat[a][b], &two_lam), &lie_deriv(&m_mat[a][b], &f));
            for k in 0..3 {
                h_ab = poly_sub(&h_ab, &poly_mul(&j_f[k][a], &m_mat[k][b]));
                h_ab = poly_sub(&h_ab, &poly_mul(&m_mat[a][k], &j_f[k][b]));
            }
            h_ab = poly_sub(&h_ab, &poly_mul(g, &sg_ab));

            let mut sos1: Poly = BTreeMap::new();
            for i in 0..nb1 {
                for j in 0..nb1 {
                    let c_ij = &q1[a * nb1 + i][b * nb1 + j];
                    if !c_ij.is_zero() {
                        let mon = [basis1[i][0] + basis1[j][0], basis1[i][1] + basis1[j][1], basis1[i][2] + basis1[j][2]];
                        let nv = sos1.get(&mon).map_or_else(|| c_ij.clone(), |x| x.add(c_ij));
                        if nv.is_zero() { sos1.remove(&mon); } else { sos1.insert(mon, nv); }
                    }
                }
            }
            if h_ab != sos1 { return Err(format!("{sys} lyap H mismatch at ({a},{b})")); }
        }
    }
    Ok(())
}

fn verify_all(json_str: &str) -> Result<usize, String> {
    let mut p = Parser { b: json_str.as_bytes(), i: 0 };
    let root = p.parse()?;
    let obj = as_obj(&root);
    let mut g_map: BTreeMap<String, Poly> = BTreeMap::new();
    let mut count = 0usize;

    for item in as_arr(&obj["absorbing"]) {
        let c = as_obj(item);
        let sys = as_str(&c["system"]).to_string();
        let g = verify_absorbing(c)?;
        g_map.insert(sys, g);
        count += 1;
    }
    for item in as_arr(&obj["time_avg"]) {
        verify_time_avg(as_obj(item))?;
        count += 1;
    }
    for item in as_arr(&obj["lyapunov"]) {
        let c = as_obj(item);
        let sys = as_str(&c["system"]);
        let g = g_map.get(sys).ok_or_else(|| format!("missing absorbing set for {sys}"))?;
        verify_lyapunov(c, g)?;
        count += 1;
    }
    Ok(count)
}

fn main() {
    let path = env::args().nth(1).unwrap_or_else(|| "certificates/all_certs.json".to_string());
    let t0 = Instant::now();
    let content = fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("Failed to read {path}: {e}");
        process::exit(1);
    });
    match verify_all(&content) {
        Ok(n) => {
            println!("VERIFIED {n} exact rational SOS certificates (zero-float Bareiss LDL^T) in {}ms", t0.elapsed().as_millis());
        }
        Err(e) => {
            eprintln!("VERIFICATION FAILED: {e}");
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_certificates_pass() {
        let content = fs::read_to_string("certificates/all_certs.json").unwrap();
        let n = verify_all(&content).expect("all certificates should verify");
        assert_eq!(n, 13);
    }

    #[test]
    fn test_reject_tampered_time_avg_bound() {
        let content = fs::read_to_string("certificates/all_certs.json").unwrap();
        let mut p = Parser { b: content.as_bytes(), i: 0 };
        let root = p.parse().unwrap();
        let obj = as_obj(&root);
        let mut ta = as_obj(&as_arr(&obj["time_avg"])[0]).clone();
        // Tighten upper bound from 541/20 to 26/1
        ta.insert("bound".to_string(), Json::Arr(vec![Json::Int(BigInt::from_i64(26)), Json::Int(BigInt::from_i64(1))]));
        assert!(verify_time_avg(&ta).is_err(), "tampered bound must be rejected");
    }

    #[test]
    fn test_reject_tampered_gram_matrix_non_pd() {
        let content = fs::read_to_string("certificates/all_certs.json").unwrap();
        let mut p = Parser { b: content.as_bytes(), i: 0 };
        let root = p.parse().unwrap();
        let obj = as_obj(&root);
        let mut ta = as_obj(&as_arr(&obj["time_avg"])[0]).clone();
        let mut q = parse_mat(&ta["Q"]);
        // Force Q[0][0] negative -> Bareiss must reject
        q[0][0] = BigRat::from_i64(-1, 1);
        let q_json = Json::Arr(q.into_iter().map(|r| {
            Json::Arr(r.into_iter().map(|_| Json::Arr(vec![Json::Int(BigInt::from_i64(-1)), Json::Int(BigInt::from_i64(1))])).collect())
        }).collect());
        ta.insert("Q".to_string(), q_json);
        assert!(verify_time_avg(&ta).is_err(), "non-PD Gram matrix must be rejected");
    }

    #[test]
    fn test_reject_tampered_lyapunov_bound() {
        let content = fs::read_to_string("certificates/all_certs.json").unwrap();
        let mut p = Parser { b: content.as_bytes(), i: 0 };
        let root = p.parse().unwrap();
        let obj = as_obj(&root);
        let g = verify_absorbing(as_obj(&as_arr(&obj["absorbing"])[0])).unwrap();
        let mut ly = as_obj(&as_arr(&obj["lyapunov"])[0]).clone();
        // Tighten lambda from 15 to 14 -> polynomial identity must fail
        ly.insert("lambda".to_string(), Json::Arr(vec![Json::Int(BigInt::from_i64(14)), Json::Int(BigInt::from_i64(1))]));
        assert!(verify_lyapunov(&ly, &g).is_err(), "tampered lambda must be rejected");
    }
}
