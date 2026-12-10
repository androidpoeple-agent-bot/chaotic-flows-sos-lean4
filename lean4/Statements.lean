/-
  Statements.lean
  Clean mathematical specifications and universal theorem statements for
  exact rational Sum-of-Squares (SOS) certificates on 3D polynomial ODEs:
  - Lorenz-63 (sigma = 10, rho = 28, beta = 8/3)
  - Lorenz-84 (a = 1/4, b = 4, F = 8, G = 1)

  This file contains ONLY definitions and theorem statements (no certificates, no proofs).
-/

/-- Exact rational number (numerator / denominator with den > 0). -/
structure Q where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving DecidableEq, Repr

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one : Q := ⟨1, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def mk' (n : Int) (d : Nat) (hd : d > 0 := by decide) : Q := ⟨n, d, hd⟩

def eqv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

@[reducible] def isNonneg (a : Q) : Prop := a.num ≥ 0
@[reducible] def isPos (a : Q) : Prop := a.num > 0

end Q

/-- 3-variable monomial (x^e1 * y^e2 * z^e3). -/
abbrev Mon := Nat × Nat × Nat

/-- Sparse multivariate polynomial over Q in variables (x, y, z). -/
abbrev Poly := List (Mon × Q)

namespace Poly

def zero : Poly := []

def const (c : Q) : Poly :=
  if c.num == 0 then [] else [((0, 0, 0), c)]

def coeff (p : Poly) (m : Mon) : Q :=
  p.foldl (fun acc (m', c) => if m' == m then Q.add acc c else acc) Q.zero

def eqv (p q : Poly) : Prop :=
  ∀ m : Mon, Q.eqv (coeff p m) (coeff q m)

def add (p q : Poly) : Poly := p ++ q

def neg (p : Poly) : Poly :=
  p.map fun (m, c) => (m, Q.neg c)

def sub (p q : Poly) : Poly :=
  add p (neg q)

def scale (s : Q) (p : Poly) : Poly :=
  if s.num == 0 then [] else p.map fun (m, c) => (m, Q.mul s c)

def mulTerm (t : Mon × Q) (p : Poly) : Poly :=
  p.map fun (m, c) => ((t.1.1 + m.1, t.1.2.1 + m.2.1, t.1.2.2 + m.2.2), Q.mul t.2 c)

def mul (p q : Poly) : Poly :=
  p.foldl (fun acc t => add acc (mulTerm t q)) []

/-- Partial derivative with respect to variable i in {0, 1, 2}. -/
def deriv (i : Fin 3) (p : Poly) : Poly :=
  p.filterMap fun ((a, b, c), coef) =>
    match i with
    | ⟨0, _⟩ => if a == 0 then none else some ((a - 1, b, c), Q.mul (Q.ofInt a) coef)
    | ⟨1, _⟩ => if b == 0 then none else some ((a, b - 1, c), Q.mul (Q.ofInt b) coef)
    | ⟨2, _⟩ => if c == 0 then none else some ((a, b, c - 1), Q.mul (Q.ofInt c) coef)

end Poly

/-- 3D polynomial vector field (dx/dt, dy/dt, dz/dt). -/
structure VectorField3 where
  fx : Poly
  fy : Poly
  fz : Poly

/-- Formal Lie derivative L_f V = dV/dx * fx + dV/dy * fy + dV/dz * fz. -/
def lieDeriv (v : Poly) (vf : VectorField3) : Poly :=
  Poly.add (Poly.mul (Poly.deriv ⟨0, by decide⟩ v) vf.fx)
    (Poly.add (Poly.mul (Poly.deriv ⟨1, by decide⟩ v) vf.fy)
              (Poly.mul (Poly.deriv ⟨2, by decide⟩ v) vf.fz))

/-- 3x3 polynomial matrix represented as a function on Fin 3 -> Fin 3. -/
abbrev Mat3Poly := Fin 3 → Fin 3 → Poly

/-- Jacobian matrix J_f(x) where (J_f)_{i,j} = d(f_i)/d(x_j). -/
def jacobian (vf : VectorField3) : Mat3Poly := fun i j =>
  let fi := match i with
    | ⟨0, _⟩ => vf.fx
    | ⟨1, _⟩ => vf.fy
    | ⟨2, _⟩ => vf.fz
  Poly.deriv j fi

def matIdentity : Mat3Poly := fun i j =>
  if i == j then Poly.const Q.one else Poly.zero

def matSub (A B : Mat3Poly) : Mat3Poly := fun i j =>
  Poly.sub (A i j) (B i j)

def matScalePoly (g : Poly) (A : Mat3Poly) : Mat3Poly := fun i j =>
  Poly.mul g (A i j)

/-- Sum of squares witness: p = sum_k w_k * q_k(x)^2 with w_k >= 0. -/
def sosPoly (terms : List (Q × Poly)) : Poly :=
  terms.foldl (fun acc (w, q) => Poly.add acc (Poly.scale w (Poly.mul q q))) Poly.zero

def IsSOS (p : Poly) : Prop :=
  ∃ terms : List (Q × Poly), (∀ t ∈ terms, Q.isNonneg t.1) ∧ Poly.eqv p (sosPoly terms)

/-- Matrix SOS witness: H(x) = sum_k w_k * q_k(x) q_k(x)^T with w_k >= 0 and q_k in Q[x]^3. -/
def matSosEntry (terms : List (Q × (Poly × Poly × Poly))) (i j : Fin 3) : Poly :=
  let getComp (v : Poly × Poly × Poly) (k : Fin 3) : Poly :=
    match k with
    | ⟨0, _⟩ => v.1
    | ⟨1, _⟩ => v.2.1
    | ⟨2, _⟩ => v.2.2
  terms.foldl (fun acc (w, q) =>
    Poly.add acc (Poly.scale w (Poly.mul (getComp q i) (getComp q j)))) Poly.zero

def IsMatSOS (H : Mat3Poly) : Prop :=
  ∃ terms : List (Q × (Poly × Poly × Poly)),
    (∀ t ∈ terms, Q.isNonneg t.1) ∧
    (∀ i j : Fin 3, Poly.eqv (H i j) (matSosEntry terms i j))

/-- Standard Euclidean norm squared x^2 + y^2 + z^2. -/
def normSqPoly : Poly :=
  [((2, 0, 0), Q.one), ((0, 2, 0), Q.one), ((0, 0, 2), Q.one)]

/-- Lyapunov matrix operator: H(x) = 2*lam*M - (J^T M + M J + L_f M). -/
def lyapOp (vf : VectorField3) (M : Mat3Poly) (lam : Q) : Mat3Poly :=
  let J := jacobian vf
  let twoLam := Q.add lam lam
  fun a b =>
    let base := Poly.sub (Poly.scale twoLam (M a b)) (lieDeriv (M a b) vf)
    let jtm := Fin.foldl 3 (fun acc k => Poly.add acc (Poly.mul (J k a) (M k b))) Poly.zero
    let mj  := Fin.foldl 3 (fun acc k => Poly.add acc (Poly.mul (M a k) (J k b))) Poly.zero
    Poly.sub base (Poly.add jtm mj)

/-! ### Exact Vector Fields -/

/-- Lorenz-63 system: sigma = 10, rho = 28, beta = 8/3. -/
def lorenz63VF : VectorField3 :=
  { fx := [((1, 0, 0), Q.ofInt (-10)), ((0, 1, 0), Q.ofInt 10)]
    fy := [((1, 0, 0), Q.ofInt 28), ((0, 1, 0), Q.ofInt (-1)), ((1, 0, 1), Q.ofInt (-1))]
    fz := [((1, 1, 0), Q.one), ((0, 0, 1), Q.mk' (-8) 3)] }

/-- Lorenz-84 system: a = 1/4, b = 4, F = 8, G = 1. -/
def lorenz84VF : VectorField3 :=
  { fx := [((0, 2, 0), Q.ofInt (-1)), ((0, 0, 2), Q.ofInt (-1)), ((1, 0, 0), Q.mk' (-1) 4), ((0, 0, 0), Q.ofInt 2)]
    fy := [((1, 1, 0), Q.one), ((1, 0, 1), Q.ofInt (-4)), ((0, 1, 0), Q.ofInt (-1)), ((0, 0, 0), Q.one)]
    fz := [((1, 1, 0), Q.ofInt 4), ((1, 0, 1), Q.one), ((0, 0, 1), Q.ofInt (-1))] }

/-! ### Certificate Specifications -/

def IsAbsorbingEllipsoid (vf : VectorField3) (V : Poly) (alpha R : Q) : Prop :=
  Q.isPos alpha ∧ Q.isPos R ∧
  IsSOS (Poly.sub (Poly.const (Q.mul alpha R)) (Poly.add (lieDeriv V vf) (Poly.scale alpha V))) ∧
  IsSOS (Poly.sub V normSqPoly)

def IsTimeAvgUpperBound (vf : VectorField3) (phi V : Poly) (U : Q) : Prop :=
  IsSOS (Poly.sub (Poly.const U) (Poly.add phi (lieDeriv V vf)))

def IsTimeAvgLowerBound (vf : VectorField3) (phi V : Poly) (L : Q) : Prop :=
  IsSOS (Poly.sub phi (Poly.add (Poly.const L) (lieDeriv V vf)))

def IsLyapunovUpperBound (vf : VectorField3) (g : Poly) (M : Mat3Poly) (lam : Q) : Prop :=
  IsMatSOS (matSub M matIdentity) ∧
  ∃ Sg : Mat3Poly, IsMatSOS Sg ∧ IsMatSOS (matSub (lyapOp vf M lam) (matScalePoly g Sg))

/-! ### Observables -/

def obsX  : Poly := [((1, 0, 0), Q.one)]
def obsZ  : Poly := [((0, 0, 1), Q.one)]
def obsX2 : Poly := [((2, 0, 0), Q.one)]
def obsY2 : Poly := [((0, 2, 0), Q.one)]
def obsZ2 : Poly := [((0, 0, 2), Q.one)]
def obsY2Z2 : Poly := [((0, 2, 0), Q.one), ((0, 0, 2), Q.one)]

/-! ### Main Certified Theorems (13 Theorems) -/

/-! ### Universal Theorem Statements (13 Main Claims) -/

def stmt_lorenz63_absorbing : Prop :=
  ∃ V : Poly, IsAbsorbingEllipsoid lorenz63VF V Q.one (Q.mk' 121208 25)

def stmt_lorenz84_absorbing : Prop :=
  ∃ V : Poly, IsAbsorbingEllipsoid lorenz84VF V (Q.mk' 2 5) (Q.mk' 3086 25)

def stmt_lorenz63_z_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz63VF obsZ V (Q.mk' 541 20)

def stmt_lorenz63_x2_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz63VF obsX2 V (Q.mk' 1441 20)

def stmt_lorenz63_z2_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz63VF obsZ2 V (Q.mk' 14581 20)

def stmt_lorenz63_y2_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz63VF obsY2 V (Q.mk' 454 5)

def stmt_lorenz84_x_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz84VF obsX V (Q.mk' 811 100)

def stmt_lorenz84_x_lower : Prop :=
  ∃ V : Poly, IsTimeAvgLowerBound lorenz84VF obsX V (Q.mk' 51 100)

def stmt_lorenz84_x2_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz84VF obsX2 V (Q.mk' 3203 50)

def stmt_lorenz84_x2_lower : Prop :=
  ∃ V : Poly, IsTimeAvgLowerBound lorenz84VF obsX2 V (Q.mk' 83 100)

def stmt_lorenz84_y2z2_upper : Prop :=
  ∃ V : Poly, IsTimeAvgUpperBound lorenz84VF obsY2Z2 V (Q.mk' 189 100)

def stmt_lorenz63_lyapunov_upper : Prop :=
  ∃ Vabs : Poly, ∃ M : Mat3Poly,
    IsAbsorbingEllipsoid lorenz63VF Vabs Q.one (Q.mk' 121208 25) ∧
    IsLyapunovUpperBound lorenz63VF (Poly.sub (Poly.const (Q.mk' 121208 25)) Vabs) M (Q.ofInt 15)

def stmt_lorenz84_lyapunov_upper : Prop :=
  ∃ Vabs : Poly, ∃ M : Mat3Poly,
    IsAbsorbingEllipsoid lorenz84VF Vabs (Q.mk' 2 5) (Q.mk' 3086 25) ∧
    IsLyapunovUpperBound lorenz84VF (Poly.sub (Poly.const (Q.mk' 3086 25)) Vabs) M (Q.ofInt 10)
