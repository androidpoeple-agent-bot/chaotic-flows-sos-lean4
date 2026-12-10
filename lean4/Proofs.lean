/-
  Proofs.lean
  Pure-kernel Lean 4.36.0 soundness bridge and `by decide` proofs for all 13
  exact rational SOS theorems in Statements.lean, using denominator-cleared
  pure-Int polynomial certificates.

  Strictly ZERO `native_decide`, ZERO `sorry`, ZERO `unsafe`, ZERO custom axioms.
-/
import Statements
import Certificates

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

namespace Proofs

/-! ### Rational Equivalence Helpers -/

theorem Q.eqv_refl (a : Q) : Q.eqv a a := rfl
theorem Q.eqv_symm {a b : Q} (h : Q.eqv a b) : Q.eqv b a := h.symm

theorem Q.eqv_trans {a b c : Q} (h1 : Q.eqv a b) (h2 : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl

theorem Q.eqv_add_compat {a a' b b' : Q} (ha : Q.eqv a a') (hb : Q.eqv b b') :
    Q.eqv (Q.add a b) (Q.add a' b') := by
  unfold Q.eqv Q.add at *
  simp only [Int.natCast_mul]
  calc (a.num * ↑b.den + b.num * ↑a.den) * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) + (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) + (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
          rw [ha, hb]
    _ = (a'.num * ↑b'.den + b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem Q.eqv_mul_compat {a a' b b' : Q} (ha : Q.eqv a a') (hb : Q.eqv b b') :
    Q.eqv (Q.mul a b) (Q.mul a' b') := by
  unfold Q.eqv Q.mul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by ac_rfl
    _ = (a'.num * ↑a.den) * (b'.num * ↑b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (↑a.den * ↑b.den) := by ac_rfl

theorem Q.eqv_add_same_den (a b : Int) (S : Nat) (hS : S > 0) :
    Q.eqv (Q.add ⟨a, S, hS⟩ ⟨b, S, hS⟩) ⟨a + b, S, hS⟩ := by
  unfold Q.eqv Q.add
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem Q.eqv_zero_same_den (S : Nat) (hS : S > 0) :
    Q.eqv Q.zero ⟨0, S, hS⟩ := by
  simp [Q.eqv, Q.zero]

theorem Q.eqv_ofInt_mul (a b : Int) :
    Q.eqv (Q.mul (Q.ofInt a) (Q.ofInt b)) (Q.ofInt (a * b)) := by
  simp [Q.eqv, Q.mul, Q.ofInt]

theorem Q.eqv_scale_same_den (w x : Int) (S : Nat) (hS : S > 0) :
    Q.eqv (Q.mul ⟨w, S, hS⟩ (Q.ofInt x)) ⟨w * x, S, hS⟩ := by
  simp [Q.eqv, Q.mul, Q.ofInt]

/-! ### Pure-Int Polynomial Algebra & Canonicalizer -/

def PolyZ.coeff (p : PolyZ) (m : Mon) : Int :=
  p.foldl (fun acc (m', c) => if m' == m then acc + c else acc) 0

def PolyZ.eqv (p q : PolyZ) : Prop :=
  ∀ m : Mon, PolyZ.coeff p m = PolyZ.coeff q m

def PolyZ.add (p q : PolyZ) : PolyZ := p ++ q

def PolyZ.scale (s : Int) (p : PolyZ) : PolyZ :=
  if s == 0 then [] else p.map fun (m, c) => (m, s * c)

def PolyZ.mulTerm (t : Mon × Int) (p : PolyZ) : PolyZ :=
  p.map fun (m, c) => ((t.1.1 + m.1, t.1.2.1 + m.2.1, t.1.2.2 + m.2.2), t.2 * c)

def PolyZ.mul (p q : PolyZ) : PolyZ :=
  p.foldl (fun acc t => PolyZ.add acc (PolyZ.mulTerm t q)) []

def PolyZ.toQ (p : PolyZ) : Poly :=
  p.map fun (m, c) => (m, Q.ofInt c)

def sosPolyZ (terms : List (Int × PolyZ)) : PolyZ :=
  terms.foldl (fun acc (w, q) => PolyZ.add acc (PolyZ.scale w (PolyZ.mul q q))) []

def matSosEntryZ (terms : List (Int × (PolyZ × PolyZ × PolyZ))) (i j : Fin 3) : PolyZ :=
  let getComp (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with
    | ⟨0, _⟩ => v.1
    | ⟨1, _⟩ => v.2.1
    | ⟨2, _⟩ => v.2.2
  terms.foldl (fun acc (w, q) =>
    PolyZ.add acc (PolyZ.scale w (PolyZ.mul (getComp q i) (getComp q j)))) []

/-! ### Int Coefficient Lemmas -/

theorem coeffZ_foldl_shift (p : PolyZ) (m : Mon) (acc1 acc2 : Int) :
    p.foldl (fun a (m', c) => if m' == m then a + c else a) (acc1 + acc2) =
    p.foldl (fun a (m', c) => if m' == m then a + c else a) acc1 + acc2 := by
  induction p generalizing acc1 acc2 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    split
    · have h1 : acc1 + acc2 + hd.2 = (acc1 + hd.2) + acc2 := by omega
      rw [h1]
      exact ih (acc1 + hd.2) acc2
    · exact ih acc1 acc2

theorem coeffZ_cons (hd : Mon × Int) (tl : PolyZ) (m : Mon) :
    PolyZ.coeff (hd :: tl) m = if hd.1 == m then PolyZ.coeff tl m + hd.2 else PolyZ.coeff tl m := by
  unfold PolyZ.coeff
  simp only [List.foldl_cons]
  split
  · have h := coeffZ_foldl_shift tl m 0 hd.2
    simpa [Int.zero_add] using h
  · rfl

theorem coeffZ_add (p q : PolyZ) (m : Mon) :
    PolyZ.coeff (PolyZ.add p q) m = PolyZ.coeff p m + PolyZ.coeff q m := by
  unfold PolyZ.add PolyZ.coeff
  rw [List.foldl_append]
  have h1 := coeffZ_foldl_shift q m 0 (PolyZ.coeff p m)
  simp only [Int.zero_add] at h1
  exact Eq.trans h1 (Int.add_comm _ _)

theorem coeffZ_scale (s : Int) (p : PolyZ) (m : Mon) :
    PolyZ.coeff (PolyZ.scale s p) m = s * PolyZ.coeff p m := by
  unfold PolyZ.scale
  by_cases hs : (s == 0) = true
  · have hs0 : s = 0 := beq_iff_eq.mp hs
    subst hs0
    simp [PolyZ.coeff]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [PolyZ.coeff]
    | cons hd tl ih =>
      simp only [List.map_cons]
      rw [coeffZ_cons, coeffZ_cons]
      split
      · rw [ih, Int.mul_add]
      · exact ih

/-! ### Fast Binary-Tree Checker on Pure-Int Polynomials -/

def monKey (m : Mon) : Nat := m.1 * 10000 + m.2.1 * 100 + m.2.2

theorem monKey_add (m1 m2 : Mon) :
    monKey (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2) = monKey m1 + monKey m2 := by
  simp only [monKey]; omega

theorem monKey_inj {m1 m2 : Mon} (h1 : m1.2.1 < 100 ∧ m1.2.2 < 100)
    (h2 : m2.2.1 < 100 ∧ m2.2.2 < 100) (heq : monKey m1 = monKey m2) : m1 = m2 := by
  simp only [monKey] at heq
  rcases m1 with ⟨a1, b1, c1⟩
  rcases m2 with ⟨a2, b2, c2⟩
  dsimp only at h1 h2 heq
  have ha : a1 = a2 := by omega
  have hb : b1 = b2 := by omega
  have hc : c1 = c2 := by omega
  subst ha hb hc; rfl

inductive PTree
  | leaf
  | node (k : Nat) (v : Int) (l r : PTree)

def PTree.All (P : Nat → Prop) : PTree → Prop
  | .leaf => True
  | .node k _ l r => P k ∧ l.All P ∧ r.All P

def PTree.WF : PTree → Prop
  | .leaf => True
  | .node k _ l r => l.All (· < k) ∧ r.All (· > k) ∧ l.WF ∧ r.WF

def PTree.insert (k : Nat) (v : Int) : PTree → PTree
  | .leaf => .node k v .leaf .leaf
  | .node k' v' l r =>
    if k == k' then .node k' (v' + v) l r
    else if k < k' then .node k' v' (l.insert k v) r
    else .node k' v' l (r.insert k v)

theorem PTree.insert_all {P : Nat → Prop} {t : PTree} (ht : t.All P) {k : Nat} (hk : P k) (v : Int) :
    (t.insert k v).All P := by
  induction t with
  | leaf => exact ⟨hk, trivial, trivial⟩
  | node k' v' l r ihl ihr =>
    rcases ht with ⟨hk', hl, hr⟩
    unfold PTree.insert
    split
    · exact ⟨hk', hl, hr⟩
    · split
      · exact ⟨hk', ihl hl, hr⟩
      · exact ⟨hk', hl, ihr hr⟩

theorem PTree.insert_wf {t : PTree} (ht : t.WF) (k : Nat) (v : Int) : (t.insert k v).WF := by
  induction t with
  | leaf => exact ⟨trivial, trivial, trivial, trivial⟩
  | node k' v' l r ihl ihr =>
    rcases ht with ⟨hl_all, hr_all, hl_wf, hr_wf⟩
    unfold PTree.insert
    by_cases heq : (k == k') = true
    · simp only [heq, ↓reduceIte]
      exact ⟨hl_all, hr_all, hl_wf, hr_wf⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte]
        exact ⟨PTree.insert_all hl_all hlt v, hr_all, ihl hl_wf, hr_wf⟩
      · simp only [hlt, ↓reduceIte]
        have hne : k ≠ k' := fun h => heq (beq_iff_eq.mpr h)
        have hgt : k > k' := by omega
        exact ⟨hl_all, PTree.insert_all hr_all hgt v, hl_wf, ihr hr_wf⟩

def PTree.get (k : Nat) : PTree → Int
  | .leaf => 0
  | .node k' v l r =>
    if k == k' then v
    else if k < k' then l.get k
    else r.get k

theorem PTree.get_eq_zero_of_all {t : PTree} {P : Nat → Prop} (ha : t.All P) {k : Nat} (hk : ¬ P k) :
    t.get k = 0 := by
  induction t with
  | leaf => rfl
  | node k' v l r ihl ihr =>
    rcases ha with ⟨hk', hl, hr⟩
    unfold PTree.get
    split
    · rename_i heq; exact absurd (beq_iff_eq.mp heq ▸ hk') hk
    · split
      · exact ihl hl
      · exact ihr hr

theorem PTree.get_insert {t : PTree} (hwf : t.WF) (k k0 : Nat) (v : Int) :
    (t.insert k v).get k0 = if k == k0 then t.get k0 + v else t.get k0 := by
  induction t with
  | leaf =>
    unfold PTree.insert PTree.get
    by_cases h : (k == k0) = true
    · have e := beq_iff_eq.mp h; subst e; simp
    · have h' : (k0 == k) = false := by
        cases hbeq : (k0 == k)
        · rfl
        · exact absurd (beq_iff_eq.mp hbeq).symm (fun e => h (beq_iff_eq.mpr e))
      simp only [h, h', Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
  | node k' v' l r ihl ihr =>
    rcases hwf with ⟨hl_all, hr_all, hl_wf, hr_wf⟩
    unfold PTree.insert
    by_cases hk : (k == k') = true
    · simp only [hk, ↓reduceIte]
      have heq : k = k' := beq_iff_eq.mp hk
      subst heq
      unfold PTree.get
      by_cases hk0 : (k == k0) = true
      · have heq0 : k = k0 := beq_iff_eq.mp hk0
        subst heq0
        simp only [beq_self_eq_true, ↓reduceIte]
      · have hk0' : (k0 == k) = false := by
          cases hbeq : (k0 == k)
          · rfl
          · exact absurd (beq_iff_eq.mp hbeq).symm (fun e => hk0 (beq_iff_eq.mpr e))
        simp only [hk0, hk0', Bool.false_eq_true, ↓reduceIte]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte]
        unfold PTree.get
        by_cases hk0' : (k0 == k') = true
        · have heq0 : k0 = k' := beq_iff_eq.mp hk0'
          subst heq0
          have hne : (k == k0) = false := Bool.eq_false_iff.mpr hk
          simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true]
        · simp only [hk0', Bool.false_eq_true, ↓reduceIte]
          by_cases hlt0 : k0 < k'
          · simp only [hlt0, ↓reduceIte]
            exact ihl hl_wf
          · simp only [hlt0, ↓reduceIte]
            have hne0 : k0 ≠ k' := fun h => hk0' (beq_iff_eq.mpr h)
            have hk_ne : (k == k0) = false := by
              cases hbeq : (k == k0)
              · rfl
              · exfalso; have := beq_iff_eq.mp hbeq; omega
            simp only [hk_ne, Bool.false_eq_true, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hne : k ≠ k' := fun h => hk (beq_iff_eq.mpr h)
        have hgt : k > k' := by omega
        unfold PTree.get
        by_cases hk0' : (k0 == k') = true
        · have heq0 : k0 = k' := beq_iff_eq.mp hk0'
          subst heq0
          have hkf : (k == k0) = false := Bool.eq_false_iff.mpr hk
          simp only [beq_self_eq_true, ↓reduceIte, hkf, Bool.false_eq_true]
        · simp only [hk0', Bool.false_eq_true, ↓reduceIte]
          by_cases hlt0 : k0 < k'
          · simp only [hlt0, ↓reduceIte]
            have hk_ne : (k == k0) = false := by
              cases hbeq : (k == k0)
              · rfl
              · exfalso; have := beq_iff_eq.mp hbeq; omega
            simp only [hk_ne, Bool.false_eq_true, ↓reduceIte]
          · simp only [hlt0, ↓reduceIte]
            exact ihr hr_wf

def PTree.allB (f : Nat → Int → Bool) : PTree → Bool
  | .leaf => true
  | .node k v l r => f k v && l.allB f && r.allB f

theorem PTree.allB_sound {t : PTree} {f : Nat → Int → Bool} (h : t.allB f = true) (hwf : t.WF) (k : Nat) :
    t.get k = 0 ∨ f k (t.get k) = true := by
  induction t with
  | leaf => left; rfl
  | node k' v l r ihl ihr =>
    rcases hwf with ⟨_, _, hl_wf, hr_wf⟩
    unfold PTree.allB at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h1a := (Bool.and_eq_true _ _).mp h1.1
    unfold PTree.get
    by_cases hk : (k == k') = true
    · simp only [hk, ↓reduceIte]
      right; rw [beq_iff_eq.mp hk]; exact h1a.1
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ihl h1a.2 hl_wf
      · exact ihr h1.2 hr_wf

def checkPTreeEq (t1 t2 : PTree) : Bool :=
  t1.allB (fun k v => v == t2.get k) && t2.allB (fun k v => v == t1.get k)

theorem checkPTreeEq_sound {t1 t2 : PTree} (h1 : t1.WF) (h2 : t2.WF)
    (heq : checkPTreeEq t1 t2 = true) (k : Nat) : t1.get k = t2.get k := by
  unfold checkPTreeEq at heq
  have hp := (Bool.and_eq_true _ _).mp heq
  cases PTree.allB_sound hp.1 h1 k with
  | inr hok => exact beq_iff_eq.mp hok
  | inl hz1 =>
    cases PTree.allB_sound hp.2 h2 k with
    | inr hok => exact (beq_iff_eq.mp hok).symm
    | inl hz2 => rw [hz1, hz2]

def PTree.fold (f : α → Nat → Int → α) (acc : α) : PTree → α
  | .leaf => acc
  | .node k v l r => r.fold f (f (l.fold f acc) k v)

def PTree.mulAdd (p q : List (Nat × Int)) (acc : PTree) : PTree :=
  p.foldl (fun t (k1, c1) =>
    q.foldl (fun t2 (k2, c2) => t2.insert (k1 + k2) (c1 * c2)) t) acc

def PTree.ofPolyZ (p : PolyZ) : PTree :=
  p.foldl (fun t (m, c) => t.insert (monKey m) c) .leaf

def PTree.ofSOSZ (terms : List (Int × PolyZ)) : PTree :=
  terms.foldl (fun acc (w, q) =>
    let qk := q.map (fun (m, c) => (monKey m, c))
    let qq := PTree.mulAdd qk qk .leaf
    qq.fold (fun a k v => a.insert k (w * v)) acc) .leaf

def PTree.ofMatSOSZ (terms : List (Int × (PolyZ × PolyZ × PolyZ))) (i j : Fin 3) : PTree :=
  let getComp (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  terms.foldl (fun acc (w, q) =>
    let p1 := (getComp q i).map (fun (m, c) => (monKey m, c))
    let p2 := (getComp q j).map (fun (m, c) => (monKey m, c))
    let qq := PTree.mulAdd p1 p2 .leaf
    qq.fold (fun a k v => a.insert k (w * v)) acc) .leaf

theorem PTree.fold_wf {t : PTree} {w : Int} {acc : PTree} (hwf : acc.WF) :
    (t.fold (fun a k v => a.insert k (w * v)) acc).WF := by
  induction t generalizing acc with
  | leaf => exact hwf
  | node k v l r ihl ihr => exact ihr (PTree.insert_wf (ihl hwf) k (w * v))

theorem PTree.fold_get {t : PTree} (ht : t.WF) {w : Int} {acc : PTree} (hacc : acc.WF) (k0 : Nat) :
    (t.fold (fun a k v => a.insert k (w * v)) acc).get k0 = acc.get k0 + w * t.get k0 := by
  induction t generalizing acc with
  | leaf => simp [PTree.fold, PTree.get]
  | node k v l r ihl ihr =>
    rcases ht with ⟨hl_all, hr_all, hl_wf, hr_wf⟩
    unfold PTree.fold
    have h1 := PTree.fold_wf (t := l) (w := w) hacc
    have h2 := PTree.insert_wf h1 k (w * v)
    rw [ihr hr_wf h2, PTree.get_insert h1 k k0 (w * v), ihl hl_wf hacc]
    have hget : (PTree.node k v l r).get k0 = if k0 == k then v else if k0 < k then l.get k0 else r.get k0 := rfl
    rw [hget]
    by_cases hk : (k0 == k) = true
    · have heq : k0 = k := beq_iff_eq.mp hk
      subst heq
      have h0l : l.get k0 = 0 := PTree.get_eq_zero_of_all hl_all (by intro h; omega)
      have h0r : r.get k0 = 0 := PTree.get_eq_zero_of_all hr_all (by intro h; omega)
      simp only [beq_self_eq_true, ↓reduceIte, h0l, h0r]
      omega
    · have hkf : (k0 == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      have hkf2 : (k == k0) = false := by
        cases hbeq : (k == k0)
        · rfl
        · exact absurd (beq_iff_eq.mp hbeq).symm (fun e => hk (beq_iff_eq.mpr e))
      simp only [hkf2, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k0 < k
      · have h0r : r.get k0 = 0 := PTree.get_eq_zero_of_all hr_all (by intro h; omega)
        simp only [hlt, ↓reduceIte, h0r]; omega
      · have h0l : l.get k0 = 0 := PTree.get_eq_zero_of_all hl_all (by intro h; omega)
        simp only [hlt, ↓reduceIte, h0l]; omega

theorem PTree.mulAdd_wf (p q : List (Nat × Int)) (acc : PTree) (hacc : acc.WF) :
    (PTree.mulAdd p q acc).WF := by
  unfold PTree.mulAdd
  induction p generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    have hmt : ∀ (r : List (Nat × Int)) (a : PTree), a.WF →
        (r.foldl (fun t2 (k2, c2) => t2.insert (hd.1 + k2) (hd.2 * c2)) a).WF := by
      intro r
      induction r with
      | nil => intro a ha; exact ha
      | cons x xs ir => intro a ha; simp only [List.foldl_cons]; exact ir _ (PTree.insert_wf ha _ _)
    exact hmt q acc hacc

theorem PTree.ofPolyZ_wf (p : PolyZ) : (PTree.ofPolyZ p).WF := by
  unfold PTree.ofPolyZ
  have hgen : ∀ (l : PolyZ) (acc : PTree), acc.WF → (l.foldl (fun t (m, c) => t.insert (monKey m) c) acc).WF := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (PTree.insert_wf h _ _)
  exact hgen p .leaf trivial

theorem PTree.ofSOSZ_wf (terms : List (Int × PolyZ)) : (PTree.ofSOSZ terms).WF := by
  unfold PTree.ofSOSZ
  have hgen : ∀ (ts : List (Int × PolyZ)) (acc : PTree), acc.WF →
      (ts.foldl (fun a (w, q) =>
        (PTree.mulAdd (q.map fun (m, c) => (monKey m, c)) (q.map fun (m, c) => (monKey m, c)) .leaf).fold
          (fun a2 k v => a2.insert k (w * v)) a) acc).WF := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons hd tl ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (PTree.fold_wf h)
  exact hgen terms .leaf trivial

theorem PTree.ofMatSOSZ_wf (terms : List (Int × (PolyZ × PolyZ × PolyZ))) (i j : Fin 3) :
    (PTree.ofMatSOSZ terms i j).WF := by
  unfold PTree.ofMatSOSZ
  let getComp (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  have hgen : ∀ (ts : List (Int × (PolyZ × PolyZ × PolyZ))) (acc : PTree), acc.WF →
      (ts.foldl (fun a (w, q) =>
        (PTree.mulAdd ((getComp q i).map fun (m, c) => (monKey m, c)) ((getComp q j).map fun (m, c) => (monKey m, c)) .leaf).fold
          (fun a2 k v => a2.insert k (w * v)) a) acc).WF := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons hd tl ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (PTree.fold_wf h)
  exact hgen terms .leaf trivial

def PolyZ.ok50 (p : PolyZ) : Bool :=
  p.all fun (m, _) => decide (m.2.1 < 50 && m.2.2 < 50)

def PolyZ.ok100 (p : PolyZ) : Bool :=
  p.all fun (m, _) => decide (m.2.1 < 100 && m.2.2 < 100)

theorem PolyZ.ok100_of_ok50 {p : PolyZ} (h : PolyZ.ok50 p = true) : PolyZ.ok100 p = true := by
  unfold PolyZ.ok100 PolyZ.ok50 at *
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have hx' := of_decide_eq_true (h x hx)
  have hb := (Bool.and_eq_true _ _).mp hx'
  exact decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (by have := of_decide_eq_true hb.1; omega),
                                                    decide_eq_true (by have := of_decide_eq_true hb.2; omega)⟩)

theorem PolyZ.coeff_zero_of_not_ok100 {p : PolyZ} (hp : PolyZ.ok100 p = true) {m : Mon}
    (hm : ¬ (m.2.1 < 100 ∧ m.2.2 < 100)) : PolyZ.coeff p m = 0 := by
  have hgen : ∀ (l : PolyZ) (acc : Int), PolyZ.ok100 l = true →
      l.foldl (fun a (m', c) => if m' == m then a + c else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons hd tl ih =>
      intro acc hl
      unfold PolyZ.ok100 at hl
      rw [List.all_eq_true] at hl
      have hhd := of_decide_eq_true (hl hd (List.mem_cons_self ..))
      have hhd_b := (Bool.and_eq_true _ _).mp hhd
      have hne : (hd.1 == m) = false := by
        cases hbeq : (hd.1 == m)
        · rfl
        · exfalso
          have e := beq_iff_eq.mp hbeq
          rw [← e] at hm
          exact hm ⟨of_decide_eq_true hhd_b.1, of_decide_eq_true hhd_b.2⟩
      simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih acc (List.all_eq_true.mpr fun x hx => hl x (List.mem_cons_of_mem hd hx))
  exact hgen p 0 hp

theorem PolyZ.mul_ok100 {p q : PolyZ} (hp : PolyZ.ok50 p = true) (hq : PolyZ.ok50 q = true) :
    PolyZ.ok100 (PolyZ.mul p q) = true := by
  unfold PolyZ.ok50 at hp hq
  rw [List.all_eq_true] at hp hq
  have hadd : ∀ (a b : PolyZ), PolyZ.ok100 a = true → PolyZ.ok100 b = true → PolyZ.ok100 (PolyZ.add a b) = true := by
    intro a b ha hb
    unfold PolyZ.ok100 PolyZ.add at *
    rw [List.all_eq_true] at ha hb ⊢
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact ha x h
    | inr h => exact hb x h
  have hgen : ∀ (l : PolyZ) (acc : PolyZ),
      (∀ x ∈ l, decide (x.1.2.1 < 50 && x.1.2.2 < 50) = true) →
      PolyZ.ok100 acc = true → PolyZ.ok100 (l.foldl (fun a t => PolyZ.add a (PolyZ.mulTerm t q)) acc) = true := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem hd hx))
      apply hadd _ _ hacc
      unfold PolyZ.ok100 PolyZ.mulTerm
      rw [List.all_eq_true]
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have h1 := (Bool.and_eq_true _ _).mp (of_decide_eq_true (hl hd (List.mem_cons_self ..)))
      have h2 := (Bool.and_eq_true _ _).mp (of_decide_eq_true (hq y hy))
      exact decide_eq_true ((Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (by have := of_decide_eq_true h1.1; have := of_decide_eq_true h2.1; dsimp only; omega),
         decide_eq_true (by have := of_decide_eq_true h1.2; have := of_decide_eq_true h2.2; dsimp only; omega)⟩)
  exact hgen p [] hp (by simp [PolyZ.ok100])

theorem PolyZ.scale_ok100 (s : Int) {p : PolyZ} (hp : PolyZ.ok100 p = true) : PolyZ.ok100 (PolyZ.scale s p) = true := by
  unfold PolyZ.scale
  split
  · simp [PolyZ.ok100]
  · unfold PolyZ.ok100 at hp ⊢
    rw [List.all_eq_true] at hp ⊢
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hp y hy

theorem PTree.ofPolyZ_get {p : PolyZ} (hp : PolyZ.ok100 p = true) {m : Mon} (hm : m.2.1 < 100 ∧ m.2.2 < 100) :
    (PTree.ofPolyZ p).get (monKey m) = PolyZ.coeff p m := by
  unfold PTree.ofPolyZ
  have hgen : ∀ (l : PolyZ) (acc : PTree) (accz : PolyZ),
      acc.WF → PolyZ.ok100 l = true →
      (acc.get (monKey m) = PolyZ.coeff accz m) →
      (l.foldl (fun t (m', c) => t.insert (monKey m') c) acc).get (monKey m) =
      PolyZ.coeff (l.foldl (fun a t => PolyZ.add a [t]) accz) m := by
    intro l
    induction l with
    | nil => intro acc accz _ _ h; exact h
    | cons hd tl ih =>
      intro acc accz hwf hl h
      simp only [List.foldl_cons]
      unfold PolyZ.ok100 at hl
      rw [List.all_eq_true] at hl
      have hhd := (Bool.and_eq_true _ _).mp (of_decide_eq_true (hl hd (List.mem_cons_self ..)))
      have hhd_b : hd.1.2.1 < 100 ∧ hd.1.2.2 < 100 := ⟨of_decide_eq_true hhd.1, of_decide_eq_true hhd.2⟩
      apply ih _ _ (PTree.insert_wf hwf _ _) (List.all_eq_true.mpr fun x hx => hl x (List.mem_cons_of_mem hd hx))
      rw [PTree.get_insert hwf (monKey hd.1) (monKey m) hd.2, coeffZ_add, coeffZ_cons]
      by_cases hmeq : (hd.1 == m) = true
      · have e := beq_iff_eq.mp hmeq
        subst e
        simp only [beq_self_eq_true, ↓reduceIte, h, show PolyZ.coeff [] hd.1 = 0 from rfl, Int.zero_add]
      · have hne_key : (monKey hd.1 == monKey m) = false := by
          cases hbeq : (monKey hd.1 == monKey m)
          · rfl
          · exfalso
            have e := monKey_inj hhd_b hm (beq_iff_eq.mp hbeq)
            exact absurd (beq_iff_eq.mpr e) (by simp [hmeq])
        simp only [hne_key, hmeq, Bool.false_eq_true, ↓reduceIte, h, show PolyZ.coeff [] m = 0 from rfl, Int.add_zero]
  -- Note: PolyZ.coeff p m = PolyZ.coeff (p.foldl (fun a t => PolyZ.add a [t]) []) m
  have hfold_eq : ∀ (l accz : PolyZ), PolyZ.coeff (l.foldl (fun a t => PolyZ.add a [t]) accz) m =
      PolyZ.coeff accz m + PolyZ.coeff l m := by
    intro l
    induction l with
    | nil => intro accz; simp [PolyZ.coeff]
    | cons hd tl ih =>
      intro accz
      simp only [List.foldl_cons]
      rw [ih, coeffZ_add, coeffZ_cons, coeffZ_cons]
      simp [PolyZ.coeff]
      split <;> omega
  have h1 := hgen p .leaf [] trivial hp rfl
  rw [hfold_eq p [], show PolyZ.coeff ([] : PolyZ) m = 0 from rfl, Int.zero_add] at h1
  exact h1

theorem PTree.mulAdd_get {p q : PolyZ} (hp : PolyZ.ok50 p = true) (hq : PolyZ.ok50 q = true)
    {m : Mon} (hm : m.2.1 < 100 ∧ m.2.2 < 100) (acc : PTree) (hacc : acc.WF) :
    (PTree.mulAdd (p.map fun (m, c) => (monKey m, c)) (q.map fun (m, c) => (monKey m, c)) acc).get (monKey m) =
    acc.get (monKey m) + PolyZ.coeff (PolyZ.mul p q) m := by
  unfold PTree.mulAdd PolyZ.mul
  unfold PolyZ.ok50 at hp hq
  rw [List.all_eq_true] at hp hq
  have hgen : ∀ (l : PolyZ) (a : PTree) (az : PolyZ),
      a.WF → (∀ x ∈ l, decide (x.1.2.1 < 50 && x.1.2.2 < 50) = true) →
      a.get (monKey m) = acc.get (monKey m) + PolyZ.coeff az m →
      ((l.map fun (m, c) => (monKey m, c)).foldl (fun t (k1, c1) =>
        (q.map fun (m, c) => (monKey m, c)).foldl (fun t2 (k2, c2) => t2.insert (k1 + k2) (c1 * c2)) t) a).get (monKey m) =
      acc.get (monKey m) + PolyZ.coeff (l.foldl (fun a2 t => PolyZ.add a2 (PolyZ.mulTerm t q)) az) m := by
    intro l
    induction l with
    | nil => intro a az _ _ h; exact h
    | cons hd tl ih =>
      intro a az ha hl h
      simp only [List.map_cons, List.foldl_cons]
      have hmt : ∀ (r : PolyZ) (b : PTree) (bz : PolyZ),
          b.WF → (∀ y ∈ r, decide (y.1.2.1 < 50 && y.1.2.2 < 50) = true) →
          b.get (monKey m) = acc.get (monKey m) + PolyZ.coeff bz m →
          ((r.map fun (m, c) => (monKey m, c)).foldl (fun t2 (k2, c2) => t2.insert (monKey hd.1 + k2) (hd.2 * c2)) b).get (monKey m) =
          acc.get (monKey m) + PolyZ.coeff (PolyZ.add bz (PolyZ.mulTerm hd r)) m := by
        intro r
        induction r with
        | nil => intro b bz _ _ hb; unfold PolyZ.mulTerm; simp only [List.map_nil, List.foldl_nil]; rw [coeffZ_add, hb]; simp [PolyZ.coeff]
        | cons y ys ir =>
          intro b bz hb hr hbz
          simp only [List.map_cons, List.foldl_cons]
          have h1 := (Bool.and_eq_true _ _).mp (of_decide_eq_true (hl hd (List.mem_cons_self ..)))
          have h2 := (Bool.and_eq_true _ _).mp (of_decide_eq_true (hr y (List.mem_cons_self ..)))
          let msum : Mon := (hd.1.1 + y.1.1, hd.1.2.1 + y.1.2.1, hd.1.2.2 + y.1.2.2)
          have hmsum : msum.2.1 < 100 ∧ msum.2.2 < 100 :=
            ⟨by have := of_decide_eq_true h1.1; have := of_decide_eq_true h2.1; dsimp only [msum]; omega,
             by have := of_decide_eq_true h1.2; have := of_decide_eq_true h2.2; dsimp only [msum]; omega⟩
          have heq_sum := ir (b.insert (monKey hd.1 + monKey y.1) (hd.2 * y.2)) (PolyZ.add bz [(msum, hd.2 * y.2)])
            (PTree.insert_wf hb _ _) (fun z hz => hr z (List.mem_cons_of_mem y hz)) (by
              rw [PTree.get_insert hb _ (monKey m) (hd.2 * y.2), coeffZ_add, coeffZ_cons, show PolyZ.coeff [] m = 0 from rfl, Int.zero_add, hbz, ← monKey_add hd.1 y.1]
              by_cases hmeq : (msum == m) = true
              · have e := beq_iff_eq.mp hmeq
                dsimp only [msum] at e
                rw [e, beq_self_eq_true]
                simp only [hmeq, ↓reduceIte]; omega
              · have hne_key : (monKey (hd.1.1 + y.1.1, hd.1.2.1 + y.1.2.1, hd.1.2.2 + y.1.2.2) == monKey m) = false := by
                  cases hbeq : (monKey (hd.1.1 + y.1.1, hd.1.2.1 + y.1.2.1, hd.1.2.2 + y.1.2.2) == monKey m)
                  · rfl
                  · exfalso
                    have e := monKey_inj hmsum hm (beq_iff_eq.mp hbeq)
                    exact absurd (beq_iff_eq.mpr e) (by simp [hmeq])
                have hmeqf : (msum == m) = false := Bool.eq_false_iff.mpr hmeq
                simp only [hne_key, hmeqf, Bool.false_eq_true, ↓reduceIte, Int.add_zero])
          rw [heq_sum]
          rw [coeffZ_add, coeffZ_add, coeffZ_add, coeffZ_cons, show PolyZ.coeff [] m = 0 from rfl, Int.zero_add]
          unfold PolyZ.mulTerm
          simp only [List.map_cons]
          rw [coeffZ_cons]
          split <;> omega
      have hnext := hmt q a az ha hq h
      apply ih _ _ (PTree.mulAdd_wf [(monKey hd.1, hd.2)] (q.map fun (m, c) => (monKey m, c)) a ha)
        (fun x hx => hl x (List.mem_cons_of_mem hd hx))
      simpa [PTree.mulAdd] using hnext
  exact hgen p acc [] hacc hp (by simp [PolyZ.coeff])

theorem PTree.ofSOSZ_get {terms : List (Int × PolyZ)}
    (hok : terms.all (fun (_, q) => PolyZ.ok50 q) = true)
    {m : Mon} (hm : m.2.1 < 100 ∧ m.2.2 < 100) :
    (PTree.ofSOSZ terms).get (monKey m) = PolyZ.coeff (sosPolyZ terms) m := by
  unfold PTree.ofSOSZ sosPolyZ
  rw [List.all_eq_true] at hok
  have hgen : ∀ (ts : List (Int × PolyZ)) (acc : PTree) (accz : PolyZ),
      acc.WF → (∀ t ∈ ts, PolyZ.ok50 t.2 = true) →
      acc.get (monKey m) = PolyZ.coeff accz m →
      (ts.foldl (fun a (w, q) =>
        (PTree.mulAdd (q.map fun (m, c) => (monKey m, c)) (q.map fun (m, c) => (monKey m, c)) .leaf).fold
          (fun a2 k v => a2.insert k (w * v)) a) acc).get (monKey m) =
      PolyZ.coeff (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul q q))) accz) m := by
    intro ts
    induction ts with
    | nil => intro acc accz _ _ h; exact h
    | cons hd tl ih =>
      intro acc accz hwf hts h
      simp only [List.foldl_cons]
      have hhd := hts hd (List.mem_cons_self ..)
      have hqq_wf := PTree.mulAdd_wf (hd.2.map fun (m, c) => (monKey m, c)) (hd.2.map fun (m, c) => (monKey m, c)) .leaf trivial
      apply ih _ _ (PTree.fold_wf hwf) (fun x hx => hts x (List.mem_cons_of_mem hd hx))
      rw [PTree.fold_get hqq_wf hwf (monKey m), PTree.mulAdd_get hhd hhd hm .leaf trivial, coeffZ_add, coeffZ_scale, h]
      simp [PTree.get]
  exact hgen terms .leaf [] trivial hok (by simp [PTree.get, PolyZ.coeff])

theorem PTree.ofMatSOSZ_get {terms : List (Int × (PolyZ × PolyZ × PolyZ))}
    (hok : terms.all (fun (_, q) => PolyZ.ok50 q.1 && PolyZ.ok50 q.2.1 && PolyZ.ok50 q.2.2) = true)
    (i j : Fin 3) {m : Mon} (hm : m.2.1 < 100 ∧ m.2.2 < 100) :
    (PTree.ofMatSOSZ terms i j).get (monKey m) = PolyZ.coeff (matSosEntryZ terms i j) m := by
  unfold PTree.ofMatSOSZ matSosEntryZ
  let getComp (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  have hcomp_ok : ∀ (v : PolyZ × PolyZ × PolyZ),
      (PolyZ.ok50 v.1 && PolyZ.ok50 v.2.1 && PolyZ.ok50 v.2.2) = true → PolyZ.ok50 (getComp v i) = true := by
    intro v hv
    have h1 := (Bool.and_eq_true _ _).mp hv
    have h1a := (Bool.and_eq_true _ _).mp h1.1
    match i with | ⟨0, _⟩ => exact h1a.1 | ⟨1, _⟩ => exact h1a.2 | ⟨2, _⟩ => exact h1.2
  have hcomp_okj : ∀ (v : PolyZ × PolyZ × PolyZ),
      (PolyZ.ok50 v.1 && PolyZ.ok50 v.2.1 && PolyZ.ok50 v.2.2) = true → PolyZ.ok50 (getComp v j) = true := by
    intro v hv
    have h1 := (Bool.and_eq_true _ _).mp hv
    have h1a := (Bool.and_eq_true _ _).mp h1.1
    match j with | ⟨0, _⟩ => exact h1a.1 | ⟨1, _⟩ => exact h1a.2 | ⟨2, _⟩ => exact h1.2
  rw [List.all_eq_true] at hok
  have hgen : ∀ (ts : List (Int × (PolyZ × PolyZ × PolyZ))) (acc : PTree) (accz : PolyZ),
      acc.WF → (∀ t ∈ ts, (PolyZ.ok50 t.2.1 && PolyZ.ok50 t.2.2.1 && PolyZ.ok50 t.2.2.2) = true) →
      acc.get (monKey m) = PolyZ.coeff accz m →
      (ts.foldl (fun a (w, q) =>
        (PTree.mulAdd ((getComp q i).map fun (m, c) => (monKey m, c)) ((getComp q j).map fun (m, c) => (monKey m, c)) .leaf).fold
          (fun a2 k v => a2.insert k (w * v)) a) acc).get (monKey m) =
      PolyZ.coeff (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul (getComp q i) (getComp q j)))) accz) m := by
    intro ts
    induction ts with
    | nil => intro acc accz _ _ h; exact h
    | cons hd tl ih =>
      intro acc accz hwf hts h
      simp only [List.foldl_cons]
      have hhd := hts hd (List.mem_cons_self ..)
      have hi_ok := hcomp_ok hd.2 hhd
      have hj_ok := hcomp_okj hd.2 hhd
      have hqq_wf := PTree.mulAdd_wf ((getComp hd.2 i).map fun (m, c) => (monKey m, c)) ((getComp hd.2 j).map fun (m, c) => (monKey m, c)) .leaf trivial
      apply ih _ _ (PTree.fold_wf hwf) (fun x hx => hts x (List.mem_cons_of_mem hd hx))
      rw [PTree.fold_get hqq_wf hwf (monKey m), PTree.mulAdd_get hi_ok hj_ok hm .leaf trivial, coeffZ_add, coeffZ_scale, h]
      simp [PTree.get]
  exact hgen terms .leaf [] trivial hok (by simp [PTree.get, PolyZ.coeff])

theorem sosPolyZ_ok100 {terms : List (Int × PolyZ)} (hok : terms.all (fun (_, q) => PolyZ.ok50 q) = true) :
    PolyZ.ok100 (sosPolyZ terms) = true := by
  unfold sosPolyZ
  rw [List.all_eq_true] at hok
  have hadd : ∀ (a b : PolyZ), PolyZ.ok100 a = true → PolyZ.ok100 b = true → PolyZ.ok100 (PolyZ.add a b) = true := by
    intro a b ha hb
    unfold PolyZ.ok100 PolyZ.add at *
    rw [List.all_eq_true] at ha hb ⊢
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact ha x h
    | inr h => exact hb x h
  have hgen : ∀ (ts : List (Int × PolyZ)) (acc : PolyZ),
      (∀ t ∈ ts, PolyZ.ok50 t.2 = true) → PolyZ.ok100 acc = true →
      PolyZ.ok100 (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul q q))) acc) = true := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hts hacc
      simp only [List.foldl_cons]
      have hhd := hts hd (List.mem_cons_self ..)
      apply ih _ (fun x hx => hts x (List.mem_cons_of_mem hd hx))
      exact hadd _ _ hacc (PolyZ.scale_ok100 hd.1 (PolyZ.mul_ok100 hhd hhd))
  exact hgen terms [] hok (by simp [PolyZ.ok100])

theorem matSosEntryZ_ok100 {terms : List (Int × (PolyZ × PolyZ × PolyZ))}
    (hok : terms.all (fun (_, q) => PolyZ.ok50 q.1 && PolyZ.ok50 q.2.1 && PolyZ.ok50 q.2.2) = true) (i j : Fin 3) :
    PolyZ.ok100 (matSosEntryZ terms i j) = true := by
  unfold matSosEntryZ
  let getComp (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  have hcomp_ok : ∀ (v : PolyZ × PolyZ × PolyZ) (k : Fin 3),
      (PolyZ.ok50 v.1 && PolyZ.ok50 v.2.1 && PolyZ.ok50 v.2.2) = true → PolyZ.ok50 (getComp v k) = true := by
    intro v k hv
    have h1 := (Bool.and_eq_true _ _).mp hv
    have h1a := (Bool.and_eq_true _ _).mp h1.1
    match k with | ⟨0, _⟩ => exact h1a.1 | ⟨1, _⟩ => exact h1a.2 | ⟨2, _⟩ => exact h1.2
  rw [List.all_eq_true] at hok
  have hadd : ∀ (a b : PolyZ), PolyZ.ok100 a = true → PolyZ.ok100 b = true → PolyZ.ok100 (PolyZ.add a b) = true := by
    intro a b ha hb
    unfold PolyZ.ok100 PolyZ.add at *
    rw [List.all_eq_true] at ha hb ⊢
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact ha x h
    | inr h => exact hb x h
  have hgen : ∀ (ts : List (Int × (PolyZ × PolyZ × PolyZ))) (acc : PolyZ),
      (∀ t ∈ ts, (PolyZ.ok50 t.2.1 && PolyZ.ok50 t.2.2.1 && PolyZ.ok50 t.2.2.2) = true) → PolyZ.ok100 acc = true →
      PolyZ.ok100 (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul (getComp q i) (getComp q j)))) acc) = true := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc; exact hacc
    | cons hd tl ih =>
      intro acc hts hacc
      simp only [List.foldl_cons]
      have hhd := hts hd (List.mem_cons_self ..)
      apply ih _ (fun x hx => hts x (List.mem_cons_of_mem hd hx))
      exact hadd _ _ hacc (PolyZ.scale_ok100 hd.1 (PolyZ.mul_ok100 (hcomp_ok hd.2 i hhd) (hcomp_ok hd.2 j hhd)))
  exact hgen terms [] hok (by simp [PolyZ.ok100])

/-! ### Bridge from Q-Polynomials to Scaled Int-Polynomials -/

def scalePolyToZ (S : Nat) : Poly → Option PolyZ
  | [] => some []
  | (m, c) :: tl =>
    if S % c.den == 0 then
      match scalePolyToZ S tl with
      | some rest => some ((m, c.num * ((S / c.den : Nat) : Int)) :: rest)
      | none => none
    else none

theorem scalePolyToZ_sound {S : Nat} (hS : S > 0) {p : Poly} {pz : PolyZ}
    (h : scalePolyToZ S p = some pz) (m : Mon) :
    Q.eqv (Poly.coeff p m) ⟨PolyZ.coeff pz m, S, hS⟩ := by
  have hgen : ∀ (l : Poly) (lz : PolyZ) (acc : Q) (accz : Int),
      scalePolyToZ S l = some lz →
      Q.eqv acc ⟨accz, S, hS⟩ →
      Q.eqv (l.foldl (fun a (m', c) => if m' == m then Q.add a c else a) acc)
            ⟨lz.foldl (fun a (m', c) => if m' == m then a + c else a) accz, S, hS⟩ := by
    intro l
    induction l with
    | nil =>
      intro lz acc accz hlz hacc
      unfold scalePolyToZ at hlz
      cases hlz
      exact hacc
    | cons hd tl ih =>
      intro lz acc accz hlz hacc
      unfold scalePolyToZ at hlz
      split at hlz
      · rename_i hdiv
        cases hrest : scalePolyToZ S tl with
        | none => rw [hrest] at hlz; cases hlz
        | some rest =>
          rw [hrest] at hlz
          cases hlz
          simp only [List.foldl_cons]
          by_cases hm : (hd.1 == m) = true
          · simp only [hm, ↓reduceIte]
            apply ih rest _ _ hrest
            have hterm : Q.eqv hd.2 ⟨hd.2.num * ((S / hd.2.den : Nat) : Int), S, hS⟩ := by
              unfold Q.eqv
              dsimp only
              have hdvd : hd.2.den ∣ S := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
              have hmul : S = hd.2.den * (S / hd.2.den) := (Nat.mul_div_cancel' hdvd).symm
              calc hd.2.num * (S : Int)
                  = hd.2.num * ((hd.2.den : Int) * ((S / hd.2.den : Nat) : Int)) := by
                      rw [← Int.natCast_mul, ← hmul]
                _ = hd.2.num * ((S / hd.2.den : Nat) : Int) * (hd.2.den : Int) := by ac_rfl
            exact Q.eqv_trans (Q.eqv_add_compat hacc hterm) (Q.eqv_add_same_den accz _ S hS)
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            exact ih rest acc accz hrest hacc
      · cases hlz
  exact hgen p pz Q.zero 0 h (Q.eqv_zero_same_den S hS)

/-! ### Bridge from PolyZ.toQ to Poly -/

theorem poly_coeff_cons (hd : Mon × Q) (tl : Poly) (m : Mon) :
    Q.eqv (Poly.coeff (hd :: tl) m) (if hd.1 == m then Q.add (Poly.coeff tl m) hd.2 else Poly.coeff tl m) := by
  -- Prove shift for Q
  have hshift : ∀ (l : Poly) (acc1 acc2 : Q),
      Q.eqv (l.foldl (fun a (m', c) => if m' == m then Q.add a c else a) (Q.add acc1 acc2))
            (Q.add (l.foldl (fun a (m', c) => if m' == m then Q.add a c else a) acc1) acc2) := by
    intro l
    induction l with
    | nil => intro a1 a2; exact Q.eqv_refl _
    | cons x xs ih =>
      intro a1 a2
      simp only [List.foldl_cons]
      split
      · have hcomm : Q.eqv (Q.add (Q.add a1 a2) x.2) (Q.add (Q.add a1 x.2) a2) := by
          unfold Q.eqv Q.add
          simp only [Int.natCast_mul, Int.add_mul]
          have e1 : a1.num * ↑a2.den * ↑x.2.den * (↑a1.den * ↑x.2.den * ↑a2.den) =
                    a1.num * ↑x.2.den * ↑a2.den * (↑a1.den * ↑a2.den * ↑x.2.den) := by ac_rfl
          have e2 : a2.num * ↑a1.den * ↑x.2.den * (↑a1.den * ↑x.2.den * ↑a2.den) =
                    a2.num * (↑a1.den * ↑x.2.den) * (↑a1.den * ↑a2.den * ↑x.2.den) := by ac_rfl
          have e3 : x.2.num * (↑a1.den * ↑a2.den) * (↑a1.den * ↑x.2.den * ↑a2.den) =
                    x.2.num * ↑a1.den * ↑a2.den * (↑a1.den * ↑a2.den * ↑x.2.den) := by ac_rfl
          rw [e1, e2, e3, Int.add_assoc, Int.add_comm (a2.num * (↑a1.den * ↑x.2.den) * _), ← Int.add_assoc]
        have hfold : ∀ (ll : Poly) (x1 x2 : Q), Q.eqv x1 x2 →
            Q.eqv (ll.foldl (fun a (m', c) => if m' == m then Q.add a c else a) x1)
                  (ll.foldl (fun a (m', c) => if m' == m then Q.add a c else a) x2) := by
          intro ll
          induction ll with
          | nil => intro x1 x2 hx; exact hx
          | cons y ys ihl =>
            intro x1 x2 hx
            simp only [List.foldl_cons]
            split
            · exact ihl _ _ (Q.eqv_add_compat hx (Q.eqv_refl _))
            · exact ihl _ _ hx
        exact Q.eqv_trans (hfold xs _ _ hcomm) (ih (Q.add a1 x.2) a2)
      · exact ih a1 a2
  unfold Poly.coeff
  simp only [List.foldl_cons]
  split
  · exact hshift tl Q.zero hd.2
  · exact Q.eqv_refl _

theorem poly_coeff_add (p q : Poly) (m : Mon) :
    Q.eqv (Poly.coeff (Poly.add p q) m) (Q.add (Poly.coeff p m) (Poly.coeff q m)) := by
  have hgen : ∀ (l : Poly) (acc : Q),
      Q.eqv (l.foldl (fun a (m', c) => if m' == m then Q.add a c else a) acc)
            (Q.add acc (Poly.coeff l m)) := by
    intro l
    induction l with
    | nil => intro acc; simp [Poly.coeff, Q.eqv, Q.add, Q.zero]
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      have hc := poly_coeff_cons hd tl m
      by_cases hm : (hd.1 == m) = true
      · simp only [hm, ↓reduceIte] at hc ⊢
        have h1 := ih (Q.add acc hd.2)
        have hassoc : Q.eqv (Q.add (Q.add acc hd.2) (Poly.coeff tl m)) (Q.add acc (Q.add (Poly.coeff tl m) hd.2)) := by
          unfold Q.eqv Q.add
          simp only [Int.natCast_mul]
          calc ((acc.num * ↑hd.2.den + hd.2.num * ↑acc.den) * ↑(Poly.coeff tl m).den + (Poly.coeff tl m).num * (↑acc.den * ↑hd.2.den)) * (↑acc.den * (↑(Poly.coeff tl m).den * ↑hd.2.den))
              = acc.num * (↑(Poly.coeff tl m).den * ↑hd.2.den) * (↑acc.den * ↑hd.2.den * ↑(Poly.coeff tl m).den) +
                ((Poly.coeff tl m).num * ↑hd.2.den + hd.2.num * ↑(Poly.coeff tl m).den) * ↑acc.den * (↑acc.den * ↑hd.2.den * ↑(Poly.coeff tl m).den) := by
                simp only [Int.add_mul]; ac_rfl
            _ = (acc.num * (↑(Poly.coeff tl m).den * ↑hd.2.den) + ((Poly.coeff tl m).num * ↑hd.2.den + hd.2.num * ↑(Poly.coeff tl m).den) * ↑acc.den) * (↑acc.den * ↑hd.2.den * ↑(Poly.coeff tl m).den) := by
                rw [← Int.add_mul]
        exact Q.eqv_trans h1 (Q.eqv_trans hassoc (Q.eqv_add_compat (Q.eqv_refl acc) (Q.eqv_symm hc)))
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact Q.eqv_trans (ih acc) (Q.eqv_add_compat (Q.eqv_refl acc) (Q.eqv_symm hc))
  unfold Poly.add Poly.coeff
  rw [List.foldl_append]
  exact hgen q (Poly.coeff p m)

theorem poly_coeff_scale (s : Q) (p : Poly) (m : Mon) :
    Q.eqv (Poly.coeff (Poly.scale s p) m) (Q.mul s (Poly.coeff p m)) := by
  unfold Poly.scale
  by_cases hs : (s.num == 0) = true
  · simp only [hs, ↓reduceIte]
    have h0 : Poly.coeff ([] : Poly) m = Q.zero := rfl
    rw [h0]
    simp [Q.eqv, Q.mul, Q.zero, beq_iff_eq.mp hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [Poly.coeff, Q.eqv, Q.mul, Q.zero]
    | cons hd tl ih =>
      simp only [List.map_cons]
      have h1 := poly_coeff_cons (hd.1, Q.mul s hd.2) (tl.map fun (m, c) => (m, Q.mul s c)) m
      have h2 := poly_coeff_cons hd tl m
      by_cases hm : (hd.1 == m) = true
      · simp only [hm, ↓reduceIte] at h1 h2
        have h3 := Q.eqv_trans h1 (Q.eqv_add_compat ih (Q.eqv_refl _))
        have hmul_add : Q.eqv (Q.add (Q.mul s (Poly.coeff tl m)) (Q.mul s hd.2))
                              (Q.mul s (Q.add (Poly.coeff tl m) hd.2)) := by
          unfold Q.eqv Q.add Q.mul
          simp only [Int.natCast_mul, Int.add_mul, Int.mul_add]
          congr 1 <;> ac_rfl
        exact Q.eqv_trans h3 (Q.eqv_trans hmul_add (Q.eqv_mul_compat (Q.eqv_refl s) (Q.eqv_symm h2)))
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact Q.eqv_trans h1 (Q.eqv_trans ih (Q.eqv_mul_compat (Q.eqv_refl s) (Q.eqv_symm h2)))

theorem poly_coeff_toQ (p : PolyZ) (m : Mon) :
    Q.eqv (Poly.coeff (PolyZ.toQ p) m) (Q.ofInt (PolyZ.coeff p m)) := by
  induction p with
  | nil => simp [PolyZ.toQ, Poly.coeff, PolyZ.coeff, Q.eqv, Q.zero, Q.ofInt]
  | cons hd tl ih =>
    unfold PolyZ.toQ
    simp only [List.map_cons]
    have h1 := poly_coeff_cons (hd.1, Q.ofInt hd.2) (PolyZ.toQ tl) m
    rw [coeffZ_cons]
    by_cases hm : (hd.1 == m) = true
    · simp only [hm, ↓reduceIte] at h1 ⊢
      have h2 := Q.eqv_trans h1 (Q.eqv_add_compat ih (Q.eqv_refl _))
      have h3 : Q.eqv (Q.add (Q.ofInt (PolyZ.coeff tl m)) (Q.ofInt hd.2)) (Q.ofInt (PolyZ.coeff tl m + hd.2)) := by
        simp [Q.eqv, Q.add, Q.ofInt]
      exact Q.eqv_trans h2 h3
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      exact Q.eqv_trans h1 ih

theorem poly_coeff_mul_toQ (p q : PolyZ) (m : Mon) :
    Q.eqv (Poly.coeff (Poly.mul (PolyZ.toQ p) (PolyZ.toQ q)) m)
          (Q.ofInt (PolyZ.coeff (PolyZ.mul p q) m)) := by
  have hgen : ∀ (l : PolyZ) (acc : Poly) (accz : PolyZ),
      (∀ m', Q.eqv (Poly.coeff acc m') (Q.ofInt (PolyZ.coeff accz m'))) →
      Q.eqv (Poly.coeff ((PolyZ.toQ l).foldl (fun a t => Poly.add a (Poly.mulTerm t (PolyZ.toQ q))) acc) m)
            (Q.ofInt (PolyZ.coeff (l.foldl (fun a t => PolyZ.add a (PolyZ.mulTerm t q)) accz) m)) := by
    intro l
    induction l with
    | nil => intro acc accz h; exact h m
    | cons hd tl ih =>
      intro acc accz h
      unfold PolyZ.toQ
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      intro m'
      have hadd := poly_coeff_add acc (Poly.mulTerm (hd.1, Q.ofInt hd.2) (PolyZ.toQ q)) m'
      rw [coeffZ_add]
      have hmt : ∀ (r : PolyZ),
          Q.eqv (Poly.coeff (Poly.mulTerm (hd.1, Q.ofInt hd.2) (PolyZ.toQ r)) m')
                (Q.ofInt (PolyZ.coeff (PolyZ.mulTerm hd r) m')) := by
        intro r
        induction r with
        | nil => simp [PolyZ.toQ, Poly.mulTerm, PolyZ.mulTerm, Poly.coeff, PolyZ.coeff, Q.eqv, Q.zero, Q.ofInt]
        | cons x xs ix =>
          have c1 := poly_coeff_cons ((hd.1.1 + x.1.1, hd.1.2.1 + x.1.2.1, hd.1.2.2 + x.1.2.2), Q.mul (Q.ofInt hd.2) (Q.ofInt x.2)) (Poly.mulTerm (hd.1, Q.ofInt hd.2) (PolyZ.toQ xs)) m'
          have c2 := coeffZ_cons ((hd.1.1 + x.1.1, hd.1.2.1 + x.1.2.1, hd.1.2.2 + x.1.2.2), hd.2 * x.2) (PolyZ.mulTerm hd xs) m'
          change Q.eqv (Poly.coeff (((hd.1.1 + x.1.1, hd.1.2.1 + x.1.2.1, hd.1.2.2 + x.1.2.2), Q.mul (Q.ofInt hd.2) (Q.ofInt x.2)) :: Poly.mulTerm (hd.1, Q.ofInt hd.2) (PolyZ.toQ xs)) m')
                       (Q.ofInt (PolyZ.coeff (((hd.1.1 + x.1.1, hd.1.2.1 + x.1.2.1, hd.1.2.2 + x.1.2.2), hd.2 * x.2) :: PolyZ.mulTerm hd xs) m'))
          rw [c2]
          by_cases hm' : ((hd.1.1 + x.1.1, hd.1.2.1 + x.1.2.1, hd.1.2.2 + x.1.2.2) == m') = true
          · simp only [hm', ↓reduceIte] at c1 ⊢
            have hsum := Q.eqv_add_compat ix (Q.eqv_ofInt_mul hd.2 x.2)
            have hof : Q.eqv (Q.add (Q.ofInt (PolyZ.coeff (PolyZ.mulTerm hd xs) m')) (Q.ofInt (hd.2 * x.2)))
                             (Q.ofInt (PolyZ.coeff (PolyZ.mulTerm hd xs) m' + hd.2 * x.2)) := by
              simp [Q.eqv, Q.add, Q.ofInt]
            exact Q.eqv_trans c1 (Q.eqv_trans hsum hof)
          · simp only [hm', Bool.false_eq_true, ↓reduceIte] at c1 ⊢
            exact Q.eqv_trans c1 ix
      have hcomb := Q.eqv_add_compat (h m') (hmt q)
      have hof : Q.eqv (Q.add (Q.ofInt (PolyZ.coeff accz m')) (Q.ofInt (PolyZ.coeff (PolyZ.mulTerm hd q) m')))
                       (Q.ofInt (PolyZ.coeff accz m' + PolyZ.coeff (PolyZ.mulTerm hd q) m')) := by
        simp [Q.eqv, Q.add, Q.ofInt]
      exact Q.eqv_trans hadd (Q.eqv_trans hcomb hof)
  exact hgen p Poly.zero [] (fun m' => by simp [Poly.zero, Poly.coeff, PolyZ.coeff, Q.eqv, Q.zero, Q.ofInt])

def toQTerms (S : Nat) (hS : S > 0) (terms : List (Int × PolyZ)) : List (Q × Poly) :=
  terms.map fun (w, q) => (⟨w, S, hS⟩, PolyZ.toQ q)

theorem toQTerms_sound (S : Nat) (hS : S > 0) (terms : List (Int × PolyZ)) (m : Mon) :
    Q.eqv (Poly.coeff (sosPoly (toQTerms S hS terms)) m)
          ⟨PolyZ.coeff (sosPolyZ terms) m, S, hS⟩ := by
  have hgen : ∀ (ts : List (Int × PolyZ)) (acc : Poly) (accz : PolyZ),
      (∀ m', Q.eqv (Poly.coeff acc m') ⟨PolyZ.coeff accz m', S, hS⟩) →
      Q.eqv (Poly.coeff ((toQTerms S hS ts).foldl (fun a (w, q) => Poly.add a (Poly.scale w (Poly.mul q q))) acc) m)
            ⟨PolyZ.coeff (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul q q))) accz) m, S, hS⟩ := by
    intro ts
    induction ts with
    | nil => intro acc accz h; exact h m
    | cons hd tl ih =>
      intro acc accz h
      unfold toQTerms
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      intro m'
      have hadd := poly_coeff_add acc (Poly.scale ⟨hd.1, S, hS⟩ (Poly.mul (PolyZ.toQ hd.2) (PolyZ.toQ hd.2))) m'
      rw [coeffZ_add, coeffZ_scale]
      have hsc := poly_coeff_scale ⟨hd.1, S, hS⟩ (Poly.mul (PolyZ.toQ hd.2) (PolyZ.toQ hd.2)) m'
      have hmul := poly_coeff_mul_toQ hd.2 hd.2 m'
      have hterm := Q.eqv_trans hsc (Q.eqv_trans (Q.eqv_mul_compat (Q.eqv_refl _) hmul) (Q.eqv_scale_same_den hd.1 _ S hS))
      exact Q.eqv_trans hadd (Q.eqv_trans (Q.eqv_add_compat (h m') hterm) (Q.eqv_add_same_den _ _ S hS))
  exact hgen terms Poly.zero [] (fun m' => Q.eqv_zero_same_den S hS)

def toQMatTerms (S : Nat) (hS : S > 0) (terms : List (Int × (PolyZ × PolyZ × PolyZ))) :
    List (Q × (Poly × Poly × Poly)) :=
  terms.map fun (w, q) => (⟨w, S, hS⟩, (PolyZ.toQ q.1, PolyZ.toQ q.2.1, PolyZ.toQ q.2.2))

theorem toQMatTerms_sound (S : Nat) (hS : S > 0)
    (terms : List (Int × (PolyZ × PolyZ × PolyZ))) (i j : Fin 3) (m : Mon) :
    Q.eqv (Poly.coeff (matSosEntry (toQMatTerms S hS terms) i j) m)
          ⟨PolyZ.coeff (matSosEntryZ terms i j) m, S, hS⟩ := by
  let getCompZ (v : PolyZ × PolyZ × PolyZ) (k : Fin 3) : PolyZ :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  let getCompQ (v : Poly × Poly × Poly) (k : Fin 3) : Poly :=
    match k with | ⟨0, _⟩ => v.1 | ⟨1, _⟩ => v.2.1 | ⟨2, _⟩ => v.2.2
  have hcomp : ∀ (v : PolyZ × PolyZ × PolyZ) (k : Fin 3),
      getCompQ (PolyZ.toQ v.1, PolyZ.toQ v.2.1, PolyZ.toQ v.2.2) k = PolyZ.toQ (getCompZ v k) := by
    intro v k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hgen : ∀ (ts : List (Int × (PolyZ × PolyZ × PolyZ))) (acc : Poly) (accz : PolyZ),
      (∀ m', Q.eqv (Poly.coeff acc m') ⟨PolyZ.coeff accz m', S, hS⟩) →
      Q.eqv (Poly.coeff ((toQMatTerms S hS ts).foldl (fun a (w, q) => Poly.add a (Poly.scale w (Poly.mul (getCompQ q i) (getCompQ q j)))) acc) m)
            ⟨PolyZ.coeff (ts.foldl (fun a (w, q) => PolyZ.add a (PolyZ.scale w (PolyZ.mul (getCompZ q i) (getCompZ q j)))) accz) m, S, hS⟩ := by
    intro ts
    induction ts with
    | nil => intro acc accz h; exact h m
    | cons hd tl ih =>
      intro acc accz h
      unfold toQMatTerms
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      intro m'
      rw [hcomp hd.2 i, hcomp hd.2 j]
      have hadd := poly_coeff_add acc (Poly.scale ⟨hd.1, S, hS⟩ (Poly.mul (PolyZ.toQ (getCompZ hd.2 i)) (PolyZ.toQ (getCompZ hd.2 j)))) m'
      rw [coeffZ_add, coeffZ_scale]
      have hsc := poly_coeff_scale ⟨hd.1, S, hS⟩ (Poly.mul (PolyZ.toQ (getCompZ hd.2 i)) (PolyZ.toQ (getCompZ hd.2 j))) m'
      have hmul := poly_coeff_mul_toQ (getCompZ hd.2 i) (getCompZ hd.2 j) m'
      have hterm := Q.eqv_trans hsc (Q.eqv_trans (Q.eqv_mul_compat (Q.eqv_refl _) hmul) (Q.eqv_scale_same_den hd.1 _ S hS))
      exact Q.eqv_trans hadd (Q.eqv_trans (Q.eqv_add_compat (h m') hterm) (Q.eqv_add_same_den _ _ S hS))
  exact hgen terms Poly.zero [] (fun m' => Q.eqv_zero_same_den S hS)

/-! ### Decidable Checkers for Scaled Int Certificates -/

def checkNonnegZ (terms : List (Int × α)) : Bool :=
  terms.all fun (w, _) => decide (w ≥ 0)

theorem checkNonnegZ_sound {α : Type} {S : Nat} {_hS : S > 0} {terms : List (Int × α)}
    (h : checkNonnegZ terms = true) (f : Int × α → Q × β)
    (hf : ∀ t, (f t).1.num = t.1) :
    ∀ u ∈ terms.map f, Q.isNonneg u.1 := by
  intro u hu
  rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
  have hall := List.all_eq_true.mp h t ht
  change (f t).1.num ≥ 0
  rw [hf t]
  exact of_decide_eq_true hall

def checkScaledSOSZ (p : Poly) (cert : CertSOSZ) : Bool :=
  decide (cert.1 > 0) &&
  checkNonnegZ cert.2 &&
  cert.2.all (fun (_, q) => PolyZ.ok50 q) &&
  match scalePolyToZ cert.1 p with
  | none => false
  | some pz => PolyZ.ok50 pz && checkPTreeEq (PTree.ofPolyZ pz) (PTree.ofSOSZ cert.2)

theorem checkScaledSOSZ_sound {p : Poly} {cert : CertSOSZ}
    (h : checkScaledSOSZ p cert = true) : IsSOS p := by
  unfold checkScaledSOSZ at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h1a := (Bool.and_eq_true _ _).mp h1.1
  have h1b := (Bool.and_eq_true _ _).mp h1a.1
  have hS : cert.1 > 0 := of_decide_eq_true h1b.1
  have hnn := checkNonnegZ_sound (_hS := hS) h1b.2 (fun (w, q) => (⟨w, cert.1, hS⟩, PolyZ.toQ q)) (fun _ => rfl)
  have hok_q : cert.2.all (fun (_, q) => PolyZ.ok50 q) = true := h1a.2
  cases hsc : scalePolyToZ cert.1 p with
  | none => rw [hsc] at h1; cases h1.2
  | some pz =>
    rw [hsc] at h1
    have hp_all := (Bool.and_eq_true _ _).mp h1.2
    have hok_p50 : PolyZ.ok50 pz = true := hp_all.1
    have hok_p100 : PolyZ.ok100 pz = true := PolyZ.ok100_of_ok50 hok_p50
    have hok_s100 : PolyZ.ok100 (sosPolyZ cert.2) = true := sosPolyZ_ok100 hok_q
    have htree_eq := checkPTreeEq_sound (PTree.ofPolyZ_wf pz) (PTree.ofSOSZ_wf cert.2) hp_all.2
    refine ⟨toQTerms cert.1 hS cert.2, hnn, fun m => ?_⟩
    have hl := scalePolyToZ_sound hS hsc m
    have hr := toQTerms_sound cert.1 hS cert.2 m
    have hm : PolyZ.coeff pz m = PolyZ.coeff (sosPolyZ cert.2) m := by
      by_cases hbound : m.2.1 < 100 ∧ m.2.2 < 100
      · rw [← PTree.ofPolyZ_get hok_p100 hbound, ← PTree.ofSOSZ_get hok_q hbound]
        exact htree_eq (monKey m)
      · rw [PolyZ.coeff_zero_of_not_ok100 hok_p100 hbound, PolyZ.coeff_zero_of_not_ok100 hok_s100 hbound]
    rw [hm] at hl
    exact Q.eqv_trans hl (Q.eqv_symm hr)

def checkScaledMatSOSZ (H : Mat3Poly) (cert : CertMatSOSZ) : Bool :=
  decide (cert.1 > 0) &&
  checkNonnegZ cert.2 &&
  cert.2.all (fun (_, q) => PolyZ.ok50 q.1 && PolyZ.ok50 q.2.1 && PolyZ.ok50 q.2.2) &&
  (List.finRange 3).all fun i =>
    (List.finRange 3).all fun j =>
      match scalePolyToZ cert.1 (H i j) with
      | none => false
      | some pz => PolyZ.ok50 pz && checkPTreeEq (PTree.ofPolyZ pz) (PTree.ofMatSOSZ cert.2 i j)

theorem checkScaledMatSOSZ_sound {H : Mat3Poly} {cert : CertMatSOSZ}
    (h : checkScaledMatSOSZ H cert = true) : IsMatSOS H := by
  unfold checkScaledMatSOSZ at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h1a := (Bool.and_eq_true _ _).mp h1.1
  have h1b := (Bool.and_eq_true _ _).mp h1a.1
  have hS : cert.1 > 0 := of_decide_eq_true h1b.1
  have hnn := checkNonnegZ_sound (_hS := hS) h1b.2
    (fun (w, q) => (⟨w, cert.1, hS⟩, (PolyZ.toQ q.1, PolyZ.toQ q.2.1, PolyZ.toQ q.2.2))) (fun _ => rfl)
  have hok_q := h1a.2
  refine ⟨toQMatTerms cert.1 hS cert.2, hnn, fun i j m => ?_⟩
  have hi := List.all_eq_true.mp h1.2 i (List.mem_finRange i)
  have hij := List.all_eq_true.mp hi j (List.mem_finRange j)
  cases hsc : scalePolyToZ cert.1 (H i j) with
  | none => rw [hsc] at hij; cases hij
  | some pz =>
    rw [hsc] at hij
    have hp_all := (Bool.and_eq_true _ _).mp hij
    have hok_p50 : PolyZ.ok50 pz = true := hp_all.1
    have hok_p100 : PolyZ.ok100 pz = true := PolyZ.ok100_of_ok50 hok_p50
    have hok_s100 : PolyZ.ok100 (matSosEntryZ cert.2 i j) = true := matSosEntryZ_ok100 hok_q i j
    have htree_eq := checkPTreeEq_sound (PTree.ofPolyZ_wf pz) (PTree.ofMatSOSZ_wf cert.2 i j) hp_all.2
    have hl := scalePolyToZ_sound hS hsc m
    have hr := toQMatTerms_sound cert.1 hS cert.2 i j m
    have hm : PolyZ.coeff pz m = PolyZ.coeff (matSosEntryZ cert.2 i j) m := by
      by_cases hbound : m.2.1 < 100 ∧ m.2.2 < 100
      · rw [← PTree.ofPolyZ_get hok_p100 hbound, ← PTree.ofMatSOSZ_get hok_q i j hbound]
        exact htree_eq (monKey m)
      · rw [PolyZ.coeff_zero_of_not_ok100 hok_p100 hbound, PolyZ.coeff_zero_of_not_ok100 hok_s100 hbound]
    rw [hm] at hl
    exact Q.eqv_trans hl (Q.eqv_symm hr)

end Proofs

open Proofs

/-! ### 1. Global Absorbing Ellipsoids -/

theorem lorenz63_absorbing : stmt_lorenz63_absorbing := by
  refine ⟨cert_lorenz63_abs_V, by decide, by decide, ?_, ?_⟩
  · exact @checkScaledSOSZ_sound _ cert_lorenz63_abs_sos1 (by decide)
  · exact @checkScaledSOSZ_sound _ cert_lorenz63_abs_sos2 (by decide)

theorem lorenz84_absorbing : stmt_lorenz84_absorbing := by
  refine ⟨cert_lorenz84_abs_V, by decide, by decide, ?_, ?_⟩
  · exact @checkScaledSOSZ_sound _ cert_lorenz84_abs_sos1 (by decide)
  · exact @checkScaledSOSZ_sound _ cert_lorenz84_abs_sos2 (by decide)

/-! ### 2. Time-Averaged Observable Bounds -/

theorem lorenz63_z_upper : stmt_lorenz63_z_upper :=
  ⟨cert_lorenz63_z_upper_V, @checkScaledSOSZ_sound _ cert_lorenz63_z_upper_sos (by decide)⟩

theorem lorenz63_x2_upper : stmt_lorenz63_x2_upper :=
  ⟨cert_lorenz63_x2_upper_V, @checkScaledSOSZ_sound _ cert_lorenz63_x2_upper_sos (by decide)⟩

theorem lorenz63_z2_upper : stmt_lorenz63_z2_upper :=
  ⟨cert_lorenz63_z2_upper_V, @checkScaledSOSZ_sound _ cert_lorenz63_z2_upper_sos (by decide)⟩

theorem lorenz63_y2_upper : stmt_lorenz63_y2_upper :=
  ⟨cert_lorenz63_y2_upper_V, @checkScaledSOSZ_sound _ cert_lorenz63_y2_upper_sos (by decide)⟩

theorem lorenz84_x_upper : stmt_lorenz84_x_upper :=
  ⟨cert_lorenz84_x_upper_V, @checkScaledSOSZ_sound _ cert_lorenz84_x_upper_sos (by decide)⟩

theorem lorenz84_x_lower : stmt_lorenz84_x_lower :=
  ⟨cert_lorenz84_x_lower_V, @checkScaledSOSZ_sound _ cert_lorenz84_x_lower_sos (by decide)⟩

theorem lorenz84_x2_upper : stmt_lorenz84_x2_upper :=
  ⟨cert_lorenz84_x2_upper_V, @checkScaledSOSZ_sound _ cert_lorenz84_x2_upper_sos (by decide)⟩

theorem lorenz84_x2_lower : stmt_lorenz84_x2_lower :=
  ⟨cert_lorenz84_x2_lower_V, @checkScaledSOSZ_sound _ cert_lorenz84_x2_lower_sos (by decide)⟩

theorem lorenz84_y2z2_upper : stmt_lorenz84_y2z2_upper :=
  ⟨cert_lorenz84_y2_z2_upper_V, @checkScaledSOSZ_sound _ cert_lorenz84_y2_z2_upper_sos (by decide)⟩

/-! ### 3. Largest Lyapunov Exponent Upper Bounds -/

theorem lorenz63_lyapunov_upper : stmt_lorenz63_lyapunov_upper := by
  refine ⟨cert_lorenz63_abs_V, cert_lorenz63_lyap_M, ?_, ?_⟩
  · exact ⟨by decide, by decide, @checkScaledSOSZ_sound _ cert_lorenz63_abs_sos1 (by decide), @checkScaledSOSZ_sound _ cert_lorenz63_abs_sos2 (by decide)⟩
  · exact ⟨@checkScaledMatSOSZ_sound _ cert_lorenz63_lyap_sosM (by decide),
      matSosEntry (toQMatTerms cert_lorenz63_lyap_sos2.1 (by decide) cert_lorenz63_lyap_sos2.2),
      @checkScaledMatSOSZ_sound _ cert_lorenz63_lyap_sos2 (by decide),
      @checkScaledMatSOSZ_sound _ cert_lorenz63_lyap_sos1 (by decide)⟩

theorem lorenz84_lyapunov_upper : stmt_lorenz84_lyapunov_upper := by
  refine ⟨cert_lorenz84_abs_V, cert_lorenz84_lyap_M, ?_, ?_⟩
  · exact ⟨by decide, by decide, @checkScaledSOSZ_sound _ cert_lorenz84_abs_sos1 (by decide), @checkScaledSOSZ_sound _ cert_lorenz84_abs_sos2 (by decide)⟩
  · exact ⟨@checkScaledMatSOSZ_sound _ cert_lorenz84_lyap_sosM (by decide),
      matSosEntry (toQMatTerms cert_lorenz84_lyap_sos2.1 (by decide) cert_lorenz84_lyap_sos2.2),
      @checkScaledMatSOSZ_sound _ cert_lorenz84_lyap_sos2 (by decide),
      @checkScaledMatSOSZ_sound _ cert_lorenz84_lyap_sos1 (by decide)⟩

/-! ### Axiom Audit -/
#print axioms lorenz63_absorbing
#print axioms lorenz84_absorbing
#print axioms lorenz63_z_upper
#print axioms lorenz63_x2_upper
#print axioms lorenz63_z2_upper
#print axioms lorenz63_y2_upper
#print axioms lorenz84_x_upper
#print axioms lorenz84_x_lower
#print axioms lorenz84_x2_upper
#print axioms lorenz84_x2_lower
#print axioms lorenz84_y2z2_upper
#print axioms lorenz63_lyapunov_upper
#print axioms lorenz84_lyapunov_upper
