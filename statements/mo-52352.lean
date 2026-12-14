/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 52352:
Extending a representable functor from normal schemes to non-normal schemes
via the cuspidal cubic normalization obstruction.
Source: https://mathoverflow.net/questions/52352
-/

import Mathlib.Init

namespace OMA.S_mo_52352

/-- Concrete commutative ring with explicit operations and axioms. -/
structure CommRing where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  zero : Carrier
  one : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_zero : ∀ x : Carrier, add x zero = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  add_comm : ∀ x y : Carrier, add x y = add y x
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : Carrier, mul one x = x
  mul_one : ∀ x : Carrier, mul x one = x
  mul_comm : ∀ x y : Carrier, mul x y = mul y x
  left_distrib : ∀ x y z : Carrier, mul x (add y z) = add (mul x y) (mul x z)

/-- Unital ring homomorphism between commutative rings. -/
structure RingHom (R S : CommRing) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ x y : R.Carrier, toFun (R.add x y) = S.add (toFun x) (toFun y)
  map_mul : ∀ x y : R.Carrier, toFun (R.mul x y) = S.mul (toFun x) (toFun y)
  map_neg : ∀ x : R.Carrier, toFun (R.neg x) = S.neg (toFun x)

/-- Concrete field with decidable zero test (for constructive geometric points). -/
structure FieldStruct extends CommRing where
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ x : Carrier, x ≠ zero → mul x (inv x) = one
  decZero : ∀ x : Carrier, Decidable (x = zero)

/-- Strip trailing zeros from a coefficient list. -/
def stripZeros : List Int → List Int
  | [] => []
  | a :: rest =>
    match stripZeros rest with
    | [] => if a = 0 then [] else [a]
    | r => a :: r

/-- Extract the k-th coefficient of a polynomial represented as a coefficient list. -/
def polyCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k + 1 => polyCoeff rest k

/-- Coefficient-wise addition of polynomial lists. -/
def listAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

/-- Coefficient-wise negation of a polynomial list. -/
def listNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: listNeg xs

/-- Scalar multiplication of a polynomial list by an integer. -/
def listScale (a : Int) : List Int → List Int
  | [] => []
  | x :: xs => (a * x) :: listScale a xs

/-- Cauchy multiplication of polynomial lists. -/
def listMul : List Int → List Int → List Int
  | [], _ => []
  | a :: xs, ys => listAdd (listScale a ys) (0 :: listMul xs ys)

/-- Canonical univariate polynomial in Z[t] with no trailing zeros. -/
structure IntPoly where
  coeffs : List Int
  isNorm : stripZeros coeffs = coeffs

/-- Evaluate a polynomial in Z[t] at an integer c via Horner's method. -/
def listEvalZ (c : Int) : List Int → Int
  | [] => 0
  | a :: rest => a + c * listEvalZ c rest

/-- Evaluation of an IntPoly at an integer c. -/
def polyEvalZ (p : IntPoly) (c : Int) : Int :=
  listEvalZ c p.coeffs

/-- Concrete polynomial ring Z[t] (coordinate ring of the affine line A^1_Z). -/
def intPolyRing : CommRing where
  Carrier := IntPoly
  add := fun p q =>
    ⟨stripZeros (listAdd p.coeffs q.coeffs), by
      have hidem : ∀ l : List Int, stripZeros (stripZeros l) = stripZeros l := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih =>
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, stripZeros]
            · simp only [ha, ↓reduceIte, stripZeros]
          | cons b bs =>
            rw [h] at ih
            change (match stripZeros (b :: bs) with | [] => if a = 0 then [] else [a] | r => a :: r) = a :: b :: bs
            rw [ih]
      exact hidem _⟩
  mul := fun p q =>
    ⟨stripZeros (listMul p.coeffs q.coeffs), by
      have hidem : ∀ l : List Int, stripZeros (stripZeros l) = stripZeros l := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih =>
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, stripZeros]
            · simp only [ha, ↓reduceIte, stripZeros]
          | cons b bs =>
            rw [h] at ih
            change (match stripZeros (b :: bs) with | [] => if a = 0 then [] else [a] | r => a :: r) = a :: b :: bs
            rw [ih]
      exact hidem _⟩
  zero := ⟨[], rfl⟩
  one := ⟨[1], rfl⟩
  neg := fun p =>
    ⟨stripZeros (listNeg p.coeffs), by
      have hidem : ∀ l : List Int, stripZeros (stripZeros l) = stripZeros l := by
        intro l
        induction l with
        | nil => rfl
        | cons a rest ih =>
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, stripZeros]
            · simp only [ha, ↓reduceIte, stripZeros]
          | cons b bs =>
            rw [h] at ih
            change (match stripZeros (b :: bs) with | [] => if a = 0 then [] else [a] | r => a :: r) = a :: b :: bs
            rw [ih]
      exact hidem _⟩
  add_assoc := fun p q r => by
    have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro k
        dsimp only [stripZeros]
        cases h : stripZeros rest with
        | nil =>
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' =>
              have := ih k'
              rw [h] at this
              exact this
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' =>
              have := ih k'
              rw [h] at this
              exact this
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' =>
            have := ih k'
            rw [h] at this
            exact this
    have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
      intro xs
      induction xs with
      | nil =>
        intro ys k
        dsimp only [listAdd, polyCoeff]
        omega
      | cons x xs ih =>
        intro ys k
        cases ys with
        | nil =>
          dsimp only [listAdd, polyCoeff]
          omega
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' => exact ih ys k'
    have hext : ∀ (u v : IntPoly), (∀ k, polyCoeff u.coeffs k = polyCoeff v.coeffs k) → u = v := by
      intro ⟨ul, hu⟩ ⟨vl, hv⟩ h
      have hlist : ∀ (l1 l2 : List Int), stripZeros l1 = l1 → stripZeros l2 = l2 →
          (∀ k, polyCoeff l1 k = polyCoeff l2 k) → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ h2 hc
          cases l2 with
          | nil => rfl
          | cons b bs =>
            have h0 : (0 : Int) = b := hc 0
            subst h0
            have hrest : ∀ k, polyCoeff bs k = 0 := fun k => (hc (k + 1)).symm
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]
                rw [hcs, hc0]
                rfl
            have hbs : stripZeros bs = [] := hstrip_nil bs hrest
            dsimp only [stripZeros] at h2
            rw [hbs] at h2
            cases h2
        | cons a as ih =>
          intro l2 h1 h2 hc
          cases l2 with
          | nil =>
            have h0 : a = 0 := hc 0
            subst h0
            have hrest : ∀ k, polyCoeff as k = 0 := fun k => hc (k + 1)
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]
                rw [hcs, hc0]
                rfl
            have has : stripZeros as = [] := hstrip_nil as hrest
            dsimp only [stripZeros] at h1
            rw [has] at h1
            cases h1
          | cons b bs =>
            have h0 : a = b := hc 0
            have h1' : stripZeros as = as := by
              dsimp only [stripZeros] at h1
              cases hsr : stripZeros as with
              | nil =>
                rw [hsr] at h1
                by_cases ha : a = 0
                · simp only [ha, ↓reduceIte] at h1; cases h1
                · simp only [ha, ↓reduceIte] at h1
                  cases h1; rfl
              | cons c cs =>
                rw [hsr] at h1
                cases h1; rfl
            have h2' : stripZeros bs = bs := by
              dsimp only [stripZeros] at h2
              cases hsr : stripZeros bs with
              | nil =>
                rw [hsr] at h2
                by_cases hb : b = 0
                · simp only [hb, ↓reduceIte] at h2; cases h2
                · simp only [hb, ↓reduceIte] at h2
                  cases h2; rfl
              | cons c cs =>
                rw [hsr] at h2
                cases h2; rfl
            have htail := ih bs h1' h2' (fun k => hc (k + 1))
            rw [h0, htail]
      have hl := hlist ul vl hu hv h
      subst hl
      rfl
    apply hext
    intro k
    dsimp only []
    rw [hstrip_coeff, hadd_coeff, hstrip_coeff, hadd_coeff, hstrip_coeff, hadd_coeff, hstrip_coeff, hadd_coeff]
    omega
  zero_add := fun p => by
    have h1 : listAdd [] p.coeffs = p.coeffs := rfl
    cases p with
    | mk cs hc =>
      dsimp only []
      rw [h1]
      congr 1
  add_zero := fun p => by
    have h1 : ∀ l : List Int, listAdd l [] = l := fun l => by cases l <;> rfl
    cases p with
    | mk cs hc =>
      dsimp only []
      rw [h1]
      congr 1
  add_left_neg := fun p => by
    have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ihc =>
        intro hz
        have hc0 : c = 0 := hz 0
        have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
        dsimp only [stripZeros]
        rw [hcs, hc0]
        rfl
    have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro k
        dsimp only [stripZeros]
        cases h : stripZeros rest with
        | nil =>
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => have := ih k'; rw [h] at this; exact this
    have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
      intro xs
      induction xs with
      | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
      | cons x xs ih =>
        intro ys k
        cases ys with
        | nil => dsimp only [listAdd, polyCoeff]; omega
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' => exact ih ys k'
    have hneg_coeff : ∀ (xs : List Int) (k : Nat), polyCoeff (listNeg xs) k = -(polyCoeff xs k) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have h0 : stripZeros (listAdd (stripZeros (listNeg p.coeffs)) p.coeffs) = [] := by
      apply hstrip_nil
      intro k
      rw [hadd_coeff, hstrip_coeff, hneg_coeff]
      omega
    cases p with
    | mk cs hc =>
      dsimp only []
      congr 1
  add_comm := fun p q => by
    have hadd_comm : ∀ xs ys : List Int, listAdd xs ys = listAdd ys xs := by
      intro xs
      induction xs with
      | nil => intro ys; cases ys <;> rfl
      | cons x xs ih =>
        intro ys
        cases ys with
        | nil => rfl
        | cons y ys =>
          dsimp only [listAdd]
          rw [Int.add_comm x y, ih ys]
    congr 1
    rw [hadd_comm]
  mul_assoc := fun p q r => by
    have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro k
        dsimp only [stripZeros]
        cases h : stripZeros rest with
        | nil =>
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => have := ih k'; rw [h] at this; exact this
    have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
      intro xs
      induction xs with
      | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
      | cons x xs ih =>
        intro ys k
        cases ys with
        | nil => dsimp only [listAdd, polyCoeff]; omega
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' => exact ih ys k'
    have hscale_coeff : ∀ (a : Int) (xs : List Int) (k : Nat),
        polyCoeff (listScale a xs) k = a * polyCoeff xs k := by
      intro a xs
      induction xs with
      | nil => intro _; dsimp only [listScale, polyCoeff]; rw [Int.mul_zero]
      | cons x xs ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have hmul_congr_left : ∀ (xs1 xs2 ys : List Int),
        (∀ k, polyCoeff xs1 k = polyCoeff xs2 k) →
        ∀ k, polyCoeff (listMul xs1 ys) k = polyCoeff (listMul xs2 ys) k := by
      intro xs1
      induction xs1 with
      | nil =>
        intro xs2 ys h
        induction xs2 with
        | nil => intro _; rfl
        | cons b bs ihb =>
          intro k
          have hb : b = 0 := (h 0).symm
          dsimp only [listMul]
          rw [hadd_coeff, hscale_coeff, hb, Int.zero_mul, Int.zero_add]
          cases k with
          | zero => rfl
          | succ k' => exact ihb (fun j => h (j + 1)) k'
      | cons a as iha =>
        intro xs2 ys h
        cases xs2 with
        | nil =>
          intro k
          have ha : a = 0 := h 0
          dsimp only [listMul]
          rw [hadd_coeff, hscale_coeff, ha, Int.zero_mul, Int.zero_add]
          cases k with
          | zero => rfl
          | succ k' => exact iha [] ys (fun j => h (j + 1)) k'
        | cons b bs =>
          intro k
          have hab : a = b := h 0
          dsimp only [listMul]
          rw [hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, hab]
          cases k with
          | zero => rfl
          | succ k' =>
            dsimp only [polyCoeff]
            rw [iha bs ys (fun j => h (j + 1)) k']
    have hmul_congr_right : ∀ (xs ys1 ys2 : List Int),
        (∀ k, polyCoeff ys1 k = polyCoeff ys2 k) →
        ∀ k, polyCoeff (listMul xs ys1) k = polyCoeff (listMul xs ys2) k := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons a as ih =>
        intro ys1 ys2 h k
        dsimp only [listMul]
        rw [hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, h k]
        cases k with
        | zero => rfl
        | succ k' =>
          dsimp only [polyCoeff]
          rw [ih ys1 ys2 h k']
    have hmul_add_left : ∀ (xs ys zs : List Int) (k : Nat),
        polyCoeff (listMul (listAdd xs ys) zs) k =
        polyCoeff (listMul xs zs) k + polyCoeff (listMul ys zs) k := by
      intro xs
      induction xs with
      | nil =>
        intro ys zs k
        dsimp only [listAdd, listMul, polyCoeff]
        omega
      | cons x xs ih =>
        intro ys zs k
        cases ys with
        | nil =>
          dsimp only [listAdd, listMul, polyCoeff]
          omega
        | cons y ys =>
          dsimp only [listAdd, listMul]
          rw [hadd_coeff, hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, hscale_coeff,
              Int.add_mul]
          cases k with
          | zero => dsimp only [polyCoeff]; omega
          | succ k' =>
            dsimp only [polyCoeff]
            rw [ih ys zs k']
            omega
    have hmul_scale_left : ∀ (a : Int) (xs ys : List Int) (k : Nat),
        polyCoeff (listMul (listScale a xs) ys) k = a * polyCoeff (listMul xs ys) k := by
      intro a xs
      induction xs with
      | nil => intro ys k; dsimp only [listScale, listMul, polyCoeff]; rw [Int.mul_zero]
      | cons x xs ih =>
        intro ys k
        dsimp only [listScale, listMul]
        rw [hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, Int.mul_add, Int.mul_assoc]
        cases k with
        | zero => dsimp only [polyCoeff]; rw [Int.mul_zero]
        | succ k' =>
          dsimp only [polyCoeff]
          rw [ih ys k']
    have hmul_assoc : ∀ (xs ys zs : List Int) (k : Nat),
        polyCoeff (listMul (listMul xs ys) zs) k = polyCoeff (listMul xs (listMul ys zs)) k := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons a as ih =>
        intro ys zs k
        dsimp only [listMul]
        rw [hmul_add_left, hmul_scale_left, hadd_coeff, hscale_coeff]
        cases k with
        | zero =>
          dsimp only [listMul, polyCoeff]
          rw [hadd_coeff, hscale_coeff, Int.zero_mul]
          dsimp only [polyCoeff]
          omega
        | succ k' =>
          dsimp only [listMul, polyCoeff]
          rw [hadd_coeff, hscale_coeff, Int.zero_mul, Int.zero_add]
          dsimp only [polyCoeff]
          rw [ih ys zs k']
    have hext : ∀ (u v : IntPoly), (∀ k, polyCoeff u.coeffs k = polyCoeff v.coeffs k) → u = v := by
      intro ⟨ul, hu⟩ ⟨vl, hv⟩ h
      have hlist : ∀ (l1 l2 : List Int), stripZeros l1 = l1 → stripZeros l2 = l2 →
          (∀ k, polyCoeff l1 k = polyCoeff l2 k) → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ h2 hc
          cases l2 with
          | nil => rfl
          | cons b bs =>
            have h0 : (0 : Int) = b := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have hbs : stripZeros bs = [] := hstrip_nil bs (fun k => (hc (k + 1)).symm)
            dsimp only [stripZeros] at h2; rw [hbs] at h2; cases h2
        | cons a as ih =>
          intro l2 h1 h2 hc
          cases l2 with
          | nil =>
            have h0 : a = 0 := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have has : stripZeros as = [] := hstrip_nil as (fun k => hc (k + 1))
            dsimp only [stripZeros] at h1; rw [has] at h1; cases h1
          | cons b bs =>
            have h0 : a = b := hc 0
            have h1' : stripZeros as = as := by
              dsimp only [stripZeros] at h1
              cases hsr : stripZeros as with
              | nil =>
                rw [hsr] at h1
                by_cases ha : a = 0
                · simp only [ha, ↓reduceIte] at h1; cases h1
                · simp only [ha, ↓reduceIte] at h1; cases h1; rfl
              | cons c cs => rw [hsr] at h1; cases h1; rfl
            have h2' : stripZeros bs = bs := by
              dsimp only [stripZeros] at h2
              cases hsr : stripZeros bs with
              | nil =>
                rw [hsr] at h2
                by_cases hb : b = 0
                · simp only [hb, ↓reduceIte] at h2; cases h2
                · simp only [hb, ↓reduceIte] at h2; cases h2; rfl
              | cons c cs => rw [hsr] at h2; cases h2; rfl
            rw [h0, ih bs h1' h2' (fun k => hc (k + 1))]
      have hl := hlist ul vl hu hv h
      subst hl
      rfl
    apply hext
    intro k
    dsimp only []
    rw [hstrip_coeff, hstrip_coeff]
    rw [hmul_congr_left (stripZeros (listMul p.coeffs q.coeffs)) (listMul p.coeffs q.coeffs) r.coeffs
          (hstrip_coeff _)]
    rw [hmul_congr_right p.coeffs (stripZeros (listMul q.coeffs r.coeffs)) (listMul q.coeffs r.coeffs)
          (hstrip_coeff _)]
    exact hmul_assoc p.coeffs q.coeffs r.coeffs k
  one_mul := fun p => by
    have h1 : ∀ l : List Int, listAdd (listScale 1 l) [0] =
        match l with | [] => [0] | a :: rest => a :: rest := by
      intro l
      cases l with
      | nil => rfl
      | cons a rest =>
        dsimp only [listScale, listAdd]
        rw [Int.one_mul, Int.add_zero]
        have hsc : ∀ r : List Int, listScale 1 r = r := by
          intro r
          induction r with
          | nil => rfl
          | cons b bs ih => dsimp only [listScale]; rw [Int.one_mul, ih]
        have hnil : ∀ r : List Int, listAdd r [] = r := fun r => by cases r <;> rfl
        rw [hsc, hnil]
    cases p with
    | mk cs hc =>
      congr 1
      dsimp only [listMul]
      rw [h1]
      cases cs with
      | nil => rfl
      | cons a rest => exact hc
  mul_one := fun p => by
    have h1 : ∀ l : List Int, stripZeros (listMul l [1]) = stripZeros l := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        dsimp only [listMul, listScale, listAdd, stripZeros]
        rw [Int.mul_one, Int.add_zero, ih]
    cases p with
    | mk cs hc =>
      dsimp only []
      congr 1
      rw [h1, hc]
  mul_comm := fun p q => by
    have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro k
        dsimp only [stripZeros]
        cases h : stripZeros rest with
        | nil =>
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => have := ih k'; rw [h] at this; exact this
    have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
      intro xs
      induction xs with
      | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
      | cons x xs ih =>
        intro ys k
        cases ys with
        | nil => dsimp only [listAdd, polyCoeff]; omega
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' => exact ih ys k'
    have hscale_coeff : ∀ (a : Int) (xs : List Int) (k : Nat),
        polyCoeff (listScale a xs) k = a * polyCoeff xs k := by
      intro a xs
      induction xs with
      | nil => intro _; dsimp only [listScale, polyCoeff]; rw [Int.mul_zero]
      | cons x xs ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have hmul_nil_right : ∀ (xs : List Int) (k : Nat), polyCoeff (listMul xs []) k = 0 := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons a as ih =>
        intro k
        dsimp only [listMul, listScale, listAdd]
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have hmul_cons_right : ∀ (xs ys : List Int) (b : Int) (k : Nat),
        polyCoeff (listMul xs (b :: ys)) k =
        b * polyCoeff xs k + (match k with | 0 => 0 | k' + 1 => polyCoeff (listMul xs ys) k') := by
      intro xs
      induction xs with
      | nil =>
        intro ys b k
        dsimp only [listMul, polyCoeff]
        rw [Int.mul_zero]
        cases k <;> rfl
      | cons a as ih =>
        intro ys b k
        dsimp only [listMul]
        rw [hadd_coeff, hscale_coeff]
        cases k with
        | zero =>
          dsimp only [polyCoeff]
          rw [Int.mul_comm a b, Int.add_zero]
        | succ k' =>
          dsimp only [polyCoeff]
          rw [ih ys b k', hadd_coeff, hscale_coeff]
          cases k' with
          | zero => dsimp only [polyCoeff]; omega
          | succ k'' => dsimp only [polyCoeff]; omega
    have hmul_comm : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listMul xs ys) k = polyCoeff (listMul ys xs) k := by
      intro xs
      induction xs with
      | nil => intro ys k; exact (hmul_nil_right ys k).symm
      | cons a as ih =>
        intro ys k
        dsimp only [listMul]
        rw [hadd_coeff, hscale_coeff, hmul_cons_right]
        cases k with
        | zero => rfl
        | succ k' =>
          dsimp only [polyCoeff]
          rw [ih ys k']
    have hext : ∀ (u v : IntPoly), (∀ k, polyCoeff u.coeffs k = polyCoeff v.coeffs k) → u = v := by
      intro ⟨ul, hu⟩ ⟨vl, hv⟩ h
      have hlist : ∀ (l1 l2 : List Int), stripZeros l1 = l1 → stripZeros l2 = l2 →
          (∀ k, polyCoeff l1 k = polyCoeff l2 k) → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ h2 hc
          cases l2 with
          | nil => rfl
          | cons b bs =>
            have h0 : (0 : Int) = b := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have hbs : stripZeros bs = [] := hstrip_nil bs (fun k => (hc (k + 1)).symm)
            dsimp only [stripZeros] at h2; rw [hbs] at h2; cases h2
        | cons a as ih =>
          intro l2 h1 h2 hc
          cases l2 with
          | nil =>
            have h0 : a = 0 := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have has : stripZeros as = [] := hstrip_nil as (fun k => hc (k + 1))
            dsimp only [stripZeros] at h1; rw [has] at h1; cases h1
          | cons b bs =>
            have h0 : a = b := hc 0
            have h1' : stripZeros as = as := by
              dsimp only [stripZeros] at h1
              cases hsr : stripZeros as with
              | nil =>
                rw [hsr] at h1
                by_cases ha : a = 0
                · simp only [ha, ↓reduceIte] at h1; cases h1
                · simp only [ha, ↓reduceIte] at h1; cases h1; rfl
              | cons c cs => rw [hsr] at h1; cases h1; rfl
            have h2' : stripZeros bs = bs := by
              dsimp only [stripZeros] at h2
              cases hsr : stripZeros bs with
              | nil =>
                rw [hsr] at h2
                by_cases hb : b = 0
                · simp only [hb, ↓reduceIte] at h2; cases h2
                · simp only [hb, ↓reduceIte] at h2; cases h2; rfl
              | cons c cs => rw [hsr] at h2; cases h2; rfl
            rw [h0, ih bs h1' h2' (fun k => hc (k + 1))]
      have hl := hlist ul vl hu hv h
      subst hl
      rfl
    apply hext
    intro k
    dsimp only []
    rw [hstrip_coeff, hstrip_coeff]
    exact hmul_comm p.coeffs q.coeffs k
  left_distrib := fun p q r => by
    have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro k
        dsimp only [stripZeros]
        cases h : stripZeros rest with
        | nil =>
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
          · simp only [ha, ↓reduceIte]
            cases k with
            | zero => rfl
            | succ k' => have := ih k'; rw [h] at this; exact this
        | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => have := ih k'; rw [h] at this; exact this
    have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
        polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
      intro xs
      induction xs with
      | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
      | cons x xs ih =>
        intro ys k
        cases ys with
        | nil => dsimp only [listAdd, polyCoeff]; omega
        | cons y ys =>
          cases k with
          | zero => rfl
          | succ k' => exact ih ys k'
    have hscale_coeff : ∀ (a : Int) (xs : List Int) (k : Nat),
        polyCoeff (listScale a xs) k = a * polyCoeff xs k := by
      intro a xs
      induction xs with
      | nil => intro _; dsimp only [listScale, polyCoeff]; rw [Int.mul_zero]
      | cons x xs ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k' => exact ih k'
    have hmul_congr_right : ∀ (xs ys1 ys2 : List Int),
        (∀ k, polyCoeff ys1 k = polyCoeff ys2 k) →
        ∀ k, polyCoeff (listMul xs ys1) k = polyCoeff (listMul xs ys2) k := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons a as ih =>
        intro ys1 ys2 h k
        dsimp only [listMul]
        rw [hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, h k]
        cases k with
        | zero => rfl
        | succ k' => dsimp only [polyCoeff]; rw [ih ys1 ys2 h k']
    have hmul_add_right : ∀ (xs ys zs : List Int) (k : Nat),
        polyCoeff (listMul xs (listAdd ys zs)) k =
        polyCoeff (listMul xs ys) k + polyCoeff (listMul xs zs) k := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons a as ih =>
        intro ys zs k
        dsimp only [listMul]
        rw [hadd_coeff, hadd_coeff, hadd_coeff, hscale_coeff, hscale_coeff, hscale_coeff,
            hadd_coeff, Int.mul_add]
        cases k with
        | zero => dsimp only [polyCoeff]; omega
        | succ k' => dsimp only [polyCoeff]; rw [ih ys zs k']; omega
    have hext : ∀ (u v : IntPoly), (∀ k, polyCoeff u.coeffs k = polyCoeff v.coeffs k) → u = v := by
      intro ⟨ul, hu⟩ ⟨vl, hv⟩ h
      have hlist : ∀ (l1 l2 : List Int), stripZeros l1 = l1 → stripZeros l2 = l2 →
          (∀ k, polyCoeff l1 k = polyCoeff l2 k) → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ h2 hc
          cases l2 with
          | nil => rfl
          | cons b bs =>
            have h0 : (0 : Int) = b := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have hbs : stripZeros bs = [] := hstrip_nil bs (fun k => (hc (k + 1)).symm)
            dsimp only [stripZeros] at h2; rw [hbs] at h2; cases h2
        | cons a as ih =>
          intro l2 h1 h2 hc
          cases l2 with
          | nil =>
            have h0 : a = 0 := hc 0
            subst h0
            have hstrip_nil : ∀ (l : List Int), (∀ k, polyCoeff l k = 0) → stripZeros l = [] := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro hz
                have hc0 : c = 0 := hz 0
                have hcs : stripZeros cs = [] := ihc (fun k => hz (k + 1))
                dsimp only [stripZeros]; rw [hcs, hc0]; rfl
            have has : stripZeros as = [] := hstrip_nil as (fun k => hc (k + 1))
            dsimp only [stripZeros] at h1; rw [has] at h1; cases h1
          | cons b bs =>
            have h0 : a = b := hc 0
            have h1' : stripZeros as = as := by
              dsimp only [stripZeros] at h1
              cases hsr : stripZeros as with
              | nil =>
                rw [hsr] at h1
                by_cases ha : a = 0
                · simp only [ha, ↓reduceIte] at h1; cases h1
                · simp only [ha, ↓reduceIte] at h1; cases h1; rfl
              | cons c cs => rw [hsr] at h1; cases h1; rfl
            have h2' : stripZeros bs = bs := by
              dsimp only [stripZeros] at h2
              cases hsr : stripZeros bs with
              | nil =>
                rw [hsr] at h2
                by_cases hb : b = 0
                · simp only [hb, ↓reduceIte] at h2; cases h2
                · simp only [hb, ↓reduceIte] at h2; cases h2; rfl
              | cons c cs => rw [hsr] at h2; cases h2; rfl
            rw [h0, ih bs h1' h2' (fun k => hc (k + 1))]
      have hl := hlist ul vl hu hv h
      subst hl
      rfl
    apply hext
    intro k
    dsimp only []
    rw [hstrip_coeff, hstrip_coeff, hadd_coeff, hstrip_coeff, hstrip_coeff]
    rw [hmul_congr_right p.coeffs (stripZeros (listAdd q.coeffs r.coeffs)) (listAdd q.coeffs r.coeffs)
          (hstrip_coeff _)]
    exact hmul_add_right p.coeffs q.coeffs r.coeffs k

/-- The indeterminate t in Z[t]. -/
def polyT : IntPoly := ⟨[0, 1], rfl⟩

/-- The monomial t^2 in Z[t]. -/
def polyT2 : IntPoly := ⟨[0, 0, 1], rfl⟩

/-- The monomial t^3 in Z[t]. -/
def polyT3 : IntPoly := ⟨[0, 0, 0, 1], rfl⟩

/-- Coordinate ring Z[t^2, t^3] of the cuspidal cubic S = Spec Z[t^2, t^3] subset A^2_Z:
    the subring of Z[t] consisting of polynomials with vanishing linear coefficient. -/
def cuspRing : CommRing where
  Carrier := { p : IntPoly // polyCoeff p.coeffs 1 = 0 }
  add := fun x y =>
    ⟨intPolyRing.add x.1 y.1, by
      have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro k
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
          | cons b bs =>
            cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
      have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
          polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
        intro xs
        induction xs with
        | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
        | cons a as ih =>
          intro ys k
          cases ys with
          | nil => dsimp only [listAdd, polyCoeff]; omega
          | cons b bs => cases k with | zero => rfl | succ k' => exact ih bs k'
      dsimp only [intPolyRing]
      rw [hstrip_coeff, hadd_coeff, x.2, y.2]
      rfl⟩
  mul := fun x y =>
    ⟨intPolyRing.mul x.1 y.1, by
      have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro k
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
          | cons b bs =>
            cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
      have hadd_coeff : ∀ (xs ys : List Int) (k : Nat),
          polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
        intro xs
        induction xs with
        | nil => intro ys k; dsimp only [listAdd, polyCoeff]; omega
        | cons a as ih =>
          intro ys k
          cases ys with
          | nil => dsimp only [listAdd, polyCoeff]; omega
          | cons b bs => cases k with | zero => rfl | succ k' => exact ih bs k'
      have hscale_coeff : ∀ (a : Int) (xs : List Int) (k : Nat),
          polyCoeff (listScale a xs) k = a * polyCoeff xs k := by
        intro a xs
        induction xs with
        | nil => intro _; dsimp only [listScale, polyCoeff]; rw [Int.mul_zero]
        | cons c cs ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
      dsimp only [intPolyRing]
      rw [hstrip_coeff]
      cases hx : x.1.coeffs with
      | nil => rfl
      | cons a as =>
        dsimp only [listMul]
        rw [hadd_coeff, hscale_coeff, y.2, Int.mul_zero, Int.zero_add]
        dsimp only [polyCoeff]
        cases as with
        | nil => rfl
        | cons a1 as' =>
          have ha1 : a1 = 0 := by
            have := x.2
            rw [hx] at this
            exact this
          dsimp only [listMul]
          rw [hadd_coeff, hscale_coeff, ha1, Int.zero_mul]
          rfl⟩
  zero := ⟨intPolyRing.zero, rfl⟩
  one := ⟨intPolyRing.one, rfl⟩
  neg := fun x =>
    ⟨intPolyRing.neg x.1, by
      have hstrip_coeff : ∀ (l : List Int) (k : Nat), polyCoeff (stripZeros l) k = polyCoeff l k := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro k
          dsimp only [stripZeros]
          cases h : stripZeros rest with
          | nil =>
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
            · simp only [ha, ↓reduceIte]
              cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
          | cons b bs =>
            cases k with | zero => rfl | succ k' => have := ih k'; rw [h] at this; exact this
      have hneg_coeff : ∀ (xs : List Int) (k : Nat), polyCoeff (listNeg xs) k = -(polyCoeff xs k) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a as ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
      dsimp only [intPolyRing]
      rw [hstrip_coeff, hneg_coeff, x.2]
      rfl⟩
  add_assoc := fun x y z => Subtype.ext (intPolyRing.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (intPolyRing.zero_add x.1)
  add_zero := fun x => Subtype.ext (intPolyRing.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (intPolyRing.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (intPolyRing.add_comm x.1 y.1)
  mul_assoc := fun x y z => Subtype.ext (intPolyRing.mul_assoc x.1 y.1 z.1)
  one_mul := fun x => Subtype.ext (intPolyRing.one_mul x.1)
  mul_one := fun x => Subtype.ext (intPolyRing.mul_one x.1)
  mul_comm := fun x y => Subtype.ext (intPolyRing.mul_comm x.1 y.1)
  left_distrib := fun x y z => Subtype.ext (intPolyRing.left_distrib x.1 y.1 z.1)

/-- Normalization morphism alpha^# : Z[t^2, t^3] -> Z[t] of the cuspidal cubic. -/
def cuspNorm : RingHom cuspRing intPolyRing where
  toFun := fun x => x.1
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_neg := fun _ => rfl

/--
MathOverflow 52352 (Extending a representable functor from normal schemes to non-normal schemes):

1. (Non-Normality of the Cuspidal Cubic & Integral Normalization):
   The cuspidal cubic ring Z[t^2, t^3] is not normal (t = t^3 / t^2 satisfies t^2 = t^2 in Z[t]
   with t^2, t^3 in Z[t^2, t^3], t^2 != 0, yet t is not in Z[t^2, t^3]), while every element of
   Z[t] is integral of degree <= 2 over Z[t^2, t^3].

2. (Bijection on Geometric / Field Points):
   For every field F, the normalization morphism alpha : A^1 -> S induces a bijection on F-points:
   every ring homomorphism phi : Z[t^2, t^3] -> F extends uniquely to psi : Z[t] -> F.

3. (Obstruction — Normality Cannot Be Relaxed):
   (a) There is no retraction rho : Z[t] -> Z[t^2, t^3] with rho o cuspNorm = id (so the
       crooked family alpha : A^1 -> S cannot be pulled back from id : A^1 -> A^1 along any S -> A^1).
   (b) There is no ring homomorphism beta : Z[t] -> Z[t^2, t^3] inducing the inverse bijection
       on Z-points (eval_c(cuspNorm(beta(t))) = c for all c : Int).

4. (Exact Factorization / Obstruction Criterion Through the Normalization):
   For any commutative ring R and morphism f_tilde : R -> Z[t] from the normalization,
   f_tilde factors through cuspNorm : Z[t^2, t^3] -> Z[t] if and only if the linear coefficient
   of f_tilde(r) vanishes for every r in R, and when it exists, the factorization is unique.
-/
theorem main :
    -- Part 1: Non-normality of cuspRing and integrality of intPolyRing over cuspRing
    ((polyT2 ≠ intPolyRing.zero ∧
      polyCoeff polyT2.coeffs 1 = 0 ∧
      polyCoeff polyT3.coeffs 1 = 0 ∧
      intPolyRing.mul polyT polyT2 = polyT3 ∧
      intPolyRing.mul polyT polyT = polyT2 ∧
      polyCoeff polyT.coeffs 1 ≠ 0) ∧
     (∀ p : IntPoly,
      ∃ r s : cuspRing.Carrier,
        intPolyRing.add
          (intPolyRing.add (intPolyRing.mul p p) (intPolyRing.mul (cuspNorm.toFun r) p))
          (cuspNorm.toFun s) = intPolyRing.zero)) ∧
    -- Part 2: Bijection on F-points for every field F
    (∀ (F : FieldStruct) (phi : RingHom cuspRing F.toCommRing),
      (∃ psi : RingHom intPolyRing F.toCommRing,
        ∀ x : cuspRing.Carrier, psi.toFun (cuspNorm.toFun x) = phi.toFun x) ∧
      (∀ psi1 psi2 : RingHom intPolyRing F.toCommRing,
        (∀ x : cuspRing.Carrier, psi1.toFun (cuspNorm.toFun x) = phi.toFun x) →
        (∀ x : cuspRing.Carrier, psi2.toFun (cuspNorm.toFun x) = phi.toFun x) →
        ∀ p : IntPoly, psi1.toFun p = psi2.toFun p)) ∧
    -- Part 3: Obstruction (no retraction & no inverse on Z-points)
    ((∀ rho : RingHom intPolyRing cuspRing,
       ¬ (∀ x : cuspRing.Carrier, rho.toFun (cuspNorm.toFun x) = x)) ∧
     (∀ beta : RingHom intPolyRing cuspRing,
       ¬ (∀ c : Int, polyEvalZ (cuspNorm.toFun (beta.toFun polyT)) c = c))) ∧
    -- Part 4: Exact factorization / obstruction criterion through normalization
    (∀ (R : CommRing) (f_tilde : RingHom R intPolyRing),
      ((∃ f : RingHom R cuspRing,
         ∀ r : R.Carrier, cuspNorm.toFun (f.toFun r) = f_tilde.toFun r) ↔
       (∀ r : R.Carrier, polyCoeff (f_tilde.toFun r).coeffs 1 = 0)) ∧
      (∀ f1 f2 : RingHom R cuspRing,
        (∀ r : R.Carrier, cuspNorm.toFun (f1.toFun r) = f_tilde.toFun r) →
        (∀ r : R.Carrier, cuspNorm.toFun (f2.toFun r) = f_tilde.toFun r) →
        ∀ r : R.Carrier, f1.toFun r = f2.toFun r)) := by
  sorry

end OMA.S_mo_52352
