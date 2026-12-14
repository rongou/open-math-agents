import OMAStatements.S_mo_499034

namespace OMA.P_mo_499034

open OMA.S_mo_499034

universe u

private def laurentOne {R : Type u} [CommRing R] : Laurent R :=
  Quotient.mk (laurentSetoid R) [(0, 1)]

/-! ### Section 1: Laurent polynomial ring laws, `ev1`, and `q`-integers -/

section LaurentAlgebra

variable {R : Type u} [CommRing R]

private theorem rawEval_append (l₁ l₂ : List (Int × R)) (n : Int) :
    rawEval (l₁ ++ l₂) n = rawEval l₁ n + rawEval l₂ n := by
  induction l₁ with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, rawEval]
    split
    · rw [ih, add_assoc]
    · exact ih

private theorem rawEval_map_neg (l : List (Int × R)) (n : Int) :
    rawEval (l.map fun p => (p.1, -p.2)) n = -rawEval l n := by
  induction l with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, rawEval]
    split
    · rw [ih, neg_add]
    · exact ih

private theorem rawEval_map_mul_left (k : Int) (a : R) (l : List (Int × R)) (n : Int) :
    rawEval (l.map fun p => (k + p.1, a * p.2)) n = a * rawEval l (n - k) := by
  induction l with
  | nil => simp [rawEval]
  | cons p t ih =>
    rcases p with ⟨m, b⟩
    simp only [List.map_cons, rawEval]
    have hiff : k + m = n ↔ m = n - k := by omega
    by_cases h1 : k + m = n
    · have h2 : m = n - k := hiff.mp h1
      rw [if_pos h1, if_pos h2, ih, left_distrib]
    · have h2 : m ≠ n - k := fun h => h1 (hiff.mpr h)
      rw [if_neg h1, if_neg h2, ih]

private theorem rawEval_rawMul_right (l₁ l₂ : List (Int × R)) (n : Int) :
    rawEval (Laurent.rawMul l₁ l₂) n =
      l₁.foldr (fun p acc => p.2 * rawEval l₂ (n - p.1) + acc) 0 := by
  induction l₁ with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [Laurent.rawMul, rawEval_append, rawEval_map_mul_left, ih, List.foldr_cons]

private theorem rawEval_rawMul_left (l₁ l₂ : List (Int × R)) (n : Int) :
    rawEval (Laurent.rawMul l₁ l₂) n =
      l₂.foldr (fun p acc => rawEval l₁ (n - p.1) * p.2 + acc) 0 := by
  induction l₁ with
  | nil =>
    simp only [Laurent.rawMul, rawEval]
    induction l₂ with
    | nil => rfl
    | cons q t₂ ih₂ =>
      change 0 = 0 * q.2 + _
      rw [zero_mul, zero_add]; exact ih₂
  | cons p t ih =>
    rcases p with ⟨k, a⟩
    simp only [Laurent.rawMul, rawEval_append, ih]
    have hstep : ∀ (l : List (Int × R)),
        rawEval (l.map fun q => (k + q.1, a * q.2)) n +
          l.foldr (fun q acc => rawEval t (n - q.1) * q.2 + acc) 0 =
        l.foldr (fun q acc => ((if k = n - q.1 then a + rawEval t (n - q.1)
          else rawEval t (n - q.1)) * q.2) + acc) 0 := by
      intro l
      induction l with
      | nil => simp [rawEval]
      | cons q t₂ ih₂ =>
        rcases q with ⟨m, b⟩
        simp only [List.map_cons, rawEval, List.foldr_cons]
        have hiff : k + m = n ↔ k = n - m := by omega
        by_cases h1 : k + m = n
        · have h2 : k = n - m := hiff.mp h1
          rw [if_pos h1, if_pos h2, right_distrib, ← ih₂]
          rw [add_assoc, ← add_assoc (rawEval _ n) (rawEval t (n - m) * b),
            add_comm (rawEval _ n) (rawEval t (n - m) * b),
            add_assoc, ← add_assoc]
        · have h2 : k ≠ n - m := fun h => h1 (hiff.mpr h)
          rw [if_neg h1, if_neg h2, ← ih₂]
          rw [← add_assoc, add_comm (rawEval _ n) (rawEval t (n - m) * b), add_assoc]
    exact hstep l₂

theorem laurent_ext {f g : Laurent R} (h : ∀ n, Laurent.coeff f n = Laurent.coeff g n) : f = g :=
  Laurent.ext.down h

theorem coeff_zero (n : Int) : Laurent.coeff (Laurent.zero : Laurent R) n = 0 := rfl

theorem coeff_monomial (k : Int) (a : R) (n : Int) :
    Laurent.coeff (Laurent.monomial k a) n = if k = n then a else 0 := by
  change (if k = n then a + 0 else 0) = if k = n then a else 0
  split <;> simp

theorem coeff_const (a : R) (n : Int) :
    Laurent.coeff (Laurent.const a) n = if 0 = n then a else 0 :=
  coeff_monomial 0 a n

theorem coeff_one (n : Int) :
    Laurent.coeff (laurentOne : Laurent R) n = if 0 = n then 1 else 0 :=
  coeff_const 1 n

theorem coeff_qPow (k : Int) (n : Int) :
    Laurent.coeff (Laurent.qPow k : Laurent R) n = if k = n then 1 else 0 :=
  coeff_monomial k 1 n

theorem coeff_add (f g : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.add f g) n = Laurent.coeff f n + Laurent.coeff g n :=
  Quotient.inductionOn₂ f g fun l₁ l₂ => rawEval_append l₁ l₂ n

theorem coeff_neg (f : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.neg f) n = -Laurent.coeff f n :=
  Quotient.inductionOn f fun l => rawEval_map_neg l n

theorem coeff_sub (f g : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.sub f g) n = Laurent.coeff f n - Laurent.coeff g n := by
  rw [Laurent.sub, coeff_add, coeff_neg, sub_eq_add_neg]

theorem coeff_mul_monomial (k : Int) (a : R) (f : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.mul (Laurent.monomial k a) f) n = a * Laurent.coeff f (n - k) :=
  Quotient.inductionOn f fun l => by
    change rawEval (Laurent.rawMul [(k, a)] l) n = a * rawEval l (n - k)
    simp only [Laurent.rawMul, List.append_nil]
    exact rawEval_map_mul_left k a l n

theorem coeff_mul_qPow (k : Int) (f : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.mul (Laurent.qPow k) f) n = Laurent.coeff f (n - k) := by
  rw [Laurent.qPow, coeff_mul_monomial, one_mul]

theorem coeff_mul_const (a : R) (f : Laurent R) (n : Int) :
    Laurent.coeff (Laurent.mul (Laurent.const a) f) n = a * Laurent.coeff f n := by
  rw [Laurent.const, coeff_mul_monomial, Int.sub_zero]

theorem laurent_add_assoc (f g h : Laurent R) :
    Laurent.add (Laurent.add f g) h = Laurent.add f (Laurent.add g h) :=
  laurent_ext fun n => by simp only [coeff_add, add_assoc]

theorem laurent_add_comm (f g : Laurent R) :
    Laurent.add f g = Laurent.add g f :=
  laurent_ext fun n => by simp only [coeff_add, add_comm]

theorem laurent_zero_add (f : Laurent R) : Laurent.add Laurent.zero f = f :=
  laurent_ext fun n => by simp only [coeff_add, coeff_zero, zero_add]

theorem laurent_add_zero (f : Laurent R) : Laurent.add f Laurent.zero = f :=
  laurent_ext fun n => by simp only [coeff_add, coeff_zero, add_zero]

theorem laurent_add_neg_cancel (f : Laurent R) : Laurent.add f (Laurent.neg f) = Laurent.zero :=
  laurent_ext fun n => by simp only [coeff_add, coeff_neg, coeff_zero, add_neg_cancel]

theorem laurent_neg_add_cancel (f : Laurent R) : Laurent.add (Laurent.neg f) f = Laurent.zero :=
  laurent_ext fun n => by simp only [coeff_add, coeff_neg, coeff_zero, neg_add_cancel]

theorem laurent_neg_zero : Laurent.neg (Laurent.zero : Laurent R) = Laurent.zero :=
  laurent_ext fun n => by simp only [coeff_neg, coeff_zero, neg_zero]

theorem laurent_neg_neg (f : Laurent R) : Laurent.neg (Laurent.neg f) = f :=
  laurent_ext fun n => by simp only [coeff_neg, neg_neg]

theorem laurent_neg_add (f g : Laurent R) :
    Laurent.neg (Laurent.add f g) = Laurent.add (Laurent.neg f) (Laurent.neg g) :=
  laurent_ext fun n => by simp only [coeff_neg, coeff_add, neg_add]

theorem laurent_sub_self (f : Laurent R) : Laurent.sub f f = Laurent.zero :=
  laurent_add_neg_cancel f

theorem laurent_neg_sub (f g : Laurent R) :
    Laurent.neg (Laurent.sub f g) = Laurent.sub g f :=
  laurent_ext fun n => by simp only [coeff_neg, coeff_sub, neg_sub]

theorem laurent_mul_comm (f g : Laurent R) : Laurent.mul f g = Laurent.mul g f :=
  Quotient.inductionOn₂ f g fun l₁ l₂ => laurent_ext fun n => by
    change rawEval (Laurent.rawMul l₁ l₂) n = rawEval (Laurent.rawMul l₂ l₁) n
    rw [rawEval_rawMul_right, rawEval_rawMul_left]
    induction l₁ with
    | nil => rfl
    | cons p t ih => simp only [List.foldr_cons, mul_comm p.2, ih]

theorem laurent_one_mul (f : Laurent R) : Laurent.mul laurentOne f = f :=
  laurent_ext fun n => by
    change Laurent.coeff (Laurent.mul (Laurent.monomial 0 1) f) n = Laurent.coeff f n
    rw [coeff_mul_monomial, one_mul, Int.sub_zero]

theorem laurent_mul_one (f : Laurent R) : Laurent.mul f laurentOne = f := by
  rw [laurent_mul_comm, laurent_one_mul]

theorem laurent_zero_mul (f : Laurent R) : Laurent.mul Laurent.zero f = Laurent.zero :=
  Quotient.inductionOn f fun _ => rfl

theorem laurent_mul_zero (f : Laurent R) : Laurent.mul f Laurent.zero = Laurent.zero := by
  rw [laurent_mul_comm, laurent_zero_mul]

theorem laurent_right_distrib (f g h : Laurent R) :
    Laurent.mul (Laurent.add f g) h = Laurent.add (Laurent.mul f h) (Laurent.mul g h) :=
  Quotient.inductionOn₃ f g h fun l₁ l₂ l₃ => laurent_ext fun n => by
    change rawEval (Laurent.rawMul (l₁ ++ l₂) l₃) n =
      rawEval (Laurent.rawMul l₁ l₃ ++ Laurent.rawMul l₂ l₃) n
    rw [rawEval_append, rawEval_rawMul_left, rawEval_rawMul_left, rawEval_rawMul_left]
    induction l₃ with
    | nil => simp
    | cons p t ih =>
      simp only [List.foldr_cons]
      rw [ih, rawEval_append, right_distrib]
      rw [add_assoc, ← add_assoc (rawEval l₂ (n - p.1) * p.2),
        add_comm (rawEval l₂ (n - p.1) * p.2), add_assoc, ← add_assoc]

theorem laurent_left_distrib (f g h : Laurent R) :
    Laurent.mul f (Laurent.add g h) = Laurent.add (Laurent.mul f g) (Laurent.mul f h) := by
  rw [laurent_mul_comm, laurent_right_distrib, laurent_mul_comm g f, laurent_mul_comm h f]

theorem laurent_mul_neg (f g : Laurent R) :
    Laurent.mul f (Laurent.neg g) = Laurent.neg (Laurent.mul f g) := by
  have h : Laurent.add (Laurent.mul f g) (Laurent.mul f (Laurent.neg g)) = Laurent.zero := by
    rw [← laurent_left_distrib, laurent_add_neg_cancel, laurent_mul_zero]
  have h2 := congrArg (Laurent.add (Laurent.neg (Laurent.mul f g))) h
  rw [← laurent_add_assoc, laurent_neg_add_cancel, laurent_zero_add, laurent_add_zero] at h2
  exact h2

theorem laurent_neg_mul (f g : Laurent R) :
    Laurent.mul (Laurent.neg f) g = Laurent.neg (Laurent.mul f g) := by
  rw [laurent_mul_comm, laurent_mul_neg, laurent_mul_comm]

theorem laurent_mul_sub (f g h : Laurent R) :
    Laurent.mul f (Laurent.sub g h) = Laurent.sub (Laurent.mul f g) (Laurent.mul f h) := by
  simp only [Laurent.sub, laurent_left_distrib, laurent_mul_neg]

theorem laurent_sub_mul (f g h : Laurent R) :
    Laurent.mul (Laurent.sub f g) h = Laurent.sub (Laurent.mul f h) (Laurent.mul g h) := by
  simp only [Laurent.sub, laurent_right_distrib, laurent_neg_mul]

theorem laurent_mul_assoc (f g h : Laurent R) :
    Laurent.mul (Laurent.mul f g) h = Laurent.mul f (Laurent.mul g h) :=
  Quotient.inductionOn₃ f g h fun l₁ l₂ l₃ => laurent_ext fun n => by
    change rawEval (Laurent.rawMul (Laurent.rawMul l₁ l₂) l₃) n =
      rawEval (Laurent.rawMul l₁ (Laurent.rawMul l₂ l₃)) n
    have hmul_app : ∀ (u v w : List (Int × R)),
        Laurent.rawMul (u ++ v) w = Laurent.rawMul u w ++ Laurent.rawMul v w := by
      intro u v w
      induction u with
      | nil => rfl
      | cons p t ih =>
        simp only [List.cons_append, Laurent.rawMul, ih, List.append_assoc]
    have hterm : ∀ (k : Int) (a : R) (u v : List (Int × R)) (m : Int),
        rawEval (Laurent.rawMul (u.map fun p => (k + p.1, a * p.2)) v) m =
          a * rawEval (Laurent.rawMul u v) (m - k) := by
      intro k a u v m
      induction u with
      | nil => simp [Laurent.rawMul, rawEval]
      | cons p t ih =>
        rcases p with ⟨j, b⟩
        simp only [List.map_cons, Laurent.rawMul, rawEval_append, ih, left_distrib]
        rw [rawEval_map_mul_left, rawEval_map_mul_left, mul_assoc]
        have hsub : m - (k + j) = m - k - j := by omega
        rw [hsub]
    induction l₁ with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨k, a⟩
      simp only [Laurent.rawMul, hmul_app, rawEval_append, hterm, rawEval_map_mul_left, ih]

theorem qPow_zero : (Laurent.qPow 0 : Laurent R) = laurentOne := rfl

theorem qPow_mul_qPow (m n : Int) :
    Laurent.mul (Laurent.qPow m : Laurent R) (Laurent.qPow n) = Laurent.qPow (m + n) :=
  laurent_ext fun k => by
    rw [coeff_mul_qPow, coeff_qPow, coeff_qPow]
    have hiff : n = k - m ↔ m + n = k := by omega
    by_cases h : n = k - m
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]

theorem monomial_eq_qPow_mul_const (k : Int) (a : R) :
    Laurent.monomial k a = Laurent.mul (Laurent.qPow k) (Laurent.const a) :=
  laurent_ext fun n => by
    rw [coeff_mul_qPow, coeff_const, coeff_monomial]
    have hiff : 0 = n - k ↔ k = n := by omega
    by_cases h : 0 = n - k
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h2 => h (hiff.mpr h2))]

theorem monomial_zero (k : Int) : (Laurent.monomial k (0 : R)) = Laurent.zero :=
  laurent_ext fun n => by simp [coeff_monomial, coeff_zero]

theorem const_zero : (Laurent.const (0 : R)) = Laurent.zero := monomial_zero 0

theorem const_one : (Laurent.const (1 : R)) = laurentOne := rfl

theorem const_add (a b : R) :
    Laurent.const (a + b) = Laurent.add (Laurent.const a) (Laurent.const b) :=
  laurent_ext fun n => by
    rw [coeff_add, coeff_const, coeff_const, coeff_const]
    by_cases h : 0 = n <;> simp [h]

theorem const_neg (a : R) : Laurent.const (-a) = Laurent.neg (Laurent.const a) :=
  laurent_ext fun n => by
    rw [coeff_neg, coeff_const, coeff_const]
    by_cases h : 0 = n <;> simp [h]

theorem const_mul (a b : R) :
    Laurent.const (a * b) = Laurent.mul (Laurent.const a) (Laurent.const b) :=
  laurent_ext fun n => by
    rw [coeff_mul_const, coeff_const, coeff_const]
    by_cases h : 0 = n <;> simp [h]

theorem monomial_mul_monomial (m n : Int) (a b : R) :
    Laurent.mul (Laurent.monomial m a) (Laurent.monomial n b) =
      Laurent.monomial (m + n) (a * b) := by
  rw [monomial_eq_qPow_mul_const, monomial_eq_qPow_mul_const, monomial_eq_qPow_mul_const]
  rw [laurent_mul_assoc, ← laurent_mul_assoc (Laurent.const a), laurent_mul_comm (Laurent.const a),
    laurent_mul_assoc (Laurent.qPow n), ← laurent_mul_assoc, qPow_mul_qPow, const_mul]

/-- Induction principle on `Laurent R` by zero and adding monomials. -/
theorem laurent_induction {P : Laurent R → Prop}
    (hzero : P Laurent.zero)
    (hcons : ∀ (e : Int) (a : R) (f : Laurent R), P f → P (Laurent.add (Laurent.monomial e a) f))
    (f : Laurent R) : P f :=
  Quotient.inductionOn f fun l => by
    induction l with
    | nil => exact hzero
    | cons p t ih =>
      rcases p with ⟨e, a⟩
      have hmk : (Quotient.mk (laurentSetoid R) ((e, a) :: t) : Laurent R) =
          Laurent.add (Laurent.monomial e a) (Quotient.mk (laurentSetoid R) t : Laurent R) :=
        laurent_ext fun _ => rfl
      rw [hmk]
      exact hcons e a _ ih

/-- `ev1` is a ring homomorphism `Laurent R → R`. -/
theorem ev1_zero : Laurent.ev1 (Laurent.zero : Laurent R) = 0 := rfl

theorem ev1_one : Laurent.ev1 (laurentOne : Laurent R) = 1 := by
  change (1 : R) + 0 = 1; exact add_zero 1

theorem ev1_monomial (k : Int) (a : R) : Laurent.ev1 (Laurent.monomial k a) = a := by
  change a + 0 = a; exact add_zero a

theorem ev1_const (a : R) : Laurent.ev1 (Laurent.const a) = a := ev1_monomial 0 a

theorem ev1_qPow (k : Int) : Laurent.ev1 (Laurent.qPow k : Laurent R) = 1 := ev1_monomial k 1

theorem ev1_add (f g : Laurent R) :
    Laurent.ev1 (Laurent.add f g) = Laurent.ev1 f + Laurent.ev1 g :=
  Quotient.inductionOn₂ f g fun l₁ l₂ => by
    change Laurent.rawEv1 (l₁ ++ l₂) = Laurent.rawEv1 l₁ + Laurent.rawEv1 l₂
    induction l₁ with
    | nil => simp [Laurent.rawEv1]
    | cons p t ih => simp only [List.cons_append, Laurent.rawEv1, ih, add_assoc]

theorem ev1_neg (f : Laurent R) : Laurent.ev1 (Laurent.neg f) = -Laurent.ev1 f :=
  Quotient.inductionOn f fun l => by
    change Laurent.rawEv1 (l.map fun p => (p.1, -p.2)) = -Laurent.rawEv1 l
    induction l with
    | nil => simp [Laurent.rawEv1]
    | cons p t ih => simp only [List.map_cons, Laurent.rawEv1, ih, neg_add]

theorem ev1_sub (f g : Laurent R) :
    Laurent.ev1 (Laurent.sub f g) = Laurent.ev1 f - Laurent.ev1 g := by
  rw [Laurent.sub, ev1_add, ev1_neg, sub_eq_add_neg]

theorem ev1_mul (f g : Laurent R) :
    Laurent.ev1 (Laurent.mul f g) = Laurent.ev1 f * Laurent.ev1 g :=
  Quotient.inductionOn₂ f g fun l₁ l₂ => by
    change Laurent.rawEv1 (Laurent.rawMul l₁ l₂) = Laurent.rawEv1 l₁ * Laurent.rawEv1 l₂
    have hraw_app : ∀ (u v : List (Int × R)),
        Laurent.rawEv1 (u ++ v) = Laurent.rawEv1 u + Laurent.rawEv1 v := by
      intro u v
      induction u with
      | nil => simp [Laurent.rawEv1]
      | cons p t ih => simp only [List.cons_append, Laurent.rawEv1, ih, add_assoc]
    have hraw_map : ∀ (k : Int) (a : R) (u : List (Int × R)),
        Laurent.rawEv1 (u.map fun p => (k + p.1, a * p.2)) = a * Laurent.rawEv1 u := by
      intro k a u
      induction u with
      | nil => simp [Laurent.rawEv1]
      | cons p t ih => simp only [List.map_cons, Laurent.rawEv1, ih, left_distrib]
    induction l₁ with
    | nil => simp [Laurent.rawMul, Laurent.rawEv1]
    | cons p t ih =>
      rcases p with ⟨k, a⟩
      simp only [Laurent.rawMul, hraw_app, hraw_map, ih, Laurent.rawEv1, right_distrib]

/-- `q`-integer identities. -/
theorem qIntNat_add (m n : Nat) :
    Laurent.qIntNat R (m + n) =
      Laurent.add (Laurent.qIntNat R m) (Laurent.mul (Laurent.qPow (Int.ofNat m)) (Laurent.qIntNat R n)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Laurent.qIntNat, laurent_mul_zero, laurent_add_zero]
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [h1]
    simp only [Laurent.qIntNat]
    rw [ih, laurent_left_distrib, laurent_add_assoc, qPow_mul_qPow]
    rfl

theorem qInt_ofNat (n : Nat) : Laurent.qInt R (Int.ofNat n) = Laurent.qIntNat R n := rfl

theorem qInt_mul_qSubOne (n : Int) :
    Laurent.mul (Laurent.sub (Laurent.qPow 1) laurentOne) (Laurent.qInt R n) =
      Laurent.sub (Laurent.qPow n) laurentOne := by
  have hnat : ∀ m : Nat,
      Laurent.mul (Laurent.sub (Laurent.qPow 1) laurentOne) (Laurent.qIntNat R m) =
        Laurent.sub (Laurent.qPow (Int.ofNat m)) laurentOne := by
    intro m
    induction m with
    | zero =>
      simp only [Laurent.qIntNat, laurent_mul_zero]
      change Laurent.zero = Laurent.sub laurentOne laurentOne
      exact (laurent_sub_self laurentOne).symm
    | succ m ih =>
      simp only [Laurent.qIntNat, laurent_left_distrib, ih]
      rw [laurent_sub_mul, qPow_mul_qPow, laurent_one_mul]
      have hsucc : (1 : Int) + Int.ofNat m = Int.ofNat (m + 1) := by
        change (1 : Int) + (m : Int) = ((m + 1 : Nat) : Int); omega
      rw [hsucc]
      refine laurent_ext fun k => ?_
      simp only [coeff_add, coeff_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      have hcancel : ∀ x y z : R, (x + -y) + (z + -x) = z + -y := fun x y z => by
        rw [add_comm x (-y), add_assoc, ← add_assoc x z (-x), add_comm x z, add_assoc,
          add_neg_cancel, add_zero, add_comm]
      exact hcancel _ _ _
  cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
    simp only [Laurent.qInt]
    rw [laurent_mul_neg, ← laurent_mul_assoc, laurent_mul_comm (Laurent.sub _ _),
      laurent_mul_assoc, hnat (m + 1), laurent_mul_sub, qPow_mul_qPow, laurent_mul_one]
    have h0 : Int.negSucc m + Int.ofNat (m + 1) = 0 := Int.add_left_neg (Int.ofNat (m + 1))
    rw [h0, qPow_zero, laurent_neg_sub]

/-- Multiplication by `q - 1` is injective on `Laurent R`. -/
theorem mul_qSubOne_inj {f g : Laurent R}
    (h : Laurent.mul (Laurent.sub (Laurent.qPow 1) laurentOne) f =
      Laurent.mul (Laurent.sub (Laurent.qPow 1) laurentOne) g) : f = g := by
  have hsub : Laurent.mul (Laurent.sub (Laurent.qPow 1) laurentOne) (Laurent.sub f g) = Laurent.zero := by
    rw [laurent_mul_sub, h, laurent_sub_self]
  suffices hz : Laurent.sub f g = Laurent.zero by
    refine laurent_ext fun n => ?_
    have hn := congrArg (fun p => Laurent.coeff p n) hz
    rw [coeff_sub, coeff_zero] at hn
    exact sub_eq_zero.mp hn
  have hstep_f : ∀ n : Int, Laurent.coeff (Laurent.sub f g) (n - 1) = Laurent.coeff (Laurent.sub f g) n := by
    intro n
    have hn := congrArg (fun p => Laurent.coeff p n) hsub
    rw [laurent_sub_mul, laurent_one_mul, coeff_sub, coeff_mul_qPow, coeff_zero] at hn
    exact sub_eq_zero.mp hn
  have hexists_lb : ∀ (l : List (Int × R)), ∃ B : Int, ∀ n : Int, n < B → rawEval l n = 0 := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ => rfl⟩
    | cons p t ih =>
      rcases p with ⟨k, a⟩
      rcases ih with ⟨B, hB⟩
      refine ⟨if k < B then k else B, fun n hn => ?_⟩
      have hnk : k ≠ n := by split at hn <;> omega
      have hnB : n < B := by split at hn <;> omega
      simp only [rawEval, if_neg hnk]
      exact hB n hnB
  have hlb : ∃ B : Int, ∀ n : Int, n < B → Laurent.coeff (Laurent.sub f g) n = 0 :=
    Quotient.inductionOn (Laurent.sub f g) fun l => hexists_lb l
  rcases hlb with ⟨B, hB⟩
  refine laurent_ext fun n => ?_
  rw [coeff_zero]
  have hshift : ∀ k : Nat, Laurent.coeff (Laurent.sub f g) (B - 1 + (k : Int)) = 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : B - 1 + ((0 : Nat) : Int) = B - 1 := by omega
      rw [h0]
      exact hB (B - 1) (by omega)
    | succ k ih =>
      have heq := hstep_f (B - 1 + ((k + 1 : Nat) : Int))
      have hprev : B - 1 + ((k + 1 : Nat) : Int) - 1 = B - 1 + (k : Int) := by omega
      rw [hprev, ih] at heq
      exact heq.symm
  by_cases hlt : n < B
  · exact hB n hlt
  · have hk := hshift (Int.toNat (n - (B - 1)))
    have hidx : B - 1 + ((Int.toNat (n - (B - 1)) : Nat) : Int) = n := by omega
    rw [hidx] at hk
    exact hk

theorem qInt_add (m n : Int) :
    Laurent.qInt R (m + n) =
      Laurent.add (Laurent.qInt R m) (Laurent.mul (Laurent.qPow m) (Laurent.qInt R n)) := by
  apply mul_qSubOne_inj
  rw [qInt_mul_qSubOne, laurent_left_distrib, qInt_mul_qSubOne, ← laurent_mul_assoc,
    laurent_mul_comm (Laurent.sub _ _) (Laurent.qPow m), laurent_mul_assoc,
    qInt_mul_qSubOne, laurent_mul_sub, qPow_mul_qPow, laurent_mul_one]
  refine laurent_ext fun k => ?_
  simp only [coeff_add, coeff_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  have hcancel : ∀ x y z : R, z + -y = (x + -y) + (z + -x) := fun x y z => by
    rw [add_comm x (-y), add_assoc, ← add_assoc x z (-x), add_comm x z, add_assoc,
      add_neg_cancel, add_zero, add_comm]
  exact hcancel _ _ _

theorem ev1_qIntNat (n : Nat) : Laurent.ev1 (Laurent.qIntNat R n) = (n : R) := by
  induction n with
  | zero =>
    change Laurent.ev1 (Laurent.zero : Laurent R) = ((0 : Nat) : R)
    rw [ev1_zero, Nat.cast_zero]
  | succ n ih =>
    change Laurent.ev1 (Laurent.add (Laurent.qIntNat R n) (Laurent.qPow (Int.ofNat n) : Laurent R)) = ((n + 1 : Nat) : R)
    have hq : Laurent.ev1 (Laurent.qPow (Int.ofNat n) : Laurent R) = 1 := ev1_qPow (Int.ofNat n)
    rw [ev1_add, hq, ih, Nat.cast_succ]

theorem ev1_qInt (n : Int) : Laurent.ev1 (Laurent.qInt R n) = (n : R) := by
  cases n with
  | ofNat m =>
    change Laurent.ev1 (Laurent.qIntNat R m) = ((m : Int) : R)
    rw [ev1_qIntNat (R := R) m, Int.cast_natCast]
  | negSucc m =>
    have hq : Laurent.ev1 (Laurent.qPow (Int.negSucc m) : Laurent R) = 1 := ev1_qPow _
    rw [Laurent.qInt, ev1_neg, ev1_mul, hq, one_mul, ev1_qIntNat (R := R), Int.cast_negSucc]

end LaurentAlgebra

/-! ### Section 2: `ZGradedCommAlg` helpers, `ext1`, `sigma`, and Part 1 -/

section GradedAlgHelpers

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

theorem laurentSmul_zero (c : k) : A.laurentSmul c Laurent.zero = Laurent.zero :=
  laurent_mul_zero _

theorem laurentSmul_add (c : k) (f g : Laurent A.A) :
    A.laurentSmul c (Laurent.add f g) = Laurent.add (A.laurentSmul c f) (A.laurentSmul c g) :=
  laurent_left_distrib _ _ _

theorem laurentSmul_neg (c : k) (f : Laurent A.A) :
    A.laurentSmul c (Laurent.neg f) = Laurent.neg (A.laurentSmul c f) :=
  laurent_mul_neg _ _

theorem laurentSmul_sub (c : k) (f g : Laurent A.A) :
    A.laurentSmul c (Laurent.sub f g) = Laurent.sub (A.laurentSmul c f) (A.laurentSmul c g) :=
  laurent_mul_sub _ _ _

theorem laurentSmul_mul_left (c : k) (f g : Laurent A.A) :
    A.laurentSmul c (Laurent.mul f g) = Laurent.mul (A.laurentSmul c f) g :=
  (laurent_mul_assoc _ _ _).symm

theorem laurentSmul_mul_right (c : k) (f g : Laurent A.A) :
    A.laurentSmul c (Laurent.mul f g) = Laurent.mul f (A.laurentSmul c g) := by
  simp only [ZGradedCommAlg.laurentSmul]
  rw [← laurent_mul_assoc, laurent_mul_comm (Laurent.const _), laurent_mul_assoc]

theorem laurentSmul_const (c : k) (a : A.A) :
    A.laurentSmul c (Laurent.const a) = Laurent.const (A.smul c a) := by
  rw [ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]

theorem ev1_laurentSmul (c : k) (f : Laurent A.A) :
    Laurent.ev1 (A.laurentSmul c f) = A.smul c (Laurent.ev1 f) := by
  rw [ZGradedCommAlg.laurentSmul, ev1_mul, ev1_const, ← A.smul_mul_left, one_mul]

theorem smul_zero_A (c : k) : A.smul c 0 = 0 := by
  have h := A.smul_add c 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun x => x - A.smul c 0) h
  simp only [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

theorem smul_neg_A (c : k) (a : A.A) : A.smul c (-a) = -A.smul c a := by
  have h := A.smul_add c a (-a)
  rw [add_neg_cancel, smul_zero_A] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ext1_zero (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) :
    A.ext1 d hadd h0 Laurent.zero = Laurent.zero := rfl

theorem ext1_monomial (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (m : Int) (a : A.A) :
    A.ext1 d hadd h0 (Laurent.monomial m a) = Laurent.mul (Laurent.qPow m) (d a) := by
  change Laurent.add (Laurent.mul (Laurent.qPow m) (d a)) Laurent.zero = _
  exact laurent_add_zero _

theorem ext1_const (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (a : A.A) :
    A.ext1 d hadd h0 (Laurent.const a) = d a := by
  rw [Laurent.const, ext1_monomial, qPow_zero, laurent_one_mul]

theorem ext1_add (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (f g : Laurent A.A) :
    A.ext1 d hadd h0 (Laurent.add f g) =
      Laurent.add (A.ext1 d hadd h0 f) (A.ext1 d hadd h0 g) :=
  Quotient.inductionOn₂ f g fun l₁ l₂ => by
    change A.rawExt1 d (l₁ ++ l₂) = Laurent.add (A.rawExt1 d l₁) (A.rawExt1 d l₂)
    induction l₁ with
    | nil => exact (laurent_zero_add _).symm
    | cons p t ih =>
      rcases p with ⟨m, a⟩
      simp only [List.cons_append, ZGradedCommAlg.rawExt1, ih, laurent_add_assoc]

theorem ext1_neg (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (f : Laurent A.A) :
    A.ext1 d hadd h0 (Laurent.neg f) = Laurent.neg (A.ext1 d hadd h0 f) := by
  have h : Laurent.add (A.ext1 d hadd h0 f) (A.ext1 d hadd h0 (Laurent.neg f)) = Laurent.zero := by
    rw [← ext1_add, laurent_add_neg_cancel, ext1_zero]
  have h2 := congrArg (Laurent.add (Laurent.neg (A.ext1 d hadd h0 f))) h
  rw [← laurent_add_assoc, laurent_neg_add_cancel, laurent_zero_add, laurent_add_zero] at h2
  exact h2

theorem ext1_sub (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (f g : Laurent A.A) :
    A.ext1 d hadd h0 (Laurent.sub f g) =
      Laurent.sub (A.ext1 d hadd h0 f) (A.ext1 d hadd h0 g) := by
  simp only [Laurent.sub, ext1_add, ext1_neg]

theorem ext1_mul_qPow (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (m : Int) (f : Laurent A.A) :
    A.ext1 d hadd h0 (Laurent.mul (Laurent.qPow m) f) =
      Laurent.mul (Laurent.qPow m) (A.ext1 d hadd h0 f) := by
  induction f using laurent_induction with
  | hzero => rw [laurent_mul_zero, ext1_zero, laurent_mul_zero]
  | hcons e a f ih =>
    rw [laurent_left_distrib, ext1_add, ext1_add, laurent_left_distrib, ih]
    congr 1
    rw [ext1_monomial, monomial_eq_qPow_mul_const, ← laurent_mul_assoc, qPow_mul_qPow,
      ← monomial_eq_qPow_mul_const, ext1_monomial, ← laurent_mul_assoc, qPow_mul_qPow]

theorem ext1_smul (d : A.A → Laurent A.A) (hlin : A.IsKLinear d)
    (h0 : d 0 = Laurent.zero) (c : k) (f : Laurent A.A) :
    A.ext1 d hlin.1 h0 (A.laurentSmul c f) = A.laurentSmul c (A.ext1 d hlin.1 h0 f) := by
  induction f using laurent_induction with
  | hzero => rw [laurentSmul_zero, ext1_zero, laurentSmul_zero]
  | hcons e a f ih =>
    rw [laurentSmul_add, ext1_add, ext1_add, laurentSmul_add, ih]
    congr 1
    rw [ext1_monomial, monomial_eq_qPow_mul_const, laurentSmul_mul_right, laurentSmul_const,
      ← monomial_eq_qPow_mul_const, ext1_monomial, hlin.2, laurentSmul_mul_right]

theorem ev1_ext1 (d : A.A → Laurent A.A)
    (hadd : ∀ x y, d (x + y) = Laurent.add (d x) (d y))
    (h0 : d 0 = Laurent.zero) (f : Laurent A.A) :
    Laurent.ev1 (A.ext1 d hadd h0 f) = Laurent.ev1 (d (Laurent.ev1 f)) := by
  induction f using laurent_induction with
  | hzero => rw [ext1_zero, ev1_zero, h0, ev1_zero]
  | hcons e a f ih =>
    rw [ext1_add, ev1_add, ext1_monomial, ev1_mul, ev1_qPow, one_mul,
      ev1_add, ev1_monomial, hadd, ev1_add, ih]

theorem ext1_congr {d₁ d₂ : A.A → Laurent A.A}
    (hadd₁ : ∀ x y, d₁ (x + y) = Laurent.add (d₁ x) (d₁ y)) (h0₁ : d₁ 0 = Laurent.zero)
    (hadd₂ : ∀ x y, d₂ (x + y) = Laurent.add (d₂ x) (d₂ y)) (h0₂ : d₂ 0 = Laurent.zero)
    (heq : ∀ a, d₁ a = d₂ a) (f : Laurent A.A) :
    A.ext1 d₁ hadd₁ h0₁ f = A.ext1 d₂ hadd₂ h0₂ f :=
  Quotient.inductionOn f fun l => by
    induction l with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨e, a⟩
      change Laurent.add (Laurent.mul (Laurent.qPow e) (d₁ a)) (A.rawExt1 d₁ t) =
        Laurent.add (Laurent.mul (Laurent.qPow e) (d₂ a)) (A.rawExt1 d₂ t)
      rw [heq a]
      exact congrArg (Laurent.add _) ih

private def dedupInt : List Int → List Int
  | [] => []
  | x :: xs =>
    let rest := dedupInt xs
    if x ∈ rest then rest else x :: rest

private theorem mem_dedupInt {x : Int} {xs : List Int} : x ∈ dedupInt xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupInt]
  | cons y ys ih =>
    simp only [dedupInt, List.mem_cons]
    by_cases hy : y ∈ dedupInt ys
    · rw [if_pos hy]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · intro hx
        rcases hx with rfl | hys
        · exact hy
        · exact ih.mpr hys
    · rw [if_neg hy, List.mem_cons, ih]

private theorem nodup_dedupInt (xs : List Int) : (dedupInt xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupInt]
    by_cases hy : y ∈ dedupInt ys
    · rw [if_pos hy]; exact ih
    · rw [if_neg hy]; exact List.nodup_cons.mpr ⟨hy, ih⟩

/-- General constructive list-sum invariance over `Nodup` lists for any `f : Int → S`. -/
theorem foldr_nodup_eq_of_zero {S : Type u} [CommRing S] (f : Int → S)
    {L₁ L₂ : List Int} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hz1 : ∀ n, n ∉ L₁ → f n = 0) (hz2 : ∀ n, n ∉ L₂ → f n = 0) :
    L₁.foldr (fun n acc => f n + acc) 0 = L₂.foldr (fun n acc => f n + acc) 0 := by
  have hfilt_not_mem : ∀ (x : Int) (ys : List Int), x ∉ ys → ys.filter (fun z => z != x) = ys := by
    intro x ys
    induction ys with
    | nil => intro _; rfl
    | cons z zs ih =>
      intro hx
      simp only [List.mem_cons, not_or] at hx
      simp only [List.filter_cons, bne_iff_ne.mpr (Ne.symm hx.1), ↓reduceIte, ih hx.2]
  have hsplit : ∀ (x : Int) (L : List Int), L.Nodup →
      L.foldr (fun n acc => f n + acc) 0 =
        (if x ∈ L then f x else 0) +
        (L.filter (fun y => y != x)).foldr (fun n acc => f n + acc) 0 := by
    intro x L hL
    induction L with
    | nil => simp
    | cons y ys ih =>
      rcases List.nodup_cons.mp hL with ⟨hy, hys⟩
      simp only [List.foldr_cons, List.filter_cons, List.mem_cons]
      by_cases hxy : x = y
      · subst hxy
        simp only [bne_self_eq_false, ↓reduceIte, true_or, Bool.false_eq_true]
        rw [hfilt_not_mem x ys hy]
      · have hne : (y != x) = true := bne_iff_ne.mpr (Ne.symm hxy)
        rw [hne]
        simp only [↓reduceIte, List.foldr_cons, hxy, false_or]
        rw [ih hys, ← add_assoc, add_comm (f y), add_assoc]
  have hfilt_nd : ∀ (p : Int → Bool) (L : List Int), L.Nodup → (L.filter p).Nodup := by
    intro p L
    induction L with
    | nil => intro _; exact List.nodup_nil
    | cons y ys ih =>
      intro hL
      rcases List.nodup_cons.mp hL with ⟨hy, hys⟩
      simp only [List.filter_cons]
      cases p y
      · exact ih hys
      · exact List.nodup_cons.mpr ⟨fun hm => hy (List.mem_filter.mp hm).1, ih hys⟩
  have haux : ∀ (L₁ L₂ : List Int), L₁.Nodup → L₂.Nodup →
      (∀ n, (n ∈ L₁ ∧ n ∉ L₂) ∨ (n ∈ L₂ ∧ n ∉ L₁) → f n = 0) →
      L₁.foldr (fun n acc => f n + acc) 0 = L₂.foldr (fun n acc => f n + acc) 0 := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hdiff
      symm
      induction L₂ with
      | nil => rfl
      | cons y ys ih2 =>
        simp only [List.foldr_cons]
        have hy0 : f y = 0 := hdiff y (Or.inr ⟨List.mem_cons_self, List.not_mem_nil⟩)
        rw [hy0, zero_add]
        exact ih2 (List.nodup_cons.mp (by assumption)).2 (fun n hn => hdiff n (by
          rcases hn with ⟨h1', _⟩ | ⟨h2', h1'⟩
          · exact absurd h1' List.not_mem_nil
          · exact Or.inr ⟨List.mem_cons_of_mem y h2', h1'⟩))
    | cons x xs ih =>
      intro L₂ h1' h2' hdiff
      rcases List.nodup_cons.mp h1' with ⟨hx, hxs⟩
      simp only [List.foldr_cons]
      rw [hsplit x L₂ h2']
      have hdiff' : ∀ n, (n ∈ xs ∧ n ∉ L₂.filter (fun y => y != x)) ∨
          (n ∈ L₂.filter (fun y => y != x) ∧ n ∉ xs) → f n = 0 := by
        intro n hn
        rcases hn with ⟨hxs_n, hnf⟩ | ⟨hf, hnxs⟩
        · have hne : n ≠ x := fun h => hx (h ▸ hxs_n)
          have hnL2 : n ∉ L₂ := fun h2n => hnf (List.mem_filter.mpr ⟨h2n, bne_iff_ne.mpr hne⟩)
          exact hdiff n (Or.inl ⟨List.mem_cons_of_mem x hxs_n, hnL2⟩)
        · rcases List.mem_filter.mp hf with ⟨h2n, hne⟩
          have hnx : n ≠ x := bne_iff_ne.mp hne
          have hn1 : n ∉ x :: xs := fun h => by
            rcases List.mem_cons.mp h with rfl | h'
            · exact hnx rfl
            · exact hnxs h'
          exact hdiff n (Or.inr ⟨h2n, hn1⟩)
      by_cases hmem : x ∈ L₂
      · rw [if_pos hmem]
        congr 1
        exact ih (L₂.filter (fun y => y != x)) hxs (hfilt_nd _ _ h2') hdiff'
      · rw [if_neg hmem, zero_add]
        have hx0 : f x = 0 := hdiff x (Or.inl ⟨List.mem_cons_self, hmem⟩)
        rw [hx0, zero_add]
        exact ih (L₂.filter (fun y => y != x)) hxs (hfilt_nd _ _ h2') hdiff'
  exact haux L₁ L₂ h1 h2 fun n hn => by
    rcases hn with ⟨_, h2n⟩ | ⟨_, h1n⟩
    · exact hz2 n h2n
    · exact hz1 n h1n

theorem foldr_laurent_nodup_eq (f : Int → Laurent A.A)
    {L₁ L₂ : List Int} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hz1 : ∀ n, n ∉ L₁ → f n = Laurent.zero) (hz2 : ∀ n, n ∉ L₂ → f n = Laurent.zero) :
    L₁.foldr (fun n acc => Laurent.add (f n) acc) Laurent.zero =
      L₂.foldr (fun n acc => Laurent.add (f n) acc) Laurent.zero := by
  refine laurent_ext fun m => ?_
  have hfold_c : ∀ L : List Int,
      Laurent.coeff (L.foldr (fun n acc => Laurent.add (f n) acc) Laurent.zero) m =
        L.foldr (fun n acc => Laurent.coeff (f n) m + acc) 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, coeff_add, ih]
  rw [hfold_c, hfold_c]
  exact foldr_nodup_eq_of_zero (fun n => Laurent.coeff (f n) m) h1 h2
    (fun n hn => by rw [hz1 n hn, coeff_zero]) (fun n hn => by rw [hz2 n hn, coeff_zero])

theorem foldr_supp_eq (a : A.A) {S : List Int} (hnd : S.Nodup)
    (hzero : ∀ n, n ∉ S → A.comp n a = 0)
    (φ : Int → A.A → Laurent A.A) (hφ0 : ∀ n, φ n 0 = Laurent.zero) :
    (A.supp a).foldr (fun n acc => Laurent.add (φ n (A.comp n a)) acc) Laurent.zero =
      S.foldr (fun n acc => Laurent.add (φ n (A.comp n a)) acc) Laurent.zero :=
  foldr_laurent_nodup_eq A (fun n => φ n (A.comp n a)) (A.supp_nodup a) hnd
    (fun n hn => by rw [A.supp_complete a n hn, hφ0])
    (fun n hn => by rw [hzero n hn, hφ0])

theorem nodup_singleton_int (n : Int) : ([n] : List Int).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-- `sigma0` on a homogeneous component `A.comp n a`. -/
theorem sigma0_comp (r n : Int) (a : A.A) :
    A.sigma0 r (A.comp n a) = Laurent.monomial (r * n) (A.comp n a) := by
  rw [ZGradedCommAlg.sigma0]
  have hsub : ∀ m, m ∉ [n] → A.comp m (A.comp n a) = 0 := by
    intro m hm
    simp only [List.mem_singleton] at hm
    rw [A.comp_idem, if_neg hm]
  rw [foldr_supp_eq A (A.comp n a) (nodup_singleton_int n) hsub
    (fun m x => Laurent.monomial (r * m) x) (fun m => monomial_zero (r * m))]
  simp only [List.foldr_cons, List.foldr_nil, A.comp_idem, ↓reduceIte, laurent_add_zero]

theorem sigma0_zero_a (r : Int) : A.sigma0 r 0 = Laurent.zero := by
  rw [ZGradedCommAlg.sigma0]
  rw [foldr_supp_eq A 0 List.nodup_nil (fun m _ => A.comp_zero m)
    (fun m x => Laurent.monomial (r * m) x) (fun m => monomial_zero (r * m))]
  rfl

theorem sigma0_add_a (r : Int) (a b : A.A) :
    A.sigma0 r (a + b) = Laurent.add (A.sigma0 r a) (A.sigma0 r b) := by
  let S := dedupInt (A.supp a ++ A.supp b)
  have hnd : S.Nodup := nodup_dedupInt _
  have hza : ∀ n, n ∉ S → A.comp n a = 0 := fun n hn =>
    A.supp_complete a n fun h =>
      hn (mem_dedupInt.mpr (List.mem_append_left _ h))
  have hzb : ∀ n, n ∉ S → A.comp n b = 0 := fun n hn =>
    A.supp_complete b n fun h =>
      hn (mem_dedupInt.mpr (List.mem_append_right _ h))
  have hzab : ∀ n, n ∉ S → A.comp n (a + b) = 0 := fun n hn => by
    rw [A.comp_add, hza n hn, hzb n hn, add_zero]
  simp only [ZGradedCommAlg.sigma0]
  rw [foldr_supp_eq A (a + b) hnd hzab _ (fun m => monomial_zero _),
      foldr_supp_eq A a hnd hza _ (fun m => monomial_zero _),
      foldr_supp_eq A b hnd hzb _ (fun m => monomial_zero _)]
  clear hnd hza hzb hzab
  induction S with
  | nil => exact (laurent_zero_add _).symm
  | cons n ns ih =>
    simp only [List.foldr_cons]
    rw [ih, A.comp_add]
    have hmon : Laurent.monomial (r * n) (A.comp n a + A.comp n b) =
        Laurent.add (Laurent.monomial (r * n) (A.comp n a)) (Laurent.monomial (r * n) (A.comp n b)) := by
      rw [monomial_eq_qPow_mul_const, const_add, laurent_left_distrib,
        ← monomial_eq_qPow_mul_const, ← monomial_eq_qPow_mul_const]
    rw [hmon, laurent_add_assoc, ← laurent_add_assoc (Laurent.monomial (r * n) (A.comp n b)),
      laurent_add_comm (Laurent.monomial (r * n) (A.comp n b)), laurent_add_assoc, ← laurent_add_assoc]

theorem sigma0_one (r : Int) : A.sigma0 r 1 = laurentOne := by
  rw [ZGradedCommAlg.sigma0]
  have hz : ∀ n, n ∉ [(0 : Int)] → A.comp n 1 = 0 := by
    intro n hn
    simp only [List.mem_singleton] at hn
    rw [A.comp_one, if_neg hn]
  rw [foldr_supp_eq A 1 (nodup_singleton_int 0) hz _ (fun m => monomial_zero _)]
  simp only [List.foldr_cons, List.foldr_nil, A.comp_one, ↓reduceIte, Int.mul_zero, laurent_add_zero]
  rfl

theorem sigma0_zero_r (a : A.A) : A.sigma0 0 a = Laurent.const a := by
  rw [ZGradedCommAlg.sigma0]
  have hfold : ∀ L : List Int,
      L.foldr (fun n acc => Laurent.add (Laurent.monomial (0 * n) (A.comp n a)) acc) Laurent.zero =
        Laurent.const (L.foldr (fun n acc => A.comp n a + acc) 0) := by
    intro L
    induction L with
    | nil => exact const_zero.symm
    | cons n ns ih =>
      simp only [List.foldr_cons, const_add]
      rw [Int.zero_mul, ih]; rfl
  rw [hfold, ← A.decomp a]

theorem sigma0_smul (r : Int) (c : k) (a : A.A) :
    A.sigma0 r (A.smul c a) = A.laurentSmul c (A.sigma0 r a) := by
  have hz : ∀ n, n ∉ A.supp a → A.comp n (A.smul c a) = 0 := fun n hn => by
    rw [A.comp_smul, A.supp_complete a n hn, smul_zero_A]
  simp only [ZGradedCommAlg.sigma0]
  rw [foldr_supp_eq A (A.smul c a) (A.supp_nodup a) hz _ (fun m => monomial_zero _)]
  generalize A.supp a = L
  induction L with
  | nil => exact (laurentSmul_zero A c).symm
  | cons n ns ih =>
    simp only [List.foldr_cons, laurentSmul_add]
    rw [ih]
    congr 1
    rw [A.comp_smul, monomial_eq_qPow_mul_const, monomial_eq_qPow_mul_const,
      laurentSmul_mul_right, laurentSmul_const]

theorem sigma0_mul (r : Int) (a b : A.A) :
    A.sigma0 r (a * b) = Laurent.mul (A.sigma0 r a) (A.sigma0 r b) := by
  have hstep : ∀ (La Lb : List Int),
      A.sigma0 r ((La.foldr (fun m acc => A.comp m a + acc) 0) *
        (Lb.foldr (fun n acc => A.comp n b + acc) 0)) =
      Laurent.mul
        (La.foldr (fun m acc => Laurent.add (Laurent.monomial (r * m) (A.comp m a)) acc) Laurent.zero)
        (Lb.foldr (fun n acc => Laurent.add (Laurent.monomial (r * n) (A.comp n b)) acc) Laurent.zero) := by
    intro La Lb
    induction La with
    | nil => simp only [List.foldr_nil, zero_mul, sigma0_zero_a, laurent_zero_mul]
    | cons m ms ihm =>
      simp only [List.foldr_cons, right_distrib, sigma0_add_a, laurent_right_distrib, ihm]
      congr 1
      clear ihm ms
      induction Lb with
      | nil => simp only [List.foldr_nil, mul_zero, sigma0_zero_a, laurent_mul_zero]
      | cons n ns ihn =>
        simp only [List.foldr_cons, left_distrib, sigma0_add_a, laurent_left_distrib, ihn]
        congr 1
        rw [← A.comp_mul_same m n a b, sigma0_comp, A.comp_mul_same, Int.mul_add, monomial_mul_monomial]
  have h := hstep (A.supp a) (A.supp b)
  rw [← A.decomp a, ← A.decomp b] at h
  exact h

theorem ev1_sigma0 (r : Int) (a : A.A) : Laurent.ev1 (A.sigma0 r a) = a := by
  rw [ZGradedCommAlg.sigma0]
  have hfold : ∀ L : List Int,
      Laurent.ev1 (L.foldr (fun n acc => Laurent.add (Laurent.monomial (r * n) (A.comp n a)) acc) Laurent.zero) =
        L.foldr (fun n acc => A.comp n a + acc) 0 := by
    intro L
    induction L with
    | nil => exact ev1_zero
    | cons n ns ih => simp only [List.foldr_cons, ev1_add, ev1_monomial, ih]
  rw [hfold, ← A.decomp a]

/-- `sigma r` is a `k[q, q⁻¹]`-algebra automorphism of `Laurent A.A`. -/
theorem sigma_zero (r : Int) : A.sigma r Laurent.zero = Laurent.zero := rfl

theorem sigma_const (r : Int) (a : A.A) : A.sigma r (Laurent.const a) = A.sigma0 r a :=
  ext1_const A _ _ _ a

theorem sigma_monomial (r m : Int) (a : A.A) :
    A.sigma r (Laurent.monomial m a) = Laurent.mul (Laurent.qPow m) (A.sigma0 r a) :=
  ext1_monomial A _ _ _ m a

theorem sigma_qPow (r m : Int) : A.sigma r (Laurent.qPow m) = Laurent.qPow m := by
  change A.sigma r (Laurent.monomial m 1) = Laurent.qPow m
  rw [sigma_monomial, sigma0_one, laurent_mul_one]

theorem sigma_one (r : Int) : A.sigma r laurentOne = laurentOne := sigma_qPow A r 0

theorem sigma_add (r : Int) (f g : Laurent A.A) :
    A.sigma r (Laurent.add f g) = Laurent.add (A.sigma r f) (A.sigma r g) :=
  ext1_add A _ _ _ f g

theorem sigma_neg (r : Int) (f : Laurent A.A) :
    A.sigma r (Laurent.neg f) = Laurent.neg (A.sigma r f) :=
  ext1_neg A _ _ _ f

theorem sigma_sub (r : Int) (f g : Laurent A.A) :
    A.sigma r (Laurent.sub f g) = Laurent.sub (A.sigma r f) (A.sigma r g) :=
  ext1_sub A _ _ _ f g

theorem sigma_mul_qPow (r m : Int) (f : Laurent A.A) :
    A.sigma r (Laurent.mul (Laurent.qPow m) f) = Laurent.mul (Laurent.qPow m) (A.sigma r f) :=
  ext1_mul_qPow A _ _ _ m f

theorem sigma_mul (r : Int) (f g : Laurent A.A) :
    A.sigma r (Laurent.mul f g) = Laurent.mul (A.sigma r f) (A.sigma r g) := by
  induction f using laurent_induction with
  | hzero => rw [laurent_zero_mul, sigma_zero, laurent_zero_mul]
  | hcons e₁ a₁ f ih₁ =>
    rw [laurent_right_distrib, sigma_add, sigma_add, laurent_right_distrib, ih₁]
    congr 1
    clear ih₁ f
    induction g using laurent_induction with
    | hzero => rw [laurent_mul_zero, sigma_zero, laurent_mul_zero]
    | hcons e₂ a₂ g ih₂ =>
      rw [laurent_left_distrib, sigma_add, sigma_add, laurent_left_distrib, ih₂]
      congr 1
      rw [monomial_mul_monomial, sigma_monomial, sigma_monomial, sigma_monomial, sigma0_mul]
      rw [← qPow_mul_qPow, laurent_mul_assoc, ← laurent_mul_assoc (Laurent.qPow e₂),
        laurent_mul_comm (Laurent.qPow e₂), laurent_mul_assoc (A.sigma0 r a₁), ← laurent_mul_assoc]

theorem sigma_zero_r (f : Laurent A.A) : A.sigma 0 f = f := by
  induction f using laurent_induction with
  | hzero => rfl
  | hcons e a f ih =>
    rw [sigma_add, sigma_monomial, sigma0_zero_r, ← monomial_eq_qPow_mul_const, ih]

theorem sigma_sigma0 (r s : Int) (a : A.A) :
    A.sigma r (A.sigma0 s a) = A.sigma0 (r + s) a := by
  simp only [ZGradedCommAlg.sigma0]
  generalize A.supp a = L
  induction L with
  | nil => exact sigma_zero A r
  | cons n ns ih =>
    simp only [List.foldr_cons, sigma_add, ih]
    congr 1
    rw [sigma_monomial, sigma0_comp, monomial_eq_qPow_mul_const, monomial_eq_qPow_mul_const,
      ← laurent_mul_assoc, qPow_mul_qPow]
    have hexp : s * n + r * n = (r + s) * n := by
      rw [Int.add_mul, Int.add_comm]
    rw [hexp]

theorem sigma_comp (r s : Int) (f : Laurent A.A) :
    A.sigma r (A.sigma s f) = A.sigma (r + s) f := by
  induction f using laurent_induction with
  | hzero => rfl
  | hcons e a f ih =>
    rw [sigma_add, sigma_add, sigma_add, ih]
    congr 1
    rw [sigma_monomial, sigma_mul_qPow, sigma_sigma0, sigma_monomial]

theorem ev1_sigma (r : Int) (f : Laurent A.A) : Laurent.ev1 (A.sigma r f) = Laurent.ev1 f := by
  rw [ZGradedCommAlg.sigma, ev1_ext1, ev1_sigma0]

end GradedAlgHelpers


/-! ### Section 3: Part 1 — Hochschild 1-cocycles and the `q`-Euler derivation -/

section Part1

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

theorem hochDiff_zero_iff_isQDeriv (r : Int) (d : HochCochain A 0) :
    A.IsQDeriv r (fun a => d.fn (fun _ => a)) ↔ ∀ v, hochDiffFn A r d v = Laurent.zero := by
  have hu : ∀ (a : A.A), updateFin (fun _ : Fin 1 => (0 : A.A)) 0 a = fun _ => a := by
    intro a; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  have hlin : A.IsKLinear (fun a => d.fn (fun _ => a)) := by
    refine ⟨fun a b => ?_, fun c a => ?_⟩
    · have h := d.map_add (fun _ => 0) 0 a b
      rw [hu, hu, hu] at h; exact h
    · have h := d.map_smul (fun _ => 0) 0 c a
      rw [hu, hu] at h; exact h
  have hval : ∀ (v : Fin 2 → A.A),
      hochDiffFn A r d v =
        Laurent.sub
          (Laurent.add (Laurent.mul (Laurent.const (v 0)) (d.fn fun _ => v 1))
            (Laurent.mul (d.fn fun _ => v 0) (A.sigma0 r (v 1))))
          (d.fn fun _ => v 0 * v 1) := by
    intro v
    have hf1 : (fun i : Fin 1 => v i.succ) = fun _ => v 1 := by
      funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
    have hf0 : (fun i : Fin 1 => v ⟨i.val, by omega⟩) = fun _ => v 0 := by
      funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
    have hfm : faceMul A (0 : Fin 1) v = fun _ => v 0 * v 1 := by
      funext i; have hi : i = 0 := Fin.ext (by omega); subst hi
      simp [faceMul]
    have hsum : sumFinLaurent (fun j : Fin 1 => signLaurent (j.val + 1) (d.fn (faceMul A j v))) =
        Laurent.neg (d.fn fun _ => v 0 * v 1) := by
      simp only [sumFinLaurent, signLaurent, Fin.val_zero, Nat.zero_add]
      rw [hfm, laurent_add_zero]
      rfl
    have hsign2 : signLaurent (0 + 2) (A.bimodRight r (d.fn fun i => v ⟨i.val, by omega⟩) (v ⟨0 + 1, by omega⟩)) =
        Laurent.mul (d.fn fun _ => v 0) (A.sigma0 r (v 1)) := by
      simp only [signLaurent, ZGradedCommAlg.bimodRight, hf0]
      rfl
    simp only [hochDiffFn, ZGradedCommAlg.bimodLeft, hf1, hsum, hsign2, Laurent.sub]
    rw [laurent_add_comm (Laurent.neg _), ← laurent_add_assoc]
  constructor
  · intro hq v
    have h := hq.2 (v 0) (v 1)
    dsimp only [ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight] at h
    rw [hval v, h, laurent_sub_self]
  · intro h0
    refine ⟨hlin, fun a b => ?_⟩
    let v : Fin 2 → A.A := fun i => if i.val = 0 then a else b
    have hv0 : v 0 = a := rfl
    have hv1 : v 1 = b := rfl
    have h := h0 v
    rw [hval v, hv0, hv1] at h
    refine laurent_ext fun n => ?_
    have hn := congrArg (fun p => Laurent.coeff p n) h
    rw [coeff_sub, coeff_zero] at hn
    exact (sub_eq_zero.mp hn).symm

theorem qEuler_comp (n : Int) (a : A.A) :
    A.qEuler (A.comp n a) = Laurent.mul (Laurent.qInt A.A n) (Laurent.const (A.comp n a)) := by
  rw [ZGradedCommAlg.qEuler]
  have hsub : ∀ m, m ∉ [n] → A.comp m (A.comp n a) = 0 := by
    intro m hm
    simp only [List.mem_singleton] at hm
    rw [A.comp_idem, if_neg hm]
  rw [foldr_supp_eq A (A.comp n a) (nodup_singleton_int n) hsub
    (fun m x => Laurent.mul (Laurent.qInt A.A m) (Laurent.const x))
    (fun m => by rw [const_zero, laurent_mul_zero])]
  simp only [List.foldr_cons, List.foldr_nil, A.comp_idem, ↓reduceIte, laurent_add_zero]

theorem qEuler_zero : A.qEuler 0 = Laurent.zero := by
  rw [ZGradedCommAlg.qEuler]
  rw [foldr_supp_eq A 0 List.nodup_nil (fun m _ => A.comp_zero m)
    (fun m x => Laurent.mul (Laurent.qInt A.A m) (Laurent.const x))
    (fun m => by rw [const_zero, laurent_mul_zero])]
  rfl

theorem qEuler_add (a b : A.A) :
    A.qEuler (a + b) = Laurent.add (A.qEuler a) (A.qEuler b) := by
  let S := dedupInt (A.supp a ++ A.supp b)
  have hnd : S.Nodup := nodup_dedupInt _
  have hza : ∀ n, n ∉ S → A.comp n a = 0 := fun n hn =>
    A.supp_complete a n fun h => hn (mem_dedupInt.mpr (List.mem_append_left _ h))
  have hzb : ∀ n, n ∉ S → A.comp n b = 0 := fun n hn =>
    A.supp_complete b n fun h => hn (mem_dedupInt.mpr (List.mem_append_right _ h))
  have hzab : ∀ n, n ∉ S → A.comp n (a + b) = 0 := fun n hn => by
    rw [A.comp_add, hza n hn, hzb n hn, add_zero]
  let φ : Int → A.A → Laurent A.A := fun m x => Laurent.mul (Laurent.qInt A.A m) (Laurent.const x)
  have hφ0 : ∀ m, φ m 0 = Laurent.zero := fun m => by simp only [φ]; rw [const_zero, laurent_mul_zero]
  simp only [ZGradedCommAlg.qEuler]
  rw [foldr_supp_eq A (a + b) hnd hzab φ hφ0,
      foldr_supp_eq A a hnd hza φ hφ0,
      foldr_supp_eq A b hnd hzb φ hφ0]
  clear hnd hza hzb hzab hφ0
  induction S with
  | nil => exact (laurent_zero_add _).symm
  | cons n ns ih =>
    simp only [List.foldr_cons, φ]
    rw [ih, A.comp_add, const_add, laurent_left_distrib]
    rw [laurent_add_assoc, ← laurent_add_assoc (Laurent.mul (Laurent.qInt A.A n) (Laurent.const (A.comp n b))),
      laurent_add_comm (Laurent.mul (Laurent.qInt A.A n) (Laurent.const (A.comp n b))),
      laurent_add_assoc, ← laurent_add_assoc]

theorem qEuler_smul (c : k) (a : A.A) :
    A.qEuler (A.smul c a) = A.laurentSmul c (A.qEuler a) := by
  have hz : ∀ n, n ∉ A.supp a → A.comp n (A.smul c a) = 0 := fun n hn => by
    rw [A.comp_smul, A.supp_complete a n hn, smul_zero_A]
  let φ : Int → A.A → Laurent A.A := fun m x => Laurent.mul (Laurent.qInt A.A m) (Laurent.const x)
  have hφ0 : ∀ m, φ m 0 = Laurent.zero := fun m => by simp only [φ]; rw [const_zero, laurent_mul_zero]
  simp only [ZGradedCommAlg.qEuler]
  rw [foldr_supp_eq A (A.smul c a) (A.supp_nodup a) hz φ hφ0]
  generalize A.supp a = L
  induction L with
  | nil => exact (laurentSmul_zero A c).symm
  | cons n ns ih =>
    simp only [List.foldr_cons, φ, laurentSmul_add]
    rw [ih, A.comp_smul, ← laurentSmul_const, laurentSmul_mul_right]

theorem qEuler_isKLinear : A.IsKLinear A.qEuler :=
  ⟨qEuler_add A, qEuler_smul A⟩

theorem qEuler_isQDeriv : A.IsQDeriv 1 A.qEuler := by
  refine ⟨qEuler_isKLinear A, fun a b => ?_⟩
  have hstep : ∀ (La Lb : List Int),
      A.qEuler ((La.foldr (fun m acc => A.comp m a + acc) 0) *
        (Lb.foldr (fun n acc => A.comp n b + acc) 0)) =
      Laurent.add
        (Laurent.mul (Laurent.const (La.foldr (fun m acc => A.comp m a + acc) 0))
          (Lb.foldr (fun n acc => Laurent.add (Laurent.mul (Laurent.qInt A.A n) (Laurent.const (A.comp n b))) acc) Laurent.zero))
        (Laurent.mul
          (La.foldr (fun m acc => Laurent.add (Laurent.mul (Laurent.qInt A.A m) (Laurent.const (A.comp m a))) acc) Laurent.zero)
          (Lb.foldr (fun n acc => Laurent.add (Laurent.monomial (1 * n) (A.comp n b)) acc) Laurent.zero)) := by
    intro La Lb
    induction La with
    | nil =>
      simp only [List.foldr_nil, zero_mul, qEuler_zero, const_zero, laurent_zero_mul, laurent_add_zero]
    | cons m ms ihm =>
      simp only [List.foldr_cons, right_distrib, qEuler_add, const_add, laurent_right_distrib, ihm]
      have hrearr : ∀ x₁ x₂ y₁ y₂ : Laurent A.A,
          Laurent.add (Laurent.add x₁ y₁) (Laurent.add x₂ y₂) =
            Laurent.add (Laurent.add x₁ x₂) (Laurent.add y₁ y₂) := fun x₁ x₂ y₁ y₂ => by
        rw [laurent_add_assoc, ← laurent_add_assoc y₁ x₂ y₂, laurent_add_comm y₁ x₂,
          laurent_add_assoc x₂ y₁ y₂, ← laurent_add_assoc]
      rw [← hrearr]
      congr 1
      clear ihm ms
      induction Lb with
      | nil =>
        simp only [List.foldr_nil, mul_zero, qEuler_zero, laurent_mul_zero, laurent_add_zero]
      | cons n ns ihn =>
        simp only [List.foldr_cons, left_distrib, qEuler_add, laurent_left_distrib, ihn]
        rw [← hrearr]
        congr 1
        rw [← A.comp_mul_same m n a b, qEuler_comp, A.comp_mul_same]
        rw [Int.add_comm m n, qInt_add, laurent_right_distrib, const_mul, Int.one_mul,
          monomial_eq_qPow_mul_const]
        congr 1
        · rw [← laurent_mul_assoc, laurent_mul_comm (Laurent.qInt A.A n), laurent_mul_assoc]
        · rw [laurent_mul_assoc (Laurent.qPow n), laurent_mul_assoc (Laurent.qInt A.A m),
            laurent_mul_comm (Laurent.qPow n), laurent_mul_assoc (Laurent.qInt A.A m),
            laurent_mul_assoc (Laurent.const (A.comp m a)),
            laurent_mul_comm (Laurent.const (A.comp n b)) (Laurent.qPow n)]
  have h := hstep (A.supp a) (A.supp b)
  rw [← A.decomp a, ← A.decomp b] at h
  exact h

theorem qEuler_isGmEquiv1 : A.IsGmEquiv1 A.qEuler (qEuler_isKLinear A) := by
  intro a
  simp only [ZGradedCommAlg.qEuler, ZGradedCommAlg.sigma0]
  generalize A.supp a = L
  induction L with
  | nil => simp only [List.foldr_nil, sigma_zero, ext1_zero]
  | cons n ns ih =>
    simp only [List.foldr_cons, sigma_add, ext1_add, ih]
    congr 1
    rw [sigma_mul, sigma_const, sigma0_comp, ext1_monomial, qEuler_comp, Int.one_mul]
    have hsq : ∀ m : Int, A.sigma 1 (Laurent.qInt A.A m) = Laurent.qInt A.A m := by
      have hnat : ∀ t : Nat, A.sigma 1 (Laurent.qIntNat A.A t) = Laurent.qIntNat A.A t := by
        intro t
        induction t with
        | zero => exact sigma_zero A 1
        | succ t iht => simp only [Laurent.qIntNat, sigma_add, iht, sigma_qPow]
      intro m
      cases m with
      | ofNat t => exact hnat t
      | negSucc t =>
        simp only [Laurent.qInt, sigma_neg, sigma_mul, sigma_qPow, hnat]
    rw [hsq n, monomial_eq_qPow_mul_const, ← laurent_mul_assoc,
      laurent_mul_comm (Laurent.qInt A.A n) (Laurent.qPow n), laurent_mul_assoc]

private theorem int_cast_mul_eq_zsmul {S : Type u} [CommRing S] (n : Int) (x : S) :
    (n : S) * x = n • x := by
  have hnat : ∀ m : Nat, (m : S) * x = m • x := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, zero_mul, zero_nsmul]
    | succ m ih => rw [Nat.cast_succ, right_distrib, one_mul, ih, succ_nsmul]
  cases n with
  | ofNat m =>
    change ((m : Int) : S) * x = (m : Int) • x
    rw [Int.cast_natCast, natCast_zsmul]
    exact hnat m
  | negSucc m =>
    rw [Int.cast_negSucc, neg_mul, negSucc_zsmul, hnat (m + 1)]

theorem ev1_qEuler (a : A.A) : Laurent.ev1 (A.qEuler a) = A.classicalEuler a := by
  simp only [ZGradedCommAlg.qEuler, ZGradedCommAlg.classicalEuler]
  generalize A.supp a = L
  induction L with
  | nil => exact ev1_zero
  | cons n ns ih =>
    simp only [List.foldr_cons, ev1_add, ev1_mul, ev1_qInt, ev1_const, ih, int_cast_mul_eq_zsmul]

theorem classicalEuler_isClassicalDeriv : A.IsClassicalDeriv A.classicalEuler := by
  have hq := qEuler_isQDeriv A
  refine ⟨fun a b => ?_, fun c a => ?_, fun a b => ?_⟩
  · rw [← ev1_qEuler, ← ev1_qEuler, ← ev1_qEuler, hq.1.1, ev1_add]
  · rw [← ev1_qEuler, ← ev1_qEuler, hq.1.2, ev1_laurentSmul]
  · rw [← ev1_qEuler, ← ev1_qEuler, ← ev1_qEuler, hq.2, ev1_add,
      ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight, ev1_mul, ev1_const, ev1_mul, ev1_sigma0]

end Part1

/-! ### Section 4: Part 2 — Non-closure of single-twist `q`-derivations on `ℤ[x]` -/

section Part2

private abbrev IP : Type := IntPoly.gradedAlg.A

private def ipMon (m : Nat) (a : Int) : IP := IntPoly.mon m a

private def ipCoeff (p : IP) (n : Nat) : Int := IntPoly.coeff p n

/-- Jackson `q`-derivative `∂_q(x^n) = [n]_q x^{n-1}` on `ℤ[x]`. -/
def jacksonD (p : IP) : Laurent IP :=
  (IntPoly.gradedAlg.supp p).foldr
    (fun n acc =>
      match n with
      | Int.ofNat (m + 1) =>
        Laurent.add
          (Laurent.mul (Laurent.qIntNat IP (m + 1)) (Laurent.const (ipMon m (ipCoeff p (m + 1)))))
          acc
      | _ => acc)
    Laurent.zero

private theorem ip_comp_ofNat (n : Nat) (p : IP) :
    IntPoly.gradedAlg.comp (Int.ofNat n) p = ipMon n (ipCoeff p n) := rfl

private theorem ip_comp_negSucc (n : Nat) (p : IP) :
    IntPoly.gradedAlg.comp (Int.negSucc n) p = 0 := rfl

private theorem ip_coeff_mon (m : Nat) (a : Int) (n : Nat) :
    ipCoeff (ipMon m a) n = if m = n then a else 0 := by
  change (if m = n then a + 0 else 0) = if m = n then a else 0
  split <;> simp

private theorem ip_coeff_add (p q : IP) (n : Nat) :
    ipCoeff (p + q) n = ipCoeff p n + ipCoeff q n :=
  Quotient.inductionOn₂ (s₁ := intPolySetoid) (s₂ := intPolySetoid) p q fun l₁ l₂ => by
    change rawPolyEval (l₁ ++ l₂) n = rawPolyEval l₁ n + rawPolyEval l₂ n
    induction l₁ with
    | nil => simp [rawPolyEval]
    | cons u t ih =>
      rcases u with ⟨k, a⟩
      simp only [List.cons_append, rawPolyEval]
      split
      · rw [ih, Int.add_assoc]
      · exact ih

private theorem ip_mon_zero (m : Nat) : ipMon m 0 = 0 :=
  IntPoly.ext.down fun n => by
    change ipCoeff (ipMon m 0) n = 0
    rw [ip_coeff_mon]; split <;> rfl

private theorem ip_mon_add (m : Nat) (a b : Int) :
    ipMon m (a + b) = ipMon m a + ipMon m b :=
  IntPoly.ext.down fun n => by
    change ipCoeff (ipMon m (a + b)) n = ipCoeff (ipMon m a + ipMon m b) n
    rw [ip_coeff_add, ip_coeff_mon, ip_coeff_mon, ip_coeff_mon]
    split <;> simp

private theorem ip_mon_mul_mon (m n : Nat) (a b : Int) :
    ipMon m a * ipMon n b = ipMon (m + n) (a * b) :=
  IntPoly.ext.down fun k => by
    change rawPolyEval (IntPoly.rawPolyMul [(m, a)] [(n, b)]) k = ipCoeff (ipMon (m + n) (a * b)) k
    simp only [IntPoly.rawPolyMul, List.map_cons, List.map_nil, List.append_nil, rawPolyEval]
    rw [ip_coeff_mon]
    split <;> simp

private def jacksonTerm (n : Int) (q : IP) : Laurent IP :=
  match n with
  | Int.ofNat (m + 1) =>
    Laurent.mul (Laurent.qIntNat IP (m + 1)) (Laurent.const (ipMon m (ipCoeff q (m + 1))))
  | _ => Laurent.zero

private theorem jacksonTerm_zero (n : Int) : jacksonTerm n 0 = Laurent.zero := by
  cases n with
  | ofNat t =>
    cases t with
    | zero => rfl
    | succ m =>
      change Laurent.mul (Laurent.qIntNat IP (m + 1)) (Laurent.const (ipMon m 0)) = Laurent.zero
      rw [ip_mon_zero, const_zero, laurent_mul_zero]
  | negSucc _ => rfl

private theorem jacksonD_eq_foldr (p : IP) :
    jacksonD p =
      (IntPoly.gradedAlg.supp p).foldr
        (fun n acc => Laurent.add (jacksonTerm n (IntPoly.gradedAlg.comp n p)) acc)
        Laurent.zero := by
  simp only [jacksonD]
  generalize IntPoly.gradedAlg.supp p = L
  induction L with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | ofNat t =>
      cases t with
      | zero =>
        simp only [List.foldr_cons, jacksonTerm, laurent_zero_add]
        exact ih
      | succ m =>
        simp only [List.foldr_cons, jacksonTerm, ip_comp_ofNat, ip_coeff_mon, ↓reduceIte, ih]
    | negSucc _ =>
      simp only [List.foldr_cons, jacksonTerm, laurent_zero_add]
      exact ih

theorem jacksonD_mon (m : Nat) (a : Int) :
    jacksonD (ipMon m a) =
      match m with
      | 0 => Laurent.zero
      | k + 1 => Laurent.mul (Laurent.qIntNat IP (k + 1)) (Laurent.const (ipMon k a)) := by
  rw [jacksonD_eq_foldr]
  have hz : ∀ n : Int, n ∉ [Int.ofNat m] → IntPoly.gradedAlg.comp n (ipMon m a) = 0 := by
    intro n hn
    simp only [List.mem_singleton] at hn
    cases n with
    | ofNat t =>
      have hmt : m ≠ t := fun h => hn (by subst h; rfl)
      rw [ip_comp_ofNat, ip_coeff_mon, if_neg hmt, ip_mon_zero]
    | negSucc _ => rfl
  rw [foldr_supp_eq IntPoly.gradedAlg (ipMon m a) (nodup_singleton_int (Int.ofNat m)) hz
    jacksonTerm jacksonTerm_zero]
  simp only [List.foldr_cons, List.foldr_nil, laurent_add_zero]
  cases m with
  | zero => rfl
  | succ k =>
    simp only [jacksonTerm, ip_comp_ofNat, ip_coeff_mon, ↓reduceIte]

theorem jacksonD_zero : jacksonD 0 = Laurent.zero := by
  rw [← ip_mon_zero 0, jacksonD_mon]

theorem jacksonD_add (p q : IP) :
    jacksonD (p + q) = Laurent.add (jacksonD p) (jacksonD q) := by
  let S := dedupInt (IntPoly.gradedAlg.supp p ++ IntPoly.gradedAlg.supp q)
  have hnd : S.Nodup := nodup_dedupInt _
  have hzp : ∀ n, n ∉ S → IntPoly.gradedAlg.comp n p = 0 := fun n hn =>
    IntPoly.gradedAlg.supp_complete p n fun h => hn (mem_dedupInt.mpr (List.mem_append_left _ h))
  have hzq : ∀ n, n ∉ S → IntPoly.gradedAlg.comp n q = 0 := fun n hn =>
    IntPoly.gradedAlg.supp_complete q n fun h => hn (mem_dedupInt.mpr (List.mem_append_right _ h))
  have hzpq : ∀ n, n ∉ S → IntPoly.gradedAlg.comp n (p + q) = 0 := fun n hn => by
    rw [IntPoly.gradedAlg.comp_add, hzp n hn, hzq n hn, add_zero]
  rw [jacksonD_eq_foldr, jacksonD_eq_foldr, jacksonD_eq_foldr]
  rw [foldr_supp_eq IntPoly.gradedAlg (p + q) hnd hzpq jacksonTerm jacksonTerm_zero,
      foldr_supp_eq IntPoly.gradedAlg p hnd hzp jacksonTerm jacksonTerm_zero,
      foldr_supp_eq IntPoly.gradedAlg q hnd hzq jacksonTerm jacksonTerm_zero]
  clear hnd hzp hzq hzpq
  induction S with
  | nil => exact (laurent_zero_add _).symm
  | cons n ns ih =>
    simp only [List.foldr_cons]
    rw [ih]
    have hterm : jacksonTerm n (IntPoly.gradedAlg.comp n (p + q)) =
        Laurent.add (jacksonTerm n (IntPoly.gradedAlg.comp n p))
          (jacksonTerm n (IntPoly.gradedAlg.comp n q)) := by
      cases n with
      | ofNat t =>
        cases t with
        | zero => exact (laurent_zero_add _).symm
        | succ m =>
          simp only [jacksonTerm, ip_comp_ofNat, ip_coeff_mon, ↓reduceIte]
          rw [ip_coeff_add, ip_mon_add, const_add, laurent_left_distrib]
      | negSucc _ => exact (laurent_zero_add _).symm
    rw [hterm, laurent_add_assoc, ← laurent_add_assoc (jacksonTerm n (IntPoly.gradedAlg.comp n q)),
      laurent_add_comm (jacksonTerm n (IntPoly.gradedAlg.comp n q)),
      laurent_add_assoc, ← laurent_add_assoc]

theorem jacksonD_smul (c : Int) (p : IP) :
    jacksonD (IntPoly.gradedAlg.smul c p) = IntPoly.gradedAlg.laurentSmul c (jacksonD p) := by
  have hz : ∀ n, n ∉ IntPoly.gradedAlg.supp p →
      IntPoly.gradedAlg.comp n (IntPoly.gradedAlg.smul c p) = 0 := fun n hn => by
    rw [IntPoly.gradedAlg.comp_smul, IntPoly.gradedAlg.supp_complete p n hn, smul_zero_A]
  rw [jacksonD_eq_foldr, jacksonD_eq_foldr]
  rw [foldr_supp_eq IntPoly.gradedAlg (IntPoly.gradedAlg.smul c p) (IntPoly.gradedAlg.supp_nodup p) hz
    jacksonTerm jacksonTerm_zero]
  generalize IntPoly.gradedAlg.supp p = L
  induction L with
  | nil => exact (laurentSmul_zero IntPoly.gradedAlg c).symm
  | cons n ns ih =>
    simp only [List.foldr_cons, laurentSmul_add]
    rw [ih]
    congr 1
    cases n with
    | ofNat t =>
      cases t with
      | zero => exact (laurentSmul_zero IntPoly.gradedAlg c).symm
      | succ m =>
        simp only [jacksonTerm, IntPoly.gradedAlg.comp_smul]
        have hsmul : IntPoly.gradedAlg.smul c (IntPoly.gradedAlg.comp (Int.ofNat (m + 1)) p) =
            ipMon (m + 1) (c * ipCoeff p (m + 1)) := by
          change ipMon 0 c * ipMon (m + 1) (ipCoeff p (m + 1)) = _
          rw [ip_mon_mul_mon, Nat.zero_add]
        rw [hsmul, ip_coeff_mon, if_pos rfl]
        have hsmul2 : ipMon m (c * ipCoeff p (m + 1)) =
            IntPoly.gradedAlg.smul c (ipMon m (ipCoeff p (m + 1))) := by
          change _ = ipMon 0 c * ipMon m (ipCoeff p (m + 1))
          rw [ip_mon_mul_mon, Nat.zero_add]
        rw [hsmul2, ← laurentSmul_const, laurentSmul_mul_right]
        congr 2
        simp only [ip_comp_ofNat, ip_coeff_mon, ↓reduceIte]
    | negSucc _ => exact (laurentSmul_zero IntPoly.gradedAlg c).symm

theorem jacksonD_isQDeriv : IntPoly.gradedAlg.IsQDeriv 1 jacksonD := by
  refine ⟨⟨jacksonD_add, jacksonD_smul⟩, fun p q => ?_⟩
  have hstep : ∀ (Lp Lq : List Int),
      jacksonD ((Lp.foldr (fun m acc => IntPoly.gradedAlg.comp m p + acc) 0) *
        (Lq.foldr (fun n acc => IntPoly.gradedAlg.comp n q + acc) 0)) =
      Laurent.add
        (Laurent.mul (Laurent.const (Lp.foldr (fun m acc => IntPoly.gradedAlg.comp m p + acc) 0))
          (Lq.foldr (fun n acc => Laurent.add (jacksonTerm n (IntPoly.gradedAlg.comp n q)) acc) Laurent.zero))
        (Laurent.mul
          (Lp.foldr (fun m acc => Laurent.add (jacksonTerm m (IntPoly.gradedAlg.comp m p)) acc) Laurent.zero)
          (Lq.foldr (fun n acc => Laurent.add (Laurent.monomial (1 * n) (IntPoly.gradedAlg.comp n q)) acc) Laurent.zero)) := by
    intro Lp Lq
    induction Lp with
    | nil =>
      simp only [List.foldr_nil, zero_mul, jacksonD_zero, const_zero, laurent_zero_mul, laurent_add_zero]
    | cons m ms ihm =>
      simp only [List.foldr_cons, right_distrib, jacksonD_add, const_add, laurent_right_distrib, ihm]
      have hrearr : ∀ x₁ x₂ y₁ y₂ : Laurent IP,
          Laurent.add (Laurent.add x₁ y₁) (Laurent.add x₂ y₂) =
            Laurent.add (Laurent.add x₁ x₂) (Laurent.add y₁ y₂) := fun x₁ x₂ y₁ y₂ => by
        rw [laurent_add_assoc, ← laurent_add_assoc y₁ x₂ y₂, laurent_add_comm y₁ x₂,
          laurent_add_assoc x₂ y₁ y₂, ← laurent_add_assoc]
      rw [← hrearr]
      congr 1
      clear ihm ms
      induction Lq with
      | nil =>
        simp only [List.foldr_nil, mul_zero, jacksonD_zero, laurent_mul_zero, laurent_add_zero]
      | cons n ns ihn =>
        simp only [List.foldr_cons, left_distrib, jacksonD_add, laurent_left_distrib, ihn]
        rw [← hrearr]
        congr 1
        cases m with
        | negSucc _ =>
          simp only [ip_comp_negSucc, zero_mul, jacksonD_zero, const_zero, laurent_zero_mul,
            jacksonTerm, laurent_add_zero]
        | ofNat m =>
          cases n with
          | negSucc _ =>
            simp only [ip_comp_negSucc, mul_zero, jacksonD_zero, jacksonTerm, laurent_mul_zero,
              monomial_zero, laurent_add_zero]
          | ofNat n =>
            rw [ip_comp_ofNat, ip_comp_ofNat, ip_mon_mul_mon, jacksonD_mon]
            cases m with
            | zero =>
              cases n with
              | zero =>
                simp only [jacksonTerm, laurent_mul_zero, laurent_zero_mul, laurent_add_zero]
              | succ n' =>
                simp only [jacksonTerm, ip_coeff_mon, ↓reduceIte, laurent_zero_mul,
                  laurent_add_zero]
                rw [← laurent_mul_assoc, laurent_mul_comm (Laurent.const _), laurent_mul_assoc,
                  ← const_mul, ip_mon_mul_mon]
                have h0n : Nat.add 0 n' = n' := Nat.zero_add n'
                rw [h0n, Nat.zero_add]
            | succ m' =>
              cases n with
              | zero =>
                simp only [jacksonTerm, ip_coeff_mon, ↓reduceIte, laurent_mul_zero,
                  laurent_zero_add]
                have h0 : (1 : Int) * Int.ofNat 0 = 0 := rfl
                rw [h0, monomial_eq_qPow_mul_const, qPow_zero, laurent_one_mul,
                  laurent_mul_assoc, ← const_mul, ip_mon_mul_mon]
                simp only [Nat.add_zero]
              | succ n' =>
                have hadd : (m' + 1) + (n' + 1) = (m' + n' + 1) + 1 := by omega
                rw [hadd]
                simp only [jacksonTerm, ip_coeff_mon, ↓reduceIte, Int.one_mul]
                have hq : Laurent.qIntNat IP ((m' + n' + 1) + 1) =
                    Laurent.add (Laurent.qIntNat IP (n' + 1))
                      (Laurent.mul (Laurent.qPow (Int.ofNat (n' + 1))) (Laurent.qIntNat IP (m' + 1))) := by
                  have hcomm : (m' + n' + 1) + 1 = (n' + 1) + (m' + 1) := by omega
                  rw [hcomm, qIntNat_add]
                rw [hq, laurent_right_distrib]
                congr 1
                · rw [← laurent_mul_assoc, laurent_mul_comm (Laurent.const _), laurent_mul_assoc,
                    ← const_mul, ip_mon_mul_mon]
                  have hexp : m' + 1 + n' = m' + n' + 1 := by omega
                  rw [hexp]
                · rw [monomial_eq_qPow_mul_const]
                  rw [laurent_mul_assoc (Laurent.qPow _), laurent_mul_assoc (Laurent.qIntNat _ _),
                    ← laurent_mul_assoc (Laurent.const (ipMon m' _)),
                    laurent_mul_comm (Laurent.const (ipMon m' _)) (Laurent.qPow _),
                    laurent_mul_assoc (Laurent.qPow _), ← laurent_mul_assoc (Laurent.qIntNat _ _),
                    laurent_mul_comm (Laurent.qIntNat _ _) (Laurent.qPow _),
                    laurent_mul_assoc (Laurent.qPow _), ← const_mul, ip_mon_mul_mon]
                  have hexp : m' + (n' + 1) = m' + n' + 1 := by omega
                  rw [hexp]
  have h := hstep (IntPoly.gradedAlg.supp p) (IntPoly.gradedAlg.supp q)
  rw [← IntPoly.gradedAlg.decomp p, ← IntPoly.gradedAlg.decomp q] at h
  rw [← jacksonD_eq_foldr p, ← jacksonD_eq_foldr q] at h
  exact h

theorem part2_counterexample :
    ∃ (d₁ : IntPoly.gradedAlg.A → Laurent IntPoly.gradedAlg.A)
      (h₁ : IntPoly.gradedAlg.IsQDeriv 1 d₁)
      (h₂ : IntPoly.gradedAlg.IsQDeriv 1 IntPoly.gradedAlg.qEuler),
      ¬ IntPoly.gradedAlg.IsQDeriv 1 (fun a =>
        Laurent.sub
          (IntPoly.gradedAlg.ext1 d₁ h₁.1.1 (IntPoly.gradedAlg.map_zero_of_add.down d₁ h₁.1.1)
            (IntPoly.gradedAlg.qEuler a))
          (IntPoly.gradedAlg.ext1 IntPoly.gradedAlg.qEuler h₂.1.1
            (IntPoly.gradedAlg.map_zero_of_add.down IntPoly.gradedAlg.qEuler h₂.1.1)
            (d₁ a))) := by
  refine ⟨jacksonD, jacksonD_isQDeriv, qEuler_isQDeriv IntPoly.gradedAlg, ?_⟩
  intro hcomm
  let x : IP := ipMon 1 1
  have hx2 : x * x = ipMon 2 1 := by
    change ipMon 1 1 * ipMon 1 1 = ipMon 2 1
    rw [ip_mon_mul_mon]; rfl
  have hq1 : IntPoly.gradedAlg.qEuler x = Laurent.const x := by
    have hcomp : IntPoly.gradedAlg.comp (Int.ofNat 1) x = x := by
      rw [ip_comp_ofNat, ip_coeff_mon, if_pos rfl]
    conv_lhs => rw [← hcomp]
    rw [qEuler_comp, hcomp]
    change Laurent.mul (Laurent.add Laurent.zero laurentOne) (Laurent.const x) = Laurent.const x
    rw [laurent_zero_add, laurent_one_mul]
  have hq2 : IntPoly.gradedAlg.qEuler (x * x) =
      Laurent.mul (Laurent.add laurentOne (Laurent.qPow 1)) (Laurent.const (x * x)) := by
    rw [hx2]
    have hcomp : IntPoly.gradedAlg.comp (Int.ofNat 2) (ipMon 2 1) = ipMon 2 1 := by
      rw [ip_comp_ofNat, ip_coeff_mon, if_pos rfl]
    conv_lhs => rw [← hcomp]
    rw [qEuler_comp, hcomp]
    change Laurent.mul (Laurent.add (Laurent.add Laurent.zero laurentOne) (Laurent.qPow 1)) _ = _
    rw [laurent_zero_add]
  have hq0 : IntPoly.gradedAlg.qEuler (ipMon 0 1) = Laurent.zero := by
    have hcomp : IntPoly.gradedAlg.comp (Int.ofNat 0) (ipMon 0 1) = ipMon 0 1 := by
      rw [ip_comp_ofNat, ip_coeff_mon, if_pos rfl]
    conv_lhs => rw [← hcomp]
    rw [qEuler_comp, hcomp]
    exact laurent_zero_mul _
  have hj1 : jacksonD x = Laurent.const (ipMon 0 1) := by
    change jacksonD (ipMon 1 1) = Laurent.const (ipMon 0 1)
    rw [jacksonD_mon]
    change Laurent.mul (Laurent.add Laurent.zero laurentOne) (Laurent.const (ipMon 0 1)) = _
    rw [laurent_zero_add, laurent_one_mul]
  have hj2 : jacksonD (x * x) =
      Laurent.mul (Laurent.add laurentOne (Laurent.qPow 1)) (Laurent.const x) := by
    rw [hx2, jacksonD_mon]
    change Laurent.mul (Laurent.add (Laurent.add Laurent.zero laurentOne) (Laurent.qPow 1)) _ = _
    rw [laurent_zero_add]
  have hsx : IntPoly.gradedAlg.sigma0 1 x = Laurent.monomial 1 x := by
    have hcomp : IntPoly.gradedAlg.comp (Int.ofNat 1) x = x := by
      rw [ip_comp_ofNat, ip_coeff_mon, if_pos rfl]
    conv_lhs => rw [← hcomp]
    rw [sigma0_comp, hcomp]; rfl
  have hleib := hcomm.2 x x
  dsimp only [ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight] at hleib
  rw [hq1, hq2, hj1, hj2, hsx] at hleib
  rw [ext1_const, ext1_const, hj1, hq0] at hleib
  rw [laurent_right_distrib, laurent_one_mul, ext1_add, ext1_const, ext1_mul_qPow, ext1_const] at hleib
  rw [laurent_right_distrib, laurent_one_mul, ext1_add, ext1_const, ext1_mul_qPow, ext1_const] at hleib
  rw [hj2, hq1] at hleib
  have hsub0 : Laurent.sub (Laurent.const (ipMon 0 1)) Laurent.zero = Laurent.const (ipMon 0 1) := by
    rw [Laurent.sub, laurent_neg_zero, laurent_add_zero]
  rw [hsub0] at hleib
  rw [monomial_eq_qPow_mul_const, ← laurent_mul_assoc (Laurent.const (ipMon 0 1)),
    laurent_mul_comm (Laurent.const (ipMon 0 1)) (Laurent.qPow 1), laurent_mul_assoc] at hleib
  have hc0 := congrArg (fun p => ipCoeff (Laurent.coeff p 0) 1) hleib
  simp only [laurent_right_distrib, laurent_one_mul] at hc0
  simp only [coeff_sub, coeff_add, coeff_mul_qPow, coeff_mul_const, coeff_const] at hc0
  have h01 : (0 : Int) - 1 = -1 := rfl
  have hne01 : (0 : Int) ≠ -1 := by omega
  have hne02 : (0 : Int) ≠ -1 - 1 := by omega
  simp only [↓reduceIte, h01, if_neg hne01, if_neg hne02, add_zero,
    mul_zero, sub_self] at hc0
  have hxm0 : x * ipMon 0 1 = ipMon 1 1 := by
    change ipMon 1 1 * ipMon 0 1 = ipMon 1 1
    rw [ip_mon_mul_mon]; rfl
  rw [hxm0, ip_coeff_mon, if_pos rfl] at hc0
  have h0ne1 : (0 : Int) ≠ 1 := by omega
  exact h0ne1 hc0

end Part2

/-! ### Section 5: Part 3 — Hom-Lie algebra on cyclic `q`-derivation submodules -/

section Part3

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

/-- If `D` is a `q`-derivation of `A`, then `ext1 D` is a `σ¹`-derivation of `Laurent A.A`. -/
theorem ext1_isSigmaDeriv (D : A.A → Laurent A.A) (hD : A.IsQDeriv 1 D) (hD0 : D 0 = Laurent.zero)
    (f g : Laurent A.A) :
    A.ext1 D hD.1.1 hD0 (Laurent.mul f g) =
      Laurent.add (Laurent.mul f (A.ext1 D hD.1.1 hD0 g))
        (Laurent.mul (A.ext1 D hD.1.1 hD0 f) (A.sigma 1 g)) := by
  induction f using laurent_induction with
  | hzero =>
    rw [laurent_zero_mul, ext1_zero, laurent_zero_mul, laurent_zero_mul, laurent_add_zero]
  | hcons e₁ a₁ f ih₁ =>
    rw [laurent_right_distrib, ext1_add, ext1_add, laurent_right_distrib, laurent_right_distrib, ih₁]
    have hrearr : ∀ x₁ x₂ y₁ y₂ : Laurent A.A,
        Laurent.add (Laurent.add x₁ y₁) (Laurent.add x₂ y₂) =
          Laurent.add (Laurent.add x₁ x₂) (Laurent.add y₁ y₂) := fun x₁ x₂ y₁ y₂ => by
      rw [laurent_add_assoc, ← laurent_add_assoc y₁ x₂ y₂, laurent_add_comm y₁ x₂,
        laurent_add_assoc x₂ y₁ y₂, ← laurent_add_assoc]
    rw [← hrearr]
    congr 1
    clear ih₁ f
    induction g using laurent_induction with
    | hzero =>
      rw [laurent_mul_zero, ext1_zero, sigma_zero, laurent_mul_zero, laurent_mul_zero, laurent_add_zero]
    | hcons e₂ a₂ g ih₂ =>
      rw [laurent_left_distrib, ext1_add, ext1_add, sigma_add, laurent_left_distrib,
        laurent_left_distrib, ih₂]
      rw [← hrearr]
      congr 1
      rw [monomial_mul_monomial, ext1_monomial, ext1_monomial, ext1_monomial, sigma_monomial, hD.2 a₁ a₂]
      simp only [ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight]
      rw [laurent_left_distrib, ← qPow_mul_qPow, monomial_eq_qPow_mul_const]
      congr 1
      · rw [laurent_mul_assoc (Laurent.qPow e₁), ← laurent_mul_assoc (Laurent.qPow e₂),
          laurent_mul_comm (Laurent.qPow e₂) (Laurent.const a₁), laurent_mul_assoc (Laurent.const a₁),
          ← laurent_mul_assoc (Laurent.qPow e₁)]
      · rw [laurent_mul_assoc (Laurent.qPow e₁), ← laurent_mul_assoc (Laurent.qPow e₂),
          laurent_mul_comm (Laurent.qPow e₂) (D a₁), laurent_mul_assoc (D a₁),
          ← laurent_mul_assoc (Laurent.qPow e₁)]

theorem ext1_isSigmaDeriv_symm (D : A.A → Laurent A.A) (hD : A.IsQDeriv 1 D) (hD0 : D 0 = Laurent.zero)
    (f g : Laurent A.A) :
    A.ext1 D hD.1.1 hD0 (Laurent.mul f g) =
      Laurent.add (Laurent.mul (A.sigma 1 f) (A.ext1 D hD.1.1 hD0 g))
        (Laurent.mul (A.ext1 D hD.1.1 hD0 f) g) := by
  rw [laurent_mul_comm f g, ext1_isSigmaDeriv A D hD hD0 g f, laurent_add_comm,
    laurent_mul_comm (A.ext1 D hD.1.1 hD0 g), laurent_mul_comm g]

theorem mul_isQDeriv (D : A.A → Laurent A.A) (hD : A.IsQDeriv 1 D) (f : Laurent A.A) :
    A.IsQDeriv 1 (fun a => Laurent.mul f (D a)) := by
  refine ⟨⟨fun a b => ?_, fun c a => ?_⟩, fun a b => ?_⟩
  · dsimp only; rw [hD.1.1, laurent_left_distrib]
  · dsimp only; rw [hD.1.2, laurentSmul_mul_right]
  · dsimp only [ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight]
    have h := hD.2 a b
    dsimp only [ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight] at h
    rw [h, laurent_left_distrib, ← laurent_mul_assoc, ← laurent_mul_assoc,
      laurent_mul_comm f (Laurent.const a), laurent_mul_assoc]

theorem part3_homLie (m : Int) (D : A.A → Laurent A.A) (hD : A.IsQDeriv 1 D)
    (hD0 : D 0 = Laurent.zero)
    (hD_wt : ∀ f, A.sigma 1 (A.ext1 D hD.1.1 hD0 f) =
      Laurent.mul (Laurent.qPow m) (A.ext1 D hD.1.1 hD0 (A.sigma 1 f))) :
    ∃ (HL : HomLieAlgebra.{u}) (hL : HL.L = Laurent A.A),
      (∀ f : Laurent A.A, A.IsQDeriv 1 (fun a => Laurent.mul f (D a))) ∧
      (∀ f g : Laurent A.A,
        HL.bracket (hL ▸ f) (hL ▸ g) =
          hL ▸ Laurent.sub (Laurent.mul f (A.ext1 D hD.1.1 hD0 g))
            (Laurent.mul g (A.ext1 D hD.1.1 hD0 f))) ∧
      (∀ f : Laurent A.A,
        HL.twist (hL ▸ f) =
          hL ▸ Laurent.add f (Laurent.mul (Laurent.qPow m) (A.sigma 1 f))) ∧
      (∀ f g : Laurent A.A,
        Laurent.ev1 (hL.symm ▸ HL.bracket (hL ▸ f) (hL ▸ g)) =
          Laurent.ev1 f * Laurent.ev1 (D (Laurent.ev1 g)) -
            Laurent.ev1 g * Laurent.ev1 (D (Laurent.ev1 f))) := by
  let hatD : Laurent A.A → Laurent A.A := A.ext1 D hD.1.1 hD0
  let br : Laurent A.A → Laurent A.A → Laurent A.A :=
    fun f g => Laurent.sub (Laurent.mul f (hatD g)) (Laurent.mul g (hatD f))
  let T : Laurent A.A → Laurent A.A := fun f => Laurent.mul (Laurent.qPow m) (A.sigma 1 f)
  let tw : Laurent A.A → Laurent A.A := fun f => Laurent.add f (T f)
  have hD_T : ∀ f, hatD (T f) = A.sigma 1 (hatD f) := fun f => by
    change A.ext1 D hD.1.1 hD0 (Laurent.mul (Laurent.qPow m) (A.sigma 1 f)) =
      A.sigma 1 (A.ext1 D hD.1.1 hD0 f)
    rw [ext1_mul_qPow, ← hD_wt f]
  have hhatD_add : ∀ x y, hatD (Laurent.add x y) = Laurent.add (hatD x) (hatD y) :=
    ext1_add A D hD.1.1 hD0
  have hhatD_sub : ∀ x y, hatD (Laurent.sub x y) = Laurent.sub (hatD x) (hatD y) :=
    ext1_sub A D hD.1.1 hD0
  have hhatD_mul1 : ∀ x y, hatD (Laurent.mul x y) =
      Laurent.add (Laurent.mul x (hatD y)) (Laurent.mul (hatD x) (A.sigma 1 y)) :=
    ext1_isSigmaDeriv A D hD hD0
  have hhatD_mul2 : ∀ x y, hatD (Laurent.mul x y) =
      Laurent.add (Laurent.mul (A.sigma 1 x) (hatD y)) (Laurent.mul (hatD x) y) :=
    ext1_isSigmaDeriv_symm A D hD hD0
  let HL : HomLieAlgebra.{u} :=
    { L := Laurent A.A
      zero := Laurent.zero
      add := Laurent.add
      neg := Laurent.neg
      bracket := br
      twist := tw
      bracket_self := fun x => laurent_sub_self _
      bracket_skew := fun x y => (laurent_neg_sub _ _).symm
      bracket_add_left := fun x₁ x₂ y => by
        simp only [br, laurent_right_distrib, hhatD_add, laurent_left_distrib]
        refine laurent_ext fun n => ?_
        simp only [coeff_sub, coeff_add, sub_eq_add_neg, neg_add]
        ac_rfl
      bracket_add_right := fun x y₁ y₂ => by
        simp only [br, hhatD_add, laurent_left_distrib, laurent_right_distrib]
        refine laurent_ext fun n => ?_
        simp only [coeff_sub, coeff_add, sub_eq_add_neg, neg_add]
        ac_rfl
      twist_add := fun x y => by
        simp only [tw, T, sigma_add, laurent_left_distrib]
        refine laurent_ext fun n => ?_
        simp only [coeff_add]
        ac_rfl
      hom_jacobi := fun a b c => by
        have hexpand : ∀ x y z : Laurent A.A,
            br (tw x) (br y z) =
              Laurent.add
                (Laurent.sub
                  (Laurent.add (Laurent.mul (Laurent.mul x y) (hatD (hatD z)))
                    (Laurent.mul (Laurent.mul (T x) (A.sigma 1 y)) (hatD (hatD z))))
                  (Laurent.add (Laurent.mul (Laurent.mul x z) (hatD (hatD y)))
                    (Laurent.mul (Laurent.mul (T x) (A.sigma 1 z)) (hatD (hatD y)))))
                (Laurent.add
                  (Laurent.sub
                    (Laurent.mul (Laurent.mul x (hatD y)) (A.sigma 1 (hatD z)))
                    (Laurent.mul (Laurent.mul x (hatD z)) (A.sigma 1 (hatD y))))
                  (Laurent.add
                    (Laurent.sub
                      (Laurent.mul (Laurent.mul z (hatD y)) (hatD x))
                      (Laurent.mul (Laurent.mul y (hatD z)) (hatD x)))
                    (Laurent.sub
                      (Laurent.mul (Laurent.mul z (hatD y)) (A.sigma 1 (hatD x)))
                      (Laurent.mul (Laurent.mul y (hatD z)) (A.sigma 1 (hatD x)))))) := by
          intro x y z
          simp only [br, tw]
          rw [hhatD_sub, laurent_right_distrib, hhatD_add, hD_T]
          rw [laurent_sub_mul, laurent_left_distrib (Laurent.mul y (hatD z)),
              laurent_left_distrib (Laurent.mul z (hatD y))]
          rw [laurent_mul_sub x, laurent_mul_sub (T x)]
          conv_lhs =>
            arg 1; arg 1
            rw [hhatD_mul1 y (hatD z), hhatD_mul1 z (hatD y)]
          conv_lhs =>
            arg 1; arg 2
            rw [hhatD_mul2 y (hatD z), hhatD_mul2 z (hatD y)]
          rw [laurent_left_distrib x, laurent_left_distrib x,
              laurent_left_distrib (T x), laurent_left_distrib (T x)]
          simp only [← laurent_mul_assoc]
          have hcancelT :
              Laurent.mul (Laurent.mul (T x) (hatD y)) (hatD z) =
                Laurent.mul (Laurent.mul (T x) (hatD z)) (hatD y) := by
            rw [laurent_mul_assoc, laurent_mul_comm (hatD y) (hatD z), ← laurent_mul_assoc]
          refine laurent_ext fun n => ?_
          have hT := congrArg (fun p => Laurent.coeff p n) hcancelT
          simp only [coeff_add, coeff_sub]
          rw [hT]
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
          generalize Laurent.coeff (Laurent.mul (Laurent.mul x y) (hatD (hatD z))) n = u1
          generalize Laurent.coeff (Laurent.mul (Laurent.mul x (hatD y)) (A.sigma 1 (hatD z))) n = u2
          generalize Laurent.coeff (Laurent.mul (Laurent.mul x z) (hatD (hatD y))) n = u3
          generalize Laurent.coeff (Laurent.mul (Laurent.mul x (hatD z)) (A.sigma 1 (hatD y))) n = u4
          generalize Laurent.coeff (Laurent.mul (Laurent.mul (T x) (A.sigma 1 y)) (hatD (hatD z))) n = u5
          generalize Laurent.coeff (Laurent.mul (Laurent.mul (T x) (hatD z)) (hatD y)) n = u6
          generalize Laurent.coeff (Laurent.mul (Laurent.mul (T x) (A.sigma 1 z)) (hatD (hatD y))) n = u7
          generalize Laurent.coeff (Laurent.mul (Laurent.mul y (hatD z)) (hatD x)) n = u8
          generalize Laurent.coeff (Laurent.mul (Laurent.mul y (hatD z)) (A.sigma 1 (hatD x))) n = u9
          generalize Laurent.coeff (Laurent.mul (Laurent.mul z (hatD y)) (hatD x)) n = u10
          generalize Laurent.coeff (Laurent.mul (Laurent.mul z (hatD y)) (A.sigma 1 (hatD x))) n = u11
          have h6 : u6 + (-u7 + (-u6 + (-u8 + (-u9 + (u10 + u11))))) =
              -u7 + (-u8 + (-u9 + (u10 + u11))) := by
            have h6' : u6 + (-u7 + (-u6 + (-u8 + (-u9 + (u10 + u11))))) =
                (u6 + -u6) + (-u7 + (-u8 + (-u9 + (u10 + u11)))) := by ac_rfl
            rw [h6', add_neg_cancel, zero_add]
          rw [h6]
          have h7 :
              u1 + (u2 + (-u3 + (-u4 + (u5 + (-u7 + (-u8 + (-u9 + (u10 + u11)))))))) =
              u1 + (u5 + (-u3 + (-u7 + (u2 + (-u4 + (u10 + (-u8 + (u11 + -u9)))))))) := by ac_rfl
          exact h7
        rw [hexpand a b c, hexpand b c a, hexpand c a b]
        have hxy : ∀ x y : Laurent A.A, Laurent.mul x y = Laurent.mul y x := laurent_mul_comm
        have hTxy : ∀ x y : Laurent A.A,
            Laurent.mul (T x) (A.sigma 1 y) = Laurent.mul (T y) (A.sigma 1 x) := fun x y => by
          simp only [T]
          rw [laurent_mul_assoc, laurent_mul_comm (A.sigma 1 x) (A.sigma 1 y), ← laurent_mul_assoc]
        have hrot : ∀ x y z : Laurent A.A,
            Laurent.mul (Laurent.mul x (hatD y)) (hatD z) =
              Laurent.mul (Laurent.mul x (hatD z)) (hatD y) := fun x y z => by
          rw [laurent_mul_assoc, laurent_mul_comm (hatD y) (hatD z), ← laurent_mul_assoc]
        rw [hxy b a, hxy c b, hxy a c, hTxy b a, hTxy c b, hTxy a c,
            hrot c b a, hrot a c b, hrot b a c]
        refine laurent_ext fun n => ?_
        simp only [coeff_add, coeff_sub, coeff_zero, sub_eq_add_neg, neg_add, add_assoc]
        generalize Laurent.coeff (Laurent.mul (Laurent.mul a b) (hatD (hatD c))) n = p1
        generalize Laurent.coeff (Laurent.mul (Laurent.mul (T a) (A.sigma 1 b)) (hatD (hatD c))) n = p2
        generalize Laurent.coeff (Laurent.mul (Laurent.mul c a) (hatD (hatD b))) n = p3
        generalize Laurent.coeff (Laurent.mul (Laurent.mul (T c) (A.sigma 1 a)) (hatD (hatD b))) n = p4
        generalize Laurent.coeff (Laurent.mul (Laurent.mul a (hatD b)) (A.sigma 1 (hatD c))) n = p5
        generalize Laurent.coeff (Laurent.mul (Laurent.mul a (hatD c)) (A.sigma 1 (hatD b))) n = p6
        generalize Laurent.coeff (Laurent.mul (Laurent.mul c (hatD a)) (hatD b)) n = p7
        generalize Laurent.coeff (Laurent.mul (Laurent.mul b (hatD c)) (hatD a)) n = p8
        generalize Laurent.coeff (Laurent.mul (Laurent.mul c (hatD b)) (A.sigma 1 (hatD a))) n = p9
        generalize Laurent.coeff (Laurent.mul (Laurent.mul b (hatD c)) (A.sigma 1 (hatD a))) n = p10
        generalize Laurent.coeff (Laurent.mul (Laurent.mul b c) (hatD (hatD a))) n = p11
        generalize Laurent.coeff (Laurent.mul (Laurent.mul (T b) (A.sigma 1 c)) (hatD (hatD a))) n = p12
        generalize Laurent.coeff (Laurent.mul (Laurent.mul a (hatD b)) (hatD c)) n = p13
        have h30 :
            ∀ (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : A.A),
            q1 + (q2 + (-q3 + (-q4 + (q5 + (-q6 + (q7 + (-q8 + (q9 + (-q10 +
            (q11 + (q12 + (-q1 + (-q2 + (q10 + (-q14 + (q13 + (-q7 + (q6 + (-q15 +
            (q3 + (q4 + (-q11 + (-q12 + (q15 + (-q9 + (q8 + (-q13 + (q14 + -q5)))))))))))))))))))))))))))) = 0 := by
          intro q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15
          have h :
              q1 + (q2 + (-q3 + (-q4 + (q5 + (-q6 + (q7 + (-q8 + (q9 + (-q10 +
              (q11 + (q12 + (-q1 + (-q2 + (q10 + (-q14 + (q13 + (-q7 + (q6 + (-q15 +
              (q3 + (q4 + (-q11 + (-q12 + (q15 + (-q9 + (q8 + (-q13 + (q14 + -q5)))))))))))))))))))))))))))) =
              (q1 + -q1) + (q2 + -q2) + (q3 + -q3) + (q4 + -q4) + (q5 + -q5) + (q6 + -q6) +
              (q7 + -q7) + (q8 + -q8) + (q9 + -q9) + (q10 + -q10) + (q11 + -q11) + (q12 + -q12) +
              (q13 + -q13) + (q14 + -q14) + (q15 + -q15) := by ac_rfl
          rw [h]
          simp only [add_neg_cancel, zero_add]
        exact h30 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 _ _ }
  refine ⟨HL, rfl, mul_isQDeriv A D hD, fun _ _ => rfl, fun _ => rfl, fun f g => ?_⟩
  change Laurent.ev1 (br f g) = _
  simp only [br, hatD, ev1_sub, ev1_mul, ev1_ext1]

end Part3



/-! ## Section 6: Part 4 — ℤ-twist-graded Gerstenhaber DG-Lie algebra on C^*_eq(A, M_•) -/

namespace Part4


/-! ### 6.1: `signLaurent`, `signRing`, `sumFinLaurent`, `sumFinRing` helpers -/

section SignAndSum

variable {R : Type u} [CommRing R]

theorem signLaurent_congr {a b : Nat} (h : a % 2 = b % 2) (x : Laurent R) :
    signLaurent a x = signLaurent b x := by
  simp only [signLaurent, h]

theorem signLaurent_zero (x : Laurent R) : signLaurent 0 x = x := rfl

theorem signLaurent_one (x : Laurent R) : signLaurent 1 x = Laurent.neg x := rfl

theorem signLaurent_add_exp (a b : Nat) (x : Laurent R) :
    signLaurent (a + b) x = signLaurent a (signLaurent b x) := by
  simp only [signLaurent]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h, laurent_neg_neg]

theorem signLaurent_zero_val (n : Nat) : signLaurent n (Laurent.zero : Laurent R) = Laurent.zero := by
  simp only [signLaurent]; split <;> [rfl; exact laurent_neg_zero]

theorem signLaurent_add (n : Nat) (x y : Laurent R) :
    signLaurent n (Laurent.add x y) = Laurent.add (signLaurent n x) (signLaurent n y) := by
  simp only [signLaurent]; split <;> [rfl; exact laurent_neg_add x y]

theorem signLaurent_neg (n : Nat) (x : Laurent R) :
    signLaurent n (Laurent.neg x) = Laurent.neg (signLaurent n x) := by
  simp only [signLaurent]; split <;> rfl

theorem signLaurent_sub (n : Nat) (x y : Laurent R) :
    signLaurent n (Laurent.sub x y) = Laurent.sub (signLaurent n x) (signLaurent n y) := by
  rw [Laurent.sub, Laurent.sub, signLaurent_add, signLaurent_neg]

theorem signLaurent_mul_right (n : Nat) (x y : Laurent R) :
    signLaurent n (Laurent.mul x y) = Laurent.mul x (signLaurent n y) := by
  simp only [signLaurent]; split <;> [rfl; exact (laurent_mul_neg x y).symm]

theorem signLaurent_mul_left (n : Nat) (x y : Laurent R) :
    signLaurent n (Laurent.mul x y) = Laurent.mul (signLaurent n x) y := by
  simp only [signLaurent]; split <;> [rfl; exact (laurent_neg_mul x y).symm]

theorem signLaurent_ev1 (n : Nat) (x : Laurent R) :
    Laurent.ev1 (signLaurent n x) = signRing n (Laurent.ev1 x) := by
  simp only [signLaurent, signRing]; split <;> [rfl; exact ev1_neg x]

theorem signLaurent_cancel_add (n : Nat) (x : Laurent R) :
    Laurent.add (signLaurent n x) (signLaurent (n + 1) x) = Laurent.zero := by
  rw [signLaurent_add_exp, signLaurent_one, signLaurent_neg, laurent_add_neg_cancel]

theorem sumFinLaurent_congr {n : Nat} {f g : Fin n → Laurent R} (h : ∀ i, f i = g i) :
    sumFinLaurent f = sumFinLaurent g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinLaurent, h 0]
    congr 1
    exact ih (fun i => h i.succ)

theorem sumFinLaurent_zero (n : Nat) :
    sumFinLaurent (fun _ : Fin n => (Laurent.zero : Laurent R)) = Laurent.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFinLaurent, ih, laurent_zero_add]

theorem sumFinLaurent_add {n : Nat} (f g : Fin n → Laurent R) :
    sumFinLaurent (fun i => Laurent.add (f i) (g i)) =
      Laurent.add (sumFinLaurent f) (sumFinLaurent g) := by
  induction n with
  | zero => exact (laurent_add_zero Laurent.zero).symm
  | succ m ih =>
    simp only [sumFinLaurent, ih]
    rw [laurent_add_assoc, ← laurent_add_assoc (g 0), laurent_add_comm (g 0),
      laurent_add_assoc, ← laurent_add_assoc]

theorem sumFinLaurent_neg {n : Nat} (f : Fin n → Laurent R) :
    sumFinLaurent (fun i => Laurent.neg (f i)) = Laurent.neg (sumFinLaurent f) := by
  induction n with
  | zero => exact laurent_neg_zero.symm
  | succ m ih => simp only [sumFinLaurent, ih, laurent_neg_add]

theorem sumFinLaurent_sub {n : Nat} (f g : Fin n → Laurent R) :
    sumFinLaurent (fun i => Laurent.sub (f i) (g i)) =
      Laurent.sub (sumFinLaurent f) (sumFinLaurent g) := by
  simp only [Laurent.sub, sumFinLaurent_add, sumFinLaurent_neg]

theorem sumFinLaurent_sign {n : Nat} (k : Nat) (f : Fin n → Laurent R) :
    sumFinLaurent (fun i => signLaurent k (f i)) = signLaurent k (sumFinLaurent f) := by
  induction n with
  | zero => exact (signLaurent_zero_val k).symm
  | succ m ih => simp only [sumFinLaurent, ih, signLaurent_add]

theorem sumFinLaurent_mul_left {n : Nat} (c : Laurent R) (f : Fin n → Laurent R) :
    sumFinLaurent (fun i => Laurent.mul c (f i)) = Laurent.mul c (sumFinLaurent f) := by
  induction n with
  | zero => exact (laurent_mul_zero c).symm
  | succ m ih => simp only [sumFinLaurent, ih, laurent_left_distrib]

theorem sumFinLaurent_ev1 {n : Nat} (f : Fin n → Laurent R) :
    Laurent.ev1 (sumFinLaurent f) = sumFinRing (fun i => Laurent.ev1 (f i)) := by
  induction n with
  | zero => exact ev1_zero
  | succ m ih => simp only [sumFinLaurent, sumFinRing, ev1_add, ih]

theorem sumFinLaurent_swap {m n : Nat} (f : Fin m → Fin n → Laurent R) :
    sumFinLaurent (fun i => sumFinLaurent (fun j => f i j)) =
      sumFinLaurent (fun j => sumFinLaurent (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinLaurent]
    exact (sumFinLaurent_zero n).symm
  | succ m ih =>
    simp only [sumFinLaurent, ih, ← sumFinLaurent_add]

theorem sumFinLaurent_single {n : Nat} (k : Fin n) (x : Laurent R) :
    sumFinLaurent (fun i : Fin n => if i = k then x else Laurent.zero) = x := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ ?_ k
    · simp only [sumFinLaurent, ↓reduceIte]
      have h0 : sumFinLaurent (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then x else Laurent.zero) =
          Laurent.zero :=
        (sumFinLaurent_congr (fun i => if_neg (Fin.succ_ne_zero i))).trans (sumFinLaurent_zero m)
      rw [h0, laurent_add_zero]
    · intro k'
      simp only [sumFinLaurent, if_neg (Ne.symm (Fin.succ_ne_zero k')), laurent_zero_add]
      refine (sumFinLaurent_congr (fun i => ?_)).trans (ih k')
      simp only [Fin.succ_inj]

theorem sumFinLaurent_single_val {n : Nat} (k : Fin n) (x : Laurent R) :
    sumFinLaurent (fun i : Fin n => if i.val = k.val then x else Laurent.zero) = x := by
  refine (sumFinLaurent_congr (fun i => ?_)).trans (sumFinLaurent_single k x)
  by_cases he : i = k
  · rw [if_pos (congrArg Fin.val he), if_pos he]
  · rw [if_neg (fun hv => he (Fin.ext hv)), if_neg he]

theorem sumFinLaurent_cast {m n : Nat} (h : m = n) (f : Fin n → Laurent R) :
    sumFinLaurent (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) = sumFinLaurent f := by
  subst h; rfl

theorem sumFinLaurent_succ_last {n : Nat} (f : Fin (n + 1) → Laurent R) :
    sumFinLaurent f =
      Laurent.add (sumFinLaurent (fun i : Fin n => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩) := by
  induction n with
  | zero =>
    simp only [sumFinLaurent, laurent_zero_add, laurent_add_zero]
    rfl
  | succ m ih =>
    change Laurent.add (f 0) (sumFinLaurent (fun i : Fin (m + 1) => f i.succ)) =
      Laurent.add (Laurent.add (f 0) (sumFinLaurent (fun i : Fin m => f ⟨i.val + 1, by omega⟩)))
        (f ⟨m + 1, by omega⟩)
    rw [ih (fun i => f i.succ), ← laurent_add_assoc]
    rfl

theorem sumFinLaurent_prefix_eq {m n : Nat} (k : Nat) (hm : k ≤ m) (hn : k ≤ n)
    (g : Nat → Laurent R) :
    sumFinLaurent (fun i : Fin m => if i.val < k then g i.val else Laurent.zero) =
      sumFinLaurent (fun j : Fin n => if j.val < k then g j.val else Laurent.zero) := by
  have haux : ∀ (len : Nat) (hlen : k ≤ len),
      sumFinLaurent (fun i : Fin len => if i.val < k then g i.val else Laurent.zero) =
        sumFinLaurent (fun i : Fin k => g i.val) := by
    intro len
    induction len with
    | zero =>
      intro hlen
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ len ih =>
      intro hlen
      by_cases hlt : k ≤ len
      · rw [sumFinLaurent_succ_last]
        have hnot : ¬ (len < k) := by omega
        rw [if_neg hnot, laurent_add_zero]
        exact ih hlt
      · have heq : k = len + 1 := by omega
        subst heq
        exact sumFinLaurent_congr (fun i => if_pos i.isLt)
  rw [haux m hm, haux n hn]

theorem sumFinLaurent_window_eq {n : Nat} (a len : Nat) (h : a + len ≤ n) (g : Nat → Laurent R) :
    sumFinLaurent (fun i : Fin n => if a ≤ i.val ∧ i.val < a + len then g i.val else Laurent.zero) =
      sumFinLaurent (fun m : Fin len => g (a + m.val)) := by
  induction len with
  | zero =>
    have h0 : ∀ i : Fin n, ¬ (a ≤ i.val ∧ i.val < a + 0) := fun _ => by omega
    exact (sumFinLaurent_congr (fun i => if_neg (h0 i))).trans (sumFinLaurent_zero n)
  | succ len ih =>
    have hsplit : ∀ i : Fin n,
        (if a ≤ i.val ∧ i.val < a + (len + 1) then g i.val else Laurent.zero) =
        Laurent.add
          (if a ≤ i.val ∧ i.val < a + len then g i.val else Laurent.zero)
          (if i.val = a + len then g (a + len) else Laurent.zero) := by
      intro i
      by_cases h1 : a ≤ i.val ∧ i.val < a + len
      · have h2 : a ≤ i.val ∧ i.val < a + (len + 1) := by omega
        have h3 : i.val ≠ a + len := by omega
        rw [if_pos h2, if_pos h1, if_neg h3, laurent_add_zero]
      · by_cases h3 : i.val = a + len
        · have h2 : a ≤ i.val ∧ i.val < a + (len + 1) := by omega
          rw [if_pos h2, if_neg h1, if_pos h3, laurent_zero_add, h3]
        · have h2 : ¬ (a ≤ i.val ∧ i.val < a + (len + 1)) := by omega
          rw [if_neg h2, if_neg h1, if_neg h3, laurent_add_zero]
    rw [sumFinLaurent_congr hsplit, sumFinLaurent_add, ih (by omega),
      sumFinLaurent_single_val ⟨a + len, by omega⟩ (g (a + len)), sumFinLaurent_succ_last]

theorem sumFinLaurent_suffix_eq {p t : Nat} (i : Fin (p + 1)) (g : Nat → Laurent R) :
    sumFinLaurent (fun j : Fin (p + t + 1) => if i.val + t < j.val then g j.val else Laurent.zero) =
      sumFinLaurent (fun j : Fin (p + 1) => if i.val < j.val then g (j.val + t) else Laurent.zero) := by
  have h1 : sumFinLaurent (fun j : Fin (p + t + 1) => if i.val + t < j.val then g j.val else Laurent.zero) =
      sumFinLaurent (fun j : Fin (p + t + 1) =>
        if i.val + t + 1 ≤ j.val ∧ j.val < (i.val + t + 1) + (p - i.val) then g j.val else Laurent.zero) :=
    sumFinLaurent_congr (fun j => by
      by_cases hlt : i.val + t < j.val
      · have hw : i.val + t + 1 ≤ j.val ∧ j.val < (i.val + t + 1) + (p - i.val) := by omega
        rw [if_pos hlt, if_pos hw]
      · have hw : ¬ (i.val + t + 1 ≤ j.val ∧ j.val < (i.val + t + 1) + (p - i.val)) := by omega
        rw [if_neg hlt, if_neg hw])
  have h2 : sumFinLaurent (fun j : Fin (p + 1) => if i.val < j.val then g (j.val + t) else Laurent.zero) =
      sumFinLaurent (fun j : Fin (p + 1) =>
        if i.val + 1 ≤ j.val ∧ j.val < (i.val + 1) + (p - i.val) then g (j.val + t) else Laurent.zero) :=
    sumFinLaurent_congr (fun j => by
      by_cases hlt : i.val < j.val
      · have hw : i.val + 1 ≤ j.val ∧ j.val < (i.val + 1) + (p - i.val) := by omega
        rw [if_pos hlt, if_pos hw]
      · have hw : ¬ (i.val + 1 ≤ j.val ∧ j.val < (i.val + 1) + (p - i.val)) := by omega
        rw [if_neg hlt, if_neg hw])
  rw [h1, h2, sumFinLaurent_window_eq (i.val + t + 1) (p - i.val) (by omega) g,
    sumFinLaurent_window_eq (i.val + 1) (p - i.val) (by omega) (fun m => g (m + t))]
  exact sumFinLaurent_congr (fun m => congrArg g (by omega))

end SignAndSum

/-! ### 6.2: `extMultilinear` linearity, uniqueness, `ev1`, and `𝔾_m`-equivariance -/

section ExtMultilinearProps

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

theorem laurent_linear_eq {R S : Type u} [CommRing R] [CommRing S]
    (F G : Laurent R → Laurent S)
    (hF0 : F Laurent.zero = Laurent.zero) (hG0 : G Laurent.zero = Laurent.zero)
    (hFadd : ∀ x y, F (Laurent.add x y) = Laurent.add (F x) (F y))
    (hGadd : ∀ x y, G (Laurent.add x y) = Laurent.add (G x) (G y))
    (hFq : ∀ e x, F (Laurent.mul (Laurent.qPow e) x) = Laurent.mul (Laurent.qPow e) (F x))
    (hGq : ∀ e x, G (Laurent.mul (Laurent.qPow e) x) = Laurent.mul (Laurent.qPow e) (G x))
    (hconst : ∀ a, F (Laurent.const a) = G (Laurent.const a))
    (x : Laurent R) : F x = G x := by
  refine laurent_induction (P := fun z => F z = G z) ?_ ?_ x
  · rw [hF0, hG0]
  · intro e a y ihy
    rw [hFadd, hGadd, monomial_eq_qPow_mul_const, hFq, hGq, hconst, ihy]

theorem finCons_eta {α : Type u} {n : Nat} (v : Fin (n + 1) → α) :
    finCons (v 0) (fun i => v i.succ) = v := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro _; rfl

theorem updateFin_finCons_zero_eq {α : Type u} {n : Nat} (a z : α) (u : Fin n → α) :
    updateFin (finCons a u) 0 z = finCons z u := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro j'; simp [updateFin, finCons, Fin.succ_ne_zero]

theorem updateFin_finCons_succ_eq {α : Type u} {n : Nat} (a z : α) (u : Fin n → α) (i : Fin n) :
    updateFin (finCons a u) i.succ z = finCons a (updateFin u i z) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [updateFin, finCons, Ne.symm (Fin.succ_ne_zero i)]
  · intro j'; simp [updateFin, finCons]

theorem updateFin_same {α : Type u} {n : Nat} (v : Fin n → α) (i : Fin n) (x : α) :
    updateFin v i x i = x := by
  simp [updateFin]

theorem updateFin_ne {α : Type u} {n : Nat} (v : Fin n → α) {i j : Fin n} (h : j ≠ i) (x : α) :
    updateFin v i x j = v j := by
  simp [updateFin, h]

theorem updateFin_self {α : Type u} {n : Nat} (v : Fin n → α) (i : Fin n) :
    updateFin v i (v i) = v := by
  funext j
  by_cases h : j = i
  · subst h; simp [updateFin]
  · simp [updateFin, h]

theorem updateFin_updateFin_same {α : Type u} {n : Nat} (v : Fin n → α) (i : Fin n) (x y : α) :
    updateFin (updateFin v i x) i y = updateFin v i y := by
  funext j
  by_cases h : j = i
  · subst h; simp [updateFin]
  · simp [updateFin, h]

theorem updateFin_comm {α : Type u} {n : Nat} (v : Fin n → α) {i j : Fin n} (h : i ≠ j) (x y : α) :
    updateFin (updateFin v i x) j y = updateFin (updateFin v j y) i x := by
  funext m
  by_cases hm1 : m = j
  · subst hm1; simp [updateFin, Ne.symm h]
  · by_cases hm2 : m = i
    · subst hm2; simp [updateFin, h]
    · simp [updateFin, hm1, hm2]

theorem ext1_congr {f g : A.A → Laurent A.A}
    {hf : ∀ a b, f (a + b) = Laurent.add (f a) (f b)} {hf0 : f 0 = Laurent.zero}
    {hg : ∀ a b, g (a + b) = Laurent.add (g a) (g b)} {hg0 : g 0 = Laurent.zero}
    (hfg : ∀ a, f a = g a) (x : Laurent A.A) :
    A.ext1 f hf hf0 x = A.ext1 g hg hg0 x := by
  refine laurent_linear_eq (A.ext1 f hf hf0) (A.ext1 g hg hg0)
    (ext1_zero A f hf hf0) (ext1_zero A g hg hg0)
    (ext1_add A f hf hf0) (ext1_add A g hg hg0)
    (ext1_mul_qPow A f hf hf0) (ext1_mul_qPow A g hg hg0)
    (fun a => by rw [ext1_const, ext1_const, hfg a]) x

theorem laurentSmul_mul_qPow (c : k) (e : Int) (x : Laurent A.A) :
    A.laurentSmul c (Laurent.mul (Laurent.qPow e) x) =
      Laurent.mul (Laurent.qPow e) (A.laurentSmul c x) := by
  rw [ZGradedCommAlg.laurentSmul, ZGradedCommAlg.laurentSmul, ← laurent_mul_assoc,
    laurent_mul_comm _ (Laurent.qPow e), laurent_mul_assoc]

theorem ext1_laurentSmul {f : A.A → Laurent A.A}
    (hf : ∀ a b, f (a + b) = Laurent.add (f a) (f b)) (hf0 : f 0 = Laurent.zero)
    (hsmul : ∀ c a, f (A.smul c a) = A.laurentSmul c (f a))
    (c : k) (x : Laurent A.A) :
    A.ext1 f hf hf0 (A.laurentSmul c x) = A.laurentSmul c (A.ext1 f hf hf0 x) := by
  refine laurent_linear_eq
    (fun z => A.ext1 f hf hf0 (A.laurentSmul c z))
    (fun z => A.laurentSmul c (A.ext1 f hf hf0 z))
    (by rw [laurentSmul_zero, ext1_zero])
    (by rw [ext1_zero, laurentSmul_zero])
    (fun y z => by rw [laurentSmul_add, ext1_add])
    (fun y z => by rw [ext1_add, laurentSmul_add])
    (fun e z => by rw [laurentSmul_mul_qPow, ext1_mul_qPow])
    (fun e z => by rw [ext1_mul_qPow, laurentSmul_mul_qPow])
    (fun a => by
      have h1 : A.laurentSmul c (Laurent.const a) = Laurent.const (A.smul c a) := by
        rw [ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]
      rw [h1, ext1_const, ext1_const, hsmul]) x

theorem extMultilinear_congr : {n : Nat} →
    ∀ {f g : (Fin n → A.A) → Laurent A.A}
      {hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b))}
      {hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero}
      {hg : ∀ v i a b, g (updateFin v i (a + b)) = Laurent.add (g (updateFin v i a)) (g (updateFin v i b))}
      {hg0 : ∀ v i, g (updateFin v i 0) = Laurent.zero}
      (_hfg : ∀ v, f v = g v)
      {w₁ w₂ : Fin n → Laurent A.A} (_hw : ∀ i, w₁ i = w₂ i),
      extMultilinear A f hf hf0 w₁ = extMultilinear A g hg hg0 w₂
  | 0, _, _, _, _, _, _, hfg, _, _, _ => hfg Fin.elim0
  | n + 1, _, _, _, _, _, _, hfg, w₁, w₂, hw => by
    dsimp only [extMultilinear, mkExtBundle]
    rw [hw 0]
    refine ext1_congr A (fun a => ?_) (w₂ 0)
    exact extMultilinear_congr (n := n) (fun u => hfg (finCons a u)) (fun i => hw i.succ)

theorem extMultilinear_const : {n : Nat} →
    ∀ (f : (Fin n → A.A) → Laurent A.A)
      (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
      (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
      (v : Fin n → A.A),
      extMultilinear A f hf hf0 (fun i => Laurent.const (v i)) = f v
  | 0, f, _, _, v => congrArg f (funext fun i => Fin.elim0 i)
  | n + 1, f, hf, hf0, v => by
    dsimp only [extMultilinear, mkExtBundle]
    rw [ext1_const]
    have ih : extMultilinear A (fun u => f (finCons (v 0) u))
        (fun u i x y => by
          have h := hf (finCons (v 0) u) i.succ x y
          rw [updateFin_finCons_succ_eq, updateFin_finCons_succ_eq, updateFin_finCons_succ_eq] at h
          exact h)
        (fun u i => by
          have h := hf0 (finCons (v 0) u) i.succ
          rw [updateFin_finCons_succ_eq] at h
          exact h)
        (fun i => Laurent.const (v i.succ)) = f (finCons (v 0) (fun i => v i.succ)) :=
      extMultilinear_const (n := n) (fun u => f (finCons (v 0) u)) _ _ (fun i => v i.succ)
    rw [finCons_eta] at ih
    exact (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl)).trans ih

theorem extMultilinear_add_at : {n : Nat} →
    ∀ (f : (Fin n → A.A) → Laurent A.A)
      (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
      (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
      (w : Fin n → Laurent A.A) (i : Fin n) (x y : Laurent A.A),
      extMultilinear A f hf hf0 (updateFin w i (Laurent.add x y)) =
        Laurent.add (extMultilinear A f hf hf0 (updateFin w i x))
          (extMultilinear A f hf hf0 (updateFin w i y))
  | 0, _, _, _, _, i, _, _ => Fin.elim0 i
  | n + 1, f, hf, hf0, w, i, x, y => by
    refine Fin.cases ?_ ?_ i
    · dsimp only [extMultilinear, mkExtBundle]
      simp only [updateFin_same]
      have htail : ∀ z (j : Fin n), updateFin w 0 z j.succ = w j.succ := fun z j =>
        updateFin_ne w (Fin.succ_ne_zero j) z
      rw [ext1_add]
      exact congrArg₂ Laurent.add
        (ext1_congr A (fun a => extMultilinear_congr A (fun _ => rfl) (fun j => by rw [htail, htail])) x)
        (ext1_congr A (fun a => extMultilinear_congr A (fun _ => rfl) (fun j => by rw [htail, htail])) y)
    · intro i'
      dsimp only [extMultilinear, mkExtBundle]
      have h0 : ∀ z, updateFin w i'.succ z 0 = w 0 := fun z =>
        updateFin_ne w (Ne.symm (Fin.succ_ne_zero i')) z
      rw [h0, h0, h0]
      have htail : ∀ z (j : Fin n), updateFin w i'.succ z j.succ =
          updateFin (fun j : Fin n => w j.succ) i' z j := fun z j => by
        by_cases hj : j = i'
        · subst hj; simp [updateFin]
        · simp [updateFin, hj]
      refine laurent_linear_eq
        (A.ext1 _ _ _)
        (fun z => Laurent.add (A.ext1 _ _ _ z) (A.ext1 _ _ _ z))
        (ext1_zero A _ _ _)
        (by rw [ext1_zero, ext1_zero, laurent_add_zero])
        (ext1_add A _ _ _)
        (fun u v => by
          rw [ext1_add, ext1_add]
          rw [laurent_add_assoc, ← laurent_add_assoc _ (A.ext1 _ _ _ u),
            laurent_add_comm _ (A.ext1 _ _ _ u), laurent_add_assoc, ← laurent_add_assoc])
        (ext1_mul_qPow A _ _ _)
        (fun e u => by rw [ext1_mul_qPow, ext1_mul_qPow, laurent_left_distrib])
        (fun a => by
          rw [ext1_const, ext1_const, ext1_const]
          have h1 := extMultilinear_add_at (n := n) (fun u => f (finCons a u))
            (fun u j b c => by
              have h := hf (finCons a u) j.succ b c
              rw [updateFin_finCons_succ_eq, updateFin_finCons_succ_eq, updateFin_finCons_succ_eq] at h
              exact h)
            (fun u j => by
              have h := hf0 (finCons a u) j.succ
              rw [updateFin_finCons_succ_eq] at h
              exact h)
            (fun j => w j.succ) i' x y
          exact (extMultilinear_congr A (fun _ => rfl) (htail (Laurent.add x y))).trans
            (h1.trans (congrArg₂ Laurent.add
              (extMultilinear_congr A (fun _ => rfl) (fun j => (htail x j).symm))
              (extMultilinear_congr A (fun _ => rfl) (fun j => (htail y j).symm))))) (w 0)

theorem extMultilinear_zero_at : {n : Nat} →
    ∀ (f : (Fin n → A.A) → Laurent A.A)
      (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
      (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
      (w : Fin n → Laurent A.A) (i : Fin n),
      extMultilinear A f hf hf0 (updateFin w i Laurent.zero) = Laurent.zero
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, f, hf, hf0, w, i => by
    refine Fin.cases ?_ ?_ i
    · dsimp only [extMultilinear, mkExtBundle]
      rw [updateFin_same, ext1_zero]
    · intro i'
      dsimp only [extMultilinear, mkExtBundle]
      refine laurent_linear_eq (A.ext1 _ _ _) (fun _ => Laurent.zero)
        (ext1_zero A _ _ _) rfl
        (ext1_add A _ _ _) (fun _ _ => (laurent_add_zero _).symm)
        (ext1_mul_qPow A _ _ _) (fun e _ => (laurent_mul_zero _).symm)
        (fun a => by
          rw [ext1_const]
          have htail : ∀ j : Fin n, updateFin w i'.succ Laurent.zero j.succ =
              updateFin (fun j : Fin n => w j.succ) i' Laurent.zero j := fun j => by
            by_cases hj : j = i'
            · subst hj; simp [updateFin]
            · simp [updateFin, hj]
          exact (extMultilinear_congr A (fun _ => rfl) htail).trans
            (extMultilinear_zero_at (n := n) (fun u => f (finCons a u))
              (fun u j b c => by
                have h := hf (finCons a u) j.succ b c
                rw [updateFin_finCons_succ_eq, updateFin_finCons_succ_eq, updateFin_finCons_succ_eq] at h
                exact h)
              (fun u j => by
                have h := hf0 (finCons a u) j.succ
                rw [updateFin_finCons_succ_eq] at h
                exact h)
              (fun j => w j.succ) i')) _

theorem extMultilinear_neg_at {n : Nat}
    (f : (Fin n → A.A) → Laurent A.A)
    (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
    (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
    (w : Fin n → Laurent A.A) (i : Fin n) (x : Laurent A.A) :
    extMultilinear A f hf hf0 (updateFin w i (Laurent.neg x)) =
      Laurent.neg (extMultilinear A f hf hf0 (updateFin w i x)) := by
  have h := extMultilinear_add_at A f hf hf0 w i x (Laurent.neg x)
  rw [laurent_add_neg_cancel, extMultilinear_zero_at] at h
  have h2 := congrArg (Laurent.add (Laurent.neg (extMultilinear A f hf hf0 (updateFin w i x)))) h.symm
  rw [laurent_add_zero, ← laurent_add_assoc, laurent_neg_add_cancel, laurent_zero_add] at h2
  exact h2

theorem extMultilinear_sign_at {n : Nat}
    (f : (Fin n → A.A) → Laurent A.A)
    (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
    (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
    (w : Fin n → Laurent A.A) (i : Fin n) (m : Nat) (x : Laurent A.A) :
    extMultilinear A f hf hf0 (updateFin w i (signLaurent m x)) =
      signLaurent m (extMultilinear A f hf hf0 (updateFin w i x)) := by
  simp only [signLaurent]; split <;> [rfl; exact extMultilinear_neg_at A f hf hf0 w i x]

theorem extMultilinear_sum_at {n m : Nat}
    (f : (Fin n → A.A) → Laurent A.A)
    (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
    (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
    (w : Fin n → Laurent A.A) (i : Fin n) (g : Fin m → Laurent A.A) :
    extMultilinear A f hf hf0 (updateFin w i (sumFinLaurent g)) =
      sumFinLaurent (fun j => extMultilinear A f hf hf0 (updateFin w i (g j))) := by
  induction m with
  | zero => exact extMultilinear_zero_at A f hf hf0 w i
  | succ m ih =>
    simp only [sumFinLaurent]
    rw [extMultilinear_add_at, ih]

theorem extMultilinear_mul_qPow_at : {n : Nat} →
    ∀ (f : (Fin n → A.A) → Laurent A.A)
      (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
      (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
      (w : Fin n → Laurent A.A) (i : Fin n) (e : Int) (x : Laurent A.A),
      extMultilinear A f hf hf0 (updateFin w i (Laurent.mul (Laurent.qPow e) x)) =
        Laurent.mul (Laurent.qPow e) (extMultilinear A f hf hf0 (updateFin w i x))
  | 0, _, _, _, _, i, _, _ => Fin.elim0 i
  | n + 1, f, hf, hf0, w, i, e, x => by
    refine Fin.cases ?_ ?_ i
    · dsimp only [extMultilinear, mkExtBundle]
      simp only [updateFin_same]
      have htail : ∀ z (j : Fin n), updateFin w 0 z j.succ = w j.succ := fun z j =>
        updateFin_ne w (Fin.succ_ne_zero j) z
      rw [ext1_mul_qPow]
      exact congrArg (Laurent.mul (Laurent.qPow e))
        (ext1_congr A (fun a => extMultilinear_congr A (fun _ => rfl) (fun j => by rw [htail, htail])) x)
    · intro i'
      dsimp only [extMultilinear, mkExtBundle]
      have h0 : ∀ z, updateFin w i'.succ z 0 = w 0 := fun z =>
        updateFin_ne w (Ne.symm (Fin.succ_ne_zero i')) z
      rw [h0, h0]
      have htail : ∀ z (j : Fin n), updateFin w i'.succ z j.succ =
          updateFin (fun j : Fin n => w j.succ) i' z j := fun z j => by
        by_cases hj : j = i'
        · subst hj; simp [updateFin]
        · simp [updateFin, hj]
      refine laurent_linear_eq
        (A.ext1 _ _ _)
        (fun z => Laurent.mul (Laurent.qPow e) (A.ext1 _ _ _ z))
        (ext1_zero A _ _ _)
        (by rw [ext1_zero, laurent_mul_zero])
        (ext1_add A _ _ _)
        (fun u v => by rw [ext1_add, laurent_left_distrib])
        (ext1_mul_qPow A _ _ _)
        (fun e' u => by
          rw [ext1_mul_qPow, ← laurent_mul_assoc, laurent_mul_comm (Laurent.qPow e) (Laurent.qPow e'),
            laurent_mul_assoc])
        (fun a => by
          rw [ext1_const, ext1_const]
          have h1 := extMultilinear_mul_qPow_at (n := n) (fun u => f (finCons a u))
            (fun u j b c => by
              have h := hf (finCons a u) j.succ b c
              rw [updateFin_finCons_succ_eq, updateFin_finCons_succ_eq, updateFin_finCons_succ_eq] at h
              exact h)
            (fun u j => by
              have h := hf0 (finCons a u) j.succ
              rw [updateFin_finCons_succ_eq] at h
              exact h)
            (fun j => w j.succ) i' e x
          exact (extMultilinear_congr A (fun _ => rfl) (htail (Laurent.mul (Laurent.qPow e) x))).trans
            (h1.trans (congrArg (Laurent.mul (Laurent.qPow e))
              (extMultilinear_congr A (fun _ => rfl) (fun j => (htail x j).symm))))) (w 0)

theorem extMultilinear_unique : {n : Nat} →
    ∀ (F G : (Fin n → Laurent A.A) → Laurent A.A)
      (_hF0 : ∀ w i, F (updateFin w i Laurent.zero) = Laurent.zero)
      (_hG0 : ∀ w i, G (updateFin w i Laurent.zero) = Laurent.zero)
      (_hFadd : ∀ w i x y, F (updateFin w i (Laurent.add x y)) = Laurent.add (F (updateFin w i x)) (F (updateFin w i y)))
      (_hGadd : ∀ w i x y, G (updateFin w i (Laurent.add x y)) = Laurent.add (G (updateFin w i x)) (G (updateFin w i y)))
      (_hFq : ∀ w i e x, F (updateFin w i (Laurent.mul (Laurent.qPow e) x)) = Laurent.mul (Laurent.qPow e) (F (updateFin w i x)))
      (_hGq : ∀ w i e x, G (updateFin w i (Laurent.mul (Laurent.qPow e) x)) = Laurent.mul (Laurent.qPow e) (G (updateFin w i x)))
      (_hconst : ∀ v : Fin n → A.A, F (fun i => Laurent.const (v i)) = G (fun i => Laurent.const (v i)))
      (w : Fin n → Laurent A.A),
      F w = G w
  | 0, F, G, _, _, _, _, _, _, hconst, w => by
    have hw : w = fun i => Laurent.const (Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [hw]
    exact hconst Fin.elim0
  | n + 1, F, G, hF0, hG0, hFadd, hGadd, hFq, hGq, hconst, w => by
    have hstep : ∀ x : Laurent A.A, F (finCons x (fun i => w i.succ)) = G (finCons x (fun i => w i.succ)) := by
      intro x
      refine laurent_linear_eq
        (fun z => F (finCons z (fun i => w i.succ)))
        (fun z => G (finCons z (fun i => w i.succ)))
        (by
          have h := hF0 (finCons Laurent.zero (fun i => w i.succ)) 0
          rw [updateFin_finCons_zero_eq] at h; exact h)
        (by
          have h := hG0 (finCons Laurent.zero (fun i => w i.succ)) 0
          rw [updateFin_finCons_zero_eq] at h; exact h)
        (fun y z => by
          have h := hFadd (finCons y (fun i => w i.succ)) 0 y z
          rw [updateFin_finCons_zero_eq, updateFin_finCons_zero_eq, updateFin_finCons_zero_eq] at h
          exact h)
        (fun y z => by
          have h := hGadd (finCons y (fun i => w i.succ)) 0 y z
          rw [updateFin_finCons_zero_eq, updateFin_finCons_zero_eq, updateFin_finCons_zero_eq] at h
          exact h)
        (fun e z => by
          have h := hFq (finCons z (fun i => w i.succ)) 0 e z
          rw [updateFin_finCons_zero_eq, updateFin_finCons_zero_eq] at h; exact h)
        (fun e z => by
          have h := hGq (finCons z (fun i => w i.succ)) 0 e z
          rw [updateFin_finCons_zero_eq, updateFin_finCons_zero_eq] at h; exact h)
        (fun a => by
          exact extMultilinear_unique (n := n)
            (fun u => F (finCons (Laurent.const a) u))
            (fun u => G (finCons (Laurent.const a) u))
            (fun u i => by rw [← updateFin_finCons_succ_eq]; exact hF0 (finCons (Laurent.const a) u) i.succ)
            (fun u i => by rw [← updateFin_finCons_succ_eq]; exact hG0 (finCons (Laurent.const a) u) i.succ)
            (fun u i y z => by
              simp only [← updateFin_finCons_succ_eq]
              exact hFadd (finCons (Laurent.const a) u) i.succ y z)
            (fun u i y z => by
              simp only [← updateFin_finCons_succ_eq]
              exact hGadd (finCons (Laurent.const a) u) i.succ y z)
            (fun u i e z => by
              simp only [← updateFin_finCons_succ_eq]
              exact hFq (finCons (Laurent.const a) u) i.succ e z)
            (fun u i e z => by
              simp only [← updateFin_finCons_succ_eq]
              exact hGq (finCons (Laurent.const a) u) i.succ e z)
            (fun v => by
              have hc : finCons (Laurent.const a) (fun i => Laurent.const (v i)) =
                  fun j => Laurent.const (finCons a v j) :=
                funext fun j => Fin.cases rfl (fun _ => rfl) j
              rw [hc]
              exact hconst (finCons a v))
            (fun i => w i.succ)) x
    have hw := hstep (w 0)
    rw [finCons_eta] at hw
    exact hw

theorem extMultilinear_ev1 : {n : Nat} →
    ∀ (f : (Fin n → A.A) → Laurent A.A)
      (hf : ∀ v i a b, f (updateFin v i (a + b)) = Laurent.add (f (updateFin v i a)) (f (updateFin v i b)))
      (hf0 : ∀ v i, f (updateFin v i 0) = Laurent.zero)
      (w : Fin n → Laurent A.A),
      Laurent.ev1 (extMultilinear A f hf hf0 w) = Laurent.ev1 (f (fun i => Laurent.ev1 (w i)))
  | 0, f, _, _, _ => congrArg (fun u => Laurent.ev1 (f u)) (funext fun i => Fin.elim0 i)
  | n + 1, f, hf, hf0, w => by
    dsimp only [extMultilinear, mkExtBundle]
    rw [ev1_ext1]
    have ih := extMultilinear_ev1 (n := n) (fun u => f (finCons (Laurent.ev1 (w 0)) u))
      (fun u i x y => by
        have h := hf (finCons (Laurent.ev1 (w 0)) u) i.succ x y
        rw [updateFin_finCons_succ_eq, updateFin_finCons_succ_eq, updateFin_finCons_succ_eq] at h
        exact h)
      (fun u i => by
        have h := hf0 (finCons (Laurent.ev1 (w 0)) u) i.succ
        rw [updateFin_finCons_succ_eq] at h
        exact h)
      (fun i => w i.succ)
    refine (congrArg Laurent.ev1 (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl))).trans (ih.trans ?_)
    congr 2
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

theorem cochain_map_zero {p : Nat} (f : HochCochain A p) (v : Fin (p + 1) → A.A) (i : Fin (p + 1)) :
    f.fn (updateFin v i 0) = Laurent.zero := by
  have h := f.map_add v i 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun x => Laurent.add x (Laurent.neg (f.fn (updateFin v i 0)))) h
  rw [laurent_add_neg_cancel, laurent_add_assoc, laurent_add_neg_cancel, laurent_add_zero] at h2
  exact h2.symm

def extCochain {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A) : Laurent A.A :=
  extMultilinear A f.fn f.map_add (cochain_map_zero A f) w

theorem extCochain_const {p : Nat} (f : HochCochain A p) (v : Fin (p + 1) → A.A) :
    extCochain A f (fun i => Laurent.const (v i)) = f.fn v :=
  extMultilinear_const A f.fn f.map_add (cochain_map_zero A f) v

theorem extCochain_add_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (x y : Laurent A.A) :
    extCochain A f (updateFin w i (Laurent.add x y)) =
      Laurent.add (extCochain A f (updateFin w i x)) (extCochain A f (updateFin w i y)) :=
  extMultilinear_add_at A f.fn f.map_add (cochain_map_zero A f) w i x y

theorem extCochain_zero_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) :
    extCochain A f (updateFin w i Laurent.zero) = Laurent.zero :=
  extMultilinear_zero_at A f.fn f.map_add (cochain_map_zero A f) w i

theorem extCochain_neg_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (x : Laurent A.A) :
    extCochain A f (updateFin w i (Laurent.neg x)) =
      Laurent.neg (extCochain A f (updateFin w i x)) :=
  extMultilinear_neg_at A f.fn f.map_add (cochain_map_zero A f) w i x

theorem extCochain_sign_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (m : Nat) (x : Laurent A.A) :
    extCochain A f (updateFin w i (signLaurent m x)) =
      signLaurent m (extCochain A f (updateFin w i x)) :=
  extMultilinear_sign_at A f.fn f.map_add (cochain_map_zero A f) w i m x

theorem extCochain_sum_at {p m : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (g : Fin m → Laurent A.A) :
    extCochain A f (updateFin w i (sumFinLaurent g)) =
      sumFinLaurent (fun j => extCochain A f (updateFin w i (g j))) :=
  extMultilinear_sum_at A f.fn f.map_add (cochain_map_zero A f) w i g

theorem extCochain_mul_qPow_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (e : Int) (x : Laurent A.A) :
    extCochain A f (updateFin w i (Laurent.mul (Laurent.qPow e) x)) =
      Laurent.mul (Laurent.qPow e) (extCochain A f (updateFin w i x)) :=
  extMultilinear_mul_qPow_at A f.fn f.map_add (cochain_map_zero A f) w i e x

theorem extCochain_smul_at {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A)
    (i : Fin (p + 1)) (c : k) (x : Laurent A.A) :
    extCochain A f (updateFin w i (A.laurentSmul c x)) =
      A.laurentSmul c (extCochain A f (updateFin w i x)) := by
  have h : ∀ u : Fin (p + 1) → Laurent A.A,
      extCochain A f (updateFin u i (A.laurentSmul c (u i))) = A.laurentSmul c (extCochain A f u) := by
    intro u
    refine extMultilinear_unique A
      (fun z => extCochain A f (updateFin z i (A.laurentSmul c (z i))))
      (fun z => A.laurentSmul c (extCochain A f z))
      (fun z j => by
        by_cases hj : j = i
        · subst hj
          rw [updateFin_same, laurentSmul_zero, updateFin_updateFin_same, extCochain_zero_at]
        · rw [updateFin_ne z (Ne.symm hj), updateFin_comm z hj, extCochain_zero_at])
      (fun z j => by rw [extCochain_zero_at, laurentSmul_zero])
      (fun z j a b => by
        by_cases hj : j = i
        · subst hj
          simp only [updateFin_same, updateFin_updateFin_same, laurentSmul_add, extCochain_add_at]
        · simp only [updateFin_ne z (Ne.symm hj)]
          rw [updateFin_comm z hj, updateFin_comm z hj, updateFin_comm z hj, extCochain_add_at])
      (fun z j a b => by rw [extCochain_add_at, laurentSmul_add])
      (fun z j e a => by
        by_cases hj : j = i
        · subst hj
          simp only [updateFin_same, updateFin_updateFin_same, laurentSmul_mul_qPow, extCochain_mul_qPow_at]
        · simp only [updateFin_ne z (Ne.symm hj)]
          rw [updateFin_comm z hj, updateFin_comm z hj, extCochain_mul_qPow_at])
      (fun z j e a => by rw [extCochain_mul_qPow_at, laurentSmul_mul_qPow])
      (fun v => by
        have hsm : A.laurentSmul c (Laurent.const (v i)) = Laurent.const (A.smul c (v i)) := by
          rw [ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]
        have hu : updateFin (fun j => Laurent.const (v j)) i (Laurent.const (A.smul c (v i))) =
            fun j => Laurent.const (updateFin v i (A.smul c (v i)) j) := by
          funext j; by_cases hj : j = i <;> simp [updateFin, hj]
        rw [hsm, hu, extCochain_const, extCochain_const, f.map_smul, updateFin_self]) u
  have h1 := h (updateFin w i x)
  rw [updateFin_same, updateFin_updateFin_same] at h1
  exact h1

theorem extCochain_ev1 {p : Nat} (f : HochCochain A p) (w : Fin (p + 1) → Laurent A.A) :
    Laurent.ev1 (extCochain A f w) = Laurent.ev1 (f.fn (fun i => Laurent.ev1 (w i))) :=
  extMultilinear_ev1 A f.fn f.map_add (cochain_map_zero A f) w

theorem sigma_one_extCochain {p : Nat} (f : HochCochain A p) (hf : IsGmEquiv A f)
    (w : Fin (p + 1) → Laurent A.A) :
    A.sigma 1 (extCochain A f w) = extCochain A f (fun i => A.sigma 1 (w i)) := by
  refine extMultilinear_unique A
    (fun z => A.sigma 1 (extCochain A f z))
    (fun z => extCochain A f (fun i => A.sigma 1 (z i)))
    (fun z i => by rw [extCochain_zero_at, sigma_zero])
    (fun z i => by
      have hu : (fun j => A.sigma 1 (updateFin z i Laurent.zero j)) =
          updateFin (fun j => A.sigma 1 (z j)) i Laurent.zero := by
        funext j; by_cases hj : j = i <;> simp [updateFin, hj, sigma_zero]
      rw [hu, extCochain_zero_at])
    (fun z i x y => by rw [extCochain_add_at, sigma_add])
    (fun z i x y => by
      have hu : ∀ a, (fun j => A.sigma 1 (updateFin z i a j)) =
          updateFin (fun j => A.sigma 1 (z j)) i (A.sigma 1 a) := fun a =>
        funext fun j => by by_cases hj : j = i <;> simp [updateFin, hj]
      rw [hu, hu, hu, sigma_add, extCochain_add_at])
    (fun z i e x => by rw [extCochain_mul_qPow_at, sigma_mul_qPow])
    (fun z i e x => by
      have hu : ∀ a, (fun j => A.sigma 1 (updateFin z i a j)) =
          updateFin (fun j => A.sigma 1 (z j)) i (A.sigma 1 a) := fun a =>
        funext fun j => by by_cases hj : j = i <;> simp [updateFin, hj]
      rw [hu, hu, sigma_mul_qPow, extCochain_mul_qPow_at])
    (fun v => by
      rw [extCochain_const, hf v]
      exact extMultilinear_congr A (fun _ => rfl) (fun i => (sigma_const A 1 (v i)).symm)) w

theorem sigma_neg_one_extCochain {p : Nat} (f : HochCochain A p) (hf : IsGmEquiv A f)
    (w : Fin (p + 1) → Laurent A.A) :
    A.sigma (-1) (extCochain A f w) = extCochain A f (fun i => A.sigma (-1) (w i)) := by
  have h1 := sigma_one_extCochain A f hf (fun i => A.sigma (-1) (w i))
  have hcomp : (fun i => A.sigma 1 (A.sigma (-1) (w i))) = w := by
    funext i
    rw [sigma_comp, show (1 : Int) + -1 = 0 by omega, sigma_zero_r]
  rw [hcomp] at h1
  have h2 := congrArg (A.sigma (-1)) h1
  rw [sigma_comp, show (-1 : Int) + 1 = 0 by omega, sigma_zero_r] at h2
  exact h2.symm

theorem sigma_extCochain {p : Nat} (f : HochCochain A p) (hf : IsGmEquiv A f)
    (r : Int) (w : Fin (p + 1) → Laurent A.A) :
    A.sigma r (extCochain A f w) = extCochain A f (fun i => A.sigma r (w i)) := by
  have hnat : ∀ (m : Nat) (u : Fin (p + 1) → Laurent A.A),
      A.sigma (m : Int) (extCochain A f u) = extCochain A f (fun i => A.sigma (m : Int) (u i)) := by
    intro m
    induction m with
    | zero =>
      intro u
      change A.sigma 0 (extCochain A f u) = extCochain A f (fun i => A.sigma 0 (u i))
      rw [sigma_zero_r]
      exact congrArg (extCochain A f) (funext fun i => (sigma_zero_r A (u i)).symm)
    | succ m ih =>
      intro u
      have hadd : ((m + 1 : Nat) : Int) = 1 + (m : Int) := by omega
      rw [hadd, ← sigma_comp, ih, sigma_one_extCochain A f hf]
      exact congrArg (extCochain A f) (funext fun i => sigma_comp A 1 (m : Int) (u i))
  have hneg : ∀ (m : Nat) (u : Fin (p + 1) → Laurent A.A),
      A.sigma (-(m : Int)) (extCochain A f u) = extCochain A f (fun i => A.sigma (-(m : Int)) (u i)) := by
    intro m
    induction m with
    | zero =>
      intro u
      have h0 : -((0 : Nat) : Int) = 0 := rfl
      rw [h0, sigma_zero_r]
      exact congrArg (extCochain A f) (funext fun i => (sigma_zero_r A (u i)).symm)
    | succ m ih =>
      intro u
      have hadd : -((m + 1 : Nat) : Int) = (-1) + (-(m : Int)) := by omega
      rw [hadd, ← sigma_comp, ih, sigma_neg_one_extCochain A f hf]
      exact congrArg (extCochain A f) (funext fun i => sigma_comp A (-1) (-(m : Int)) (u i))
  cases r with
  | ofNat m => exact hnat m w
  | negSucc m =>
    have hns : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
    rw [hns]
    exact hneg (m + 1) w

/-! ### 6.3: Twisted `∘_i` insertion (`qCompAt`) and non-symmetric operad axioms -/

/-- The `q`-twisted `∘_i` insertion of `g ∈ C^{t+1}_eq(A, M_s)` into slot `i` of
`f ∈ C^{p+1}_eq(A, M_r)`. -/
def qCompAtFn {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) : Laurent A.A :=
  extCochain A f.cochain fun j =>
    if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
    else if heq : j.val = i.val then g.cochain.fn fun m => v ⟨i.val + m.val, by omega⟩
    else A.sigma0 s (v ⟨j.val + t, by omega⟩)

private theorem qCompAt_update_slot {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) (idx : Fin (p + t + 1)) (z : A.A) :
    qCompAtFn A f g i (updateFin v idx z) =
      if h1 : idx.val < i.val then
        extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
          if _hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
          else if heq : j.val = i.val then g.cochain.fn fun m => v ⟨i.val + m.val, by omega⟩
          else A.sigma0 s (v ⟨j.val + t, by omega⟩)) ⟨idx.val, by omega⟩ (Laurent.const z))
      else if h2 : idx.val ≤ i.val + t then
        extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
          if _hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
          else if heq : j.val = i.val then g.cochain.fn fun m => v ⟨i.val + m.val, by omega⟩
          else A.sigma0 s (v ⟨j.val + t, by omega⟩)) i
          (g.cochain.fn (updateFin (fun m : Fin (t + 1) => v ⟨i.val + m.val, by omega⟩)
            ⟨idx.val - i.val, by omega⟩ z)))
      else
        extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
          if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
          else if heq : j.val = i.val then g.cochain.fn fun m => v ⟨i.val + m.val, by omega⟩
          else A.sigma0 s (v ⟨j.val + t, by omega⟩)) ⟨idx.val - t, by omega⟩ (A.sigma0 s z)) := by
  dsimp only [qCompAtFn]
  by_cases h1 : idx.val < i.val
  · simp only [h1, ↓reduceDIte]
    congr 1; funext j
    by_cases hj : j = ⟨idx.val, by omega⟩
    · subst hj; simp only [h1, ↓reduceDIte, updateFin_same]
    · rw [updateFin_ne _ hj]
      have hjv : j.val ≠ idx.val := fun h => hj (Fin.ext h)
      by_cases a : j.val < i.val
      · simp only [a, ↓reduceDIte]; congr 1
        exact updateFin_ne v (fun h => hjv (congrArg Fin.val h)) z
      · by_cases b : j.val = i.val
        · rw [dif_neg a, dif_pos b, dif_neg a, dif_pos b]; congr 1; funext m
          exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
        · simp only [a, b, ↓reduceDIte]; congr 1
          exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
  · by_cases h2 : idx.val ≤ i.val + t
    · simp only [h1, h2, ↓reduceDIte]
      congr 1; funext j
      by_cases hj : j = i
      · rw [hj]; simp only [lt_irrefl, ↓reduceDIte, updateFin_same]
        congr 1; funext m
        by_cases hm : m = ⟨idx.val - i.val, by omega⟩
        · subst hm
          have hidx_lt := idx.isLt
          have hidx : (⟨i.val + (idx.val - i.val), by omega⟩ : Fin (p + t + 1)) = idx := Fin.ext (by dsimp; omega)
          rw [hidx, updateFin_same, updateFin_same]
        · have hne : (⟨i.val + m.val, by omega⟩ : Fin (p + t + 1)) ≠ idx := fun h =>
            hm (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
          rw [updateFin_ne _ hne, updateFin_ne _ hm]
      · rw [updateFin_ne _ hj]
        have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases a : j.val < i.val
        · simp only [a, ↓reduceDIte]; congr 1
          exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
        · simp only [a, hjv, ↓reduceDIte]; congr 1
          exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
    · simp only [h1, h2, ↓reduceDIte]
      congr 1; funext j
      by_cases hj : j = ⟨idx.val - t, by omega⟩
      · subst hj
        have ha : ¬ (idx.val - t < i.val) := by omega
        have hb : ¬ (idx.val - t = i.val) := by omega
        simp only [ha, hb, ↓reduceDIte, updateFin_same]
        have hidx_lt := idx.isLt
        have hidx : (⟨idx.val - t + t, by omega⟩ : Fin (p + t + 1)) = idx := Fin.ext (by dsimp; omega)
        rw [hidx, updateFin_same]
      · rw [updateFin_ne _ hj]
        have hjv : j.val ≠ idx.val - t := fun h => hj (Fin.ext h)
        by_cases a : j.val < i.val
        · simp only [a, ↓reduceDIte]; congr 1
          exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
        · by_cases b : j.val = i.val
          · rw [dif_neg a, dif_pos b, dif_neg a, dif_pos b]; congr 1; funext m
            have hm := m.isLt
            exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z
          · simp only [a, b, ↓reduceDIte]; congr 1
            exact updateFin_ne v (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) z

def qCompAtCochain {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) : HochCochain A (p + t) where
  fn := qCompAtFn A f g i
  map_add v idx a b := by
    rw [qCompAt_update_slot, qCompAt_update_slot, qCompAt_update_slot]
    by_cases h1 : idx.val < i.val
    · simp only [h1, ↓reduceDIte, const_add, extCochain_add_at]
    · by_cases h2 : idx.val ≤ i.val + t
      · simp only [h1, h2, ↓reduceDIte, g.cochain.map_add, extCochain_add_at]
      · simp only [h1, h2, ↓reduceDIte, sigma0_add_a, extCochain_add_at]
  map_smul v idx c a := by
    rw [qCompAt_update_slot, qCompAt_update_slot]
    by_cases h1 : idx.val < i.val
    · have hsm : Laurent.const (A.smul c a) = A.laurentSmul c (Laurent.const a) := by
        rw [ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]
      simp only [h1, ↓reduceDIte, hsm, extCochain_smul_at]
    · by_cases h2 : idx.val ≤ i.val + t
      · simp only [h1, h2, ↓reduceDIte, g.cochain.map_smul, extCochain_smul_at]
      · simp only [h1, h2, ↓reduceDIte, sigma0_smul, extCochain_smul_at]

theorem qCompAt_ext {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (w : Fin (p + t + 1) → Laurent A.A) :
    extCochain A (qCompAtCochain A f g i) w =
      extCochain A f.cochain fun j =>
        if hlt : j.val < i.val then w ⟨j.val, by omega⟩
        else if heq : j.val = i.val then extCochain A g.cochain fun m => w ⟨i.val + m.val, by omega⟩
        else A.sigma s (w ⟨j.val + t, by omega⟩) := by
  let G : (Fin (p + t + 1) → Laurent A.A) → Laurent A.A := fun z =>
    extCochain A f.cochain fun j =>
      if hlt : j.val < i.val then z ⟨j.val, by omega⟩
      else if heq : j.val = i.val then extCochain A g.cochain fun m => z ⟨i.val + m.val, by omega⟩
      else A.sigma s (z ⟨j.val + t, by omega⟩)
  have hGslot : ∀ (z : Fin (p + t + 1) → Laurent A.A) (idx : Fin (p + t + 1)) (x : Laurent A.A),
      G (updateFin z idx x) =
        if h1 : idx.val < i.val then
          extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
            if hlt : j.val < i.val then z ⟨j.val, by omega⟩
            else if heq : j.val = i.val then extCochain A g.cochain fun m => z ⟨i.val + m.val, by omega⟩
            else A.sigma s (z ⟨j.val + t, by omega⟩)) ⟨idx.val, by omega⟩ x)
        else if h2 : idx.val ≤ i.val + t then
          extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
            if hlt : j.val < i.val then z ⟨j.val, by omega⟩
            else if heq : j.val = i.val then extCochain A g.cochain fun m => z ⟨i.val + m.val, by omega⟩
            else A.sigma s (z ⟨j.val + t, by omega⟩)) i
            (extCochain A g.cochain (updateFin (fun m : Fin (t + 1) => z ⟨i.val + m.val, by omega⟩)
              ⟨idx.val - i.val, by omega⟩ x)))
        else
          extCochain A f.cochain (updateFin (fun j : Fin (p + 1) =>
            if hlt : j.val < i.val then z ⟨j.val, by omega⟩
            else if heq : j.val = i.val then extCochain A g.cochain fun m => z ⟨i.val + m.val, by omega⟩
            else A.sigma s (z ⟨j.val + t, by omega⟩)) ⟨idx.val - t, by omega⟩ (A.sigma s x)) := by
    intro z idx x
    dsimp only [G]
    by_cases h1 : idx.val < i.val
    · simp only [h1, ↓reduceDIte]
      congr 1; funext j
      by_cases hj : j = ⟨idx.val, by omega⟩
      · subst hj; simp only [h1, ↓reduceDIte, updateFin_same]
      · rw [updateFin_ne _ hj]
        have hjv : j.val ≠ idx.val := fun h => hj (Fin.ext h)
        by_cases a : j.val < i.val
        · simp only [a, ↓reduceDIte]
          exact updateFin_ne z (fun h => hjv (congrArg Fin.val h)) x
        · by_cases b : j.val = i.val
          · rw [dif_neg a, dif_pos b, dif_neg a, dif_pos b]; congr 1; funext m
            exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
          · simp only [a, b, ↓reduceDIte]; congr 1
            exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
    · by_cases h2 : idx.val ≤ i.val + t
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; funext j
        by_cases hj : j = i
        · rw [hj]; simp only [lt_irrefl, ↓reduceDIte, updateFin_same]
          congr 1; funext m
          by_cases hm : m = ⟨idx.val - i.val, by omega⟩
          · subst hm
            have hidx_lt := idx.isLt
            have hidx : (⟨i.val + (idx.val - i.val), by omega⟩ : Fin (p + t + 1)) = idx := Fin.ext (by dsimp; omega)
            rw [hidx, updateFin_same, updateFin_same]
          · have hne : (⟨i.val + m.val, by omega⟩ : Fin (p + t + 1)) ≠ idx := fun h =>
              hm (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
            rw [updateFin_ne _ hne, updateFin_ne _ hm]
        · rw [updateFin_ne _ hj]
          have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
          by_cases a : j.val < i.val
          · simp only [a, ↓reduceDIte]
            exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
          · simp only [a, hjv, ↓reduceDIte]; congr 1
            exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; funext j
        by_cases hj : j = ⟨idx.val - t, by omega⟩
        · subst hj
          have ha : ¬ (idx.val - t < i.val) := by omega
          have hb : ¬ (idx.val - t = i.val) := by omega
          simp only [ha, hb, ↓reduceDIte, updateFin_same]
          have hidx_lt := idx.isLt
          have hidx : (⟨idx.val - t + t, by omega⟩ : Fin (p + t + 1)) = idx := Fin.ext (by dsimp; omega)
          rw [hidx, updateFin_same]
        · rw [updateFin_ne _ hj]
          have hjv : j.val ≠ idx.val - t := fun h => hj (Fin.ext h)
          by_cases a : j.val < i.val
          · simp only [a, ↓reduceDIte]
            exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
          · by_cases b : j.val = i.val
            · rw [dif_neg a, dif_pos b, dif_neg a, dif_pos b]; congr 1; funext m
              have hm := m.isLt
              exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
            · simp only [a, b, ↓reduceDIte]; congr 1
              exact updateFin_ne z (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega) x
  refine extMultilinear_unique A (extCochain A (qCompAtCochain A f g i)) G
    (extCochain_zero_at A _)
    (fun z idx => by
      rw [hGslot]
      by_cases h1 : idx.val < i.val
      · simp only [h1, ↓reduceDIte, extCochain_zero_at]
      · by_cases h2 : idx.val ≤ i.val + t
        · simp only [h1, h2, ↓reduceDIte, extCochain_zero_at]
        · simp only [h1, h2, ↓reduceDIte, sigma_zero, extCochain_zero_at])
    (extCochain_add_at A _)
    (fun z idx x y => by
      rw [hGslot, hGslot, hGslot]
      by_cases h1 : idx.val < i.val
      · simp only [h1, ↓reduceDIte, extCochain_add_at]
      · by_cases h2 : idx.val ≤ i.val + t
        · simp only [h1, h2, ↓reduceDIte, extCochain_add_at]
        · simp only [h1, h2, ↓reduceDIte, sigma_add, extCochain_add_at])
    (extCochain_mul_qPow_at A _)
    (fun z idx e x => by
      rw [hGslot, hGslot]
      by_cases h1 : idx.val < i.val
      · simp only [h1, ↓reduceDIte, extCochain_mul_qPow_at]
      · by_cases h2 : idx.val ≤ i.val + t
        · simp only [h1, h2, ↓reduceDIte, extCochain_mul_qPow_at]
        · simp only [h1, h2, ↓reduceDIte, sigma_mul_qPow, extCochain_mul_qPow_at])
    (fun v => by
      rw [extCochain_const]
      dsimp only [G, qCompAtCochain, qCompAtFn]
      congr 1; funext j
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
      · by_cases h2 : j.val = i.val
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]; exact (extCochain_const A g.cochain _).symm
        · simp only [h1, h2, ↓reduceDIte]; exact (sigma_const A s _).symm) w

def qCompAt {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) : EquivHochCochain A (r + s) (p + t) where
  cochain := qCompAtCochain A f g i
  equiv v := by
    have hmain : A.sigma 1 (qCompAtFn A f g i v) =
        extCochain A (qCompAtCochain A f g i) (fun m => A.sigma0 1 (v m)) := by
      rw [qCompAt_ext]
      dsimp only [qCompAtFn]
      rw [sigma_one_extCochain A f.cochain f.equiv]
      congr 1; funext j
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]; exact sigma_const A 1 _
      · by_cases h2 : j.val = i.val
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          rw [g.equiv (fun m => v ⟨i.val + m.val, by omega⟩)]
          exact extMultilinear_congr A (fun _ => rfl) (fun _ => rfl)
        · simp only [h1, h2, ↓reduceDIte]
          rw [← sigma_const A s, sigma_comp, add_comm 1 s, ← sigma_comp, sigma_const A 1]
    exact hmain.trans (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl))

/-- Parallel non-symmetric operad axiom (`i < j`):
`(f ∘_i g) ∘_{j + t} h = (f ∘_j h) ∘_i g`. -/
theorem qCompAt_parallel {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (i j : Fin (p + 1)) (hij : i.val < j.val) (v : Fin (p + t + u + 1) → A.A) :
    (qCompAt A (qCompAt A f g i) h ⟨j.val + t, by omega⟩).cochain.fn v =
      (qCompAt A (qCompAt A f h j) g ⟨i.val, by omega⟩).cochain.fn (fun m => v ⟨m.val, by omega⟩) := by
  change qCompAtFn A (qCompAt A f g i) h ⟨j.val + t, by omega⟩ v =
    qCompAtFn A (qCompAt A f h j) g ⟨i.val, by omega⟩ (fun m => v ⟨m.val, by omega⟩)
  dsimp only [qCompAtFn, qCompAt]
  rw [qCompAt_ext, qCompAt_ext]
  congr 1; funext k
  by_cases hk1 : k.val < i.val
  · have hk1' : k.val < j.val := by omega
    have hk2' : k.val < j.val + t := by omega
    simp only [hk1, hk1', hk2', ↓reduceDIte]
  · by_cases hk2 : k.val = i.val
    · have hk2' : k.val < j.val := by omega
      rw [dif_neg hk1, dif_pos hk2, dif_pos hk2', dif_neg hk1, dif_pos hk2]
      have harg : (fun m : Fin (t + 1) =>
          if hlt : i.val + m.val < j.val + t then Laurent.const (v ⟨i.val + m.val, by omega⟩)
          else if heq : i.val + m.val = j.val + t then h.cochain.fn fun l => v ⟨j.val + t + l.val, by omega⟩
          else A.sigma0 w (v ⟨i.val + m.val + u, by omega⟩)) =
          fun m => Laurent.const (v ⟨i.val + m.val, by omega⟩) := by
        funext m
        have hm := m.isLt
        have hlt : i.val + m.val < j.val + t := by omega
        simp only [hlt, ↓reduceDIte]
      rw [harg, extCochain_const]
    · by_cases hk3 : k.val < j.val
      · have hkt : k.val + t < j.val + t := by omega
        rw [dif_neg hk1, dif_neg hk2, dif_pos hkt, dif_pos hk3, dif_neg hk1, dif_neg hk2, sigma_const]
      · by_cases hk4 : k.val = j.val
        · have hkt1 : ¬ (k.val + t < j.val + t) := by omega
          have hkt2 : k.val + t = j.val + t := by omega
          rw [dif_neg hk1, dif_neg hk2, dif_neg hkt1, dif_pos hkt2, dif_neg hk3, dif_pos hk4]
          have harg : (fun l : Fin (u + 1) =>
              if hlt : j.val + l.val < i.val then Laurent.const (v ⟨j.val + l.val, by omega⟩)
              else if heq : j.val + l.val = i.val then g.cochain.fn fun m => v ⟨i.val + m.val, by omega⟩
              else A.sigma0 s (v ⟨j.val + l.val + t, by omega⟩)) =
              fun l => A.sigma s (Laurent.const (v ⟨j.val + t + l.val, by omega⟩)) := by
            funext l
            have hl1 : ¬ (j.val + l.val < i.val) := by omega
            have hl2 : ¬ (j.val + l.val = i.val) := by omega
            have hlt_v : j.val + t + l.val < p + t + u + 1 := by
              have := j.isLt; have := l.isLt; omega
            rw [dif_neg hl1, dif_neg hl2, sigma_const]
            congr 1; congr 1; exact Fin.ext (by dsimp; omega)
          rw [harg, ← sigma_extCochain A h.cochain h.equiv s, extCochain_const]
        · have hkt1 : ¬ (k.val + t < j.val + t) := by omega
          have hkt2 : ¬ (k.val + t = j.val + t) := by omega
          have hku1 : ¬ (k.val + u < i.val) := by omega
          have hku2 : ¬ (k.val + u = i.val) := by omega
          have hk_lt := k.isLt
          rw [dif_neg hk1, dif_neg hk2, dif_neg hkt1, dif_neg hkt2, dif_neg hk3, dif_neg hk4,
            dif_neg hku1, dif_neg hku2]
          rw [← sigma_const A w, ← sigma_const A s, sigma_comp, sigma_comp, add_comm s w]
          congr 1; congr 1; congr 1; exact Fin.ext (by dsimp; omega)

/-- Sequential non-symmetric operad axiom:
`(f ∘_i g) ∘_{i + m} h = f ∘_i (g ∘_m h)`. -/
theorem qCompAt_sequential {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (i : Fin (p + 1)) (m : Fin (t + 1)) (v : Fin (p + t + u + 1) → A.A) :
    (qCompAt A (qCompAt A f g i) h ⟨i.val + m.val, by omega⟩).cochain.fn v =
      (qCompAt A f (qCompAt A g h m) i).cochain.fn (fun l => v ⟨l.val, by omega⟩) := by
  change qCompAtFn A (qCompAt A f g i) h ⟨i.val + m.val, by omega⟩ v =
    qCompAtFn A f (qCompAt A g h m) i (fun l => v ⟨l.val, by omega⟩)
  dsimp only [qCompAtFn, qCompAt]
  rw [qCompAt_ext]
  congr 1; funext k
  by_cases hk1 : k.val < i.val
  · have hkm : k.val < i.val + m.val := by omega
    simp only [hk1, hkm, ↓reduceDIte]
  · by_cases hk2 : k.val = i.val
    · rw [dif_neg hk1, dif_pos hk2, dif_neg hk1, dif_pos hk2]
      dsimp only [qCompAtCochain, qCompAtFn]
      congr 1; funext l
      by_cases hl1 : l.val < m.val
      · have h1 : i.val + l.val < i.val + m.val := by omega
        rw [dif_pos h1, dif_pos hl1]
      · by_cases hl2 : l.val = m.val
        · have h1 : ¬ (i.val + l.val < i.val + m.val) := by omega
          have h2 : i.val + l.val = i.val + m.val := by omega
          rw [dif_neg h1, dif_pos h2, dif_neg hl1, dif_pos hl2]
          congr 1; funext a; congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ (i.val + l.val < i.val + m.val) := by omega
          have h2 : ¬ (i.val + l.val = i.val + m.val) := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg hl1, dif_neg hl2]
          congr 1; congr 1; exact Fin.ext (by dsimp; omega)
    · have hm := m.isLt
      have hk_lt := k.isLt
      have h1 : ¬ (k.val + t < i.val + m.val) := by omega
      have h2 : ¬ (k.val + t = i.val + m.val) := by omega
      rw [dif_neg hk1, dif_neg hk2, dif_neg h1, dif_neg h2, dif_neg hk1, dif_neg hk2]
      rw [← sigma_const A w, sigma_comp, sigma_const]
      congr 1; congr 1; exact Fin.ext (by dsimp; omega)

end ExtMultilinearProps


/-! ### 6.4: Linear combinators on `EquivHochCochain`, `qCircle`, `qBr`, and `qAssoc` -/

section GerstenhaberAlgebra

variable {k : Type u} [CommRing k] (A : ZGradedCommAlg k)

def equivAdd {r : Int} {p : Nat} (f g : EquivHochCochain A r p) : EquivHochCochain A r p where
  cochain :=
    { fn := fun v => Laurent.add (f.cochain.fn v) (g.cochain.fn v)
      map_add := fun v i a b => by
        rw [f.cochain.map_add, g.cochain.map_add]
        rw [laurent_add_assoc, ← laurent_add_assoc (f.cochain.fn (updateFin v i b)),
          laurent_add_comm (f.cochain.fn (updateFin v i b)), laurent_add_assoc, ← laurent_add_assoc]
      map_smul := fun v i c a => by
        rw [f.cochain.map_smul, g.cochain.map_smul, laurentSmul_add] }
  equiv v := by
    have hext : ∀ w, extMultilinear A (fun u => Laurent.add (f.cochain.fn u) (g.cochain.fn u))
        (fun u i a b => by
          rw [f.cochain.map_add, g.cochain.map_add]
          rw [laurent_add_assoc, ← laurent_add_assoc (f.cochain.fn (updateFin u i b)),
            laurent_add_comm (f.cochain.fn (updateFin u i b)), laurent_add_assoc, ← laurent_add_assoc])
        (fun u i => by rw [cochain_map_zero A f.cochain, cochain_map_zero A g.cochain, laurent_add_zero]) w =
        Laurent.add (extCochain A f.cochain w) (extCochain A g.cochain w) := fun w =>
      (mkExtBundle A (p + 1)).ext_add _ _ _ _ _ _ _ _ _ (fun _ => rfl) w
    have hf' : A.sigma 1 (f.cochain.fn v) = extCochain A f.cochain (fun i => A.sigma0 1 (v i)) :=
      (f.equiv v).trans (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl))
    have hg' : A.sigma 1 (g.cochain.fn v) = extCochain A g.cochain (fun i => A.sigma0 1 (v i)) :=
      (g.equiv v).trans (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl))
    rw [sigma_add, hf', hg', ← hext (fun i => A.sigma0 1 (v i))]

def equivZero (r : Int) (p : Nat) : EquivHochCochain A r p where
  cochain :=
    { fn := fun _ => Laurent.zero
      map_add := fun _ _ _ _ => (laurent_add_zero Laurent.zero).symm
      map_smul := fun _ _ c _ => (laurentSmul_zero A c).symm }
  equiv v := by
    rw [sigma_zero]
    exact ((mkExtBundle A (p + 1)).ext_zero _ _ _ (fun _ => rfl) _).symm

def equivNeg {r : Int} {p : Nat} (f : EquivHochCochain A r p) : EquivHochCochain A r p where
  cochain :=
    { fn := fun v => Laurent.neg (f.cochain.fn v)
      map_add := fun v i a b => by rw [f.cochain.map_add, laurent_neg_add]
      map_smul := fun v i c a => by
        rw [f.cochain.map_smul, ZGradedCommAlg.laurentSmul, ZGradedCommAlg.laurentSmul, laurent_mul_neg] }
  equiv v := by
    have hneg_ext : ∀ w, extMultilinear A (fun u => Laurent.neg (f.cochain.fn u))
        (fun u i a b => by rw [f.cochain.map_add, laurent_neg_add])
        (fun u i => by rw [cochain_map_zero A f.cochain, laurent_neg_zero]) w =
        Laurent.neg (extCochain A f.cochain w) := fun w => by
      refine extMultilinear_unique A _ (fun z => Laurent.neg (extCochain A f.cochain z))
        (extMultilinear_zero_at A _ _ _)
        (fun z i => by rw [extCochain_zero_at, laurent_neg_zero])
        (extMultilinear_add_at A _ _ _)
        (fun z i x y => by rw [extCochain_add_at, laurent_neg_add])
        (extMultilinear_mul_qPow_at A _ _ _)
        (fun z i e x => by rw [extCochain_mul_qPow_at, laurent_mul_neg])
        (fun u => by rw [extMultilinear_const, extCochain_const]) w
    have hf' : A.sigma 1 (f.cochain.fn v) = extCochain A f.cochain (fun i => A.sigma0 1 (v i)) :=
      (f.equiv v).trans (extMultilinear_congr A (fun _ => rfl) (fun _ => rfl))
    rw [sigma_neg, hf', ← hneg_ext (fun i => A.sigma0 1 (v i))]

def equivSub {r : Int} {p : Nat} (f g : EquivHochCochain A r p) : EquivHochCochain A r p :=
  equivAdd A f (equivNeg A g)

def equivSign {r : Int} {p : Nat} (n : Nat) (f : EquivHochCochain A r p) : EquivHochCochain A r p :=
  if n % 2 = 0 then f else equivNeg A f

theorem equivSign_fn {r : Int} {p : Nat} (n : Nat) (f : EquivHochCochain A r p) (v : Fin (p + 1) → A.A) :
    (equivSign A n f).cochain.fn v = signLaurent n (f.cochain.fn v) := by
  simp only [equivSign, signLaurent]
  split <;> rfl

def equivSumFin {r : Int} {p : Nat} : {n : Nat} → (Fin n → EquivHochCochain A r p) → EquivHochCochain A r p
  | 0, _ => equivZero A r p
  | _ + 1, F => equivAdd A (F 0) (equivSumFin fun i => F i.succ)

theorem equivSumFin_fn {r : Int} {p : Nat} : {n : Nat} →
    ∀ (F : Fin n → EquivHochCochain A r p) (v : Fin (p + 1) → A.A),
      (equivSumFin A F).cochain.fn v = sumFinLaurent (fun i => (F i).cochain.fn v)
  | 0, _, _ => rfl
  | _ + 1, F, v => by
    change Laurent.add ((F 0).cochain.fn v) ((equivSumFin A (fun i => F i.succ)).cochain.fn v) = _
    rw [equivSumFin_fn (fun i => F i.succ) v]
    rfl

def equivCast {r r' : Int} {p p' : Nat} (hr : r = r') (hp : p = p')
    (f : EquivHochCochain A r p) : EquivHochCochain A r' p' := by
  subst hr; subst hp; exact f

theorem equivCast_fn {r r' : Int} {p p' : Nat} (hr : r = r') (hp : p = p')
    (f : EquivHochCochain A r p) (v : Fin (p' + 1) → A.A) :
    (equivCast A hr hp f).cochain.fn v = f.cochain.fn (fun i => v ⟨i.val, by omega⟩) := by
  subst hr; subst hp; rfl

/-- `q`-deformed Gerstenhaber circle product `f ∘_q g = ∑_{i=0}^p (-1)^{i·t} (f ∘_i g)`. -/
def qCircle {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) :
    EquivHochCochain A (r + s) (p + t) :=
  equivSumFin A fun i : Fin (p + 1) => equivSign A (i.val * t) (qCompAt A f g i)

theorem qCircle_fn {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (v : Fin (p + t + 1) → A.A) :
    (qCircle A f g).cochain.fn v =
      sumFinLaurent (fun i : Fin (p + 1) => signLaurent (i.val * t) ((qCompAt A f g i).cochain.fn v)) := by
  rw [qCircle, equivSumFin_fn]
  exact sumFinLaurent_congr (fun i => equivSign_fn A (i.val * t) (qCompAt A f g i) v)

/-- `q`-deformed Gerstenhaber bracket `[f, g]_q = f ∘_q g - (-1)^{p·t} (g ∘_q f)`. -/
def qBr {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) :
    EquivHochCochain A (r + s) (p + t) :=
  equivSub A (qCircle A f g)
    (equivSign A (p * t) (equivCast A (add_comm s r) (Nat.add_comm t p) (qCircle A g f)))

theorem qBr_fn {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (v : Fin (p + t + 1) → A.A) :
    (qBr A f g).cochain.fn v =
      Laurent.sub ((qCircle A f g).cochain.fn v)
        (signLaurent (p * t) ((qCircle A g f).cochain.fn (fun i => v ⟨i.val, by omega⟩))) := by
  change Laurent.add ((qCircle A f g).cochain.fn v) (Laurent.neg _) = _
  rw [equivSign_fn, equivCast_fn]
  rfl

/-! ### 6.5: Linearity of `qCompAt` and Pre-Lie associator symmetry -/

theorem extCochain_equivAdd {r : Int} {p : Nat}
    (f g : EquivHochCochain A r p) (w : Fin (p + 1) → Laurent A.A) :
    extCochain A (equivAdd A f g).cochain w =
      Laurent.add (extCochain A f.cochain w) (extCochain A g.cochain w) :=
  (mkExtBundle A (p + 1)).ext_add _ _ _ _ _ _ _ _ _ (fun _ => rfl) w

theorem extCochain_equivZero (r : Int) (p : Nat) (w : Fin (p + 1) → Laurent A.A) :
    extCochain A (equivZero A r p).cochain w = Laurent.zero :=
  (mkExtBundle A (p + 1)).ext_zero _ _ _ (fun _ => rfl) w

theorem extCochain_equivNeg {r : Int} {p : Nat}
    (f : EquivHochCochain A r p) (w : Fin (p + 1) → Laurent A.A) :
    extCochain A (equivNeg A f).cochain w = Laurent.neg (extCochain A f.cochain w) := by
  refine extMultilinear_unique A (extCochain A (equivNeg A f).cochain)
    (fun z => Laurent.neg (extCochain A f.cochain z))
    (extCochain_zero_at A _)
    (fun z i => by rw [extCochain_zero_at, laurent_neg_zero])
    (extCochain_add_at A _)
    (fun z i x y => by rw [extCochain_add_at, laurent_neg_add])
    (extCochain_mul_qPow_at A _)
    (fun z i e x => by rw [extCochain_mul_qPow_at, laurent_mul_neg])
    (fun v => by rw [extCochain_const, extCochain_const]; rfl) w

theorem extCochain_equivSign {r : Int} {p : Nat}
    (n : Nat) (f : EquivHochCochain A r p) (w : Fin (p + 1) → Laurent A.A) :
    extCochain A (equivSign A n f).cochain w = signLaurent n (extCochain A f.cochain w) := by
  simp only [equivSign, signLaurent]
  split <;> [rfl; exact extCochain_equivNeg A f w]

theorem extCochain_equivSumFin {r : Int} {p : Nat} : {n : Nat} →
    ∀ (F : Fin n → EquivHochCochain A r p) (w : Fin (p + 1) → Laurent A.A),
      extCochain A (equivSumFin A F).cochain w =
        sumFinLaurent (fun i => extCochain A (F i).cochain w)
  | 0, _, w => extCochain_equivZero A r p w
  | _ + 1, F, w => by
    change extCochain A (equivAdd A (F 0) (equivSumFin A (fun i => F i.succ))).cochain w = _
    rw [extCochain_equivAdd, extCochain_equivSumFin]
    rfl

theorem qCompAt_sumFin_left {r s : Int} {p t n : Nat}
    (F : Fin n → EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) :
    (qCompAt A (equivSumFin A F) g i).cochain.fn v =
      sumFinLaurent (fun m => (qCompAt A (F m) g i).cochain.fn v) := by
  dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
  exact extCochain_equivSumFin A F _

theorem qCompAt_sign_left {r s : Int} {p t : Nat} (m : Nat)
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) :
    (qCompAt A (equivSign A m f) g i).cochain.fn v =
      signLaurent m ((qCompAt A f g i).cochain.fn v) := by
  dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
  exact extCochain_equivSign A m f _

theorem qCompAt_sumFin_right {r s : Int} {p t n : Nat}
    (f : EquivHochCochain A r p) (G : Fin n → EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) :
    (qCompAt A f (equivSumFin A G) i).cochain.fn v =
      sumFinLaurent (fun m => (qCompAt A f (G m) i).cochain.fn v) := by
  change qCompAtFn A f (equivSumFin A G) i v = _
  dsimp only [qCompAtFn]
  have harg : ∀ x : Laurent A.A,
      updateFin (fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then x
        else A.sigma0 s (v ⟨j.val + t, by omega⟩)) i x =
      fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then x
        else A.sigma0 s (v ⟨j.val + t, by omega⟩) := fun x =>
    funext fun j => by
      by_cases hj : j = i
      · rw [hj]; simp [updateFin_same]
      · rw [updateFin_ne _ hj]
  have hlhs : (fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then (equivSumFin A G).cochain.fn fun l => v ⟨i.val + l.val, by omega⟩
        else A.sigma0 s (v ⟨j.val + t, by omega⟩)) =
      updateFin (fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then Laurent.zero
        else A.sigma0 s (v ⟨j.val + t, by omega⟩)) i
        (sumFinLaurent fun m => (G m).cochain.fn fun l => v ⟨i.val + l.val, by omega⟩) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same, equivSumFin_fn]
    · rw [updateFin_ne _ hj]
      have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, hjv, ↓reduceDIte]
  rw [hlhs, extCochain_sum_at]
  refine sumFinLaurent_congr (fun m => ?_)
  dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same]
  · rw [updateFin_ne _ hj]
    have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
    by_cases h1 : j.val < i.val
    · simp only [h1, ↓reduceDIte]
    · simp only [h1, hjv, ↓reduceDIte]

theorem qCompAt_sign_right {r s : Int} {p t : Nat} (m : Nat)
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) :
    (qCompAt A f (equivSign A m g) i).cochain.fn v =
      signLaurent m ((qCompAt A f g i).cochain.fn v) := by
  change qCompAtFn A f (equivSign A m g) i v = signLaurent m (qCompAtFn A f g i v)
  dsimp only [qCompAtFn]
  have hlhs : (fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then (equivSign A m g).cochain.fn fun l => v ⟨i.val + l.val, by omega⟩
        else A.sigma0 s (v ⟨j.val + t, by omega⟩)) =
      updateFin (fun j : Fin (p + 1) =>
        if hlt : j.val < i.val then Laurent.const (v ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then g.cochain.fn fun l => v ⟨i.val + l.val, by omega⟩
        else A.sigma0 s (v ⟨j.val + t, by omega⟩)) i
        (signLaurent m (g.cochain.fn fun l => v ⟨i.val + l.val, by omega⟩)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same, equivSign_fn]
    · rw [updateFin_ne _ hj]
      have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, hjv, ↓reduceDIte]
  rw [hlhs, extCochain_sign_at]
  congr 2; funext j
  by_cases hj : j = i
  · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same]
  · rw [updateFin_ne _ hj]

/-- Associator of `qCircle`: `A(f, g, h) = (f ∘_q g) ∘_q h - f ∘_q (g ∘_q h)`. -/
def qAssoc {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (v : Fin (p + t + u + 1) → A.A) : Laurent A.A :=
  Laurent.sub
    ((qCircle A (qCircle A f g) h).cochain.fn v)
    ((qCircle A f (qCircle A g h)).cochain.fn (fun l => v ⟨l.val, by omega⟩))

/-- Explicit off-diagonal double-sum formula for `qAssoc A f g h v`. -/
theorem qAssoc_formula {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (v : Fin (p + t + u + 1) → A.A) :
    qAssoc A f g h v =
      Laurent.add
        (sumFinLaurent fun i : Fin (p + 1) =>
          sumFinLaurent fun j : Fin (p + 1) =>
            if _hij : j.val < i.val then
              signLaurent (i.val * t + j.val * u)
                ((qCompAt A (qCompAt A f h j) g ⟨i.val + u, by omega⟩).cochain.fn
                  (fun l => v ⟨l.val, by omega⟩))
            else Laurent.zero)
        (sumFinLaurent fun i : Fin (p + 1) =>
          sumFinLaurent fun j : Fin (p + 1) =>
            if _hij : i.val < j.val then
              signLaurent (i.val * t + (j.val + t) * u)
                ((qCompAt A (qCompAt A f g i) h ⟨j.val + t, by omega⟩).cochain.fn v)
            else Laurent.zero) := by
  dsimp only [qAssoc]
  -- Expand LHS: (f ∘ g) ∘ h = ∑_i ∑_j (-1)^{i*t + j*u} ((f ∘_i g) ∘_j h)
  have hlhs : (qCircle A (qCircle A f g) h).cochain.fn v =
      sumFinLaurent fun i : Fin (p + 1) =>
        sumFinLaurent fun j : Fin (p + t + 1) =>
          signLaurent (i.val * t + j.val * u) ((qCompAt A (qCompAt A f g i) h j).cochain.fn v) := by
    rw [qCircle_fn, qCircle]
    trans (sumFinLaurent fun j : Fin (p + t + 1) =>
      sumFinLaurent fun i : Fin (p + 1) =>
        signLaurent (i.val * t + j.val * u) ((qCompAt A (qCompAt A f g i) h j).cochain.fn v))
    · refine sumFinLaurent_congr (fun j => ?_)
      rw [qCompAt_sumFin_left, ← sumFinLaurent_sign]
      refine sumFinLaurent_congr (fun i => ?_)
      rw [qCompAt_sign_left, ← signLaurent_add_exp]
      exact signLaurent_congr (by omega) _
    · exact sumFinLaurent_swap _
  -- Expand RHS: f ∘ (g ∘ h) = ∑_i ∑_m (-1)^{i*(t+u) + m*u} (f ∘_i (g ∘_m h))
  have hrhs : (qCircle A f (qCircle A g h)).cochain.fn (fun l => v ⟨l.val, by omega⟩) =
      sumFinLaurent fun i : Fin (p + 1) =>
        sumFinLaurent fun m : Fin (t + 1) =>
          signLaurent (i.val * t + (i.val + m.val) * u)
            ((qCompAt A (qCompAt A f g i) h ⟨i.val + m.val, by omega⟩).cochain.fn v) := by
    rw [qCircle_fn, qCircle]
    refine sumFinLaurent_congr (fun i => ?_)
    rw [qCompAt_sumFin_right, ← sumFinLaurent_sign]
    refine sumFinLaurent_congr (fun m => ?_)
    rw [qCompAt_sign_right, ← signLaurent_add_exp, qCompAt_sequential]
    refine signLaurent_congr ?_ _
    have hmul : i.val * (t + u) + m.val * u = i.val * t + (i.val + m.val) * u := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    rw [hmul]
  -- Split inner sum over j : Fin (p + t + 1) into three intervals: j < i, i ≤ j < i + t + 1, i + t < j
  have hsplit : ∀ i : Fin (p + 1),
      (sumFinLaurent fun j : Fin (p + t + 1) =>
        signLaurent (i.val * t + j.val * u) ((qCompAt A (qCompAt A f g i) h j).cochain.fn v)) =
      Laurent.add
        (Laurent.add
          (sumFinLaurent fun j : Fin (p + 1) =>
            if _hij : j.val < i.val then
              signLaurent (i.val * t + j.val * u)
                ((qCompAt A (qCompAt A f h j) g ⟨i.val + u, by omega⟩).cochain.fn
                  (fun l => v ⟨l.val, by omega⟩))
            else Laurent.zero)
          (sumFinLaurent fun j : Fin (p + 1) =>
            if _hij : i.val < j.val then
              signLaurent (i.val * t + (j.val + t) * u)
                ((qCompAt A (qCompAt A f g i) h ⟨j.val + t, by omega⟩).cochain.fn v)
            else Laurent.zero))
        (sumFinLaurent fun m : Fin (t + 1) =>
          signLaurent (i.val * t + (i.val + m.val) * u)
            ((qCompAt A (qCompAt A f g i) h ⟨i.val + m.val, by omega⟩).cochain.fn v)) := by
    intro i
    let term : Nat → Laurent A.A := fun jv =>
      if hjv : jv < p + t + 1 then
        signLaurent (i.val * t + jv * u) ((qCompAt A (qCompAt A f g i) h ⟨jv, hjv⟩).cochain.fn v)
      else Laurent.zero
    have hpt : ∀ j : Fin (p + t + 1),
        signLaurent (i.val * t + j.val * u) ((qCompAt A (qCompAt A f g i) h j).cochain.fn v) =
        Laurent.add
          (Laurent.add
            (if j.val < i.val then term j.val else Laurent.zero)
            (if i.val + t < j.val then term j.val else Laurent.zero))
          (if i.val ≤ j.val ∧ j.val < i.val + (t + 1) then term j.val else Laurent.zero) := by
      intro j
      have htj : term j.val =
          signLaurent (i.val * t + j.val * u) ((qCompAt A (qCompAt A f g i) h j).cochain.fn v) := by
        simp [term, j.isLt]
      by_cases h1 : j.val < i.val
      · have h2 : ¬ (i.val + t < j.val) := by omega
        have h3 : ¬ (i.val ≤ j.val ∧ j.val < i.val + (t + 1)) := by omega
        rw [if_pos h1, if_neg h2, if_neg h3, laurent_add_zero, laurent_add_zero, htj]
      · by_cases h2 : i.val + t < j.val
        · have h3 : ¬ (i.val ≤ j.val ∧ j.val < i.val + (t + 1)) := by omega
          rw [if_neg h1, if_pos h2, if_neg h3, laurent_zero_add, laurent_add_zero, htj]
        · have h3 : i.val ≤ j.val ∧ j.val < i.val + (t + 1) := by omega
          rw [if_neg h1, if_neg h2, if_pos h3, laurent_add_zero, laurent_zero_add, htj]
    rw [sumFinLaurent_congr hpt, sumFinLaurent_add, sumFinLaurent_add]
    congr 1
    · congr 1
      · rw [sumFinLaurent_prefix_eq (n := p + 1) i.val (by omega) (by omega) term]
        refine sumFinLaurent_congr (fun j => ?_)
        by_cases hij : j.val < i.val
        · simp only [hij, ↓reduceIte, ↓reduceDIte, term, show j.val < p + t + 1 by omega]
          congr 1
          have hpar := qCompAt_parallel A f h g j i hij (fun l => v ⟨l.val, by omega⟩)
          exact hpar.symm
        · simp [hij]
      · rw [sumFinLaurent_suffix_eq i term]
        refine sumFinLaurent_congr (fun j => ?_)
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte, ↓reduceDIte, term, show j.val + t < p + t + 1 by omega]
        · simp [hij]
    · rw [sumFinLaurent_window_eq i.val (t + 1) (by omega) term]
      refine sumFinLaurent_congr (fun m => ?_)
      simp only [term, show i.val + m.val < p + t + 1 by omega, ↓reduceDIte]
  rw [hlhs, hrhs, sumFinLaurent_congr hsplit, sumFinLaurent_add, sumFinLaurent_add]
  rw [Laurent.sub, laurent_add_assoc, laurent_add_neg_cancel, laurent_add_zero]

/-- Pre-Lie associator graded symmetry: `A(f, g, h) = (-1)^{t·u} A(f, h, g)`. -/
theorem qAssoc_symm {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (v : Fin (p + t + u + 1) → A.A) :
    qAssoc A f g h v =
      signLaurent (t * u) (qAssoc A f h g (fun l => v ⟨l.val, by omega⟩)) := by
  rw [qAssoc_formula, qAssoc_formula, signLaurent_add, laurent_add_comm]
  congr 1
  · rw [← sumFinLaurent_sign, sumFinLaurent_swap]
    refine sumFinLaurent_congr (fun i => ?_)
    rw [← sumFinLaurent_sign]
    refine sumFinLaurent_congr (fun j => ?_)
    by_cases hij : j.val < i.val
    · simp only [hij, ↓reduceDIte]
      rw [← signLaurent_add_exp]
      refine signLaurent_congr ?_ _
      have h1 : j.val * t + (i.val + t) * u = t * u + (i.val * u + j.val * t) := by
        rw [Nat.add_mul]; omega
      rw [h1]
    · simp only [hij, ↓reduceDIte, signLaurent_zero_val]
  · rw [← sumFinLaurent_sign, sumFinLaurent_swap]
    refine sumFinLaurent_congr (fun i => ?_)
    rw [← sumFinLaurent_sign]
    refine sumFinLaurent_congr (fun j => ?_)
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceDIte]
      rw [← signLaurent_add_exp]
      refine signLaurent_congr ?_ _
      have h1 : t * u + (i.val * u + (j.val + u) * t) = j.val * t + i.val * u + (t * u + t * u) := by
        rw [Nat.add_mul, Nat.mul_comm u t]; omega
      rw [h1]; omega
    · simp only [hij, ↓reduceDIte, signLaurent_zero_val]

/-! ### 6.6: Graded skew-symmetry and graded Jacobi for `qBr` -/

theorem qBr_skew {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (v : Fin (p + t + 1) → A.A) :
    (qBr A g f).cochain.fn (fun i => v ⟨i.val, by omega⟩) =
      Laurent.neg (signLaurent (p * t) ((qBr A f g).cochain.fn v)) := by
  rw [qBr_fn, qBr_fn, signLaurent_sub, ← signLaurent_add_exp]
  have heven : (p * t + p * t) % 2 = 0 % 2 := by omega
  rw [signLaurent_congr heven (x := (qCircle A g f).cochain.fn (fun i => v ⟨i.val, by omega⟩)),
    signLaurent_zero, Laurent.sub, Laurent.sub,
    laurent_neg_add, laurent_neg_neg, laurent_add_comm, Nat.mul_comm t p]

private theorem qCircle_sub_left {r1 r2 : Int} {d1 d2 : Nat}
    (p1 p2 : EquivHochCochain A r1 d1) (q1 : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2 + 1) → A.A) :
    (qCircle A (equivSub A p1 p2) q1).cochain.fn uu =
      Laurent.sub ((qCircle A p1 q1).cochain.fn uu) ((qCircle A p2 q1).cochain.fn uu) := by
  rw [qCircle_fn, qCircle_fn, qCircle_fn, ← sumFinLaurent_sub]
  refine sumFinLaurent_congr (fun i => ?_)
  rw [← signLaurent_sub]; congr 1
  dsimp only [qCompAt, qCompAtCochain, qCompAtFn, equivSub]
  rw [extCochain_equivAdd, extCochain_equivNeg]; rfl

private theorem qCircle_sub_right {r1 r2 : Int} {d1 d2 : Nat}
    (p1 : EquivHochCochain A r1 d1) (q1 q2 : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2 + 1) → A.A) :
    (qCircle A p1 (equivSub A q1 q2)).cochain.fn uu =
      Laurent.sub ((qCircle A p1 q1).cochain.fn uu) ((qCircle A p1 q2).cochain.fn uu) := by
  rw [qCircle_fn, qCircle_fn, qCircle_fn, ← sumFinLaurent_sub]
  refine sumFinLaurent_congr (fun i => ?_)
  rw [← signLaurent_sub]; congr 1
  dsimp only [qCompAt, qCompAtCochain, qCompAtFn, equivSub]
  let base : Fin (d1 + 1) → Laurent A.A := fun j =>
    if hlt : j.val < i.val then Laurent.const (uu ⟨j.val, by omega⟩)
    else if heq : j.val = i.val then Laurent.zero
    else A.sigma0 r2 (uu ⟨j.val + d2, by omega⟩)
  have harg : ∀ (q0 : EquivHochCochain A r2 d2),
      (fun j : Fin (d1 + 1) =>
        if hlt : j.val < i.val then Laurent.const (uu ⟨j.val, by omega⟩)
        else if heq : j.val = i.val then q0.cochain.fn fun l => uu ⟨i.val + l.val, by omega⟩
        else A.sigma0 r2 (uu ⟨j.val + d2, by omega⟩)) =
      updateFin base i (q0.cochain.fn fun l => uu ⟨i.val + l.val, by omega⟩) := fun q0 => by
    funext j; by_cases hj : j = i
    · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same]
    · rw [updateFin_ne _ hj]; dsimp only [base]
      have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, hjv, ↓reduceDIte]
  rw [harg (equivAdd A q1 (equivNeg A q2)), harg q1, harg q2]
  exact (extCochain_add_at A p1.cochain base i _ _).trans
    (congrArg (Laurent.add _) (extCochain_neg_at A p1.cochain base i _))

private theorem qCircle_cast_left {r1 r1' r2 : Int} {d1 d1' d2 : Nat} (hr : r1 = r1') (hd : d1 = d1')
    (p1 : EquivHochCochain A r1 d1) (q1 : EquivHochCochain A r2 d2) (uu : Fin (d1' + d2 + 1) → A.A) :
    (qCircle A (equivCast A hr hd p1) q1).cochain.fn uu =
      (qCircle A p1 q1).cochain.fn (fun i => uu ⟨i.val, by omega⟩) := by
  subst hr; subst hd; rfl

private theorem qCircle_cast_right {r1 r2 r2' : Int} {d1 d2 d2' : Nat} (hr : r2 = r2') (hd : d2 = d2')
    (p1 : EquivHochCochain A r1 d1) (q1 : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2' + 1) → A.A) :
    (qCircle A p1 (equivCast A hr hd q1)).cochain.fn uu =
      (qCircle A p1 q1).cochain.fn (fun i => uu ⟨i.val, by omega⟩) := by
  subst hr; subst hd; rfl

private theorem qCircle_sign_left {r1 r2 : Int} {d1 d2 : Nat} (m : Nat)
    (p1 : EquivHochCochain A r1 d1) (q1 : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2 + 1) → A.A) :
    (qCircle A (equivSign A m p1) q1).cochain.fn uu =
      signLaurent m ((qCircle A p1 q1).cochain.fn uu) := by
  rw [qCircle_fn, qCircle_fn, ← sumFinLaurent_sign]
  refine sumFinLaurent_congr (fun i => ?_)
  rw [qCompAt_sign_left, ← signLaurent_add_exp, ← signLaurent_add_exp, Nat.add_comm]

private theorem qCircle_sign_right {r1 r2 : Int} {d1 d2 : Nat} (m : Nat)
    (p1 : EquivHochCochain A r1 d1) (q1 : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2 + 1) → A.A) :
    (qCircle A p1 (equivSign A m q1)).cochain.fn uu =
      signLaurent m ((qCircle A p1 q1).cochain.fn uu) := by
  rw [qCircle_fn, qCircle_fn, ← sumFinLaurent_sign]
  refine sumFinLaurent_congr (fun i => ?_)
  rw [qCompAt_sign_right, ← signLaurent_add_exp, ← signLaurent_add_exp, Nat.add_comm]

theorem qBr_jacobi {r s w : Int} {p t u : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
    (v : Fin (p + t + u + 1) → A.A) :
    Laurent.add
      (Laurent.add
        (signLaurent (p * u) ((qBr A (qBr A f g) h).cochain.fn v))
        (signLaurent (t * p) ((qBr A (qBr A g h) f).cochain.fn (fun i => v ⟨i.val, by omega⟩))))
      (signLaurent (u * t) ((qBr A (qBr A h f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩))) =
    Laurent.zero := by
  have hexp : ∀ {rx ry rz : Int} {a b c : Nat}
      (x : EquivHochCochain A rx a) (y : EquivHochCochain A ry b) (z : EquivHochCochain A rz c)
      (u0 : Fin (a + b + c + 1) → A.A),
      signLaurent (a * c) ((qBr A (qBr A x y) z).cochain.fn u0) =
        Laurent.add
          (Laurent.add
            (signLaurent (a * c) ((qCircle A (qCircle A x y) z).cochain.fn u0))
            (Laurent.neg (signLaurent (a * c + a * b) ((qCircle A (qCircle A y x) z).cochain.fn
              (fun i => u0 ⟨i.val, by omega⟩)))))
          (Laurent.add
            (Laurent.neg (signLaurent (b * c) ((qCircle A z (qCircle A x y)).cochain.fn
              (fun i => u0 ⟨i.val, by omega⟩))))
            (signLaurent (a * b + b * c) ((qCircle A z (qCircle A y x)).cochain.fn
              (fun i => u0 ⟨i.val, by omega⟩)))) := by
    intro rx ry rz a b c x y z u0
    rw [qBr_fn, qBr, qCircle_sub_left, qCircle_sign_left, qCircle_cast_left,
      qCircle_sub_right, qCircle_sign_right, qCircle_cast_right]
    rw [signLaurent_sub, signLaurent_sub, signLaurent_sub, signLaurent_sub]
    rw [← signLaurent_add_exp (a * c) (a * b),
      ← signLaurent_add_exp (a * c) ((a + b) * c),
      ← signLaurent_add_exp (a * c) ((a + b) * c),
      ← signLaurent_add_exp (a * c + (a + b) * c) (a * b)]
    have hmod1 : (a * c + (a + b) * c) % 2 = (b * c) % 2 := by
      rw [Nat.add_mul]; omega
    have hmod2 : (a * c + (a + b) * c + a * b) % 2 = (a * b + b * c) % 2 := by
      rw [Nat.add_mul]; omega
    rw [signLaurent_congr hmod1, signLaurent_congr hmod2]
    rw [Laurent.sub, Laurent.sub, Laurent.sub, laurent_neg_add, laurent_neg_neg]
  rw [hexp f g h v, hexp g h f (fun i => v ⟨i.val, by omega⟩),
    hexp h f g (fun i => v ⟨i.val, by omega⟩)]
  have hf := qAssoc_symm A f g h v
  have hg := qAssoc_symm A g h f (fun i => v ⟨i.val, by omega⟩)
  have hh := qAssoc_symm A h f g (fun i => v ⟨i.val, by omega⟩)
  have hzero_pair : ∀ (x y : Laurent A.A), x = y → Laurent.add x (Laurent.neg y) = Laurent.zero :=
    fun x y hxy => by rw [hxy, laurent_add_neg_cancel]
  have hf0 : Laurent.add (signLaurent (p * u) (qAssoc A f g h v))
      (Laurent.neg (signLaurent (p * u + t * u) (qAssoc A f h g (fun i => v ⟨i.val, by omega⟩)))) =
      Laurent.zero := by
    refine hzero_pair _ _ ?_
    rw [hf, ← signLaurent_add_exp]
  have hg0 : Laurent.add (signLaurent (t * p) (qAssoc A g h f (fun i => v ⟨i.val, by omega⟩)))
      (Laurent.neg (signLaurent (t * p + u * p) (qAssoc A g f h (fun i => v ⟨i.val, by omega⟩)))) =
      Laurent.zero := by
    refine hzero_pair _ _ ?_
    rw [hg, ← signLaurent_add_exp]
  have hh0 : Laurent.add (signLaurent (u * t) (qAssoc A h f g (fun i => v ⟨i.val, by omega⟩)))
      (Laurent.neg (signLaurent (u * t + p * t) (qAssoc A h g f (fun i => v ⟨i.val, by omega⟩)))) =
      Laurent.zero := by
    refine hzero_pair _ _ ?_
    rw [hh, ← signLaurent_add_exp]
  dsimp only [qAssoc] at hf0 hg0 hh0
  simp only [Laurent.sub, signLaurent_add, signLaurent_neg, laurent_neg_add, laurent_neg_neg] at hf0 hg0 hh0
  have hm_tu : t * u = u * t := Nat.mul_comm t u
  have hm_up : u * p = p * u := Nat.mul_comm u p
  have hm_pt : p * t = t * p := Nat.mul_comm p t
  rw [show p * u + t * u = u * t + u * p by rw [hm_tu, hm_up, Nat.add_comm]] at hf0
  rw [show t * p + u * p = p * u + p * t by rw [hm_pt, hm_up, Nat.add_comm]] at hg0
  rw [show u * t + p * t = t * p + t * u by rw [hm_pt, hm_tu, Nat.add_comm]] at hh0
  have hsum := congrArg₂ Laurent.add (congrArg₂ Laurent.add hf0 hg0) hh0
  rw [laurent_add_zero, laurent_add_zero] at hsum
  refine Laurent.ext.down fun n => ?_
  have hc := congrArg (fun z => Laurent.coeff z n) hsum
  simp only [coeff_add, coeff_neg] at hc ⊢
  rw [← hc]
  rw [show (signLaurent (R := A.A) (u * p)) = signLaurent (p * u) by funext x; rw [hm_up]]
  rw [show (signLaurent (R := A.A) (p * t)) = signLaurent (t * p) by funext x; rw [hm_pt]]
  rw [show (signLaurent (R := A.A) (t * u)) = signLaurent (u * t) by funext x; rw [hm_tu]]
  rw [show (signLaurent (R := A.A) (p * t + t * u)) = signLaurent (t * p + t * u) by funext x; rw [hm_pt]]
  rw [show (signLaurent (R := A.A) (t * u + u * p)) = signLaurent (u * t + u * p) by funext x; rw [hm_tu]]
  rw [show (signLaurent (R := A.A) (u * p + p * t)) = signLaurent (p * u + p * t) by funext x; rw [hm_up]]
  generalize Laurent.coeff (signLaurent (p * u) ((qCircle A (qCircle A f g) h).cochain.fn v)) n = c1
  generalize Laurent.coeff (signLaurent (p * u + p * t) ((qCircle A (qCircle A g f) h).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c2
  generalize Laurent.coeff (signLaurent (u * t) ((qCircle A h (qCircle A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c3
  generalize Laurent.coeff (signLaurent (t * p + t * u) ((qCircle A h (qCircle A g f)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c4
  generalize Laurent.coeff (signLaurent (t * p) ((qCircle A (qCircle A g h) f).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c5
  generalize Laurent.coeff (signLaurent (t * p + t * u) ((qCircle A (qCircle A h g) f).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c6
  generalize Laurent.coeff (signLaurent (p * u) ((qCircle A f (qCircle A g h)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c7
  generalize Laurent.coeff (signLaurent (u * t + u * p) ((qCircle A f (qCircle A h g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c8
  generalize Laurent.coeff (signLaurent (u * t) ((qCircle A (qCircle A h f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c9
  generalize Laurent.coeff (signLaurent (u * t + u * p) ((qCircle A (qCircle A f h) g).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c10
  generalize Laurent.coeff (signLaurent (t * p) ((qCircle A g (qCircle A h f)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c11
  generalize Laurent.coeff (signLaurent (p * u + p * t) ((qCircle A g (qCircle A f h)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) n = c12
  ac_rfl

/-! ### 6.7: Multiplication cochain `m0`, twisted differential `diff`, `diff² = 0`, and DG-Lie Leibniz -/

/-- The algebra multiplication as a `𝔾_m`-equivariant Hochschild 2-cochain `m₀ ∈ C²_eq(A, M₀)`. -/
def mulCochain : EquivHochCochain A 0 1 where
  cochain :=
    { fn := fun v => Laurent.const (v 0 * v 1)
      map_add := fun v i a b => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        refine Fin.cases ?_ ?_ i
        · simp only [updateFin_same, updateFin_ne _ h10, right_distrib, const_add]
        · intro i'
          have hi : i' = 0 := Fin.ext (by omega)
          subst hi
          change Laurent.const (updateFin v 1 (a + b) 0 * updateFin v 1 (a + b) 1) =
            Laurent.add (Laurent.const (updateFin v 1 a 0 * updateFin v 1 a 1))
              (Laurent.const (updateFin v 1 b 0 * updateFin v 1 b 1))
          simp only [updateFin_same, updateFin_ne _ h01, left_distrib, const_add]
      map_smul := fun v i c a => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        refine Fin.cases ?_ ?_ i
        · simp only [updateFin_same, updateFin_ne _ h10]
          rw [← A.smul_mul_left, ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]
        · intro i'
          have hi : i' = 0 := Fin.ext (by omega)
          subst hi
          change Laurent.const (updateFin v 1 (A.smul c a) 0 * updateFin v 1 (A.smul c a) 1) =
            A.laurentSmul c (Laurent.const (updateFin v 1 a 0 * updateFin v 1 a 1))
          simp only [updateFin_same, updateFin_ne _ h01]
          rw [← A.smul_mul_right, ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul] }
  equiv v := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let mco : HochCochain A 1 :=
      { fn := fun u => Laurent.const (u 0 * u 1)
        map_add := fun u i a b => by
          refine Fin.cases ?_ ?_ i
          · simp only [updateFin_same, updateFin_ne _ h10, right_distrib, const_add]
          · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
            change Laurent.const (updateFin u 1 (a + b) 0 * updateFin u 1 (a + b) 1) =
              Laurent.add (Laurent.const (updateFin u 1 a 0 * updateFin u 1 a 1))
                (Laurent.const (updateFin u 1 b 0 * updateFin u 1 b 1))
            simp only [updateFin_same, updateFin_ne _ h01, left_distrib, const_add]
        map_smul := fun u i c a => by
          refine Fin.cases ?_ ?_ i
          · simp only [updateFin_same, updateFin_ne _ h10]
            rw [← A.smul_mul_left, ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul]
          · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
            change Laurent.const (updateFin u 1 (A.smul c a) 0 * updateFin u 1 (A.smul c a) 1) =
              A.laurentSmul c (Laurent.const (updateFin u 1 a 0 * updateFin u 1 a 1))
            simp only [updateFin_same, updateFin_ne _ h01]
            rw [← A.smul_mul_right, ZGradedCommAlg.laurentSmul, ← const_mul, ← A.smul_mul_left, one_mul] }
    have hext : ∀ w : Fin 2 → Laurent A.A, extCochain A mco w = Laurent.mul (w 0) (w 1) := fun w => by
      refine extMultilinear_unique A _ (fun z => Laurent.mul (z 0) (z 1))
        (extCochain_zero_at A _)
        (fun z i => by
          refine Fin.cases ?_ ?_ i
          · simp only [updateFin_same, laurent_zero_mul]
          · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
            change Laurent.mul (updateFin z 1 Laurent.zero 0) (updateFin z 1 Laurent.zero 1) = Laurent.zero
            simp only [updateFin_same, laurent_mul_zero])
        (extCochain_add_at A _)
        (fun z i x y => by
          refine Fin.cases ?_ ?_ i
          · simp only [updateFin_same, updateFin_ne _ h10, laurent_right_distrib]
          · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
            change Laurent.mul (updateFin z 1 (Laurent.add x y) 0) (updateFin z 1 (Laurent.add x y) 1) =
              Laurent.add (Laurent.mul (updateFin z 1 x 0) (updateFin z 1 x 1))
                (Laurent.mul (updateFin z 1 y 0) (updateFin z 1 y 1))
            simp only [updateFin_same, updateFin_ne _ h01, laurent_left_distrib])
        (extCochain_mul_qPow_at A _)
        (fun z i e x => by
          refine Fin.cases ?_ ?_ i
          · simp only [updateFin_same, updateFin_ne _ h10, laurent_mul_assoc]
          · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
            change Laurent.mul (updateFin z 1 (Laurent.mul (Laurent.qPow e) x) 0)
                (updateFin z 1 (Laurent.mul (Laurent.qPow e) x) 1) =
              Laurent.mul (Laurent.qPow e) (Laurent.mul (updateFin z 1 x 0) (updateFin z 1 x 1))
            simp only [updateFin_same, updateFin_ne _ h01]
            rw [← laurent_mul_assoc, laurent_mul_comm (z 0), laurent_mul_assoc])
        (fun u => by rw [extCochain_const]; exact const_mul (u 0) (u 1)) w
    rw [sigma_const, sigma0_mul, ← hext (fun i => A.sigma0 1 (v i))]
    exact extMultilinear_congr A (fun _ => rfl) (fun _ => rfl)

theorem extCochain_mulCochain (w : Fin 2 → Laurent A.A) :
    extCochain A (mulCochain A).cochain w = Laurent.mul (w 0) (w 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine extMultilinear_unique A _ (fun z => Laurent.mul (z 0) (z 1))
    (extCochain_zero_at A _)
    (fun z i => by
      refine Fin.cases ?_ ?_ i
      · simp only [updateFin_same, laurent_zero_mul]
      · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
        change Laurent.mul (updateFin z 1 Laurent.zero 0) (updateFin z 1 Laurent.zero 1) = Laurent.zero
        simp only [updateFin_same, laurent_mul_zero])
    (extCochain_add_at A _)
    (fun z i x y => by
      refine Fin.cases ?_ ?_ i
      · simp only [updateFin_same, updateFin_ne _ h10, laurent_right_distrib]
      · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
        change Laurent.mul (updateFin z 1 (Laurent.add x y) 0) (updateFin z 1 (Laurent.add x y) 1) =
          Laurent.add (Laurent.mul (updateFin z 1 x 0) (updateFin z 1 x 1))
            (Laurent.mul (updateFin z 1 y 0) (updateFin z 1 y 1))
        simp only [updateFin_same, updateFin_ne _ h01, laurent_left_distrib])
    (extCochain_mul_qPow_at A _)
    (fun z i e x => by
      refine Fin.cases ?_ ?_ i
      · simp only [updateFin_same, updateFin_ne _ h10, laurent_mul_assoc]
      · intro i'; have hi : i' = 0 := Fin.ext (by omega); subst hi
        change Laurent.mul (updateFin z 1 (Laurent.mul (Laurent.qPow e) x) 0)
            (updateFin z 1 (Laurent.mul (Laurent.qPow e) x) 1) =
          Laurent.mul (Laurent.qPow e) (Laurent.mul (updateFin z 1 x 0) (updateFin z 1 x 1))
        simp only [updateFin_same, updateFin_ne _ h01]
        rw [← laurent_mul_assoc, laurent_mul_comm (z 0), laurent_mul_assoc])
    (fun u => by rw [extCochain_const]; exact const_mul (u 0) (u 1)) w

/-- The twisted Hochschild differential `δ_r f = (-1)^p [m₀, f]_q` on `C^{p+1}_eq(A, M_r)`. -/
def qDiff {r : Int} {p : Nat} (f : EquivHochCochain A r p) : EquivHochCochain A r (p + 1) :=
  equivCast A (Int.zero_add r) (Nat.add_comm 1 p) (equivSign A p (qBr A (mulCochain A) f))

theorem qDiff_eq_hochDiffFn {r : Int} {p : Nat} (f : EquivHochCochain A r p)
    (v : Fin (p + 2) → A.A) :
    (qDiff A f).cochain.fn v = hochDiffFn A r f.cochain v := by
  rw [qDiff, equivCast_fn, equivSign_fn, qBr_fn, qCircle_fn, qCircle_fn]
  have hm0f : sumFinLaurent (fun i : Fin 2 =>
      signLaurent (i.val * p) ((qCompAt A (mulCochain A) f i).cochain.fn (fun l => v ⟨l.val, by omega⟩))) =
      Laurent.add
        (A.bimodRight r (f.cochain.fn fun i => v ⟨i.val, by omega⟩) (v ⟨p + 1, by omega⟩))
        (signLaurent p (A.bimodLeft (v 0) (f.cochain.fn fun i => v i.succ))) := by
    simp only [sumFinLaurent, laurent_add_zero]
    congr 1
    · simp only [Fin.val_zero, Nat.zero_mul, signLaurent_zero]
      change qCompAtFn A (mulCochain A) f 0 (fun l => v ⟨l.val, by omega⟩) = _
      dsimp only [qCompAtFn]
      rw [extCochain_mulCochain]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, Fin.val_one, show ¬ (1 < 0) by omega,
        show ¬ (1 = 0) by omega]
      dsimp only [ZGradedCommAlg.bimodRight]
      congr 1
      · congr 1; funext m; congr 1; exact Fin.ext (by simp)
      · congr 1; congr 1; exact Fin.ext (by dsimp; omega)
    · have h1 : (Fin.succ (0 : Fin 1)).val = 1 := rfl
      rw [h1, Nat.one_mul]
      congr 1
      change qCompAtFn A (mulCochain A) f 1 (fun l => v ⟨l.val, by omega⟩) = _
      dsimp only [qCompAtFn]
      rw [extCochain_mulCochain]
      simp only [Fin.val_zero, Fin.val_one, show (0 : Nat) < 1 by omega, ↓reduceDIte, lt_irrefl]
      dsimp only [ZGradedCommAlg.bimodLeft]
      congr 2; funext m; congr 1; exact Fin.ext (by dsimp [Fin.succ]; omega)
  have hfm0 : sumFinLaurent (fun j : Fin (p + 1) =>
      signLaurent (j.val * 1) ((qCompAt A f (mulCochain A) j).cochain.fn v)) =
      sumFinLaurent (fun j : Fin (p + 1) => signLaurent j.val (f.cochain.fn (faceMul A j v))) := by
    refine sumFinLaurent_congr (fun j => ?_)
    rw [Nat.mul_one]
    congr 1
    change qCompAtFn A f (mulCochain A) j v = f.cochain.fn (faceMul A j v)
    dsimp only [qCompAtFn]
    have harg : (fun i : Fin (p + 1) =>
        if hlt : i.val < j.val then Laurent.const (v ⟨i.val, by omega⟩)
        else if heq : i.val = j.val then (mulCochain A).cochain.fn fun m => v ⟨j.val + m.val, by omega⟩
        else A.sigma0 0 (v ⟨i.val + 1, by omega⟩)) =
        fun i => Laurent.const (faceMul A j v i) := by
      funext i
      dsimp only [faceMul]
      by_cases h1 : i.val < j.val
      · simp only [h1, ↓reduceDIte]
      · by_cases h2 : i.val = j.val
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]; rfl
        · simp only [h1, h2, ↓reduceDIte]; exact sigma0_zero_r A _
    rw [harg, extCochain_const]
  rw [hm0f, hfm0, signLaurent_sub, signLaurent_add, ← signLaurent_add_exp, ← signLaurent_add_exp]
  have hp2 : (p + p) % 2 = 0 % 2 := by omega
  have hp1p : (p + 1 * p) % 2 = 0 % 2 := by omega
  have hp2' : (p + 2) % 2 = p % 2 := by omega
  rw [signLaurent_congr hp2 (x := A.bimodLeft _ _), signLaurent_zero,
    signLaurent_congr hp1p (x := sumFinLaurent _), signLaurent_zero, Laurent.sub, ← sumFinLaurent_neg]
  have hneg_sum : sumFinLaurent (fun j : Fin (p + 1) => Laurent.neg (signLaurent j.val (f.cochain.fn (faceMul A j v)))) =
      sumFinLaurent (fun j : Fin (p + 1) => signLaurent (j.val + 1) (f.cochain.fn (faceMul A j v))) :=
    sumFinLaurent_congr (fun j => by rw [signLaurent_add_exp, signLaurent_one, signLaurent_neg])
  rw [hneg_sum, ← signLaurent_congr hp2']
  dsimp only [hochDiffFn]
  rw [laurent_add_comm (signLaurent (p + 2) _), laurent_add_assoc, laurent_add_comm (signLaurent (p + 2) _)]

theorem qCircle_m0_m0 (v : Fin 3 → A.A) :
    (qCircle A (mulCochain A) (mulCochain A)).cochain.fn v = Laurent.zero := by
  rw [qCircle_fn]
  simp only [sumFinLaurent, laurent_add_zero, Fin.val_zero, Nat.zero_mul, signLaurent_zero]
  change Laurent.add (qCompAtFn A (mulCochain A) (mulCochain A) 0 v)
    (Laurent.neg (qCompAtFn A (mulCochain A) (mulCochain A) 1 v)) = Laurent.zero
  dsimp only [qCompAtFn]
  rw [extCochain_mulCochain, extCochain_mulCochain]
  simp only [Fin.val_zero, Fin.val_one, lt_irrefl, ↓reduceDIte, show (0 : Nat) < 1 by omega,
    show ¬ (1 < 0) by omega, show ¬ (1 = 0) by omega, sigma0_zero_r]
  change Laurent.add (Laurent.mul (Laurent.const (v 0 * v 1)) (Laurent.const (v 2)))
    (Laurent.neg (Laurent.mul (Laurent.const (v 0)) (Laurent.const (v 1 * v 2)))) = Laurent.zero
  rw [← const_mul, ← const_mul, mul_assoc, laurent_add_neg_cancel]

/-- Direct characteristic-free proof that `A(f, m₀, m₀) = 0`. -/
theorem qAssoc_m0_m0 {r : Int} {p : Nat} (f : EquivHochCochain A r p)
    (v : Fin (p + 1 + 1 + 1) → A.A) :
    qAssoc A f (mulCochain A) (mulCochain A) v = Laurent.zero := by
  rw [qAssoc_formula]
  rw [sumFinLaurent_swap (fun i j : Fin (p + 1) =>
    if _hij : j.val < i.val then
      signLaurent (i.val * 1 + j.val * 1)
        ((qCompAt A (qCompAt A f (mulCochain A) j) (mulCochain A) ⟨i.val + 1, by omega⟩).cochain.fn
          (fun l => v ⟨l.val, by omega⟩))
    else Laurent.zero)]
  rw [← sumFinLaurent_add]
  refine (sumFinLaurent_congr (fun i => ?_)).trans (sumFinLaurent_zero (p + 1))
  rw [← sumFinLaurent_add]
  refine (sumFinLaurent_congr (fun j => ?_)).trans (sumFinLaurent_zero (p + 1))
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceDIte, Nat.mul_one]
    have hpar : (qCompAt A (qCompAt A f (mulCochain A) i) (mulCochain A) ⟨j.val + 1, by omega⟩).cochain.fn
        (fun l => v ⟨l.val, by omega⟩) =
        (qCompAt A (qCompAt A f (mulCochain A) i) (mulCochain A) ⟨j.val + 1, by omega⟩).cochain.fn v := rfl
    rw [hpar]
    have hmod : (i.val + (j.val + 1)) % 2 = ((j.val + i.val) + 1) % 2 := by omega
    rw [signLaurent_congr hmod, signLaurent_cancel_add]
  · simp only [hij, ↓reduceDIte, laurent_add_zero]

/-- Twisted Hochschild differential squares to zero over any commutative ring: `δ_r² = 0`. -/
theorem qDiff_qDiff {r : Int} {p : Nat} (f : EquivHochCochain A r p)
    (v : Fin (p + 3) → A.A) :
    (qDiff A (qDiff A f)).cochain.fn v = Laurent.zero := by
  have hbr0 : (qBr A (mulCochain A) (qBr A (mulCochain A) f)).cochain.fn
      (fun i => v ⟨i.val, by omega⟩) = Laurent.zero := by
    let u : Fin (1 + (1 + p) + 1) → A.A := fun i => v ⟨i.val, by omega⟩
    change (qBr A (mulCochain A) (qBr A (mulCochain A) f)).cochain.fn u = Laurent.zero
    rw [qBr_fn, qBr, qCircle_sub_right, qCircle_sign_right, qCircle_cast_right,
      qCircle_sub_left, qCircle_sign_left, qCircle_cast_left]
    have hfm0m0 : (qCircle A (qCircle A f (mulCochain A)) (mulCochain A)).cochain.fn
        (fun i => u ⟨i.val, by omega⟩) = Laurent.zero := by
      have ha := qAssoc_m0_m0 A f (fun i => u ⟨i.val, by omega⟩)
      dsimp only [qAssoc] at ha
      have hfm00 : (qCircle A f (qCircle A (mulCochain A) (mulCochain A))).cochain.fn
          (fun i => u ⟨i.val, by omega⟩) = Laurent.zero := by
        rw [qCircle_fn]
        refine (sumFinLaurent_congr (fun i => ?_)).trans (sumFinLaurent_zero (p + 1))
        have hzero_at : (qCompAt A f (qCircle A (mulCochain A) (mulCochain A)) i).cochain.fn
            (fun l => u ⟨l.val, by omega⟩) = Laurent.zero := by
          dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
          have harg : (fun j : Fin (p + 1) =>
              if hlt : j.val < i.val then Laurent.const (u ⟨j.val, by omega⟩)
              else if heq : j.val = i.val then (qCircle A (mulCochain A) (mulCochain A)).cochain.fn fun m => u ⟨i.val + m.val, by omega⟩
              else A.sigma0 (0 + 0) (u ⟨j.val + (1 + 1), by omega⟩)) =
              updateFin (fun j : Fin (p + 1) =>
                if hlt : j.val < i.val then Laurent.const (u ⟨j.val, by omega⟩)
                else if heq : j.val = i.val then Laurent.zero
                else A.sigma0 (0 + 0) (u ⟨j.val + (1 + 1), by omega⟩)) i Laurent.zero := by
            funext j; by_cases hj : j = i
            · subst hj; simp only [lt_irrefl, ↓reduceDIte, updateFin_same, qCircle_m0_m0]
            · rw [updateFin_ne _ hj]
              have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
              by_cases h1 : j.val < i.val
              · simp only [h1, ↓reduceDIte]
              · simp only [h1, hjv, ↓reduceDIte]
          rw [harg, extCochain_zero_at]
        rw [hzero_at, signLaurent_zero_val]
      rw [hfm00, Laurent.sub, laurent_neg_zero, laurent_add_zero] at ha
      exact ha
    have hrel := qAssoc_symm A (mulCochain A) f (mulCochain A) (fun i => u ⟨i.val, by omega⟩)
    dsimp only [qAssoc] at hrel
    have hm00f : (qCircle A (qCircle A (mulCochain A) (mulCochain A)) f).cochain.fn
        (fun i => u ⟨i.val, by omega⟩) = Laurent.zero := by
      rw [qCircle_fn]
      refine (sumFinLaurent_congr (fun i => ?_)).trans (sumFinLaurent_zero 3)
      have hzero_ext : (qCompAt A (qCircle A (mulCochain A) (mulCochain A)) f i).cochain.fn
          (fun l => u ⟨l.val, by omega⟩) = Laurent.zero := by
        dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
        exact (mkExtBundle A 3).ext_zero _ _ _ (fun z => qCircle_m0_m0 A z) _
      rw [hzero_ext, signLaurent_zero_val]
    rw [hm00f] at hrel
    have hsub0 : Laurent.sub Laurent.zero
        ((qCircle A (mulCochain A) (qCircle A (mulCochain A) f)).cochain.fn (fun i => u ⟨i.val, by omega⟩)) =
        Laurent.neg ((qCircle A (mulCochain A) (qCircle A (mulCochain A) f)).cochain.fn
          (fun i => u ⟨i.val, by omega⟩)) := by
      rw [Laurent.sub, laurent_zero_add]
    rw [hsub0, signLaurent_neg] at hrel
    have hsub_z : ∀ x : Laurent A.A, Laurent.sub x Laurent.zero = x := fun x => by
      rw [Laurent.sub, laurent_neg_zero, laurent_add_zero]
    rw [hfm0m0, signLaurent_zero_val, hsub_z]
    rw [Nat.one_mul, Nat.one_mul, signLaurent_add_exp 1 p, signLaurent_one]
    rw [Laurent.sub, Laurent.sub, laurent_neg_neg, laurent_add_assoc]
    have hcomb : Laurent.add
        (Laurent.neg (signLaurent p ((qCircle A (mulCochain A) (qCircle A f (mulCochain A))).cochain.fn
          (fun i => u ⟨i.val, by omega⟩))))
        (signLaurent p ((qCircle A (qCircle A (mulCochain A) f) (mulCochain A)).cochain.fn
          (fun i => u ⟨i.val, by omega⟩))) =
        signLaurent p (Laurent.sub
          ((qCircle A (qCircle A (mulCochain A) f) (mulCochain A)).cochain.fn
            (fun i => u ⟨i.val, by omega⟩))
          ((qCircle A (mulCochain A) (qCircle A f (mulCochain A))).cochain.fn
            (fun i => u ⟨i.val, by omega⟩))) := by
      rw [signLaurent_sub, Laurent.sub, laurent_add_comm]
    rw [hcomb, hrel, signLaurent_neg, ← signLaurent_add_exp]
    rw [Nat.mul_one, signLaurent_congr (by omega : (p + p) % 2 = 0 % 2), signLaurent_zero,
      laurent_add_neg_cancel]
  have hcast_sign : ∀ {r1 r1' : Int} {d1 d1' : Nat} (hr : r1 = r1') (hd : d1 = d1') (m : Nat)
      (g : EquivHochCochain A r1 d1) (uu : Fin (1 + d1' + 1) → A.A),
      (qBr A (mulCochain A) (equivCast A hr hd (equivSign A m g))).cochain.fn uu =
        signLaurent m ((qBr A (mulCochain A) g).cochain.fn (fun i => uu ⟨i.val, by omega⟩)) := by
    intro r1 r1' d1 d1' hr hd m g uu
    subst hr; subst hd
    rw [equivCast, qBr_fn, qBr_fn, qCircle_sign_right, qCircle_sign_left, signLaurent_sub,
      ← signLaurent_add_exp, ← signLaurent_add_exp, Nat.add_comm (1 * d1) m]
  rw [qDiff, equivCast_fn, equivSign_fn, qDiff, hcast_sign, hbr0,
    signLaurent_zero_val, signLaurent_zero_val]

/-- DG-Lie Leibniz rule: `δ_{r+s}([f, g]_q) = (-1)^t [δ_r f, g]_q + [f, δ_s g]_q`. -/
theorem qDiff_qBr_leibniz {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (v : Fin (p + t + 2) → A.A) :
    (qDiff A (qBr A f g)).cochain.fn v =
      Laurent.add
        (signLaurent t ((qBr A (qDiff A f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
        ((qBr A f (qDiff A g)).cochain.fn v) := by
  have hjac := qBr_jacobi A (mulCochain A) f g (fun i => v ⟨i.val, by omega⟩)
  -- Express qBr (qDiff f) g and qBr f (qDiff g) via qBr (qBr m0 f) g and qBr f (qBr m0 g)
  have hbr_cast_sign_l : ∀ {r1 r1' r2 : Int} {d1 d1' d2 : Nat} (hr : r1 = r1') (hd : d1 = d1') (m : Nat)
      (x : EquivHochCochain A r1 d1) (y : EquivHochCochain A r2 d2) (uu : Fin (d1' + d2 + 1) → A.A),
      (qBr A (equivCast A hr hd (equivSign A m x)) y).cochain.fn uu =
        signLaurent m ((qBr A x y).cochain.fn (fun i => uu ⟨i.val, by omega⟩)) := by
    intro r1 r1' r2 d1 d1' d2 hr hd m x y uu
    subst hr; subst hd
    rw [equivCast, qBr_fn, qBr_fn, qCircle_sign_left, qCircle_sign_right, signLaurent_sub,
      ← signLaurent_add_exp, ← signLaurent_add_exp, Nat.add_comm (d1 * d2) m]
  have hbr_cast_sign_r : ∀ {r1 r2 r2' : Int} {d1 d2 d2' : Nat} (hr : r2 = r2') (hd : d2 = d2') (m : Nat)
      (x : EquivHochCochain A r1 d1) (y : EquivHochCochain A r2 d2) (uu : Fin (d1 + d2' + 1) → A.A),
      (qBr A x (equivCast A hr hd (equivSign A m y))).cochain.fn uu =
        signLaurent m ((qBr A x y).cochain.fn (fun i => uu ⟨i.val, by omega⟩)) := by
    intro r1 r2 r2' d1 d2 d2' hr hd m x y uu
    subst hr; subst hd
    rw [equivCast, qBr_fn, qBr_fn, qCircle_sign_left, qCircle_sign_right, signLaurent_sub,
      ← signLaurent_add_exp, ← signLaurent_add_exp, Nat.add_comm (d1 * d2) m]
  -- Simplify the 3 terms of hjac
  -- Term 1: (-1)^{1*t} [[m0, f], g]
  -- Term 2: (-1)^{p*1} [[f, g], m0] = -(-1)^t [m0, [f, g]]
  have ht2 : signLaurent (p * 1) ((qBr A (qBr A f g) (mulCochain A)).cochain.fn (fun i => v ⟨i.val, by omega⟩)) =
      Laurent.neg (signLaurent t ((qBr A (mulCochain A) (qBr A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) := by
    have hsk := qBr_skew A (mulCochain A) (qBr A f g) (fun i => v ⟨i.val, by omega⟩)
    rw [hsk, signLaurent_neg, ← signLaurent_add_exp]
    congr 1
    exact signLaurent_congr (by rw [Nat.mul_one, Nat.one_mul]; omega) _
  -- Term 3: (-1)^{t*p} [[g, m0], f] = (-1)^{t+p} [f, [m0, g]]
  have ht3 : signLaurent (t * p) ((qBr A (qBr A g (mulCochain A)) f).cochain.fn (fun i => v ⟨i.val, by omega⟩)) =
      signLaurent (t + p) ((qBr A f (qBr A (mulCochain A) g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)) := by
    have hsk1 : (qBr A (qBr A g (mulCochain A)) f).cochain.fn (fun i => v ⟨i.val, by omega⟩) =
        Laurent.neg (signLaurent ((t + 1) * p)
          ((qBr A f (qBr A g (mulCochain A))).cochain.fn (fun i => v ⟨i.val, by omega⟩))) := by
      have h := qBr_skew A f (qBr A g (mulCochain A)) (fun i => v ⟨i.val, by omega⟩)
      rw [Nat.mul_comm p (t + 1)] at h
      exact h
    have hsk2 : (qBr A f (qBr A g (mulCochain A))).cochain.fn (fun i => v ⟨i.val, by omega⟩) =
        Laurent.neg (signLaurent t ((qBr A f (qBr A (mulCochain A) g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) := by
      have hgm : ∀ u, (qBr A g (mulCochain A)).cochain.fn u =
          Laurent.neg (signLaurent t ((qBr A (mulCochain A) g).cochain.fn (fun i => u ⟨i.val, by omega⟩))) := fun u => by
        have h := qBr_skew A (mulCochain A) g (fun i => u ⟨i.val, by omega⟩)
        rw [Nat.one_mul] at h; exact h
      have hcirc_eq : ∀ u, (qBr A f (qBr A g (mulCochain A))).cochain.fn u =
          (qBr A f (equivCast A (add_comm 0 s) (Nat.add_comm 1 t)
            (equivSign A (t + 1) (qBr A (mulCochain A) g)))).cochain.fn u := by
        intro u
        have hco : ∀ w, (qBr A g (mulCochain A)).cochain.fn w =
            (equivCast A (add_comm 0 s) (Nat.add_comm 1 t)
              (equivSign A (t + 1) (qBr A (mulCochain A) g))).cochain.fn w := fun w => by
          rw [equivCast_fn, equivSign_fn, signLaurent_add_exp, signLaurent_one, signLaurent_neg]
          exact hgm w
        rw [qBr_fn, qBr_fn]
        congr 1
        · rw [qCircle_fn, qCircle_fn]
          refine sumFinLaurent_congr (fun i => congrArg _ ?_)
          change qCompAtFn A f _ i u = qCompAtFn A f _ i u
          dsimp only [qCompAtFn]; congr 1; funext j; split_ifs with h1 h2
          · rfl
          · exact hco _
          · rfl
        · congr 1; rw [qCircle_fn, qCircle_fn]
          refine sumFinLaurent_congr (fun i => congrArg _ ?_)
          dsimp only [qCompAt, qCompAtCochain, qCompAtFn]
          exact extMultilinear_congr A hco (fun _ => rfl)
      rw [hcirc_eq, hbr_cast_sign_r, signLaurent_add_exp, signLaurent_one, signLaurent_neg]
    rw [hsk1, hsk2, signLaurent_neg, signLaurent_neg, signLaurent_neg, laurent_neg_neg,
      ← signLaurent_add_exp, ← signLaurent_add_exp]
    refine signLaurent_congr ?_ _
    have hmul : (t + 1) * p = t * p + p := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]; omega
  rw [ht2, ht3, Nat.one_mul] at hjac
  -- Multiply hjac by (-1)^p and move the negated term to the LHS
  have hjac' := congrArg (signLaurent p) hjac
  rw [signLaurent_zero_val, signLaurent_add, signLaurent_add, signLaurent_neg,
    ← signLaurent_add_exp, ← signLaurent_add_exp, ← signLaurent_add_exp] at hjac'
  have hmove := congrArg (Laurent.add (signLaurent (p + t)
    ((qBr A (mulCochain A) (qBr A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)))) hjac'
  rw [laurent_add_zero] at hmove
  have hcancel :
      Laurent.add
        (signLaurent (p + t) ((qBr A (mulCochain A) (qBr A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
        (Laurent.add
          (Laurent.add
            (signLaurent (p + t) ((qBr A (qBr A (mulCochain A) f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
            (Laurent.neg (signLaurent (p + t) ((qBr A (mulCochain A) (qBr A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)))))
          (signLaurent (p + (t + p)) ((qBr A f (qBr A (mulCochain A) g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)))) =
      Laurent.add
        (signLaurent (p + t) ((qBr A (qBr A (mulCochain A) f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
        (signLaurent (p + (t + p)) ((qBr A f (qBr A (mulCochain A) g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) := by
    have haux : ∀ a b c : Laurent A.A,
        Laurent.add a (Laurent.add (Laurent.add b (Laurent.neg a)) c) = Laurent.add b c := fun a b c => by
      rw [← laurent_add_assoc, laurent_add_comm a (Laurent.add b (Laurent.neg a)),
        laurent_add_assoc b (Laurent.neg a) a, laurent_neg_add_cancel, laurent_add_zero]
    exact haux _ _ _
  rw [hcancel] at hmove
  -- Match LHS and RHS with qDiff
  rw [qDiff, equivCast_fn, equivSign_fn]
  have hmove' : signLaurent (p + t) ((qBr A (mulCochain A) (qBr A f g)).cochain.fn (fun i => v ⟨i.val, by omega⟩)) =
      Laurent.add
        (signLaurent (p + t) ((qBr A (qBr A (mulCochain A) f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
        (signLaurent (p + (t + p)) ((qBr A f (qBr A (mulCochain A) g)).cochain.fn (fun i => v ⟨i.val, by omega⟩))) :=
    hmove.symm
  rw [hmove']
  congr 1
  · rw [qDiff, hbr_cast_sign_l, ← signLaurent_add_exp]
    exact signLaurent_congr (by omega) _
  · rw [qDiff, hbr_cast_sign_r]
    exact signLaurent_congr (by omega) _

/-! ### 6.8: Degree-1 commutator and exact `q = 1` specialization -/

theorem qBr_deg0_comm {r s : Int}
    (d₁ : EquivHochCochain A r 0) (d₂ : EquivHochCochain A s 0)
    (h₁ : d₁.cochain.fn (fun _ => 0) = Laurent.zero)
    (h₂ : d₂.cochain.fn (fun _ => 0) = Laurent.zero) (a : A.A) :
    (qBr A d₁ d₂).cochain.fn (fun _ => a) =
      Laurent.sub
        (A.ext1 (fun x => d₁.cochain.fn (fun _ => x))
          (fun x y => by
            have h := d₁.cochain.map_add (fun _ => 0) 0 x y
            have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
              intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
            rw [hu, hu, hu] at h; exact h)
          h₁ (d₂.cochain.fn (fun _ => a)))
        (A.ext1 (fun x => d₂.cochain.fn (fun _ => x))
          (fun x y => by
            have h := d₂.cochain.map_add (fun _ => 0) 0 x y
            have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
              intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
            rw [hu, hu, hu] at h; exact h)
          h₂ (d₁.cochain.fn (fun _ => a))) := by
  have hcirc0 : ∀ {r1 r2 : Int} (e₁ : EquivHochCochain A r1 0) (e₂ : EquivHochCochain A r2 0)
      (he₁ : e₁.cochain.fn (fun _ => 0) = Laurent.zero),
      (qCircle A e₁ e₂).cochain.fn (fun _ => a) =
        A.ext1 (fun x => e₁.cochain.fn (fun _ => x))
          (fun x y => by
            have h := e₁.cochain.map_add (fun _ => 0) 0 x y
            have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
              intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
            rw [hu, hu, hu] at h; exact h)
          he₁ (e₂.cochain.fn (fun _ => a)) := by
    intro r1 r2 e₁ e₂ he₁
    rw [qCircle_fn]
    simp only [sumFinLaurent, laurent_add_zero, Fin.val_zero, Nat.zero_mul, signLaurent_zero]
    change extCochain A e₁.cochain (fun j =>
      if hlt : j.val < 0 then Laurent.const a
      else if heq : j.val = 0 then e₂.cochain.fn (fun _ => a)
      else A.sigma0 r2 a) = _
    dsimp only [extCochain, extMultilinear, mkExtBundle, Fin.val_zero, lt_irrefl, ↓reduceDIte]
    refine ext1_congr A (fun x => ?_) _
    congr 1; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  rw [qBr_fn, Nat.mul_zero, signLaurent_zero, hcirc0 d₁ d₂ h₁, hcirc0 d₂ d₁ h₂]

theorem ev1_qDiff {r : Int} {p : Nat} (f : EquivHochCochain A r p) (v : Fin (p + 2) → A.A) :
    Laurent.ev1 ((qDiff A f).cochain.fn v) = classicalHochDiffFn A (ev1Cochain A f.cochain) v := by
  rw [qDiff_eq_hochDiffFn]
  dsimp only [hochDiffFn, classicalHochDiffFn, ZGradedCommAlg.bimodLeft, ZGradedCommAlg.bimodRight, ev1Cochain]
  rw [ev1_add, ev1_add, ev1_mul, ev1_const, sumFinLaurent_ev1, signLaurent_ev1, ev1_mul, ev1_sigma0]
  congr 1; congr 1
  refine congrArg sumFinRing (funext fun j => ?_)
  rw [signLaurent_ev1]

theorem ev1_qCompAt {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
    (i : Fin (p + 1)) (v : Fin (p + t + 1) → A.A) :
    Laurent.ev1 ((qCompAt A f g i).cochain.fn v) =
      classicalCompAt A (ev1Cochain A f.cochain) (ev1Cochain A g.cochain) i v := by
  change Laurent.ev1 (qCompAtFn A f g i v) = _
  dsimp only [qCompAtFn, classicalCompAt, ev1Cochain]
  rw [extCochain_ev1]
  congr 2; funext j
  split_ifs with h1 h2
  · exact ev1_const _
  · rfl
  · exact ev1_sigma0 A s _

theorem ev1_qCircle {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (v : Fin (p + t + 1) → A.A) :
    Laurent.ev1 ((qCircle A f g).cochain.fn v) =
      classicalCircleFn A (ev1Cochain A f.cochain) (ev1Cochain A g.cochain) v := by
  rw [qCircle_fn, sumFinLaurent_ev1]
  dsimp only [classicalCircleFn]
  refine congrArg sumFinRing (funext fun i => ?_)
  rw [signLaurent_ev1, ev1_qCompAt]

theorem ev1_qBr {r s : Int} {p t : Nat}
    (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (v : Fin (p + t + 1) → A.A) :
    Laurent.ev1 ((qBr A f g).cochain.fn v) =
      classicalGerstenhaberFn A (ev1Cochain A f.cochain) (ev1Cochain A g.cochain) v := by
  rw [qBr_fn, ev1_sub, signLaurent_ev1, ev1_qCircle, ev1_qCircle]
  rfl

theorem part4_gerstenhaber :
    ∃ (br : ∀ {r s : Int} {p t : Nat},
        EquivHochCochain A r p → EquivHochCochain A s t → EquivHochCochain A (r + s) (p + t))
      (diff : ∀ {r : Int} {p : Nat},
        EquivHochCochain A r p → EquivHochCochain A r (p + 1)),
      (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
        (diff f).cochain.fn v = hochDiffFn A r f.cochain v) ∧
      (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
        (v : Fin (p + t + 1) → A.A),
        (br g f).cochain.fn (fun i => v ⟨i.val, by omega⟩) =
          Laurent.neg (signLaurent (p * t) ((br f g).cochain.fn v))) ∧
      (∀ {r s w : Int} {p t u : Nat}
        (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) (h : EquivHochCochain A w u)
        (v : Fin (p + t + u + 1) → A.A),
        Laurent.add
          (Laurent.add
            (signLaurent (p * u) ((br (br f g) h).cochain.fn v))
            (signLaurent (t * p) ((br (br g h) f).cochain.fn (fun i => v ⟨i.val, by omega⟩))))
          (signLaurent (u * t) ((br (br h f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩))) =
        Laurent.zero) ∧
      (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
        (diff (diff f)).cochain.fn v = Laurent.zero) ∧
      (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t)
        (v : Fin (p + t + 2) → A.A),
        (diff (br f g)).cochain.fn v =
          Laurent.add
            (signLaurent t ((br (diff f) g).cochain.fn (fun i => v ⟨i.val, by omega⟩)))
            ((br f (diff g)).cochain.fn v)) ∧
      (∀ {r s : Int} (d₁ : EquivHochCochain A r 0) (d₂ : EquivHochCochain A s 0)
        (h₁ : d₁.cochain.fn (fun _ => 0) = Laurent.zero)
        (h₂ : d₂.cochain.fn (fun _ => 0) = Laurent.zero) (a : A.A),
        (br d₁ d₂).cochain.fn (fun _ => a) =
          Laurent.sub
            (A.ext1 (fun x => d₁.cochain.fn (fun _ => x))
              (fun x y => by
                have h := d₁.cochain.map_add (fun _ => 0) 0 x y
                have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
                  intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
                rw [hu, hu, hu] at h; exact h)
              h₁ (d₂.cochain.fn (fun _ => a)))
            (A.ext1 (fun x => d₂.cochain.fn (fun _ => x))
              (fun x y => by
                have h := d₂.cochain.map_add (fun _ => 0) 0 x y
                have hu : ∀ z, updateFin (fun _ : Fin 1 => (0 : A.A)) 0 z = fun _ => z := by
                  intro z; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
                rw [hu, hu, hu] at h; exact h)
              h₂ (d₁.cochain.fn (fun _ => a)))) ∧
      (∀ {r : Int} {p : Nat} (f : EquivHochCochain A r p) v,
        Laurent.ev1 ((diff f).cochain.fn v) = classicalHochDiffFn A (ev1Cochain A f.cochain) v) ∧
      (∀ {r s : Int} {p t : Nat} (f : EquivHochCochain A r p) (g : EquivHochCochain A s t) v,
        Laurent.ev1 ((br f g).cochain.fn v) =
          classicalGerstenhaberFn A (ev1Cochain A f.cochain) (ev1Cochain A g.cochain) v) :=
  ⟨fun f g => qBr A f g,
   fun f => qDiff A f,
   fun f v => qDiff_eq_hochDiffFn A f v,
   fun f g v => qBr_skew A f g v,
   fun f g h v => qBr_jacobi A f g h v,
   fun f v => qDiff_qDiff A f v,
   fun f g v => qDiff_qBr_leibniz A f g v,
   fun d₁ d₂ h₁ h₂ a => qBr_deg0_comm A d₁ d₂ h₁ h₂ a,
   fun f v => ev1_qDiff A f v,
   fun f g v => ev1_qBr A f g v⟩

end GerstenhaberAlgebra

end Part4

end OMA.P_mo_499034

theorem OMA.solution : type_of% @OMA.S_mo_499034.main :=
  ⟨fun A =>
    ⟨fun r d => OMA.P_mo_499034.hochDiff_zero_iff_isQDeriv A r d,
     ⟨OMA.P_mo_499034.qEuler_isKLinear A,
      OMA.P_mo_499034.qEuler_isQDeriv A,
      OMA.P_mo_499034.qEuler_isGmEquiv1 A,
      OMA.P_mo_499034.ev1_qEuler A,
      OMA.P_mo_499034.classicalEuler_isClassicalDeriv A⟩⟩,
   OMA.P_mo_499034.part2_counterexample,
   fun A m D hD hD0 hD_wt => OMA.P_mo_499034.part3_homLie A m D hD hD0 hD_wt,
   fun A => OMA.P_mo_499034.Part4.part4_gerstenhaber A⟩
