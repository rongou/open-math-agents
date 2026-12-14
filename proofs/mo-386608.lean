import OMAStatements.S_mo_386608

open OMA.S_mo_386608

/-! ### Constructive Commutative Ring Helpers and Structural Reflective Normalizer -/

section CRing

private theorem add_zero_of {L : Type} {zero : L} {add : L → L → L}
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a) (a : L) : add a zero = a := by
  rw [hadd_comm, hzero_add]

private theorem add_right_neg_of {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_comm : ∀ a b, add a b = add b a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (a : L) : add a (neg a) = zero := by
  rw [hadd_comm, hadd_left_neg]

private theorem add_left_cancel_of {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    {a b c : L} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← hadd_assoc, ← hadd_assoc, hadd_left_neg, hzero_add, hzero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    {a b : L} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel_of hadd_assoc hzero_add hadd_left_neg (a := a)
  rw [add_right_neg_of hadd_comm hadd_left_neg, h]

private theorem neg_zero_of {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) : neg zero = zero :=
  neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg (hzero_add zero)

private theorem neg_neg_of {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (a : L) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg (hadd_left_neg a)

private theorem neg_add_of {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (a b : L) :
    neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := hadd_assoc _ _ _
    _ = add a (add (neg a) (add b (neg b))) := by
        rw [← hadd_assoc b (neg a), hadd_comm b (neg a), hadd_assoc]
    _ = add a (add (neg a) zero) := by rw [add_right_neg_of hadd_comm hadd_left_neg]
    _ = add a (neg a) := by rw [add_zero_of hadd_comm hzero_add]
    _ = zero := add_right_neg_of hadd_comm hadd_left_neg a

private theorem right_distrib_of {L : Type} {add mul : L → L → L}
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (a b c : L) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [hmul_comm, hleft_distrib, hmul_comm c a, hmul_comm c b]

private theorem mul_zero_of {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (a : L) : mul a zero = zero := by
  apply add_left_cancel_of hadd_assoc hzero_add hadd_left_neg (a := mul a zero)
  rw [← hleft_distrib, hzero_add, add_zero_of hadd_comm hzero_add]

private theorem zero_mul_of {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (a : L) : mul zero a = zero := by
  rw [hmul_comm]
  exact mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib a

private theorem mul_neg_of {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (a b : L) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg
  rw [← hleft_distrib, add_right_neg_of hadd_comm hadd_left_neg,
      mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib]

private theorem neg_mul_of {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (a b : L) : mul (neg a) b = neg (mul a b) := by
  rw [hmul_comm, mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib, hmul_comm]

private theorem sigma_zero_of {L : Type} {zero : L} {add : L → L → L} {neg σ : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) : σ zero = zero := by
  apply add_left_cancel_of hadd_assoc hzero_add hadd_left_neg (a := σ zero)
  rw [← hσ_add, hzero_add, add_zero_of hadd_comm hzero_add]

private theorem sigma_neg_of {L : Type} {zero : L} {add : L → L → L} {neg σ : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) (a : L) : σ (neg a) = neg (σ a) := by
  symm
  apply neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg
  rw [← hσ_add, add_right_neg_of hadd_comm hadd_left_neg,
      sigma_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add]

/-! #### Structural Reflective Commutative Non-Unital Ring Normalizer -/

private inductive RExpr : Type
  | zero : RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | mul : RExpr → RExpr → RExpr

private def evalRExpr {L : Type} (zero : L) (add mul : L → L → L) (neg : L → L)
    (env : Nat → L) : RExpr → L
  | .zero => zero
  | .var n => env n
  | .add a b => add (evalRExpr zero add mul neg env a) (evalRExpr zero add mul neg env b)
  | .neg a => neg (evalRExpr zero add mul neg env a)
  | .mul a b => mul (evalRExpr zero add mul neg env a) (evalRExpr zero add mul neg env b)

private def zsmulNat {L : Type} (zero : L) (add : L → L → L) (a : L) : Nat → L
  | 0 => zero
  | n + 1 => add (zsmulNat zero add a n) a

private def zsmulInt {L : Type} (zero : L) (add : L → L → L) (neg : L → L)
    (k : Int) (a : L) : L :=
  match k with
  | Int.ofNat n => zsmulNat zero add a n
  | Int.negSucc n => neg (zsmulNat zero add a (n + 1))

private theorem zsmulNat_add {L : Type} {zero : L} {add : L → L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a) (a : L) (m n : Nat) :
    zsmulNat zero add a (m + n) = add (zsmulNat zero add a m) (zsmulNat zero add a n) := by
  induction n with
  | zero => rw [Nat.add_zero, zsmulNat, add_zero_of hadd_comm hzero_add]
  | succ n ih =>
    rw [Nat.add_succ, zsmulNat, zsmulNat, ih, hadd_assoc]

private theorem zsmulNat_mul {L : Type} {zero : L} {add : L → L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a) (a : L) (m n : Nat) :
    zsmulNat zero add (zsmulNat zero add a m) n = zsmulNat zero add a (m * n) := by
  induction n with
  | zero => simp [zsmulNat]
  | succ n ih =>
    rw [zsmulNat, ih, Nat.mul_succ, zsmulNat_add hadd_assoc hadd_comm hzero_add]

private theorem zsmulInt_neg {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (k : Int) (a : L) :
    zsmulInt zero add neg (-k) a = neg (zsmulInt zero add neg k a) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change zsmulInt zero add neg 0 a = neg (zsmulInt zero add neg 0 a)
      simp [zsmulInt, zsmulNat, neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
    | succ n => rfl
  | negSucc n =>
    change zsmulNat zero add a (n + 1) = neg (neg (zsmulNat zero add a (n + 1)))
    rw [neg_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg]

private theorem zsmulNat_sub_cancel {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (a : L) (m n : Nat) :
    zsmulInt zero add neg ((m : Int) - (n : Int)) a =
      add (zsmulNat zero add a m) (neg (zsmulNat zero add a n)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + d : Nat) : Int) - (n : Int) = Int.ofNat d := by
      change ((n + d : Nat) : Int) - (n : Int) = (d : Int); omega
    rw [hsub]
    change zsmulNat zero add a d = add (zsmulNat zero add a (n + d)) (neg (zsmulNat zero add a n))
    rw [zsmulNat_add hadd_assoc hadd_comm hzero_add,
        hadd_comm (zsmulNat zero add a n), hadd_assoc,
        add_right_neg_of hadd_comm hadd_left_neg, add_zero_of hadd_comm hzero_add]
  · have hlt : m < n := Nat.lt_of_not_ge h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : (m : Int) - ((m + 1 + d : Nat) : Int) = Int.negSucc d := by
      rw [Int.negSucc_eq]; omega
    rw [hsub]
    change neg (zsmulNat zero add a (d + 1)) =
      add (zsmulNat zero add a m) (neg (zsmulNat zero add a (m + 1 + d)))
    rw [show m + 1 + d = m + (d + 1) by omega,
        zsmulNat_add hadd_assoc hadd_comm hzero_add a m (d + 1),
        neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg,
        ← hadd_assoc, add_right_neg_of hadd_comm hadd_left_neg, hzero_add]

private theorem zsmulInt_add {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (k₁ k₂ : Int) (a : L) :
    zsmulInt zero add neg (k₁ + k₂) a =
      add (zsmulInt zero add neg k₁ a) (zsmulInt zero add neg k₂ a) := by
  cases k₁ with
  | ofNat m =>
    cases k₂ with
    | ofNat n =>
      exact zsmulNat_add hadd_assoc hadd_comm hzero_add a m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h]
      exact zsmulNat_sub_cancel hadd_assoc hadd_comm hzero_add hadd_left_neg a m (n + 1)
  | negSucc m =>
    cases k₂ with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, hadd_comm]
      exact zsmulNat_sub_cancel hadd_assoc hadd_comm hzero_add hadd_left_neg a n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change neg (zsmulNat zero add a (m + n + 1 + 1)) =
        add (neg (zsmulNat zero add a (m + 1))) (neg (zsmulNat zero add a (n + 1)))
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by omega,
          zsmulNat_add hadd_assoc hadd_comm hzero_add,
          neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg]

private theorem zsmulNat_mul_left {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (n : Nat) (a b : L) :
    mul (zsmulNat zero add a n) b = zsmulNat zero add (mul a b) n := by
  induction n with
  | zero => exact zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib b
  | succ n ih =>
    rw [zsmulNat, zsmulNat, right_distrib_of hmul_comm hleft_distrib, ih]

private theorem zsmulInt_mul_left {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (k : Int) (a b : L) :
    mul (zsmulInt zero add neg k a) b = zsmulInt zero add neg k (mul a b) := by
  cases k with
  | ofNat n =>
    exact zsmulNat_mul_left hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib n a b
  | negSucc n =>
    simp only [zsmulInt]
    rw [neg_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib,
        zsmulNat_mul_left hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib]

private theorem zsmulInt_mul_right {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (k : Int) (a b : L) :
    mul a (zsmulInt zero add neg k b) = zsmulInt zero add neg k (mul a b) := by
  rw [hmul_comm, zsmulInt_mul_left hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib, hmul_comm]

private theorem zsmulInt_mul_coeff {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (k₁ k₂ : Int) (a : L) :
    zsmulInt zero add neg (k₁ * k₂) a = zsmulInt zero add neg k₂ (zsmulInt zero add neg k₁ a) := by
  cases k₁ with
  | ofNat m =>
    cases k₂ with
    | ofNat n =>
      exact (zsmulNat_mul hadd_assoc hadd_comm hzero_add a m n).symm
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq]
        change (m : Int) * -((n + 1 : Nat) : Int) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, zsmulInt_neg hadd_assoc hadd_comm hzero_add hadd_left_neg]
      simp only [zsmulInt]
      rw [zsmulNat_mul hadd_assoc hadd_comm hzero_add]
  | negSucc m =>
    cases k₂ with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq]
        change -((m + 1 : Nat) : Int) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, zsmulInt_neg hadd_assoc hadd_comm hzero_add hadd_left_neg]
      simp only [zsmulInt]
      clear h
      induction n with
      | zero =>
        simp [zsmulNat, neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
      | succ n ih =>
        rw [zsmulNat, ← ih, Nat.mul_succ,
            zsmulNat_add hadd_assoc hadd_comm hzero_add a ((m + 1) * n) (m + 1),
            neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
        change ((m + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.natCast_mul]
      rw [h]
      simp only [zsmulInt]
      have hstep : ∀ t, zsmulNat zero add (neg (zsmulNat zero add a (m + 1))) t =
          neg (zsmulNat zero add a ((m + 1) * t)) := by
        intro t
        induction t with
        | zero => simp [zsmulNat, neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
        | succ t ih =>
          rw [zsmulNat, ih, Nat.mul_succ,
              zsmulNat_add hadd_assoc hadd_comm hzero_add a ((m + 1) * t) (m + 1),
              neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
      rw [hstep, neg_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg]

private def evalMon {L : Type} (zero : L) (mul : L → L → L) (env : Nat → L) : List Nat → L
  | [] => zero
  | [x] => env x
  | x :: xs => mul (env x) (evalMon zero mul env xs)

private def insertMon (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMon x ys

private def mergeMon : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertMon x (mergeMon xs ys)

private theorem insertMon_ne_nil (x : Nat) (ys : List Nat) : insertMon x ys ≠ [] := by
  cases ys with
  | nil => simp [insertMon]
  | cons y ys => unfold insertMon; split <;> simp

private theorem mergeMon_ne_nil : ∀ xs ys, ys ≠ [] → mergeMon xs ys ≠ [] := by
  intro xs ys hys
  induction xs with
  | nil => exact hys
  | cons x xs _ => exact insertMon_ne_nil x _

private theorem evalMon_insert {L : Type} {zero : L} {mul : L → L → L}
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (env : Nat → L) (x : Nat) :
    ∀ ys, ys ≠ [] → evalMon zero mul env (insertMon x ys) = mul (env x) (evalMon zero mul env ys) := by
  intro ys
  induction ys with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    intro _
    unfold insertMon
    split
    · rfl
    · cases ys with
      | nil =>
        simp [insertMon, evalMon, hmul_comm]
      | cons y' ys' =>
        have hne := insertMon_ne_nil x (y' :: ys')
        cases hm : insertMon x (y' :: ys') with
        | nil => exact absurd hm hne
        | cons z zs =>
          change mul (env y) (evalMon zero mul env (z :: zs)) =
            mul (env x) (mul (env y) (evalMon zero mul env (y' :: ys')))
          rw [← hm, ih (by simp), ← hmul_assoc, hmul_comm (env y), hmul_assoc]

private theorem evalMon_merge {L : Type} {zero : L} {mul : L → L → L}
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (env : Nat → L) :
    ∀ (xs ys : List Nat), xs ≠ [] → ys ≠ [] →
      evalMon zero mul env (mergeMon xs ys) =
        mul (evalMon zero mul env xs) (evalMon zero mul env ys) := by
  intro xs
  induction xs with
  | nil => intro _ h; exact absurd rfl h
  | cons x xs ih =>
    intro ys _ hys
    cases xs with
    | nil =>
      simp only [mergeMon, evalMon]
      exact evalMon_insert hmul_assoc hmul_comm env x ys hys
    | cons x' xs' =>
      change evalMon zero mul env (insertMon x (mergeMon (x' :: xs') ys)) = _
      rw [evalMon_insert hmul_assoc hmul_comm env x _ (mergeMon_ne_nil (x' :: xs') ys hys),
          ih ys (by simp) hys]
      change mul (env x) (mul (evalMon zero mul env (x' :: xs')) (evalMon zero mul env ys)) =
        mul (mul (env x) (evalMon zero mul env (x' :: xs'))) (evalMon zero mul env ys)
      rw [hmul_assoc]

private def cmpMon : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if x > y then .gt
    else cmpMon xs ys

private theorem cmpMon_eq : ∀ xs ys, cmpMon xs ys = .eq → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [cmpMon] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [cmpMon] at h
    | cons y ys =>
      unfold cmpMon at h
      split at h
      · cases h
      · split at h
        · cases h
        · have hxy : x = y := by omega
          rw [hxy, ih ys h]

private def evalPoly {L : Type} (zero : L) (add mul : L → L → L) (neg : L → L)
    (env : Nat → L) : List (List Nat × Int) → L
  | [] => zero
  | (m, c) :: rest => add (zsmulInt zero add neg c (evalMon zero mul env m))
                          (evalPoly zero add mul neg env rest)

private def insertPoly (m : List Nat) (c : Int) :
    List (List Nat × Int) → List (List Nat × Int)
  | [] => if c == 0 then [] else [(m, c)]
  | (m2, c2) :: q =>
    match cmpMon m m2 with
    | .lt => if c == 0 then (m2, c2) :: q else (m, c) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertPoly m c q
    | .eq =>
      let c' := c + c2
      if c' == 0 then q else (m2, c') :: q

private def addPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], q => q
  | (m, c) :: p, q => insertPoly m c (addPoly p q)

private theorem evalPoly_insertPoly {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (env : Nat → L) (m : List Nat) (c : Int) :
    ∀ q, evalPoly zero add mul neg env (insertPoly m c q) =
      add (zsmulInt zero add neg c (evalMon zero mul env m))
          (evalPoly zero add mul neg env q) := by
  intro q
  induction q with
  | nil =>
    simp only [insertPoly]
    by_cases hc : (c == 0) = true
    · rw [if_pos hc, beq_iff_eq.mp hc]
      simp [evalPoly, zsmulInt, zsmulNat, hzero_add]
    · rw [if_neg hc]
      rfl
  | cons mc2 q1 ih =>
    rcases mc2 with ⟨m2, c2⟩
    simp only [insertPoly]
    cases hcmp : cmpMon m m2 with
    | lt =>
      by_cases hc : (c == 0) = true
      · rw [if_pos hc, beq_iff_eq.mp hc]
        change evalPoly zero add mul neg env ((m2, c2) :: q1) =
          add zero (evalPoly zero add mul neg env ((m2, c2) :: q1))
        rw [hzero_add]
      · rw [if_neg hc]
        rfl
    | gt =>
      simp only [evalPoly]
      rw [ih, ← hadd_assoc, hadd_comm (zsmulInt zero add neg c2 (evalMon zero mul env m2)),
          hadd_assoc]
    | eq =>
      have hm : m = m2 := cmpMon_eq m m2 hcmp
      subst hm
      dsimp only
      by_cases hc : (c + c2 == 0) = true
      · rw [if_pos hc]
        have h0 : c + c2 = 0 := beq_iff_eq.mp hc
        simp only [evalPoly]
        rw [← hadd_assoc, ← zsmulInt_add hadd_assoc hadd_comm hzero_add hadd_left_neg, h0]
        change evalPoly zero add mul neg env q1 = add zero (evalPoly zero add mul neg env q1)
        rw [hzero_add]
      · rw [if_neg hc]
        simp only [evalPoly]
        rw [zsmulInt_add hadd_assoc hadd_comm hzero_add hadd_left_neg, hadd_assoc]

private theorem evalPoly_addPoly {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (env : Nat → L) :
    ∀ p q, evalPoly zero add mul neg env (addPoly p q) =
      add (evalPoly zero add mul neg env p) (evalPoly zero add mul neg env q) := by
  intro p
  induction p with
  | nil =>
    intro q
    simp [addPoly, evalPoly, hzero_add]
  | cons mc1 p1 ih =>
    rcases mc1 with ⟨m1, c1⟩
    intro q
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertPoly hadd_assoc hadd_comm hzero_add hadd_left_neg, ih q, hadd_assoc]

private def negPoly : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: p => (m, -c) :: negPoly p

private theorem evalPoly_negPoly {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (env : Nat → L) (p : List (List Nat × Int)) :
    evalPoly zero add mul neg env (negPoly p) = neg (evalPoly zero add mul neg env p) := by
  induction p with
  | nil =>
    simp [negPoly, evalPoly, neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
  | cons mc p ih =>
    rcases mc with ⟨m, c⟩
    simp only [negPoly, evalPoly]
    rw [ih, zsmulInt_neg hadd_assoc hadd_comm hzero_add hadd_left_neg,
        neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg]

private def mulTermPoly (m : List Nat) (c : Int) :
    List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m2, c2) :: q => insertPoly (mergeMon m m2) (c * c2) (mulTermPoly m c q)

private def mulPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: p, q => addPoly (mulTermPoly m c q) (mulPoly p q)

private def allNonEmpty : List (List Nat × Int) → Prop
  | [] => True
  | (m, _) :: p => m ≠ [] ∧ allNonEmpty p

private theorem allNonEmpty_insertPoly (m : List Nat) (hm : m ≠ []) (c : Int) :
    ∀ q, allNonEmpty q → allNonEmpty (insertPoly m c q) := by
  intro q
  induction q with
  | nil =>
    intro _
    simp only [insertPoly]
    split
    · trivial
    · exact ⟨hm, trivial⟩
  | cons mc2 q1 ih =>
    rcases mc2 with ⟨m2, c2⟩
    intro ⟨hm2, hq1⟩
    simp only [insertPoly]
    cases hcmp : cmpMon m m2 with
    | lt =>
      dsimp only
      split
      · exact ⟨hm2, hq1⟩
      · exact ⟨hm, hm2, hq1⟩
    | gt =>
      exact ⟨hm2, ih hq1⟩
    | eq =>
      dsimp only
      split
      · exact hq1
      · exact ⟨hm2, hq1⟩

private theorem allNonEmpty_addPoly :
    ∀ p q, allNonEmpty p → allNonEmpty q → allNonEmpty (addPoly p q) := by
  intro p
  induction p with
  | nil => intro _ _ hq; exact hq
  | cons mc1 p1 ih =>
    rcases mc1 with ⟨m1, c1⟩
    intro q ⟨hm1, hp1⟩ hq
    exact allNonEmpty_insertPoly m1 hm1 c1 _ (ih q hp1 hq)

private theorem allNonEmpty_negPoly : ∀ p, allNonEmpty p → allNonEmpty (negPoly p) := by
  intro p hp
  induction p with
  | nil => trivial
  | cons mc p ih =>
    rcases mc with ⟨m, c⟩
    exact ⟨hp.1, ih hp.2⟩

private theorem allNonEmpty_mulTermPoly (m : List Nat) (c : Int) :
    ∀ q, allNonEmpty q → allNonEmpty (mulTermPoly m c q) := by
  intro q hq
  induction q with
  | nil => trivial
  | cons mc2 q1 ih =>
    rcases mc2 with ⟨m2, c2⟩
    exact allNonEmpty_insertPoly _ (mergeMon_ne_nil m m2 hq.1) (c * c2) _ (ih hq.2)

private theorem allNonEmpty_mulPoly :
    ∀ p q, allNonEmpty p → allNonEmpty q → allNonEmpty (mulPoly p q) := by
  intro p
  induction p with
  | nil => intro _ _ _; trivial
  | cons mc p ih =>
    rcases mc with ⟨m, c⟩
    intro q hp hq
    exact allNonEmpty_addPoly _ _ (allNonEmpty_mulTermPoly m c q hq) (ih q hp.2 hq)

private theorem evalPoly_mulTermPoly {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (env : Nat → L) (m : List Nat) (hm : m ≠ []) (c : Int) :
    ∀ q, allNonEmpty q →
      evalPoly zero add mul neg env (mulTermPoly m c q) =
        mul (zsmulInt zero add neg c (evalMon zero mul env m))
            (evalPoly zero add mul neg env q) := by
  intro q hq
  induction q with
  | nil =>
    simp only [mulTermPoly, evalPoly]
    symm
    exact mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib _
  | cons mc2 q1 ih =>
    rcases mc2 with ⟨m2, c2⟩
    simp only [mulTermPoly, evalPoly]
    rw [evalPoly_insertPoly hadd_assoc hadd_comm hzero_add hadd_left_neg, ih hq.2, hleft_distrib]
    have hprod :
        mul (zsmulInt zero add neg c (evalMon zero mul env m))
            (zsmulInt zero add neg c2 (evalMon zero mul env m2)) =
        zsmulInt zero add neg (c * c2) (evalMon zero mul env (mergeMon m m2)) := by
      rw [zsmulInt_mul_left hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib,
          zsmulInt_mul_right hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib,
          ← zsmulInt_mul_coeff hadd_assoc hadd_comm hzero_add hadd_left_neg,
          evalMon_merge hmul_assoc hmul_comm env m m2 hm hq.1]
      have hcomm : c2 * c = c * c2 := Int.mul_comm c2 c
      rw [hcomm]
    rw [hprod]

private theorem evalPoly_mulPoly {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (env : Nat → L) :
    ∀ p q, allNonEmpty p → allNonEmpty q →
      evalPoly zero add mul neg env (mulPoly p q) =
        mul (evalPoly zero add mul neg env p) (evalPoly zero add mul neg env q) := by
  intro p
  induction p with
  | nil =>
    intro q _ _
    simp only [mulPoly, evalPoly]
    symm
    exact zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib _
  | cons mc p ih =>
    rcases mc with ⟨m, c⟩
    intro q hp hq
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly hadd_assoc hadd_comm hzero_add hadd_left_neg,
        evalPoly_mulTermPoly hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env m hp.1 c q hq,
        ih q hp.2 hq,
        right_distrib_of hmul_comm hleft_distrib]

private def normRExpr : RExpr → List (List Nat × Int)
  | .zero => []
  | .var n => [([n], 1)]
  | .add a b => addPoly (normRExpr a) (normRExpr b)
  | .neg a => negPoly (normRExpr a)
  | .mul a b => mulPoly (normRExpr a) (normRExpr b)

private theorem allNonEmpty_normRExpr : ∀ e, allNonEmpty (normRExpr e) := by
  intro e
  induction e with
  | zero => trivial
  | var _ => exact ⟨by simp, trivial⟩
  | add a b iha ihb => exact allNonEmpty_addPoly _ _ iha ihb
  | neg a iha => exact allNonEmpty_negPoly _ iha
  | mul a b iha ihb => exact allNonEmpty_mulPoly _ _ iha ihb

private theorem evalRExpr_norm {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (env : Nat → L) (e : RExpr) :
    evalRExpr zero add mul neg env e = evalPoly zero add mul neg env (normRExpr e) := by
  induction e with
  | zero => rfl
  | var n =>
    simp [evalRExpr, normRExpr, evalPoly, zsmulInt, zsmulNat, evalMon,
          hzero_add, add_zero_of hadd_comm hzero_add]
  | add a b iha ihb =>
    simp only [evalRExpr, normRExpr]
    rw [iha, ihb, evalPoly_addPoly hadd_assoc hadd_comm hzero_add hadd_left_neg]
  | neg a iha =>
    simp only [evalRExpr, normRExpr]
    rw [iha, evalPoly_negPoly hadd_assoc hadd_comm hzero_add hadd_left_neg]
  | mul a b iha ihb =>
    simp only [evalRExpr, normRExpr]
    rw [iha, ihb,
        evalPoly_mulPoly hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env
          (normRExpr a) (normRExpr b) (allNonEmpty_normRExpr a) (allNonEmpty_normRExpr b)]

private theorem ring_eq_by_norm {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (env : Nat → L) (e1 e2 : RExpr) (h : normRExpr e1 = normRExpr e2) :
    evalRExpr zero add mul neg env e1 = evalRExpr zero add mul neg env e2 := by
  rw [evalRExpr_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib,
      evalRExpr_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib, h]

end CRing

/-! ### 3×3 Matrix Associativity and Determinant Multiplicativity -/

section Matrix3

private theorem matMul3_assoc {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (A B C : Fin 3 → Fin 3 → L) (i j : Fin 3) :
    matMul3 add mul (matMul3 add mul A B) C i j =
      matMul3 add mul A (matMul3 add mul B C) i j := by
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  let env : Nat → L := fun n =>
    match n with
    | 0 => A i f0 | 1 => A i f1 | 2 => A i f2
    | 3 => B f0 f0 | 4 => B f0 f1 | 5 => B f0 f2
    | 6 => B f1 f0 | 7 => B f1 f1 | 8 => B f1 f2
    | 9 => B f2 f0 | 10 => B f2 f1 | 11 => B f2 f2
    | 12 => C f0 j | 13 => C f1 j | _ => C f2 j
  let v := RExpr.var
  let a := RExpr.add
  let m := RExpr.mul
  let lhs : RExpr :=
    a (a (m (a (a (m (v 0) (v 3)) (m (v 1) (v 6))) (m (v 2) (v 9))) (v 12))
         (m (a (a (m (v 0) (v 4)) (m (v 1) (v 7))) (m (v 2) (v 10))) (v 13)))
      (m (a (a (m (v 0) (v 5)) (m (v 1) (v 8))) (m (v 2) (v 11))) (v 14))
  let rhs : RExpr :=
    a (a (m (v 0) (a (a (m (v 3) (v 12)) (m (v 4) (v 13))) (m (v 5) (v 14))))
         (m (v 1) (a (a (m (v 6) (v 12)) (m (v 7) (v 13))) (m (v 8) (v 14)))))
      (m (v 2) (a (a (m (v 9) (v 12)) (m (v 10) (v 13))) (m (v 11) (v 14))))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhs rhs rfl

private def detRows {L : Type} (add : L → L → L) (neg : L → L) (mul : L → L → L)
    (r0 r1 r2 : L × L × L) : L :=
  let pos := add (add (mul r0.1 (mul r1.2.1 r2.2.2)) (mul r0.2.1 (mul r1.2.2 r2.1)))
                 (mul r0.2.2 (mul r1.1 r2.2.1))
  let negT := add (add (mul r0.1 (mul r1.2.2 r2.2.1)) (mul r0.2.1 (mul r1.1 r2.2.2)))
                  (mul r0.2.2 (mul r1.2.1 r2.1))
  add pos (neg negT)

private theorem detRows_add0 {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (p q r1 r2 : L × L × L) :
    detRows add neg mul (cycAdd add p q) r1 r2 =
      add (detRows add neg mul p r1 r2) (detRows add neg mul q r1 r2) := by
  have hrd := right_distrib_of hmul_comm hleft_distrib
  simp only [detRows, cycAdd, hrd]
  let env : Nat → L := fun n =>
    match n with
    | 0 => mul p.1 (mul r1.2.1 r2.2.2) | 1 => mul q.1 (mul r1.2.1 r2.2.2)
    | 2 => mul p.2.1 (mul r1.2.2 r2.1) | 3 => mul q.2.1 (mul r1.2.2 r2.1)
    | 4 => mul p.2.2 (mul r1.1 r2.2.1) | 5 => mul q.2.2 (mul r1.1 r2.2.1)
    | 6 => mul p.1 (mul r1.2.2 r2.2.1) | 7 => mul q.1 (mul r1.2.2 r2.2.1)
    | 8 => mul p.2.1 (mul r1.1 r2.2.2) | 9 => mul q.2.1 (mul r1.1 r2.2.2)
    | 10 => mul p.2.2 (mul r1.2.1 r2.1) | _ => mul q.2.2 (mul r1.2.1 r2.1)
  let v := RExpr.var; let a := RExpr.add; let ng := RExpr.neg
  let lhs := a (a (a (a (v 0) (v 1)) (a (v 2) (v 3))) (a (v 4) (v 5)))
               (ng (a (a (a (v 6) (v 7)) (a (v 8) (v 9))) (a (v 10) (v 11))))
  let rhs := a (a (a (a (v 0) (v 2)) (v 4)) (ng (a (a (v 6) (v 8)) (v 10))))
               (a (a (a (v 1) (v 3)) (v 5)) (ng (a (a (v 7) (v 9)) (v 11))))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhs rhs rfl

private theorem detRows_scale0 {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (c : L) (r0 r1 r2 : L × L × L) :
    detRows add neg mul (cycScale mul c r0) r1 r2 =
      mul c (detRows add neg mul r0 r1 r2) := by
  let env : Nat → L := fun n =>
    match n with
    | 0 => c | 1 => r0.1 | 2 => r0.2.1 | 3 => r0.2.2
    | 4 => r1.1 | 5 => r1.2.1 | 6 => r1.2.2
    | 7 => r2.1 | 8 => r2.2.1 | _ => r2.2.2
  let detE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : RExpr) : RExpr :=
    RExpr.add
      (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y1 z2)) (RExpr.mul x1 (RExpr.mul y2 z0)))
                 (RExpr.mul x2 (RExpr.mul y0 z1)))
      (RExpr.neg
        (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y2 z1)) (RExpr.mul x1 (RExpr.mul y0 z2)))
                   (RExpr.mul x2 (RExpr.mul y1 z0))))
  let v := RExpr.var
  let lhs := detE (RExpr.mul (v 0) (v 1)) (RExpr.mul (v 0) (v 2)) (RExpr.mul (v 0) (v 3))
                  (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
  let rhs := RExpr.mul (v 0) (detE (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhs rhs rfl

private theorem detRows_swap01 {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (r0 r1 r2 : L × L × L) :
    detRows add neg mul r1 r0 r2 = neg (detRows add neg mul r0 r1 r2) := by
  let env : Nat → L := fun n =>
    match n with
    | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
    | 3 => r1.1 | 4 => r1.2.1 | 5 => r1.2.2
    | 6 => r2.1 | 7 => r2.2.1 | _ => r2.2.2
  let detE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : RExpr) : RExpr :=
    RExpr.add
      (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y1 z2)) (RExpr.mul x1 (RExpr.mul y2 z0)))
                 (RExpr.mul x2 (RExpr.mul y0 z1)))
      (RExpr.neg
        (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y2 z1)) (RExpr.mul x1 (RExpr.mul y0 z2)))
                   (RExpr.mul x2 (RExpr.mul y1 z0))))
  let v := RExpr.var
  let lhs := detE (v 3) (v 4) (v 5) (v 0) (v 1) (v 2) (v 6) (v 7) (v 8)
  let rhs := RExpr.neg (detE (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhs rhs rfl

private theorem detRows_swap12 {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (r0 r1 r2 : L × L × L) :
    detRows add neg mul r0 r2 r1 = neg (detRows add neg mul r0 r1 r2) := by
  let env : Nat → L := fun n =>
    match n with
    | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
    | 3 => r1.1 | 4 => r1.2.1 | 5 => r1.2.2
    | 6 => r2.1 | 7 => r2.2.1 | _ => r2.2.2
  let detE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : RExpr) : RExpr :=
    RExpr.add
      (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y1 z2)) (RExpr.mul x1 (RExpr.mul y2 z0)))
                 (RExpr.mul x2 (RExpr.mul y0 z1)))
      (RExpr.neg
        (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y2 z1)) (RExpr.mul x1 (RExpr.mul y0 z2)))
                   (RExpr.mul x2 (RExpr.mul y1 z0))))
  let v := RExpr.var
  let lhs := detE (v 0) (v 1) (v 2) (v 6) (v 7) (v 8) (v 3) (v 4) (v 5)
  let rhs := RExpr.neg (detE (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhs rhs rfl

private theorem detRows_dup01 {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (r0 r2 : L × L × L) :
    detRows add neg mul r0 r0 r2 = zero := by
  let env : Nat → L := fun n =>
    match n with
    | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
    | 3 => r2.1 | 4 => r2.2.1 | _ => r2.2.2
  let detE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : RExpr) : RExpr :=
    RExpr.add
      (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y1 z2)) (RExpr.mul x1 (RExpr.mul y2 z0)))
                 (RExpr.mul x2 (RExpr.mul y0 z1)))
      (RExpr.neg
        (RExpr.add (RExpr.add (RExpr.mul x0 (RExpr.mul y2 z1)) (RExpr.mul x1 (RExpr.mul y0 z2)))
                   (RExpr.mul x2 (RExpr.mul y1 z0))))
  let v := RExpr.var
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
    env (detE (v 0) (v 1) (v 2) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) .zero rfl

private theorem matDet3_mul {L : Type} {zero : L} {add mul : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (A B : Fin 3 → Fin 3 → L) :
    matDet3 add neg mul (matMul3 add mul A B) =
      mul (matDet3 add neg mul A) (matDet3 add neg mul B) := by
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  let b0 : L × L × L := (B f0 f0, B f0 f1, B f0 f2)
  let b1 : L × L × L := (B f1 f0, B f1 f1, B f1 f2)
  let b2 : L × L × L := (B f2 f0, B f2 f1, B f2 f2)
  let rowA (i : Fin 3) : L × L × L :=
    cycAdd add (cycAdd add (cycScale mul (A i f0) b0) (cycScale mul (A i f1) b1))
               (cycScale mul (A i f2) b2)
  have hL : matDet3 add neg mul (matMul3 add mul A B) =
      detRows add neg mul (rowA f0) (rowA f1) (rowA f2) := rfl
  have hB : matDet3 add neg mul B = detRows add neg mul b0 b1 b2 := rfl
  have hAdd0 := detRows_add0 hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  have hSc0 := detRows_scale0 hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  have hSw01 := detRows_swap01 hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  have hSw12 := detRows_swap12 hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  have hDup01 := detRows_dup01 hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  have hNegNeg := neg_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hNegAdd := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hMulNeg := mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
  have hNegZero := neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hAdd1 : ∀ r0 p q r2,
      detRows add neg mul r0 (cycAdd add p q) r2 =
        add (detRows add neg mul r0 p r2) (detRows add neg mul r0 q r2) := by
    intro r0 p q r2
    rw [← hNegNeg (detRows add neg mul r0 (cycAdd add p q) r2), ← hSw01 r0 (cycAdd add p q) r2,
        hAdd0, hSw01 r0 p r2, hSw01 r0 q r2, hNegAdd, hNegNeg, hNegNeg]
  have hSc1 : ∀ c r0 r1 r2,
      detRows add neg mul r0 (cycScale mul c r1) r2 = mul c (detRows add neg mul r0 r1 r2) := by
    intro c r0 r1 r2
    rw [← hNegNeg (detRows add neg mul r0 (cycScale mul c r1) r2), ← hSw01, hSc0, hSw01,
        hMulNeg, hNegNeg]
  have hAdd2 : ∀ r0 r1 p q,
      detRows add neg mul r0 r1 (cycAdd add p q) =
        add (detRows add neg mul r0 r1 p) (detRows add neg mul r0 r1 q) := by
    intro r0 r1 p q
    rw [← hNegNeg (detRows add neg mul r0 r1 (cycAdd add p q)), ← hSw12 r0 r1 (cycAdd add p q),
        hAdd1, hSw12 r0 r1 p, hSw12 r0 r1 q, hNegAdd, hNegNeg, hNegNeg]
  have hSc2 : ∀ c r0 r1 r2,
      detRows add neg mul r0 r1 (cycScale mul c r2) = mul c (detRows add neg mul r0 r1 r2) := by
    intro c r0 r1 r2
    rw [← hNegNeg (detRows add neg mul r0 r1 (cycScale mul c r2)), ← hSw12, hSc1, hSw12,
        hMulNeg, hNegNeg]
  have hDup12 : ∀ r0 r1, detRows add neg mul r0 r1 r1 = zero := by
    intro r0 r1
    rw [← hNegNeg (detRows add neg mul r0 r1 r1), ← hSw01]
    have h1 : detRows add neg mul r1 r0 r1 = neg (detRows add neg mul r1 r1 r0) := hSw12 r1 r1 r0
    rw [h1, hDup01, hNegZero, hNegZero]
  have hDup02 : ∀ r0 r1, detRows add neg mul r0 r1 r0 = zero := by
    intro r0 r1
    rw [← hNegNeg (detRows add neg mul r0 r1 r0), ← hSw12, hDup01, hNegZero]
  let D := detRows add neg mul b0 b1 b2
  have h_b021 : detRows add neg mul b0 b2 b1 = neg D := hSw12 b0 b1 b2
  have h_b102 : detRows add neg mul b1 b0 b2 = neg D := hSw01 b0 b1 b2
  have h_b120 : detRows add neg mul b1 b2 b0 = D := by
    rw [hSw12 b1 b0 b2, h_b102, hNegNeg]
  have h_b201 : detRows add neg mul b2 b0 b1 = D := by
    rw [hSw01 b0 b2 b1, h_b021, hNegNeg]
  have h_b210 : detRows add neg mul b2 b1 b0 = neg D := by
    rw [hSw12 b2 b0 b1, h_b201]
  have hExp : ∀ r0 r1,
      detRows add neg mul r0 r1 (rowA f2) =
        add (add (mul (A f2 f0) (detRows add neg mul r0 r1 b0))
                 (mul (A f2 f1) (detRows add neg mul r0 r1 b1)))
            (mul (A f2 f2) (detRows add neg mul r0 r1 b2)) := by
    intro r0 r1
    dsimp only [rowA]
    rw [hAdd2, hAdd2, hSc2, hSc2, hSc2]
  have hExp1 : ∀ r0,
      detRows add neg mul r0 (rowA f1) (rowA f2) =
        add (add (mul (A f1 f0) (detRows add neg mul r0 b0 (rowA f2)))
                 (mul (A f1 f1) (detRows add neg mul r0 b1 (rowA f2))))
            (mul (A f1 f2) (detRows add neg mul r0 b2 (rowA f2))) := by
    intro r0
    dsimp only [rowA]
    rw [hAdd1, hAdd1, hSc1, hSc1, hSc1]
  rw [hL, hB]
  change detRows add neg mul (rowA f0) (rowA f1) (rowA f2) = mul (matDet3 add neg mul A) D
  have hExp0 :
      detRows add neg mul (rowA f0) (rowA f1) (rowA f2) =
        add (add (mul (A f0 f0) (detRows add neg mul b0 (rowA f1) (rowA f2)))
                 (mul (A f0 f1) (detRows add neg mul b1 (rowA f1) (rowA f2))))
            (mul (A f0 f2) (detRows add neg mul b2 (rowA f1) (rowA f2))) := by
    dsimp only [rowA]
    rw [hAdd0, hAdd0, hSc0, hSc0, hSc0]
  rw [hExp0, hExp1, hExp1, hExp1, hExp, hExp, hExp, hExp, hExp, hExp, hExp, hExp, hExp]
  rw [hDup01, hDup01, hDup01, hDup02, hDup02, hDup02, hDup12, hDup12, hDup12,
      hDup01, hDup01, hDup01, hDup02, hDup02, hDup02, hDup12, hDup12, hDup12,
      hDup01, hDup01, hDup01]
  rw [h_b021, h_b102, h_b120, h_b201, h_b210]
  have hMulZ := mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
  have hAddZ := add_zero_of hadd_comm hzero_add
  simp only [hMulZ, hzero_add, hAddZ]
  let env : Nat → L := fun n =>
    match n with
    | 0 => A f0 f0 | 1 => A f0 f1 | 2 => A f0 f2
    | 3 => A f1 f0 | 4 => A f1 f1 | 5 => A f1 f2
    | 6 => A f2 f0 | 7 => A f2 f1 | 8 => A f2 f2
    | _ => D
  let v := RExpr.var
  let a := RExpr.add
  let ng := RExpr.neg
  let m := RExpr.mul
  let lhsE : RExpr :=
    a (a (m (v 0) (a (m (v 4) (m (v 8) (v 9))) (m (v 5) (m (v 7) (ng (v 9))))))
         (m (v 1) (a (m (v 3) (m (v 8) (ng (v 9)))) (m (v 5) (m (v 6) (v 9))))))
      (m (v 2) (a (m (v 3) (m (v 7) (v 9))) (m (v 4) (m (v 6) (ng (v 9))))))
  let rhsE : RExpr :=
    m (a (a (a (m (v 0) (m (v 4) (v 8))) (m (v 1) (m (v 5) (v 6)))) (m (v 2) (m (v 3) (v 7))))
         (ng (a (a (m (v 0) (m (v 5) (v 7))) (m (v 1) (m (v 3) (v 8)))) (m (v 2) (m (v 4) (v 6))))))
      (v 9)
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhsE rhsE rfl

end Matrix3

/-! ### Part 1 Helpers: Cyclic Algebra Matrix Embedding, Trace, Norm, Adjoint -/

section Part1

private theorem cycMat_mul {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hσ_pi : σ π = π)
    (x y : L × L × L) (i j : Fin 3) :
    cycMat mul σ π (cycMul add mul σ π x y) i j =
      matMul3 add mul (cycMat mul σ π x) (cycMat mul σ π y) i j := by
  have hnorm := ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  let env : Nat → L := fun n =>
    match n with
    | 0 => π
    | 1 => x.1 | 2 => σ x.1 | 3 => σ (σ x.1)
    | 4 => x.2.1 | 5 => σ x.2.1 | 6 => σ (σ x.2.1)
    | 7 => x.2.2 | 8 => σ x.2.2 | 9 => σ (σ x.2.2)
    | 10 => y.1 | 11 => σ y.1 | 12 => σ (σ y.1)
    | 13 => y.2.1 | 14 => σ y.2.1 | 15 => σ (σ y.2.1)
    | 16 => y.2.2 | 17 => σ y.2.2 | _ => σ (σ y.2.2)
  let v := RExpr.var
  let a := RExpr.add
  let m := RExpr.mul
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 =>
    exact hnorm env
      (a (a (m (v 1) (v 10)) (m (v 0) (m (v 4) (v 17)))) (m (v 0) (m (v 7) (v 15))))
      (a (a (m (v 1) (v 10)) (m (v 4) (m (v 0) (v 17)))) (m (v 7) (m (v 0) (v 15)))) rfl
  | 0, 1 =>
    exact hnorm env
      (a (a (m (v 1) (v 13)) (m (v 4) (v 11))) (m (v 0) (m (v 7) (v 18))))
      (a (a (m (v 1) (v 13)) (m (v 4) (v 11))) (m (v 7) (m (v 0) (v 18)))) rfl
  | 0, 2 => rfl
  | 1, 0 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed]
    exact hnorm env
      (m (v 0) (a (a (m (v 2) (v 17)) (m (v 5) (v 15))) (m (v 8) (v 10))))
      (a (a (m (m (v 0) (v 8)) (v 10)) (m (v 2) (m (v 0) (v 17)))) (m (v 5) (m (v 0) (v 15)))) rfl
  | 1, 1 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed, hσ_pi]
    exact hnorm env
      (a (a (m (v 2) (v 11)) (m (v 0) (m (v 5) (v 18)))) (m (v 0) (m (v 8) (v 13))))
      (a (a (m (m (v 0) (v 8)) (v 13)) (m (v 2) (v 11))) (m (v 5) (m (v 0) (v 18)))) rfl
  | 1, 2 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed, hσ_pi]
    exact hnorm env
      (a (a (m (v 2) (v 14)) (m (v 5) (v 12))) (m (v 0) (m (v 8) (v 16))))
      (a (a (m (m (v 0) (v 8)) (v 16)) (m (v 2) (v 14))) (m (v 5) (v 12))) rfl
  | 2, 0 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed, hσ_pi]
    exact hnorm env
      (m (v 0) (a (a (m (v 3) (v 15)) (m (v 6) (v 10))) (m (v 0) (m (v 9) (v 17)))))
      (a (a (m (m (v 0) (v 6)) (v 10)) (m (m (v 0) (v 9)) (m (v 0) (v 17)))) (m (v 3) (m (v 0) (v 15)))) rfl
  | 2, 1 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed]
    exact hnorm env
      (m (v 0) (a (a (m (v 3) (v 18)) (m (v 6) (v 13))) (m (v 9) (v 11))))
      (a (a (m (m (v 0) (v 6)) (v 13)) (m (m (v 0) (v 9)) (v 11))) (m (v 3) (m (v 0) (v 18)))) rfl
  | 2, 2 =>
    simp only [cycMat, cycMul, matMul3, hσ_add, hσ_mul, hσ_cubed, hσ_pi]
    exact hnorm env
      (a (a (m (v 3) (v 12)) (m (v 0) (m (v 6) (v 16)))) (m (v 0) (m (v 9) (v 14))))
      (a (a (m (m (v 0) (v 6)) (v 16)) (m (m (v 0) (v 9)) (v 14))) (m (v 3) (v 12))) rfl
  | iv + 3, _ => omega
  | _, jv + 3 => omega

private theorem cycMat_inj {L : Type} {mul : L → L → L} {σ : L → L} {π : L}
    {x y : L × L × L} (h : ∀ i j, cycMat mul σ π x i j = cycMat mul σ π y i j) : x = y := by
  have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := h ⟨0, by decide⟩ ⟨1, by decide⟩
  have h2 := h ⟨0, by decide⟩ ⟨2, by decide⟩
  simp only [cycMat] at h0 h1 h2
  rcases x with ⟨x0, x1, x2⟩
  rcases y with ⟨y0, y1, y2⟩
  simp only at h0 h1 h2
  rw [h0, h1, h2]

private theorem cycMul_assoc_of {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hσ_pi : σ π = π) (x y z : L × L × L) :
    cycMul add mul σ π (cycMul add mul σ π x y) z =
      cycMul add mul σ π x (cycMul add mul σ π y z) := by
  apply cycMat_inj (mul := mul) (σ := σ) (π := π)
  intro i j
  have hcm := cycMat_mul hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
  rw [hcm, hcm]
  have hL : matMul3 add mul (cycMat mul σ π (cycMul add mul σ π x y)) (cycMat mul σ π z) i j =
      matMul3 add mul (matMul3 add mul (cycMat mul σ π x) (cycMat mul σ π y)) (cycMat mul σ π z) i j := by
    simp only [matMul3, hcm]
  have hR : matMul3 add mul (cycMat mul σ π x) (cycMat mul σ π (cycMul add mul σ π y z)) i j =
      matMul3 add mul (cycMat mul σ π x) (matMul3 add mul (cycMat mul σ π y) (cycMat mul σ π z)) i j := by
    simp only [matMul3, hcm]
  rw [hL, hR]
  exact matMul3_assoc hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib _ _ _ i j

private theorem cycTrd_comm {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hσ_pi : σ π = π) (x y : L × L × L) :
    cycTrd add σ (cycMul add mul σ π x y) = cycTrd add σ (cycMul add mul σ π y x) := by
  simp only [cycTrd, cycMul, hσ_add, hσ_mul, hσ_cubed, hσ_pi]
  let env : Nat → L := fun n =>
    match n with
    | 0 => π
    | 1 => x.1 | 2 => σ x.1 | 3 => σ (σ x.1)
    | 4 => x.2.1 | 5 => σ x.2.1 | 6 => σ (σ x.2.1)
    | 7 => x.2.2 | 8 => σ x.2.2 | 9 => σ (σ x.2.2)
    | 10 => y.1 | 11 => σ y.1 | 12 => σ (σ y.1)
    | 13 => y.2.1 | 14 => σ y.2.1 | 15 => σ (σ y.2.1)
    | 16 => y.2.2 | 17 => σ y.2.2 | _ => σ (σ y.2.2)
  let v := RExpr.var
  let a := RExpr.add
  let m := RExpr.mul
  let lhsE :=
    a (a (a (a (m (v 1) (v 10)) (m (v 0) (m (v 4) (v 17)))) (m (v 0) (m (v 7) (v 15))))
         (a (a (m (v 2) (v 11)) (m (v 0) (m (v 5) (v 18)))) (m (v 0) (m (v 8) (v 13)))))
      (a (a (m (v 3) (v 12)) (m (v 0) (m (v 6) (v 16)))) (m (v 0) (m (v 9) (v 14))))
  let rhsE :=
    a (a (a (a (m (v 10) (v 1)) (m (v 0) (m (v 13) (v 8)))) (m (v 0) (m (v 16) (v 6))))
         (a (a (m (v 11) (v 2)) (m (v 0) (m (v 14) (v 9)))) (m (v 0) (m (v 17) (v 4)))))
      (a (a (m (v 12) (v 3)) (m (v 0) (m (v 15) (v 7)))) (m (v 0) (m (v 18) (v 5))))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhsE rhsE rfl

private theorem cycNrd_eq_matDet3 {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (x : L × L × L) :
    cycNrd add neg mul σ π x = matDet3 add neg mul (cycMat mul σ π x) := by
  let env : Nat → L := fun n =>
    match n with
    | 0 => π
    | 1 => x.1 | 2 => σ x.1 | 3 => σ (σ x.1)
    | 4 => x.2.1 | 5 => σ x.2.1 | 6 => σ (σ x.2.1)
    | 7 => x.2.2 | 8 => σ x.2.2 | _ => σ (σ x.2.2)
  let v := RExpr.var
  let a := RExpr.add
  let ng := RExpr.neg
  let m := RExpr.mul
  let lhsE :=
    a (a (a (m (v 1) (m (v 2) (v 3)))
            (m (v 0) (m (v 4) (m (v 5) (v 6)))))
         (m (m (v 0) (v 0)) (m (v 7) (m (v 8) (v 9)))))
      (ng (m (v 0) (a (a (m (v 1) (m (v 5) (v 9))) (m (v 2) (m (v 6) (v 7))))
                      (m (v 3) (m (v 4) (v 8))))))
  let rhsE :=
    a (a (a (m (v 1) (m (v 2) (v 3)))
            (m (v 4) (m (v 5) (m (v 0) (v 6)))))
         (m (v 7) (m (m (v 0) (v 8)) (m (v 0) (v 9)))))
      (ng (a (a (m (v 1) (m (v 5) (m (v 0) (v 9))))
                (m (v 4) (m (m (v 0) (v 8)) (v 3))))
             (m (v 7) (m (v 2) (m (v 0) (v 6))))))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhsE rhsE rfl

private theorem cycNrd_sigma {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hσ_pi : σ π = π) (x : L × L × L) :
    σ (cycNrd add neg mul σ π x) = cycNrd add neg mul σ π x := by
  have hσ_neg := sigma_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  simp only [cycNrd, fieldNorm, hσ_add, hσ_neg, hσ_mul, hσ_cubed, hσ_pi]
  let env : Nat → L := fun n =>
    match n with
    | 0 => π
    | 1 => x.1 | 2 => σ x.1 | 3 => σ (σ x.1)
    | 4 => x.2.1 | 5 => σ x.2.1 | 6 => σ (σ x.2.1)
    | 7 => x.2.2 | 8 => σ x.2.2 | _ => σ (σ x.2.2)
  let v := RExpr.var; let a := RExpr.add; let ng := RExpr.neg; let m := RExpr.mul
  let lhsE :=
    a (a (a (m (v 2) (m (v 3) (v 1)))
            (m (v 0) (m (v 5) (m (v 6) (v 4)))))
         (m (m (v 0) (v 0)) (m (v 8) (m (v 9) (v 7)))))
      (ng (m (v 0) (a (a (m (v 2) (m (v 6) (v 7))) (m (v 3) (m (v 4) (v 8))))
                      (m (v 1) (m (v 5) (v 9))))))
  let rhsE :=
    a (a (a (m (v 1) (m (v 2) (v 3)))
            (m (v 0) (m (v 4) (m (v 5) (v 6)))))
         (m (m (v 0) (v 0)) (m (v 7) (m (v 8) (v 9)))))
      (ng (m (v 0) (a (a (m (v 1) (m (v 5) (v 9))) (m (v 2) (m (v 6) (v 7))))
                      (m (v 3) (m (v 4) (v 8))))))
  exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env lhsE rhsE rfl

private theorem cycMul_adj_both {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hσ_pi : σ π = π) (x : L × L × L) :
    cycMul add mul σ π x (cycAdj add neg mul σ π x) = cycEmbed zero (cycNrd add neg mul σ π x) ∧
    cycMul add mul σ π (cycAdj add neg mul σ π x) x = cycEmbed zero (cycNrd add neg mul σ π x) := by
  have hσ_neg := sigma_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  have hnorm := ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  let env : Nat → L := fun n =>
    match n with
    | 0 => π
    | 1 => x.1 | 2 => σ x.1 | 3 => σ (σ x.1)
    | 4 => x.2.1 | 5 => σ x.2.1 | 6 => σ (σ x.2.1)
    | 7 => x.2.2 | 8 => σ x.2.2 | _ => σ (σ x.2.2)
  let v := RExpr.var
  let a := RExpr.add
  let ng := RExpr.neg
  let m := RExpr.mul
  let nrdE :=
    a (a (a (m (v 1) (m (v 2) (v 3)))
            (m (v 0) (m (v 4) (m (v 5) (v 6)))))
         (m (m (v 0) (v 0)) (m (v 7) (m (v 8) (v 9)))))
      (ng (m (v 0) (a (a (m (v 1) (m (v 5) (v 9))) (m (v 2) (m (v 6) (v 7))))
                      (m (v 3) (m (v 4) (v 8))))))
  constructor
  · simp only [cycMul, cycAdj, cycEmbed, cycNrd, fieldNorm, hσ_add, hσ_neg, hσ_mul, hσ_cubed, hσ_pi]
    apply Prod.ext
    · exact hnorm env
        (a (a (m (v 1) (a (m (v 2) (v 3)) (ng (m (v 0) (m (v 5) (v 9))))))
              (m (v 0) (m (v 4) (a (m (v 5) (v 6)) (ng (m (v 8) (v 3)))))))
           (m (v 0) (m (v 7) (a (m (v 0) (m (v 9) (v 8))) (ng (m (v 6) (v 2)))))))
        nrdE rfl
    · apply Prod.ext
      · exact hnorm env
          (a (a (m (v 1) (a (m (v 0) (m (v 7) (v 9))) (ng (m (v 4) (v 3)))))
                (m (v 4) (a (m (v 3) (v 1)) (ng (m (v 0) (m (v 6) (v 7)))))))
             (m (v 0) (m (v 7) (a (m (v 6) (v 4)) (ng (m (v 9) (v 1)))))))
          .zero rfl
      · exact hnorm env
          (a (a (m (v 1) (a (m (v 4) (v 5)) (ng (m (v 7) (v 2)))))
                (m (v 4) (a (m (v 0) (m (v 8) (v 7))) (ng (m (v 5) (v 1))))))
             (m (v 7) (a (m (v 1) (v 2)) (ng (m (v 0) (m (v 4) (v 8)))))))
          .zero rfl
  · simp only [cycMul, cycAdj, cycEmbed, cycNrd, fieldNorm]
    apply Prod.ext
    · exact hnorm env
        (a (a (m (a (m (v 2) (v 3)) (ng (m (v 0) (m (v 5) (v 9))))) (v 1))
              (m (v 0) (m (a (m (v 0) (m (v 7) (v 9))) (ng (m (v 4) (v 3)))) (v 8))))
           (m (v 0) (m (a (m (v 4) (v 5)) (ng (m (v 7) (v 2)))) (v 6))))
        nrdE rfl
    · apply Prod.ext
      · exact hnorm env
          (a (a (m (a (m (v 2) (v 3)) (ng (m (v 0) (m (v 5) (v 9))))) (v 4))
                (m (a (m (v 0) (m (v 7) (v 9))) (ng (m (v 4) (v 3)))) (v 2)))
             (m (v 0) (m (a (m (v 4) (v 5)) (ng (m (v 7) (v 2)))) (v 9))))
          .zero rfl
      · exact hnorm env
          (a (a (m (a (m (v 2) (v 3)) (ng (m (v 0) (m (v 5) (v 9))))) (v 7))
                (m (a (m (v 0) (m (v 7) (v 9))) (ng (m (v 4) (v 3)))) (v 5)))
             (m (a (m (v 4) (v 5)) (ng (m (v 7) (v 2)))) (v 3)))
          .zero rfl

end Part1

/-! ### Part 2 Helpers: Strict Ultrametric Inequality and Non-Vanishing Reduced Norm -/

section Part2

private theorem mul_ne_zero_of_inv {L : Type} {zero one : L} {add mul : L → L → L} {neg inv : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hone_mul : ∀ a, mul one a = a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hmul_inv : ∀ a, a ≠ zero → mul a (inv a) = one)
    {a b : L} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro hab
  have h1 := congrArg (fun t => mul t (inv b)) hab
  rw [hmul_assoc, hmul_inv b hb, hmul_comm a one, hone_mul,
      zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib] at h1
  exact ha h1

private theorem sigma_ne_zero {L : Type} {zero : L} {add : L → L → L} {neg σ : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a) {a : L} (ha : a ≠ zero) : σ a ≠ zero := by
  intro h
  have h0 := sigma_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  have : a = zero := by rw [← hσ_cubed a, h, h0, h0]
  exact ha this

private theorem neg_ne_zero {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) {a : L} (ha : a ≠ zero) : neg a ≠ zero := by
  intro h
  have h1 : a = zero := by
    rw [← neg_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg a, h,
        neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg]
  exact ha h1

private theorem ultrametric_strict {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    {val : L → Int}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hval_neg : ∀ a, a ≠ zero → val (neg a) = val a)
    (hval_add : ∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b))
    {a b : L} (ha : a ≠ zero) (hb : b ≠ zero) (hlt : val a < val b) :
    add a b ≠ zero ∧ val (add a b) = val a := by
  have hab : add a b ≠ zero := by
    intro h0
    have hna : neg a = b := neg_eq_of_add_eq_zero hadd_assoc hadd_comm hzero_add hadd_left_neg h0
    have hv : val a = val b := by rw [← hval_neg a ha, hna]
    omega
  refine ⟨hab, ?_⟩
  have hge : val a ≤ val (add a b) := by
    have h1 := hval_add a b ha hb hab
    omega
  have hle : val (add a b) ≤ val a := by
    have hnb : neg b ≠ zero := neg_ne_zero hadd_assoc hadd_comm hzero_add hadd_left_neg hb
    have hsum : add (add a b) (neg b) = a := by
      rw [hadd_assoc, add_right_neg_of hadd_comm hadd_left_neg, add_zero_of hadd_comm hzero_add]
    have h1 := hval_add (add a b) (neg b) hab hnb (by rw [hsum]; exact ha)
    rw [hsum, hval_neg b hb] at h1
    omega
  omega

private theorem ultrametric_add_opt {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    {val : L → Int}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hdec : ∀ a : L, a = zero ∨ a ≠ zero)
    (hval_neg : ∀ a, a ≠ zero → val (neg a) = val a)
    (hval_add : ∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b))
    {a b : L} (ha : a ≠ zero) (hb_strict : b ≠ zero → val a < val b) :
    add a b ≠ zero ∧ val (add a b) = val a := by
  cases hdec b with
  | inl hbz =>
    rw [hbz, add_zero_of hadd_comm hzero_add]
    exact ⟨ha, rfl⟩
  | inr hbne =>
    exact ultrametric_strict hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add ha hbne (hb_strict hbne)

private theorem ultrametric_pair_distinct {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    {val : L → Int}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hval_neg : ∀ a, a ≠ zero → val (neg a) = val a)
    (hval_add : ∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b))
    {a b : L} (ha : a ≠ zero) (hb : b ≠ zero) (hne : val a ≠ val b) :
    add a b ≠ zero ∧ val (add a b) = min (val a) (val b) := by
  by_cases hlt : val a < val b
  · obtain ⟨h1, h2⟩ := ultrametric_strict hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add ha hb hlt
    exact ⟨h1, by omega⟩
  · have hlt2 : val b < val a := by omega
    obtain ⟨h1, h2⟩ := ultrametric_strict hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add hb ha hlt2
    rw [hadd_comm] at h1 h2
    exact ⟨h1, by omega⟩

private theorem cycNrd_ne_zero_val {L : Type} {zero one : L} {add mul : L → L → L}
    {neg inv σ : L → L} {π : L} {val : L → Int}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hone_mul : ∀ a, mul one a = a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hmul_inv : ∀ a, a ≠ zero → mul a (inv a) = one)
    (hdec : ∀ a : L, a = zero ∨ a ≠ zero)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (hσ_cubed : ∀ a, σ (σ (σ a)) = a)
    (hval_mul : ∀ a b, a ≠ zero → b ≠ zero → val (mul a b) = val a + val b)
    (hval_neg : ∀ a, a ≠ zero → val (neg a) = val a)
    (hval_add : ∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b))
    (hval_σ : ∀ a, a ≠ zero → val (σ a) = val a)
    (hπ_ne : π ≠ zero) (hπ_val : val π % 3 = 1)
    {x : L × L × L} (hx : x ≠ cycZero zero) :
    cycNrd add neg mul σ π x ≠ zero := by
  have hmul_ne : ∀ {a b : L}, a ≠ zero → b ≠ zero → mul a b ≠ zero :=
    fun ha hb => mul_ne_zero_of_inv hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hone_mul hleft_distrib hmul_inv ha hb
  have hσ_ne : ∀ {a : L}, a ≠ zero → σ a ≠ zero :=
    fun ha => sigma_ne_zero hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add hσ_cubed ha
  have hσ_zero := sigma_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  have hmul_z := mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
  have hzero_m := zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib
  have hadd_z := add_zero_of hadd_comm hzero_add
  have hneg_z := neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hfn_ne : ∀ a, a ≠ zero → fieldNorm mul σ a ≠ zero ∧ val (fieldNorm mul σ a) = 3 * val a := by
    intro a ha
    have ha1 := hσ_ne ha
    have ha2 := hσ_ne ha1
    have h12 := hmul_ne ha1 ha2
    have hne := hmul_ne ha h12
    refine ⟨hne, ?_⟩
    unfold fieldNorm
    rw [hval_mul a _ ha h12, hval_mul (σ a) _ ha1 ha2, hval_σ _ ha1, hval_σ _ ha]
    omega
  have hfn_z : fieldNorm mul σ zero = zero := by
    unfold fieldNorm
    exact hzero_m _
  rcases x with ⟨x0, x1, x2⟩
  dsimp only [cycNrd]
  let n0 := fieldNorm mul σ x0
  let n1 := mul π (fieldNorm mul σ x1)
  let n2 := mul (mul π π) (fieldNorm mul σ x2)
  let c0 := mul x0 (mul (σ x1) (σ (σ x2)))
  let c1 := mul (σ x0) (mul (σ (σ x1)) x2)
  let c2 := mul (σ (σ x0)) (mul x1 (σ x2))
  let cross := mul π (add (add c0 c1) c2)
  change add (add (add n0 n1) n2) (neg cross) ≠ zero
  have hcross_z0 : x0 = zero → cross = zero := by
    intro h
    simp only [cross, c0, c1, c2, h, hσ_zero, hzero_m, hzero_add, hmul_z]
  have hcross_z1 : x1 = zero → cross = zero := by
    intro h
    simp only [cross, c0, c1, c2, h, hσ_zero, hzero_m, hmul_z, hzero_add]
  have hcross_z2 : x2 = zero → cross = zero := by
    intro h
    simp only [cross, c0, c1, c2, h, hσ_zero, hmul_z, hzero_add]
  cases hdec x0 with
  | inl hx0 =>
    have hn0z : n0 = zero := by simp only [n0, hx0, hfn_z]
    have hcz : cross = zero := hcross_z0 hx0
    rw [hn0z, hzero_add, hcz, hneg_z, hadd_z]
    cases hdec x1 with
    | inl hx1 =>
      have hn1z : n1 = zero := by simp only [n1, hx1, hfn_z, hmul_z]
      rw [hn1z, hzero_add]
      cases hdec x2 with
      | inl hx2 =>
        exfalso; apply hx; simp [cycZero, hx0, hx1, hx2]
      | inr hx2 =>
        exact hmul_ne (hmul_ne hπ_ne hπ_ne) (hfn_ne x2 hx2).1
    | inr hx1 =>
      have ⟨hfn1, hv1⟩ := hfn_ne x1 hx1
      have hn1_ne := hmul_ne hπ_ne hfn1
      cases hdec x2 with
      | inl hx2 =>
        have hn2z : n2 = zero := by simp only [n2, hx2, hfn_z, hmul_z]
        rw [hn2z, hadd_z]; exact hn1_ne
      | inr hx2 =>
        have ⟨hfn2, hv2⟩ := hfn_ne x2 hx2
        have hπ2_ne := hmul_ne hπ_ne hπ_ne
        have hn2_ne := hmul_ne hπ2_ne hfn2
        have hvn1 : val n1 = val π + 3 * val x1 := by rw [hval_mul π _ hπ_ne hfn1, hv1]
        have hvn2 : val n2 = val π + val π + 3 * val x2 := by
          rw [hval_mul _ _ hπ2_ne hfn2, hval_mul π π hπ_ne hπ_ne, hv2]
        have hdist : val n1 ≠ val n2 := by omega
        exact (ultrametric_pair_distinct hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add hn1_ne hn2_ne hdist).1
  | inr hx0 =>
    have ⟨hfn0, hv0⟩ := hfn_ne x0 hx0
    have hn0_ne : n0 ≠ zero := hfn0
    have hvn0 : val n0 = 3 * val x0 := hv0
    cases hdec x1 with
    | inl hx1 =>
      have hn1z : n1 = zero := by simp only [n1, hx1, hfn_z, hmul_z]
      have hcz : cross = zero := hcross_z1 hx1
      rw [hn1z, hadd_z, hcz, hneg_z, hadd_z]
      cases hdec x2 with
      | inl hx2 =>
        have hn2z : n2 = zero := by simp only [n2, hx2, hfn_z, hmul_z]
        rw [hn2z, hadd_z]; exact hn0_ne
      | inr hx2 =>
        have ⟨hfn2, hv2⟩ := hfn_ne x2 hx2
        have hπ2_ne := hmul_ne hπ_ne hπ_ne
        have hn2_ne : n2 ≠ zero := hmul_ne hπ2_ne hfn2
        have hvn2 : val n2 = val π + val π + 3 * val x2 := by
          rw [hval_mul _ _ hπ2_ne hfn2, hval_mul π π hπ_ne hπ_ne, hv2]
        have hdist : val n0 ≠ val n2 := by omega
        exact (ultrametric_pair_distinct hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add hn0_ne hn2_ne hdist).1
    | inr hx1 =>
      have ⟨hfn1, hv1⟩ := hfn_ne x1 hx1
      have hn1_ne : n1 ≠ zero := hmul_ne hπ_ne hfn1
      have hvn1 : val n1 = val π + 3 * val x1 := by rw [hval_mul π _ hπ_ne hfn1, hv1]
      have hdist01 : val n0 ≠ val n1 := by omega
      have h01 := ultrametric_pair_distinct hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add hn0_ne hn1_ne hdist01
      have h01_ne : add n0 n1 ≠ zero := h01.1
      have hv01 : val (add n0 n1) = min (val n0) (val n1) := h01.2
      cases hdec x2 with
      | inl hx2 =>
        have hn2z : n2 = zero := by simp only [n2, hx2, hfn_z, hmul_z]
        have hcz : cross = zero := hcross_z2 hx2
        rw [hn2z, hadd_z, hcz, hneg_z, hadd_z]; exact h01_ne
      | inr hx2 =>
        have ⟨hfn2, hv2⟩ := hfn_ne x2 hx2
        have hπ2_ne := hmul_ne hπ_ne hπ_ne
        have hn2_ne : n2 ≠ zero := hmul_ne hπ2_ne hfn2
        have hvn2 : val n2 = val π + val π + 3 * val x2 := by
          rw [hval_mul _ _ hπ2_ne hfn2, hval_mul π π hπ_ne hπ_ne, hv2]
        have hdist012 : val (add n0 n1) ≠ val n2 := by omega
        have h012 := ultrametric_pair_distinct hadd_assoc hadd_comm hzero_add hadd_left_neg hval_neg hval_add h01_ne hn2_ne hdist012
        have h012_ne : add (add n0 n1) n2 ≠ zero := h012.1
        have hv012 : val (add (add n0 n1) n2) = min (val (add n0 n1)) (val n2) := h012.2
        have hvc0 : c0 ≠ zero ∧ val c0 = val x0 + val x1 + val x2 := by
          have h1 := hσ_ne hx1
          have h2 := hσ_ne (hσ_ne hx2)
          have h12 := hmul_ne h1 h2
          refine ⟨hmul_ne hx0 h12, ?_⟩
          simp only [c0]
          rw [hval_mul x0 _ hx0 h12, hval_mul _ _ h1 h2, hval_σ _ hx1, hval_σ _ (hσ_ne hx2), hval_σ _ hx2]
          omega
        have hvc1 : c1 ≠ zero ∧ val c1 = val x0 + val x1 + val x2 := by
          have h0 := hσ_ne hx0
          have h1 := hσ_ne (hσ_ne hx1)
          have h12 := hmul_ne h1 hx2
          refine ⟨hmul_ne h0 h12, ?_⟩
          simp only [c1]
          rw [hval_mul _ _ h0 h12, hval_mul _ _ h1 hx2, hval_σ _ hx0, hval_σ _ (hσ_ne hx1), hval_σ _ hx1]
          omega
        have hvc2 : c2 ≠ zero ∧ val c2 = val x0 + val x1 + val x2 := by
          have h0 := hσ_ne (hσ_ne hx0)
          have h2 := hσ_ne hx2
          have h12 := hmul_ne hx1 h2
          refine ⟨hmul_ne h0 h12, ?_⟩
          simp only [c2]
          rw [hval_mul _ _ h0 h12, hval_mul _ _ hx1 h2, hval_σ _ (hσ_ne hx0), hval_σ _ hx0, hval_σ _ hx2]
          omega
        have hneg_cross_strict : neg cross ≠ zero → val (add (add n0 n1) n2) < val (neg cross) := by
          intro hnc
          have hcr_ne : cross ≠ zero := by
            intro h0; exact hnc (by rw [h0, hneg_z])
          have hsum_ne : add (add c0 c1) c2 ≠ zero := by
            intro h0; exact hcr_ne (by simp only [cross, h0, hmul_z])
          have hval_sum : val x0 + val x1 + val x2 ≤ val (add (add c0 c1) c2) := by
            cases hdec (add c0 c1) with
            | inl h01z =>
              rw [h01z, hzero_add]
              omega
            | inr h01ne =>
              have h1 := hval_add c0 c1 hvc0.1 hvc1.1 h01ne
              have h2 := hval_add (add c0 c1) c2 h01ne hvc2.1 hsum_ne
              omega
          have hval_cr : val (neg cross) = val π + val (add (add c0 c1) c2) := by
            rw [hval_neg cross hcr_ne]
            exact hval_mul π _ hπ_ne hsum_ne
          have hdist02 : val n0 ≠ val n2 := by omega
          have hdist12 : val n1 ≠ val n2 := by omega
          omega
        exact (ultrametric_add_opt hadd_assoc hadd_comm hzero_add hadd_left_neg hdec hval_neg hval_add h012_ne hneg_cross_strict).1

end Part2

/-! ### Part 3 Helpers: Lie Algebra `sl(1, D)`, Killing Form, and Alternating Trilinear Form -/

section Part3

private theorem cycMul_add_left {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) (x y z : L × L × L) :
    cycMul add mul σ π x (cycAdd add y z) =
      cycAdd add (cycMul add mul σ π x y) (cycMul add mul σ π x z) := by
  have hnorm := ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  let env : Nat → L := fun n =>
    match n with
    | 0 => π | 1 => x.1 | 2 => x.2.1 | 3 => x.2.2
    | 4 => y.1 | 5 => σ y.1 | 6 => σ (σ y.1)
    | 7 => y.2.1 | 8 => σ y.2.1 | 9 => σ (σ y.2.1)
    | 10 => y.2.2 | 11 => σ y.2.2 | 12 => σ (σ y.2.2)
    | 13 => z.1 | 14 => σ z.1 | 15 => σ (σ z.1)
    | 16 => z.2.1 | 17 => σ z.2.1 | 18 => σ (σ z.2.1)
    | 19 => z.2.2 | 20 => σ z.2.2 | _ => σ (σ z.2.2)
  let v := RExpr.var; let a := RExpr.add; let m := RExpr.mul
  simp only [cycMul, cycAdd, hσ_add]
  apply Prod.ext
  · exact hnorm env
      (a (a (m (v 1) (a (v 4) (v 13))) (m (v 0) (m (v 2) (a (v 11) (v 20)))))
         (m (v 0) (m (v 3) (a (v 9) (v 18)))))
      (a (a (a (m (v 1) (v 4)) (m (v 0) (m (v 2) (v 11)))) (m (v 0) (m (v 3) (v 9))))
         (a (a (m (v 1) (v 13)) (m (v 0) (m (v 2) (v 20)))) (m (v 0) (m (v 3) (v 18))))) rfl
  · apply Prod.ext
    · exact hnorm env
        (a (a (m (v 1) (a (v 7) (v 16))) (m (v 2) (a (v 5) (v 14))))
           (m (v 0) (m (v 3) (a (v 12) (v 21)))))
        (a (a (a (m (v 1) (v 7)) (m (v 2) (v 5))) (m (v 0) (m (v 3) (v 12))))
           (a (a (m (v 1) (v 16)) (m (v 2) (v 14))) (m (v 0) (m (v 3) (v 21))))) rfl
    · exact hnorm env
        (a (a (m (v 1) (a (v 10) (v 19))) (m (v 2) (a (v 8) (v 17))))
           (m (v 3) (a (v 6) (v 15))))
        (a (a (a (m (v 1) (v 10)) (m (v 2) (v 8))) (m (v 3) (v 6)))
           (a (a (m (v 1) (v 19)) (m (v 2) (v 17))) (m (v 3) (v 15)))) rfl

private theorem cycMul_add_right {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (x y z : L × L × L) :
    cycMul add mul σ π (cycAdd add x y) z =
      cycAdd add (cycMul add mul σ π x z) (cycMul add mul σ π y z) := by
  have hnorm := ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
  let env : Nat → L := fun n =>
    match n with
    | 0 => π | 1 => x.1 | 2 => x.2.1 | 3 => x.2.2
    | 4 => y.1 | 5 => y.2.1 | 6 => y.2.2
    | 7 => z.1 | 8 => σ z.1 | 9 => σ (σ z.1)
    | 10 => z.2.1 | 11 => σ z.2.1 | 12 => σ (σ z.2.1)
    | 13 => z.2.2 | 14 => σ z.2.2 | _ => σ (σ z.2.2)
  let v := RExpr.var; let a := RExpr.add; let m := RExpr.mul
  simp only [cycMul, cycAdd]
  apply Prod.ext
  · exact hnorm env
      (a (a (m (a (v 1) (v 4)) (v 7)) (m (v 0) (m (a (v 2) (v 5)) (v 14))))
         (m (v 0) (m (a (v 3) (v 6)) (v 12))))
      (a (a (a (m (v 1) (v 7)) (m (v 0) (m (v 2) (v 14)))) (m (v 0) (m (v 3) (v 12))))
         (a (a (m (v 4) (v 7)) (m (v 0) (m (v 5) (v 14)))) (m (v 0) (m (v 6) (v 12))))) rfl
  · apply Prod.ext
    · exact hnorm env
        (a (a (m (a (v 1) (v 4)) (v 10)) (m (a (v 2) (v 5)) (v 8)))
           (m (v 0) (m (a (v 3) (v 6)) (v 15))))
        (a (a (a (m (v 1) (v 10)) (m (v 2) (v 8))) (m (v 0) (m (v 3) (v 15))))
           (a (a (m (v 4) (v 10)) (m (v 5) (v 8))) (m (v 0) (m (v 6) (v 15))))) rfl
    · exact hnorm env
        (a (a (m (a (v 1) (v 4)) (v 13)) (m (a (v 2) (v 5)) (v 11)))
           (m (a (v 3) (v 6)) (v 9)))
        (a (a (a (m (v 1) (v 13)) (m (v 2) (v 11))) (m (v 3) (v 9)))
           (a (a (m (v 4) (v 13)) (m (v 5) (v 11))) (m (v 6) (v 9)))) rfl

private theorem cycMul_neg_left {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) (x y : L × L × L) :
    cycMul add mul σ π (cycNeg neg x) y = cycNeg neg (cycMul add mul σ π x y) := by
  have hna := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hnm := neg_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib
  have hmn := mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
  simp [cycMul, cycNeg, hna, hnm, hmn]

private theorem cycMul_neg_right {L : Type} {zero : L} {add mul : L → L → L} {neg σ : L → L} {π : L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) (x y : L × L × L) :
    cycMul add mul σ π x (cycNeg neg y) = cycNeg neg (cycMul add mul σ π x y) := by
  have hna := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hmn := mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
  have hσn := sigma_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  simp [cycMul, cycNeg, hna, hmn, hσn]

private theorem cycTrd_add {L : Type} {add : L → L → L} {σ : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) (x y : L × L × L) :
    cycTrd add σ (cycAdd add x y) = add (cycTrd add σ x) (cycTrd add σ y) := by
  simp only [cycTrd, cycAdd, hσ_add]
  have h4 : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d) := by
    intro a b c d
    rw [hadd_assoc, ← hadd_assoc b c d, hadd_comm b c, hadd_assoc, ← hadd_assoc]
  rw [h4 x.1 y.1 (σ x.1) (σ y.1), h4]

private theorem cycTrd_neg {L : Type} {zero : L} {add : L → L → L} {neg σ : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero)
    (hσ_add : ∀ a b, σ (add a b) = add (σ a) (σ b)) (x : L × L × L) :
    cycTrd add σ (cycNeg neg x) = neg (cycTrd add σ x) := by
  have hna := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  have hσn := sigma_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
  simp [cycTrd, cycNeg, hna, hσn]

private theorem scaleSix_neg {L : Type} {zero : L} {add : L → L → L} {neg : L → L}
    (hadd_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hadd_comm : ∀ a b, add a b = add b a)
    (hzero_add : ∀ a, add zero a = a)
    (hadd_left_neg : ∀ a, add (neg a) a = zero) (a : L) :
    scaleSix add (neg a) = neg (scaleSix add a) := by
  have hna := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
  simp [scaleSix, hna]

private theorem scaleSix_mul {L : Type} {add mul : L → L → L}
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) (c a : L) :
    scaleSix add (mul c a) = mul c (scaleSix add a) := by
  simp [scaleSix, hleft_distrib]

private theorem cycMul_scale_left {L : Type} {add mul : L → L → L} {σ : L → L} {π : L}
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (c : L) (x y : L × L × L) :
    cycMul add mul σ π (cycScale mul c x) y = cycScale mul c (cycMul add mul σ π x y) := by
  simp only [cycMul, cycScale, hleft_distrib, hmul_assoc]
  have hsw : ∀ u, mul π (mul c u) = mul c (mul π u) := by
    intro u; rw [← hmul_assoc, hmul_comm π c, hmul_assoc]
  simp [hsw]

private theorem cycMul_scale_right {L : Type} {add mul : L → L → L} {σ : L → L} {π : L}
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_comm : ∀ a b, mul a b = mul b a)
    (hleft_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hσ_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (c : L) (hc : σ c = c) (x y : L × L × L) :
    cycMul add mul σ π x (cycScale mul c y) = cycScale mul c (cycMul add mul σ π x y) := by
  simp only [cycMul, cycScale, hσ_mul, hc, hleft_distrib]
  have h1 : ∀ a b, mul a (mul c b) = mul c (mul a b) := by
    intro a b; rw [← hmul_assoc, hmul_comm a c, hmul_assoc]
  simp [h1]

end Part3

/-! ### Part 4 Helpers: Concrete Cubic Ring `O₇ = ℤ[t]/(t³ + t² - 2t - 1)` and Mod-2 Descent -/

section Part4

private def mod2O7 (a : Int × Int × Int) : Int × Int × Int :=
  (a.1 % 2, a.2.1 % 2, a.2.2 % 2)

private theorem mod2O7_idem (a : Int × Int × Int) : mod2O7 (mod2O7 a) = mod2O7 a := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [mod2O7, Int.emod_emod]

private theorem sigmaO7_mod2 (a : Int × Int × Int) :
    mod2O7 (sigmaO7 a) = mod2O7 (sigmaO7 (mod2O7 a)) := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [mod2O7, sigmaO7, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

private theorem mulO7_mod2 (a b : Int × Int × Int) :
    mod2O7 (mulO7 a b) = mod2O7 (mulO7 (mod2O7 a) (mod2O7 b)) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  simp only [mod2O7, mulO7, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod]
  · simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod]
  · simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod]

private theorem normO7_mod2_check (r0 r1 r2 : Int)
    (h0 : r0 = 0 ∨ r0 = 1) (h1 : r1 = 0 ∨ r1 = 1) (h2 : r2 = 0 ∨ r2 = 1)
    (h : (fieldNorm mulO7 sigmaO7 (r0, r1, r2)).1 % 2 = 0) :
    r0 = 0 ∧ r1 = 0 ∧ r2 = 0 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  all_goals (exfalso; revert h; decide)

private theorem normO7_mod2 (a : Int × Int × Int)
    (h : (fieldNorm mulO7 sigmaO7 a).1 % 2 = 0) :
    a.1 % 2 = 0 ∧ a.2.1 % 2 = 0 ∧ a.2.2 % 2 = 0 := by
  have hfn_mod : mod2O7 (fieldNorm mulO7 sigmaO7 a) =
      mod2O7 (fieldNorm mulO7 sigmaO7 (mod2O7 a)) := by
    have hs1 : mod2O7 (sigmaO7 a) = mod2O7 (sigmaO7 (mod2O7 a)) := sigmaO7_mod2 a
    have hs2 : mod2O7 (sigmaO7 (sigmaO7 a)) = mod2O7 (sigmaO7 (sigmaO7 (mod2O7 a))) := by
      rw [sigmaO7_mod2 (sigmaO7 a), hs1, ← sigmaO7_mod2 (sigmaO7 (mod2O7 a))]
    have hm1 : mod2O7 (mulO7 (sigmaO7 a) (sigmaO7 (sigmaO7 a))) =
        mod2O7 (mulO7 (sigmaO7 (mod2O7 a)) (sigmaO7 (sigmaO7 (mod2O7 a)))) := by
      rw [mulO7_mod2 (sigmaO7 a), hs1, hs2, ← mulO7_mod2 (sigmaO7 (mod2O7 a))]
    unfold fieldNorm
    rw [mulO7_mod2 a, hm1]
    symm
    rw [mulO7_mod2 (mod2O7 a), mod2O7_idem]
  have hmod1 : (fieldNorm mulO7 sigmaO7 a).1 % 2 = (fieldNorm mulO7 sigmaO7 (mod2O7 a)).1 % 2 :=
    congrArg Prod.fst hfn_mod
  rw [hmod1] at h
  exact normO7_mod2_check (a.1 % 2) (a.2.1 % 2) (a.2.2 % 2) (by omega) (by omega) (by omega) h

private def dblO7 (a : Int × Int × Int) : Int × Int × Int :=
  (2 * a.1, 2 * a.2.1, 2 * a.2.2)

private theorem addO7_dbl (a b : Int × Int × Int) :
    addO7 (dblO7 a) (dblO7 b) = dblO7 (addO7 a b) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  simp only [addO7, dblO7, Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩

private theorem negO7_dbl (a : Int × Int × Int) :
    negO7 (dblO7 a) = dblO7 (negO7 a) := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [negO7, dblO7, Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩

private theorem mulO7_dbl_left (a b : Int × Int × Int) :
    mulO7 (dblO7 a) b = dblO7 (mulO7 a b) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  simp only [mulO7, dblO7, Prod.mk.injEq, Int.mul_assoc]
  refine ⟨by omega, by omega, by omega⟩

private theorem mulO7_dbl_right (a b : Int × Int × Int) :
    mulO7 a (dblO7 b) = dblO7 (mulO7 a b) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  have h2 : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
  simp only [mulO7, dblO7, Prod.mk.injEq, h2]
  refine ⟨by omega, by omega, by omega⟩

private theorem sigmaO7_dbl (a : Int × Int × Int) :
    sigmaO7 (dblO7 a) = dblO7 (sigmaO7 a) := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [sigmaO7, dblO7, Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩

private theorem fieldNormO7_dbl (a : Int × Int × Int) :
    fieldNorm mulO7 sigmaO7 (dblO7 a) = dblO7 (dblO7 (dblO7 (fieldNorm mulO7 sigmaO7 a))) := by
  unfold fieldNorm
  rw [sigmaO7_dbl, sigmaO7_dbl, mulO7_dbl_left, mulO7_dbl_right, mulO7_dbl_right,
      mulO7_dbl_left, mulO7_dbl_right]

private theorem mulO7_pi7 (a : Int × Int × Int) : mulO7 (2, 0, 0) a = dblO7 a := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [mulO7, dblO7, Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩

private def sizeO7 (x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : Nat :=
  x.1.1.natAbs + x.1.2.1.natAbs + x.1.2.2.natAbs +
  x.2.1.1.natAbs + x.2.1.2.1.natAbs + x.2.1.2.2.natAbs +
  x.2.2.1.natAbs + x.2.2.2.1.natAbs + x.2.2.2.2.natAbs

private theorem sizeO7_eq_zero {x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)}
    (h : sizeO7 x = 0) : x = cycZero (0, 0, 0) := by
  rcases x with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩⟩
  simp only [sizeO7, Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private theorem sizeO7_dbl (y0 y1 y2 : Int × Int × Int) :
    sizeO7 (dblO7 y0, dblO7 y1, dblO7 y2) = 2 * sizeO7 (y0, y1, y2) := by
  rcases y0 with ⟨a0, a1, a2⟩; rcases y1 with ⟨b0, b1, b2⟩; rcases y2 with ⟨c0, c1, c2⟩
  have h2 : ∀ z : Int, (2 * z).natAbs = 2 * z.natAbs := fun z => Int.natAbs_mul 2 z
  simp only [sizeO7, dblO7, h2]
  omega

private theorem cycNrdO7_eq_zero_aux :
    ∀ n (x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)),
      sizeO7 x ≤ n →
      cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) x = (0, 0, 0) →
      x = cycZero (0, 0, 0) := by
  intro n
  induction n with
  | zero =>
    intro x hsz _
    exact sizeO7_eq_zero (Nat.le_zero.mp hsz)
  | succ n ih =>
    intro x hsz hnrd
    rcases x with ⟨x0, x1, x2⟩
    have hpi2 : mulO7 (2, 0, 0) (2, 0, 0) = dblO7 (2, 0, 0) := mulO7_pi7 (2, 0, 0)
    -- Step 1: 2 divides x0
    have hx0_even : (fieldNorm mulO7 sigmaO7 x0).1 % 2 = 0 := by
      have h1 := congrArg Prod.fst hnrd
      dsimp only [cycNrd] at h1
      rw [hpi2, mulO7_pi7, mulO7_dbl_left, mulO7_pi7, mulO7_pi7] at h1
      simp only [addO7, negO7, dblO7] at h1
      omega
    have ⟨h00, h01, h02⟩ := normO7_mod2 x0 hx0_even
    let y0 : Int × Int × Int := (x0.1 / 2, x0.2.1 / 2, x0.2.2 / 2)
    have hx0_eq : x0 = dblO7 y0 := by
      rcases x0 with ⟨a0, a1, a2⟩; dsimp only [y0, dblO7] at *
      simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩
    -- Step 2: 2 divides x1
    have hx1_even : (fieldNorm mulO7 sigmaO7 x1).1 % 2 = 0 := by
      have h1 := congrArg Prod.fst hnrd
      rw [hx0_eq] at h1
      dsimp only [cycNrd] at h1
      rw [hpi2, mulO7_pi7, mulO7_dbl_left, mulO7_pi7, mulO7_pi7] at h1
      simp only [fieldNormO7_dbl, sigmaO7_dbl, mulO7_dbl_left] at h1
      simp only [addO7, negO7, dblO7] at h1
      omega
    have ⟨h10, h11, h12⟩ := normO7_mod2 x1 hx1_even
    let y1 : Int × Int × Int := (x1.1 / 2, x1.2.1 / 2, x1.2.2 / 2)
    have hx1_eq : x1 = dblO7 y1 := by
      rcases x1 with ⟨b0, b1, b2⟩; dsimp only [y1, dblO7] at *
      simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩
    -- Step 3: 2 divides x2
    have hx2_even : (fieldNorm mulO7 sigmaO7 x2).1 % 2 = 0 := by
      have h1 := congrArg Prod.fst hnrd
      rw [hx0_eq, hx1_eq] at h1
      dsimp only [cycNrd] at h1
      rw [hpi2, mulO7_pi7, mulO7_dbl_left, mulO7_pi7, mulO7_pi7] at h1
      simp only [fieldNormO7_dbl, sigmaO7_dbl, mulO7_dbl_left, mulO7_dbl_right] at h1
      simp only [addO7, negO7, dblO7] at h1
      omega
    have ⟨h20, h21, h22⟩ := normO7_mod2 x2 hx2_even
    let y2 : Int × Int × Int := (x2.1 / 2, x2.2.1 / 2, x2.2.2 / 2)
    have hx2_eq : x2 = dblO7 y2 := by
      rcases x2 with ⟨c0, c1, c2⟩; dsimp only [y2, dblO7] at *
      simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩
    -- Step 4: cycNrd (y0, y1, y2) = (0, 0, 0)
    have hnrd_y : cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (y0, y1, y2) = (0, 0, 0) := by
      have hscaled : cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (dblO7 y0, dblO7 y1, dblO7 y2) =
          dblO7 (dblO7 (dblO7 (cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (y0, y1, y2)))) := by
        dsimp only [cycNrd]
        simp only [fieldNormO7_dbl, sigmaO7_dbl, mulO7_dbl_left, mulO7_dbl_right, addO7_dbl, negO7_dbl]
      rw [hx0_eq, hx1_eq, hx2_eq, hscaled] at hnrd
      have h1 := congrArg Prod.fst hnrd
      have h2 := congrArg (fun p => p.2.1) hnrd
      have h3 := congrArg (fun p => p.2.2) hnrd
      simp only [dblO7] at h1 h2 h3
      apply Prod.ext
      · dsimp only; omega
      · apply Prod.ext <;> (dsimp only; omega)
    have hsz_y : sizeO7 (y0, y1, y2) ≤ n := by
      rw [hx0_eq, hx1_eq, hx2_eq, sizeO7_dbl] at hsz
      omega
    have hy0 := ih (y0, y1, y2) hsz_y hnrd_y
    have hy_parts : y0 = (0, 0, 0) ∧ y1 = (0, 0, 0) ∧ y2 = (0, 0, 0) := by
      simpa [cycZero] using hy0
    rcases hy_parts with ⟨hy0z, hy1z, hy2z⟩
    rw [hx0_eq, hx1_eq, hx2_eq, hy0z, hy1z, hy2z]
    rfl

private theorem sigmaO7_mulO7 (a b : Int × Int × Int) :
    sigmaO7 (mulO7 a b) = mulO7 (sigmaO7 a) (sigmaO7 b) := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  have h2 : ∀ x : Int, 2 * x = x + x := fun x => by omega
  have h3 : ∀ x : Int, 3 * x = x + x + x := fun x => by omega
  simp only [sigmaO7, mulO7, Prod.mk.injEq, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega

end Part4

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_386608.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: General cyclic algebra multiplication law, matrix embedding, trace, norm, adjoint
    intro L zero one add mul neg σ π
      hadd_assoc hadd_comm hzero_add hadd_left_neg
      hmul_assoc hmul_comm hone_mul hleft_distrib
      hσ_one hσ_add hσ_mul hσ_cubed hσ_pi
    have hadd_z := add_zero_of hadd_comm hzero_add
    have hmul_z := mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
    have hzero_m := zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib
    have hmul_one : ∀ a, mul a one = a := fun a => by rw [hmul_comm, hone_mul]
    have hσ_z := sigma_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
    have hcm := cycMat_mul hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    have hnrd_det := cycNrd_eq_matDet3 (σ := σ) (π := π) hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact cycMul_assoc_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    · intro x
      rcases x with ⟨x0, x1, x2⟩
      constructor <;> simp [cycMul, cycOne, hone_mul, hmul_one, hσ_one, hσ_z, hzero_m, hmul_z, hzero_add, hadd_z]
    · simp [cycMul, cycGen, cycEmbed, hσ_one, hσ_z, hone_mul, hmul_one, hzero_m, hmul_z, hzero_add, hadd_z]
    · intro l
      simp [cycMul, cycGen, cycEmbed, hσ_one, hσ_z, hone_mul, hmul_one, hzero_m, hmul_z, hzero_add, hadd_z]
    · exact hcm
    · intro x y h
      exact cycMat_inj h
    · intro x
      rfl
    · intro x
      simp only [cycTrd, hσ_add, hσ_cubed]
      rw [hadd_comm (add (σ x.1) (σ (σ x.1))) x.1, ← hadd_assoc]
    · exact cycTrd_comm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    · exact hnrd_det
    · exact cycNrd_sigma hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    · intro x y
      rw [hnrd_det (cycMul add mul σ π x y), hnrd_det x, hnrd_det y]
      have hmat : matDet3 add neg mul (cycMat mul σ π (cycMul add mul σ π x y)) =
          matDet3 add neg mul (matMul3 add mul (cycMat mul σ π x) (cycMat mul σ π y)) := by
        simp only [matDet3, hcm]
      rw [hmat]
      exact matDet3_mul hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib _ _
    · exact cycMul_adj_both hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
  · -- Part 2: Division algebra criterion via discrete valuation (Hasse invariant 1/3)
    intro L zero one add mul neg inv σ π val
      hadd_assoc hadd_comm hzero_add hadd_left_neg
      hmul_assoc hmul_comm hone_mul hleft_distrib hmul_inv hdec
      hσ_add hσ_mul hσ_cubed hσ_pi
      hval_mul hval_neg hval_add hval_σ hπ_ne hπ_val x hx
    have hnrd_ne : cycNrd add neg mul σ π x ≠ zero :=
      cycNrd_ne_zero_val hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hone_mul hleft_distrib hmul_inv hdec hσ_add hσ_cubed hval_mul hval_neg hval_add hval_σ hπ_ne hπ_val hx
    have hσ_nrd : σ (cycNrd add neg mul σ π x) = cycNrd add neg mul σ π x :=
      cycNrd_sigma hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi x
    have hσ_one : σ one = one := by
      have h1 : mul π (σ one) = π := by
        rw [← hσ_pi, ← hσ_mul, hmul_comm π one, hone_mul, hσ_pi]
      have h2 := congrArg (mul (inv π)) h1
      rw [← hmul_assoc, hmul_comm (inv π) π, hmul_inv π hπ_ne, hone_mul] at h2
      exact h2
    have hσ_inv_nrd : σ (inv (cycNrd add neg mul σ π x)) = inv (cycNrd add neg mul σ π x) := by
      have h1 := congrArg σ (hmul_inv _ hnrd_ne)
      rw [hσ_mul, hσ_nrd, hσ_one] at h1
      have h2 := congrArg (mul (inv (cycNrd add neg mul σ π x))) h1
      rw [← hmul_assoc, hmul_comm (inv _) (cycNrd add neg mul σ π x), hmul_inv _ hnrd_ne,
          hone_mul, hmul_comm _ one, hone_mul] at h2
      exact h2
    have ⟨hadjR, hadjL⟩ := cycMul_adj_both hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi x
    have hmul_z := mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
    refine ⟨hnrd_ne, ?_, ?_⟩
    · rw [cycMul_scale_right hmul_assoc hmul_comm hleft_distrib hσ_mul _ hσ_inv_nrd, hadjR]
      simp only [cycScale, cycEmbed, cycOne, hmul_z]
      rw [hmul_comm, hmul_inv _ hnrd_ne]
    · rw [cycMul_scale_left hmul_assoc hmul_comm hleft_distrib, hadjL]
      simp only [cycScale, cycEmbed, cycOne, hmul_z]
      rw [hmul_comm, hmul_inv _ hnrd_ne]
  · -- Part 3: Lie algebra sl(1, D), Killing form, and alternating trilinear form
    intro L zero add mul neg σ π
      hadd_assoc hadd_comm hzero_add hadd_left_neg
      hmul_assoc hmul_comm hleft_distrib
      hσ_add hσ_mul hσ_cubed hσ_pi
    have hadd_rn := add_right_neg_of hadd_comm hadd_left_neg
    have hneg_add := neg_add_of hadd_assoc hadd_comm hzero_add hadd_left_neg
    have hneg_neg := neg_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg
    have hneg_zero := neg_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg
    have hmul_assocD := cycMul_assoc_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    have hmul_addL := cycMul_add_left (π := π) hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add
    have hmul_addR := cycMul_add_right (σ := σ) (π := π) hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib
    have hmul_negL := cycMul_neg_left (σ := σ) (π := π) hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib
    have hmul_negR := cycMul_neg_right (π := π) hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib hσ_add
    have htrd_comm := cycTrd_comm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib hσ_add hσ_mul hσ_cubed hσ_pi
    have htrd_add := cycTrd_add hadd_assoc hadd_comm hσ_add
    have htrd_neg := cycTrd_neg hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
    have htrd_σ : ∀ x, σ (cycTrd add σ x) = cycTrd add σ x := by
      intro x
      simp only [cycTrd, hσ_add, hσ_cubed]
      rw [hadd_comm (add (σ x.1) (σ (σ x.1))) x.1, ← hadd_assoc]
    have hbr_skew : ∀ x y, cycBracket add neg mul σ π x y =
        cycNeg neg (cycBracket add neg mul σ π y x) := by
      intro x y
      simp only [cycBracket, cycSub, cycAdd, cycNeg, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hneg_add, hneg_neg, hadd_comm]
    have hkf_sym : ∀ x y, killingForm add mul σ π x y = killingForm add mul σ π y x := by
      intro x y
      simp only [killingForm, htrd_comm]
    have hkf_ad : ∀ x y z, killingForm add mul σ π (cycBracket add neg mul σ π x y) z =
        killingForm add mul σ π x (cycBracket add neg mul σ π y z) := by
      intro x y z
      simp only [killingForm, cycBracket, cycSub]
      rw [hmul_addR, hmul_negL, hmul_addL, hmul_negR, htrd_add, htrd_add, htrd_neg, htrd_neg]
      have hcy : cycTrd add σ (cycMul add mul σ π (cycMul add mul σ π y x) z) =
          cycTrd add σ (cycMul add mul σ π x (cycMul add mul σ π z y)) := by
        rw [hmul_assocD y x z, htrd_comm y (cycMul add mul σ π x z), hmul_assocD x z y]
      rw [hmul_assocD x y z, hcy]
    have hkf_negL : ∀ x y, killingForm add mul σ π (cycNeg neg x) y =
        neg (killingForm add mul σ π x y) := by
      intro x y
      simp only [killingForm]
      rw [hmul_negL, htrd_neg, scaleSix_neg hadd_assoc hadd_comm hzero_add hadd_left_neg]
    have hkf_negR : ∀ x y, killingForm add mul σ π x (cycNeg neg y) =
        neg (killingForm add mul σ π x y) := by
      intro x y
      rw [hkf_sym, hkf_negL, hkf_sym]
    have hkf_zeroL : ∀ y, killingForm add mul σ π (cycZero zero) y = zero := by
      intro y
      have h0 : cycMul add mul σ π (cycZero zero) y = cycZero zero := by
        have hzm := zero_mul_of hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_comm hleft_distrib
        have hmz := mul_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib
        simp [cycMul, cycZero, hzm, hmz, hzero_add]
      have hσz := sigma_zero_of hadd_assoc hadd_comm hzero_add hadd_left_neg hσ_add
      simp only [killingForm]
      rw [h0]
      simp only [cycTrd, cycZero, hσz, scaleSix, hzero_add]
    have hω_swap12 : ∀ x y z, altTrilinear add neg mul σ π y x z =
        neg (altTrilinear add neg mul σ π x y z) := by
      intro x y z
      simp only [altTrilinear]
      rw [hbr_skew y x, hkf_negL]
    have hω_swap23 : ∀ x y z, altTrilinear add neg mul σ π x z y =
        neg (altTrilinear add neg mul σ π x y z) := by
      intro x y z
      simp only [altTrilinear]
      rw [hkf_ad, hbr_skew z y, hkf_negR, ← hkf_ad]
    have hbr_self : ∀ x, cycBracket add neg mul σ π x x = cycZero zero := by
      intro x
      simp [cycBracket, cycSub, cycAdd, cycNeg, cycZero, hadd_rn]
    refine ⟨?_, hbr_self, hbr_skew, ?_, ?_, hkf_sym, hkf_ad, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [cycBracket, cycSub]
      rw [htrd_add, htrd_neg, htrd_comm, hadd_rn]
    · intro x y z
      have hneg_addD : ∀ u v, cycNeg neg (cycAdd add u v) = cycAdd add (cycNeg neg u) (cycNeg neg v) := by
        intro u v; simp [cycNeg, cycAdd, hneg_add]
      have hneg_negD : ∀ u, cycNeg neg (cycNeg neg u) = u := by
        intro u; rcases u with ⟨u0, u1, u2⟩; simp [cycNeg, hneg_neg]
      simp only [cycBracket, cycSub]
      rw [hmul_addL, hmul_negR, hmul_addR, hmul_negL,
          hmul_addL, hmul_negR, hmul_addR, hmul_negL,
          hmul_addL, hmul_negR, hmul_addR, hmul_negL]
      rw [hneg_addD, hneg_addD, hneg_addD, hneg_negD, hneg_negD, hneg_negD]
      rw [hmul_assocD, hmul_assocD, hmul_assocD, hmul_assocD, hmul_assocD, hmul_assocD]
      have hcancel12 : ∀ (p1 p2 p3 p4 p5 p6 : L × L × L),
          cycAdd add
            (cycAdd add
              (cycAdd add (cycAdd add p1 (cycNeg neg p2)) (cycAdd add (cycNeg neg p3) p4))
              (cycAdd add (cycAdd add p3 (cycNeg neg p5)) (cycAdd add (cycNeg neg p6) p2)))
            (cycAdd add (cycAdd add p6 (cycNeg neg p4)) (cycAdd add (cycNeg neg p1) p5)) =
          cycZero zero := by
        intro p1 p2 p3 p4 p5 p6
        have hc : ∀ (a1 a2 a3 a4 a5 a6 : L),
            add (add (add (add a1 (neg a2)) (add (neg a3) a4))
                     (add (add a3 (neg a5)) (add (neg a6) a2)))
                (add (add a6 (neg a4)) (add (neg a1) a5)) = zero := by
          intro a1 a2 a3 a4 a5 a6
          let env : Nat → L := fun n =>
            match n with | 0 => a1 | 1 => a2 | 2 => a3 | 3 => a4 | 4 => a5 | _ => a6
          let v := RExpr.var; let ad := RExpr.add; let ng := RExpr.neg
          exact ring_eq_by_norm hadd_assoc hadd_comm hzero_add hadd_left_neg hmul_assoc hmul_comm hleft_distrib env
            (ad (ad (ad (ad (v 0) (ng (v 1))) (ad (ng (v 2)) (v 3)))
                    (ad (ad (v 2) (ng (v 4))) (ad (ng (v 5)) (v 1))))
                (ad (ad (v 5) (ng (v 3))) (ad (ng (v 0)) (v 4)))) .zero rfl
        simp only [cycAdd, cycNeg, cycZero]
        apply Prod.ext; · exact hc _ _ _ _ _ _
        apply Prod.ext <;> exact hc _ _ _ _ _ _
      exact hcancel12 _ _ _ _ _ _
    · intro x y
      simp only [killingForm, scaleSix, hσ_add, htrd_σ]
    · intro x y z
      simp only [altTrilinear, killingForm, scaleSix, hσ_add, htrd_σ]
    · intro x z
      simp only [altTrilinear, hbr_self, hkf_zeroL]
    · intro x y
      rw [← hneg_neg (altTrilinear add neg mul σ π x y x), ← hω_swap12,
          ← hneg_neg (altTrilinear add neg mul σ π y x x), ← hω_swap23]
      simp only [altTrilinear, hkf_ad, hbr_self]
      rw [hkf_sym, hkf_zeroL, hneg_zero, hneg_zero]
    · intro x y
      simp only [altTrilinear, hkf_ad, hbr_self]
      rw [hkf_sym, hkf_zeroL]
    · intro x y z
      exact ⟨hω_swap12 x y z, hω_swap23 x y z⟩
    · intro c x y z hc
      have htrd_sc : ∀ u, cycTrd add σ (cycScale mul c u) = mul c (cycTrd add σ u) := by
        intro u
        simp only [cycTrd, cycScale, hσ_mul, hc, hleft_distrib]
      have hkf_scL : ∀ u v, killingForm add mul σ π (cycScale mul c u) v =
          mul c (killingForm add mul σ π u v) := by
        intro u v
        simp only [killingForm]
        rw [cycMul_scale_left hmul_assoc hmul_comm hleft_distrib, htrd_sc,
            scaleSix_mul hleft_distrib]
      have hkf_scR : ∀ u v, killingForm add mul σ π u (cycScale mul c v) =
          mul c (killingForm add mul σ π u v) := by
        intro u v
        rw [hkf_sym, hkf_scL, hkf_sym]
      have hbr_scL : ∀ u v, cycBracket add neg mul σ π (cycScale mul c u) v =
          cycScale mul c (cycBracket add neg mul σ π u v) := by
        intro u v
        simp only [cycBracket, cycSub]
        rw [cycMul_scale_left hmul_assoc hmul_comm hleft_distrib,
            cycMul_scale_right hmul_assoc hmul_comm hleft_distrib hσ_mul c hc]
        simp only [cycAdd, cycNeg, cycScale, hleft_distrib,
                   mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib]
      have hbr_scR : ∀ u v, cycBracket add neg mul σ π u (cycScale mul c v) =
          cycScale mul c (cycBracket add neg mul σ π u v) := by
        intro u v
        rw [hbr_skew u (cycScale mul c v), hbr_scL, hbr_skew u v]
        simp only [cycNeg, cycScale,
                   mul_neg_of hadd_assoc hadd_comm hzero_add hadd_left_neg hleft_distrib]
      refine ⟨?_, ?_, ?_⟩
      · simp only [altTrilinear, hbr_scL, hkf_scL]
      · simp only [altTrilinear, hbr_scR, hkf_scL]
      · simp only [altTrilinear, hkf_scR]
  · -- Part 4: Unconditional concrete instantiation on O₇ = ℤ[t]/(t³ + t² - 2t - 1), π = 2
    refine ⟨?_, sigmaO7_mulO7, rfl, by decide, ?_, ?_⟩
    · intro ⟨a0, a1, a2⟩
      simp only [sigmaO7, Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega⟩
    · intro x hnrd
      exact cycNrdO7_eq_zero_aux (sizeO7 x) x (Nat.le_refl _) hnrd
    · refine ⟨by decide, by decide, by decide, by decide⟩
