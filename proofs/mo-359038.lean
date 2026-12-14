import OMAStatements.S_mo_359038

namespace OMA.P_mo_359038
open OMA.S_mo_359038

/-!
# Proof of mo-359038 (Simple, explicit, functorial cylinder object in CDGA)

Constructive proof with zero `Classical.choice` (`[propext, Quot.sound]` only).
-/

section FieldAndModHelpers

variable {K : CharZeroField}

private lemma k_add_right_neg (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private lemma k_add_left_cancel {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 : K.add (K.neg a) (K.add a b) = K.add (K.neg a) (K.add a c) := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private lemma k_neg_eq_of_add_eq_zero {a b : K.carrier} (h : K.add a b = K.zero) : K.neg a = b := by
  apply k_add_left_cancel (a := a)
  rw [k_add_right_neg, h]

private lemma k_neg_zero : K.neg K.zero = K.zero :=
  k_neg_eq_of_add_eq_zero (K.zero_add K.zero)

private lemma k_neg_neg (a : K.carrier) : K.neg (K.neg a) = a :=
  k_neg_eq_of_add_eq_zero (K.add_left_neg a)

private lemma k_neg_add (a b : K.carrier) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply k_neg_eq_of_add_eq_zero
  rw [K.add_assoc, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a), k_add_right_neg, K.add_zero, k_add_right_neg]

private lemma k_right_distrib (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma k_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply k_add_left_cancel (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, K.add_zero]

private lemma k_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private lemma k_mul_neg (a b : K.carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  symm
  apply k_neg_eq_of_add_eq_zero
  rw [← K.left_distrib, k_add_right_neg, k_mul_zero]

private lemma k_neg_mul (a b : K.carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private lemma k_ofNat_eq_rec (n : Nat) :
    K.ofNat n = Nat.rec K.zero (fun _ acc => K.add acc K.one) n := by
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg (fun z => K.add z K.one) ih

private lemma k_ofNat_mul_invNat (n : Nat) : K.mul (K.ofNat (n + 1)) (K.invNat n) = K.one := by
  rw [k_ofNat_eq_rec]
  exact K.mul_invNat n

private lemma k_invNat_mul_ofNat (n : Nat) : K.mul (K.invNat n) (K.ofNat (n + 1)) = K.one := by
  rw [K.mul_comm]
  exact k_ofNat_mul_invNat n

private lemma m_add_right_neg (M : KMod K) (x : M.carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma m_add_left_cancel (M : KMod K) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private lemma m_neg_eq_of_add_eq_zero (M : KMod K) {x y : M.carrier}
    (h : M.add x y = M.zero) : M.neg x = y := by
  apply m_add_left_cancel M (x := x)
  rw [m_add_right_neg, h]

private lemma m_neg_zero (M : KMod K) : M.neg M.zero = M.zero :=
  m_neg_eq_of_add_eq_zero M (M.zero_add M.zero)

private lemma m_neg_neg (M : KMod K) (x : M.carrier) : M.neg (M.neg x) = x :=
  m_neg_eq_of_add_eq_zero M (M.add_left_neg x)

private lemma m_neg_add (M : KMod K) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply m_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x), m_add_right_neg, M.add_zero, m_add_right_neg]

private lemma m_zero_smul (M : KMod K) (x : M.carrier) : M.smul K.zero x = M.zero := by
  apply m_add_left_cancel M (x := M.smul K.zero x)
  rw [← M.add_smul, K.zero_add, M.add_zero]

private lemma m_smul_zero (M : KMod K) (c : K.carrier) : M.smul c M.zero = M.zero := by
  apply m_add_left_cancel M (x := M.smul c M.zero)
  rw [← M.smul_add, M.zero_add, M.add_zero]

private lemma m_smul_neg (M : KMod K) (c : K.carrier) (x : M.carrier) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, m_add_right_neg, m_smul_zero]

private lemma m_neg_smul (M : KMod K) (c : K.carrier) (x : M.carrier) :
    M.smul (K.neg c) x = M.neg (M.smul c x) := by
  symm
  apply m_neg_eq_of_add_eq_zero M
  rw [← M.add_smul, k_add_right_neg, m_zero_smul]

private lemma kLinear_map_neg {M N : KMod K} (f : KLinear M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  symm
  apply m_neg_eq_of_add_eq_zero N
  rw [← f.map_add, m_add_right_neg, f.map_zero]

private lemma int_mod_two (n : Int) : n % 2 = 0 ∨ n % 2 = 1 := by
  have h1 : 0 ≤ n % 2 := Int.emod_nonneg n (by decide)
  have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by decide)
  cases hm : n % 2 with
  | ofNat k =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k' =>
      cases k' with
      | zero => exact Or.inr rfl
      | succ k'' =>
        rw [hm] at h2
        exact False.elim (Nat.not_lt_zero k'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Int.ofNat_lt.mp h2))))
  | negSucc k =>
    rw [hm] at h1
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero k) h1)

private lemma isEven_succ (n : Int) : ((n + 1) % 2 == 0) = !((n % 2) == 0) := by
  rcases int_mod_two n with h | h
  · rw [Int.add_emod, h]; decide
  · rw [Int.add_emod, h]; decide

private lemma signSmul_zero (M : KMod K) (n : Int) : M.signSmul n M.zero = M.zero := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp [m_neg_zero]

private lemma signSmul_add (M : KMod K) (n : Int) (x y : M.carrier) :
    M.signSmul n (M.add x y) = M.add (M.signSmul n x) (M.signSmul n y) := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp [m_neg_add]

private lemma signSmul_smul (M : KMod K) (n : Int) (c : K.carrier) (x : M.carrier) :
    M.signSmul n (M.smul c x) = M.smul c (M.signSmul n x) := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp [m_smul_neg]

private lemma signSmul_neg (M : KMod K) (n : Int) (x : M.carrier) :
    M.signSmul n (M.neg x) = M.neg (M.signSmul n x) := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp

private lemma signSmul_succ (M : KMod K) (n : Int) (x : M.carrier) :
    M.signSmul (n + 1) x = M.neg (M.signSmul n x) := by
  unfold KMod.signSmul
  rw [isEven_succ]
  cases (n % 2 == 0) <;> simp [m_neg_neg]

private lemma signSmul_idem (M : KMod K) (n : Int) (x : M.carrier) :
    M.signSmul n (M.signSmul n x) = x := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp [m_neg_neg]

private lemma kLinear_map_signSmul {M N : KMod K} (f : KLinear M N) (n : Int) (x : M.carrier) :
    f.toFun (M.signSmul n x) = N.signSmul n (f.toFun x) := by
  unfold KMod.signSmul
  cases (n % 2 == 0) <;> simp [kLinear_map_neg]

private lemma kLinear_ext {M N : KMod K} {f g : KLinear M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf; rfl

private lemma cochainMap_ext {V W : CochainComplex K} {f g : CochainMap V W}
    (h : ∀ n x, (f.app n).toFun x = (g.app n).toFun x) : f = g := by
  cases f; cases g
  have ha : _ = _ := funext (fun n => kLinear_ext (h n))
  cases ha; rfl

end FieldAndModHelpers

/-! ## Part 1: Constructive Rational Field `QField` -/

section Part1_QField

private def qDen (n : Nat) : Int := Int.ofNat (n + 1)

private lemma qDen_mul (n m : Nat) :
    qDen (n * m + n + m) = qDen n * qDen m := by
  unfold qDen
  have h : n * m + n + m + 1 = (n + 1) * (m + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [h]; rfl

private lemma int_mul4 (p q r s : Int) : p * q * (r * s) = p * r * (q * s) := by
  rw [Int.mul_assoc p, Int.mul_comm q, Int.mul_assoc r, Int.mul_comm s q, ← Int.mul_assoc p]

private def qAddRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * qDen q.2 + q.1 * qDen p.2, p.2 * q.2 + p.2 + q.2)

private def qNegRaw (p : Int × Nat) : Int × Nat := (-p.1, p.2)

private def qMulRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * q.1, p.2 * q.2 + p.2 + q.2)

private lemma qAddRaw_resp {a₁ a₂ b₁ b₂ : Int × Nat}
    (ha : qRel a₁ a₂) (hb : qRel b₁ b₂) :
    qRel (qAddRaw a₁ b₁) (qAddRaw a₂ b₂) := by
  unfold qRel qAddRaw at *
  change (a₁.1 * qDen b₁.2 + b₁.1 * qDen a₁.2) * qDen (a₂.2 * b₂.2 + a₂.2 + b₂.2) =
    (a₂.1 * qDen b₂.2 + b₂.1 * qDen a₂.2) * qDen (a₁.2 * b₁.2 + a₁.2 + b₁.2)
  rw [qDen_mul, qDen_mul, Int.add_mul, Int.add_mul]
  have h1 : a₁.1 * qDen b₁.2 * (qDen a₂.2 * qDen b₂.2) =
      a₂.1 * qDen b₂.2 * (qDen a₁.2 * qDen b₁.2) := by
    have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
    calc a₁.1 * qDen b₁.2 * (qDen a₂.2 * qDen b₂.2)
        = (a₁.1 * qDen a₂.2) * (qDen b₁.2 * qDen b₂.2) := int_mul4 _ _ _ _
      _ = (a₂.1 * qDen a₁.2) * (qDen b₁.2 * qDen b₂.2) := by rw [ha']
      _ = (a₂.1 * qDen a₁.2) * (qDen b₂.2 * qDen b₁.2) := by rw [Int.mul_comm (qDen b₁.2)]
      _ = a₂.1 * qDen b₂.2 * (qDen a₁.2 * qDen b₁.2) := int_mul4 _ _ _ _
  have h2 : b₁.1 * qDen a₁.2 * (qDen a₂.2 * qDen b₂.2) =
      b₂.1 * qDen a₂.2 * (qDen a₁.2 * qDen b₁.2) := by
    have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
    calc b₁.1 * qDen a₁.2 * (qDen a₂.2 * qDen b₂.2)
        = b₁.1 * qDen a₁.2 * (qDen b₂.2 * qDen a₂.2) := by rw [Int.mul_comm (qDen a₂.2)]
      _ = (b₁.1 * qDen b₂.2) * (qDen a₁.2 * qDen a₂.2) := int_mul4 _ _ _ _
      _ = (b₂.1 * qDen b₁.2) * (qDen a₁.2 * qDen a₂.2) := by rw [hb']
      _ = (b₂.1 * qDen b₁.2) * (qDen a₂.2 * qDen a₁.2) := by rw [Int.mul_comm (qDen a₁.2)]
      _ = b₂.1 * qDen a₂.2 * (qDen b₁.2 * qDen a₁.2) := int_mul4 _ _ _ _
      _ = b₂.1 * qDen a₂.2 * (qDen a₁.2 * qDen b₁.2) := by rw [Int.mul_comm (qDen b₁.2)]
  rw [h1, h2]

private lemma qNegRaw_resp {a₁ a₂ : Int × Nat} (ha : qRel a₁ a₂) :
    qRel (qNegRaw a₁) (qNegRaw a₂) := by
  unfold qRel qNegRaw at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private lemma qMulRaw_resp {a₁ a₂ b₁ b₂ : Int × Nat}
    (ha : qRel a₁ a₂) (hb : qRel b₁ b₂) :
    qRel (qMulRaw a₁ b₁) (qMulRaw a₂ b₂) := by
  unfold qRel qMulRaw at *
  change (a₁.1 * b₁.1) * qDen (a₂.2 * b₂.2 + a₂.2 + b₂.2) =
    (a₂.1 * b₂.1) * qDen (a₁.2 * b₁.2 + a₁.2 + b₁.2)
  rw [qDen_mul, qDen_mul]
  have ha' : a₁.1 * qDen a₂.2 = a₂.1 * qDen a₁.2 := ha
  have hb' : b₁.1 * qDen b₂.2 = b₂.1 * qDen b₁.2 := hb
  calc a₁.1 * b₁.1 * (qDen a₂.2 * qDen b₂.2)
      = (a₁.1 * qDen a₂.2) * (b₁.1 * qDen b₂.2) := by
          rw [Int.mul_assoc, Int.mul_comm b₁.1, Int.mul_assoc,
              Int.mul_comm (qDen b₂.2) b₁.1, ← Int.mul_assoc]
    _ = (a₂.1 * qDen a₁.2) * (b₂.1 * qDen b₁.2) := by rw [ha', hb']
    _ = a₂.1 * b₂.1 * (qDen a₁.2 * qDen b₁.2) := by
          rw [Int.mul_assoc, Int.mul_comm (qDen a₁.2), Int.mul_assoc,
              Int.mul_comm (qDen b₁.2) (qDen a₁.2), ← Int.mul_assoc]

private def qZero : QCarrier := Quotient.mk qSetoid (0, 0)
private def qOne : QCarrier := Quotient.mk qSetoid (1, 0)
private def qInvNat (n : Nat) : QCarrier := Quotient.mk qSetoid (1, n)

private def qAdd : QCarrier → QCarrier → QCarrier :=
  Quotient.lift₂ (fun p q => Quotient.mk qSetoid (qAddRaw p q))
    (fun _ _ _ _ ha hb => Quotient.sound (qAddRaw_resp ha hb))

private def qNeg : QCarrier → QCarrier :=
  Quotient.lift (fun p => Quotient.mk qSetoid (qNegRaw p))
    (fun _ _ ha => Quotient.sound (qNegRaw_resp ha))

private def qMul : QCarrier → QCarrier → QCarrier :=
  Quotient.lift₂ (fun p q => Quotient.mk qSetoid (qMulRaw p q))
    (fun _ _ _ _ ha hb => Quotient.sound (qMulRaw_resp ha hb))

private def QField : CharZeroField where
  carrier := QCarrier
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  invNat := qInvNat
  add_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z (fun a b c => by
      apply Quotient.sound
      change ((a.1 * qDen b.2 + b.1 * qDen a.2) * qDen c.2 +
          c.1 * qDen (a.2 * b.2 + a.2 + b.2)) *
          qDen (a.2 * (b.2 * c.2 + b.2 + c.2) + a.2 + (b.2 * c.2 + b.2 + c.2)) =
        (a.1 * qDen (b.2 * c.2 + b.2 + c.2) +
          (b.1 * qDen c.2 + c.1 * qDen b.2) * qDen a.2) *
          qDen ((a.2 * b.2 + a.2 + b.2) * c.2 + (a.2 * b.2 + a.2 + b.2) + c.2)
      rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul, Int.mul_assoc (qDen a.2)]
      apply congrArg (fun u => u * (qDen a.2 * (qDen b.2 * qDen c.2)))
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.1, Int.mul_assoc b.1,
          Int.add_assoc, Int.mul_assoc b.1 (qDen c.2), Int.mul_comm (qDen c.2) (qDen a.2),
          Int.mul_assoc c.1 (qDen b.2), Int.mul_comm (qDen b.2) (qDen a.2)])
  zero_add := fun x =>
    Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (0 * qDen a.2 + a.1 * qDen 0) * qDen a.2 = a.1 * qDen (0 * a.2 + 0 + a.2)
      rw [qDen_mul, Int.zero_mul, Int.zero_add, Int.mul_assoc, Int.mul_comm (qDen 0)])
  add_zero := fun x =>
    Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (a.1 * qDen 0 + 0 * qDen a.2) * qDen a.2 = a.1 * qDen (a.2 * 0 + a.2 + 0)
      rw [qDen_mul, Int.zero_mul, Int.add_zero, Int.mul_assoc, Int.mul_comm (qDen 0)])
  add_comm := fun x y =>
    Quotient.inductionOn₂ x y (fun a b => by
      apply Quotient.sound
      change (a.1 * qDen b.2 + b.1 * qDen a.2) * qDen (b.2 * a.2 + b.2 + a.2) =
        (b.1 * qDen a.2 + a.1 * qDen b.2) * qDen (a.2 * b.2 + a.2 + b.2)
      rw [qDen_mul, qDen_mul, Int.add_comm (a.1 * qDen b.2), Int.mul_comm (qDen b.2)])
  add_left_neg := fun x =>
    Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (-a.1 * qDen a.2 + a.1 * qDen a.2) * qDen 0 = 0 * qDen (a.2 * a.2 + a.2 + a.2)
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z (fun a b c => by
      apply Quotient.sound
      change (a.1 * b.1 * c.1) *
          qDen (a.2 * (b.2 * c.2 + b.2 + c.2) + a.2 + (b.2 * c.2 + b.2 + c.2)) =
        (a.1 * (b.1 * c.1)) *
          qDen ((a.2 * b.2 + a.2 + b.2) * c.2 + (a.2 * b.2 + a.2 + b.2) + c.2)
      rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, Int.mul_assoc a.1, Int.mul_assoc (qDen a.2)])
  one_mul := fun x =>
    Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (1 * a.1) * qDen a.2 = a.1 * qDen (0 * a.2 + 0 + a.2)
      rw [qDen_mul, Int.one_mul]
      change a.1 * qDen a.2 = a.1 * (1 * qDen a.2)
      rw [Int.one_mul])
  mul_one := fun x =>
    Quotient.inductionOn x (fun a => by
      apply Quotient.sound
      change (a.1 * 1) * qDen a.2 = a.1 * qDen (a.2 * 0 + a.2 + 0)
      rw [qDen_mul, Int.mul_one]
      change a.1 * qDen a.2 = a.1 * (qDen a.2 * 1)
      rw [Int.mul_one])
  mul_comm := fun x y =>
    Quotient.inductionOn₂ x y (fun a b => by
      apply Quotient.sound
      change (a.1 * b.1) * qDen (b.2 * a.2 + b.2 + a.2) =
        (b.1 * a.1) * qDen (a.2 * b.2 + a.2 + b.2)
      rw [qDen_mul, qDen_mul, Int.mul_comm a.1, Int.mul_comm (qDen b.2)])
  left_distrib := fun x y z =>
    Quotient.inductionOn₃ x y z (fun a b c => by
      apply Quotient.sound
      change (a.1 * (b.1 * qDen c.2 + c.1 * qDen b.2)) *
          qDen ((a.2 * b.2 + a.2 + b.2) * (a.2 * c.2 + a.2 + c.2) +
                (a.2 * b.2 + a.2 + b.2) + (a.2 * c.2 + a.2 + c.2)) =
        (a.1 * b.1 * qDen (a.2 * c.2 + a.2 + c.2) +
         a.1 * c.1 * qDen (a.2 * b.2 + a.2 + b.2)) *
          qDen (a.2 * (b.2 * c.2 + b.2 + c.2) + a.2 + (b.2 * c.2 + b.2 + c.2))
      rw [qDen_mul, qDen_mul, qDen_mul, qDen_mul, qDen_mul,
          Int.mul_add, Int.add_mul, Int.add_mul]
      have h1 : a.1 * (b.1 * qDen c.2) * (qDen a.2 * qDen b.2 * (qDen a.2 * qDen c.2)) =
          a.1 * b.1 * (qDen a.2 * qDen c.2) * (qDen a.2 * (qDen b.2 * qDen c.2)) := by
        have aux : ∀ p q r s t : Int, p * (q * r) * (s * t) = (p * q) * t * (s * r) := fun p q r s t => by
          rw [← Int.mul_assoc p q r, Int.mul_comm s t, int_mul4 (p * q) r t s, Int.mul_comm r s]
        rw [aux a.1 b.1 (qDen c.2) (qDen a.2 * qDen b.2) (qDen a.2 * qDen c.2), Int.mul_assoc (qDen a.2)]
      have h2 : a.1 * (c.1 * qDen b.2) * (qDen a.2 * qDen b.2 * (qDen a.2 * qDen c.2)) =
          a.1 * c.1 * (qDen a.2 * qDen b.2) * (qDen a.2 * (qDen b.2 * qDen c.2)) := by
        have aux : ∀ p q r s t : Int, p * (q * r) * (s * t) = (p * q) * s * (r * t) := fun p q r s t => by
          rw [← Int.mul_assoc p q r, int_mul4 (p * q) r s t]
        rw [aux a.1 c.1 (qDen b.2) (qDen a.2 * qDen b.2) (qDen a.2 * qDen c.2)]
        apply congrArg (fun u => a.1 * c.1 * (qDen a.2 * qDen b.2) * u)
        rw [← Int.mul_assoc, Int.mul_comm (qDen b.2) (qDen a.2), Int.mul_assoc]
      rw [h1, h2])
  mul_invNat := fun n => by
    let recNat : Nat → QCarrier := fun k => Nat.rec qZero (fun _ acc => qAdd acc qOne) k
    have hrec : ∀ k : Nat, recNat k = (Quotient.mk qSetoid (Int.ofNat k, 0) : QCarrier) := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        change qAdd (recNat m) qOne = (Quotient.mk qSetoid (Int.ofNat (m + 1), 0) : QCarrier)
        rw [ih]
        apply Quotient.sound
        change (Int.ofNat m * 1 + 1 * 1) * 1 = Int.ofNat (m + 1) * 1
        rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
        rfl
    change qMul (recNat (n + 1)) (qInvNat n) = qOne
    rw [hrec (n + 1)]
    apply Quotient.sound
    change (Int.ofNat (n + 1) * 1) * 1 = 1 * qDen (0 * n + 0 + n)
    rw [qDen_mul]
    change (Int.ofNat (n + 1) * 1) * 1 = 1 * (1 * Int.ofNat (n + 1))
    rw [Int.mul_one, Int.mul_one, Int.one_mul, Int.one_mul]
  one_ne_zero := fun h => by
    have hr : qRel (1, 0) (0, 0) := Quotient.exact h
    change (1 : Int) * 1 = 0 * 1 at hr
    omega

end Part1_QField

/-! ## Part 2: Polynomial Forms `Ω*(Δ¹) = K[t, dt]` (`Omega1PathSpec`) -/

section Part2_Omega1Path

variable {K : CharZeroField}

private lemma getCoeff_nil (n : Nat) : getCoeff ([] : List K.carrier) n = K.zero := rfl

private lemma getCoeff_listAdd (l₁ l₂ : List K.carrier) (n : Nat) :
    getCoeff (listAdd l₁ l₂) n = K.add (getCoeff l₁ n) (getCoeff l₂ n) := by
  induction l₁ generalizing l₂ n with
  | nil =>
    cases l₂ <;> simp [listAdd, getCoeff, K.zero_add]
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [listAdd, getCoeff, K.add_zero]
    | cons b r₂ =>
      cases n with
      | zero => rfl
      | succ m => exact ih r₂ m

private lemma getCoeff_listNeg (l : List K.carrier) (n : Nat) :
    getCoeff (listNeg l) n = K.neg (getCoeff l n) := by
  induction l generalizing n with
  | nil => simp [listNeg, getCoeff, k_neg_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma getCoeff_listSmul (c : K.carrier) (l : List K.carrier) (n : Nat) :
    getCoeff (listSmul c l) n = K.mul c (getCoeff l n) := by
  induction l generalizing n with
  | nil => simp [listSmul, getCoeff, k_mul_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma getCoeff_listDerivAux (k : Nat) (l : List K.carrier) (n : Nat) :
    getCoeff (listDerivAux k l) n = K.mul (K.ofNat (k + n + 1)) (getCoeff l n) := by
  induction l generalizing k n with
  | nil => simp [listDerivAux, getCoeff, k_mul_zero]
  | cons a r ih =>
    cases n with
    | zero =>
      change K.mul (K.ofNat (k + 1)) a = K.mul (K.ofNat (k + 0 + 1)) a
      rfl
    | succ m =>
      change getCoeff (listDerivAux (k + 1) r) m = K.mul (K.ofNat (k + (m + 1) + 1)) (getCoeff r m)
      rw [ih (k + 1) m]
      have hk : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
      rw [hk]

private lemma getCoeff_listDeriv (l : List K.carrier) (n : Nat) :
    getCoeff (listDeriv l) n = K.mul (K.ofNat (n + 1)) (getCoeff l (n + 1)) := by
  cases l with
  | nil => simp [listDeriv, getCoeff, k_mul_zero]
  | cons _ r =>
    change getCoeff (listDerivAux 0 r) n = K.mul (K.ofNat (n + 1)) (getCoeff r n)
    rw [getCoeff_listDerivAux 0 r n]
    have h0 : 0 + n + 1 = n + 1 := by omega
    rw [h0]

private lemma getCoeff_listIntegAux (k : Nat) (l : List K.carrier) (n : Nat) :
    getCoeff (listIntegAux k l) n = K.mul (K.invNat (k + n)) (getCoeff l n) := by
  induction l generalizing k n with
  | nil => simp [listIntegAux, getCoeff, k_mul_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change getCoeff (listIntegAux (k + 1) r) m = K.mul (K.invNat (k + (m + 1))) (getCoeff r m)
      rw [ih (k + 1) m]
      have hk : k + 1 + m = k + (m + 1) := by omega
      rw [hk]

private lemma getCoeff_listInteg_zero (l : List K.carrier) :
    getCoeff (listInteg l) 0 = K.zero := rfl

private lemma getCoeff_listInteg_succ (l : List K.carrier) (n : Nat) :
    getCoeff (listInteg l) (n + 1) = K.mul (K.invNat n) (getCoeff l n) := by
  change getCoeff (listIntegAux 0 l) n = _
  rw [getCoeff_listIntegAux 0 l n, Nat.zero_add]

private lemma polyRel_listAdd {l₁ l₂ m₁ m₂ : List K.carrier}
    (h₁ : polyRel K l₁ m₁) (h₂ : polyRel K l₂ m₂) :
    polyRel K (listAdd l₁ l₂) (listAdd m₁ m₂) := fun n => by
  rw [getCoeff_listAdd, getCoeff_listAdd, h₁ n, h₂ n]

private lemma polyRel_listNeg {l₁ l₂ : List K.carrier} (h : polyRel K l₁ l₂) :
    polyRel K (listNeg l₁) (listNeg l₂) := fun n => by
  rw [getCoeff_listNeg, getCoeff_listNeg, h n]

private lemma polyRel_listSmul (c : K.carrier) {l₁ l₂ : List K.carrier} (h : polyRel K l₁ l₂) :
    polyRel K (listSmul c l₁) (listSmul c l₂) := fun n => by
  rw [getCoeff_listSmul, getCoeff_listSmul, h n]

private lemma polyRel_listDeriv {l₁ l₂ : List K.carrier} (h : polyRel K l₁ l₂) :
    polyRel K (listDeriv l₁) (listDeriv l₂) := fun n => by
  rw [getCoeff_listDeriv, getCoeff_listDeriv, h (n + 1)]

private lemma polyRel_listInteg {l₁ l₂ : List K.carrier} (h : polyRel K l₁ l₂) :
    polyRel K (listInteg l₁) (listInteg l₂) := fun n => by
  cases n with
  | zero => rfl
  | succ m => rw [getCoeff_listInteg_succ, getCoeff_listInteg_succ, h m]

private def listPrefixSum (l : List K.carrier) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (listPrefixSum l n) (getCoeff l n)

private lemma listPrefixSum_cons (a : K.carrier) (r : List K.carrier) (n : Nat) :
    listPrefixSum (a :: r) (n + 1) = K.add a (listPrefixSum r n) := by
  induction n with
  | zero =>
    change K.add K.zero a = K.add a K.zero
    rw [K.zero_add, K.add_zero]
  | succ m ih =>
    change K.add (listPrefixSum (a :: r) (m + 1)) (getCoeff r m) =
      K.add a (K.add (listPrefixSum r m) (getCoeff r m))
    rw [ih, K.add_assoc]

private lemma listPrefixSum_eq_listSum (l : List K.carrier) :
    listPrefixSum l l.length = listSum l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change listPrefixSum (a :: r) (r.length + 1) = K.add a (listSum r)
    rw [listPrefixSum_cons, ih]

private lemma getCoeff_eq_zero_of_ge (l : List K.carrier) {n : Nat} (h : l.length ≤ n) :
    getCoeff l n = K.zero := by
  induction l generalizing n with
  | nil => rfl
  | cons _ r ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => exact ih (Nat.le_of_succ_le_succ h)

private lemma listPrefixSum_ge (l : List K.carrier) {n : Nat} (h : l.length ≤ n) :
    listPrefixSum l n = listSum l := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      rw [← heq]
      exact listPrefixSum_eq_listSum l
    | inr hlt =>
      have hle : l.length ≤ m := Nat.le_of_lt_succ hlt
      change K.add (listPrefixSum l m) (getCoeff l m) = listSum l
      rw [ih hle, getCoeff_eq_zero_of_ge l hle, K.add_zero]

private lemma listSum_resp {l₁ l₂ : List K.carrier} (h : polyRel K l₁ l₂) :
    listSum l₁ = listSum l₂ := by
  have hpref : ∀ n, listPrefixSum l₁ n = listPrefixSum l₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change K.add (listPrefixSum l₁ m) (getCoeff l₁ m) =
        K.add (listPrefixSum l₂ m) (getCoeff l₂ m)
      rw [ih, h m]
  let N := max l₁.length l₂.length
  rw [← listPrefixSum_ge l₁ (Nat.le_max_left _ _),
      ← listPrefixSum_ge l₂ (Nat.le_max_right _ _)]
  exact hpref N

private lemma listSum_listAdd (l₁ l₂ : List K.carrier) :
    listSum (listAdd l₁ l₂) = K.add (listSum l₁) (listSum l₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp [listAdd, listSum, K.zero_add]
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [listAdd, listSum, K.add_zero]
    | cons b r₂ =>
      change K.add (K.add a b) (listSum (listAdd r₁ r₂)) =
        K.add (K.add a (listSum r₁)) (K.add b (listSum r₂))
      rw [ih r₂, K.add_assoc, K.add_assoc, ← K.add_assoc b, K.add_comm b (listSum r₁),
          K.add_assoc (listSum r₁)]

private lemma listSum_listSmul (c : K.carrier) (l : List K.carrier) :
    listSum (listSmul c l) = K.mul c (listSum l) := by
  induction l with
  | nil => simp [listSmul, listSum, k_mul_zero]
  | cons a r ih =>
    change K.add (K.mul c a) (listSum (listSmul c r)) = K.mul c (K.add a (listSum r))
    rw [ih, K.left_distrib]

private lemma listSum_listMul (l₁ l₂ : List K.carrier) :
    listSum (listMul l₁ l₂) = K.mul (listSum l₁) (listSum l₂) := by
  induction l₁ with
  | nil => simp [listMul, listSum, k_zero_mul]
  | cons a r ih =>
    change listSum (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) =
      K.mul (K.add a (listSum r)) (listSum l₂)
    rw [listSum_listAdd, listSum_listSmul, k_right_distrib]
    change K.add (K.mul a (listSum l₂)) (K.add K.zero (listSum (listMul r l₂))) = _
    rw [K.zero_add, ih]

private def cauchySum (l₁ l₂ : List K.carrier) : Nat → Nat → K.carrier
  | _, 0 => K.zero
  | n, k + 1 => K.add (cauchySum l₁ l₂ n k) (K.mul (getCoeff l₁ k) (getCoeff l₂ (n - k)))

private lemma cauchySum_cons (a : K.carrier) (r l₂ : List K.carrier) (n : Nat) :
    cauchySum (a :: r) l₂ (n + 1) (n + 2) =
      K.add (K.mul a (getCoeff l₂ (n + 1))) (cauchySum r l₂ n (n + 1)) := by
  have hshift : ∀ k, k ≤ n + 1 →
      cauchySum (a :: r) l₂ (n + 1) (k + 1) =
        K.add (K.mul a (getCoeff l₂ (n + 1))) (cauchySum r l₂ n k) := by
    intro k hk
    induction k with
    | zero =>
      change K.add K.zero (K.mul a (getCoeff l₂ (n + 1))) =
        K.add (K.mul a (getCoeff l₂ (n + 1))) K.zero
      rw [K.zero_add, K.add_zero]
    | succ m ih =>
      change K.add (cauchySum (a :: r) l₂ (n + 1) (m + 1))
          (K.mul (getCoeff (a :: r) (m + 1)) (getCoeff l₂ (n + 1 - (m + 1)))) =
        K.add (K.mul a (getCoeff l₂ (n + 1)))
          (K.add (cauchySum r l₂ n m) (K.mul (getCoeff r m) (getCoeff l₂ (n - m))))
      rw [ih (Nat.le_of_succ_le hk), K.add_assoc]
      have hsub : n + 1 - (m + 1) = n - m := Nat.succ_sub_succ n m
      rw [hsub]
      rfl
  exact hshift (n + 1) (Nat.le_refl _)

private lemma getCoeff_listMul (l₁ l₂ : List K.carrier) (n : Nat) :
    getCoeff (listMul l₁ l₂) n = cauchySum l₁ l₂ n (n + 1) := by
  induction l₁ generalizing n with
  | nil =>
    have hz : ∀ k, cauchySum ([] : List K.carrier) l₂ n k = K.zero := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        change K.add (cauchySum [] l₂ n m) (K.mul K.zero (getCoeff l₂ (n - m))) = K.zero
        rw [ih, k_zero_mul, K.zero_add]
    rw [hz (n + 1)]; rfl
  | cons a r ih =>
    change getCoeff (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) n = _
    rw [getCoeff_listAdd, getCoeff_listSmul]
    cases n with
    | zero =>
      change K.add (K.mul a (getCoeff l₂ 0)) K.zero =
        K.add K.zero (K.mul a (getCoeff l₂ 0))
      rw [K.add_zero, K.zero_add]
    | succ m =>
      change K.add (K.mul a (getCoeff l₂ (m + 1))) (getCoeff (listMul r l₂) m) = _
      rw [ih m, cauchySum_cons]

private lemma polyRel_listMul {l₁ l₂ m₁ m₂ : List K.carrier}
    (h₁ : polyRel K l₁ m₁) (h₂ : polyRel K l₂ m₂) :
    polyRel K (listMul l₁ l₂) (listMul m₁ m₂) := fun n => by
  rw [getCoeff_listMul, getCoeff_listMul]
  have hcs : ∀ k, cauchySum l₁ l₂ n k = cauchySum m₁ m₂ n k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change K.add (cauchySum l₁ l₂ n j) (K.mul (getCoeff l₁ j) (getCoeff l₂ (n - j))) =
        K.add (cauchySum m₁ m₂ n j) (K.mul (getCoeff m₁ j) (getCoeff m₂ (n - j)))
      rw [ih, h₁ j, h₂ (n - j)]
  exact hcs (n + 1)

private lemma polyRel_listMul_nil_right (l : List K.carrier) :
    polyRel K (listMul l []) [] := by
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro n
    change getCoeff (listAdd (listSmul a []) (K.zero :: listMul r [])) n = K.zero
    rw [getCoeff_listAdd, getCoeff_listSmul, getCoeff_nil, k_mul_zero, K.zero_add]
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma polyRel_listMul_zero_cons_right (l₁ l₂ : List K.carrier) :
    polyRel K (listMul l₁ (K.zero :: l₂)) (K.zero :: listMul l₁ l₂) := by
  induction l₁ with
  | nil =>
    intro n
    cases n <;> rfl
  | cons a r ih =>
    intro n
    change getCoeff (listAdd (listSmul a (K.zero :: l₂)) (K.zero :: listMul r (K.zero :: l₂))) n =
      getCoeff (K.zero :: listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) n
    cases n with
    | zero =>
      change K.add (K.mul a K.zero) K.zero = K.zero
      rw [k_mul_zero, K.zero_add]
    | succ m =>
      rw [getCoeff_listAdd, getCoeff_listSmul]
      change K.add (K.mul a (getCoeff l₂ m)) (getCoeff (listMul r (K.zero :: l₂)) m) =
        getCoeff (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) m
      rw [getCoeff_listAdd, getCoeff_listSmul, ih m]

private lemma polyRel_listMul_add_right (l u v : List K.carrier) :
    polyRel K (listMul l (listAdd u v)) (listAdd (listMul l u) (listMul l v)) := by
  induction l with
  | nil =>
    intro n
    rw [getCoeff_listAdd]; exact (K.zero_add K.zero).symm
  | cons a r ih =>
    intro n
    change getCoeff (listAdd (listSmul a (listAdd u v)) (K.zero :: listMul r (listAdd u v))) n =
      getCoeff (listAdd (listAdd (listSmul a u) (K.zero :: listMul r u))
        (listAdd (listSmul a v) (K.zero :: listMul r v))) n
    rw [getCoeff_listAdd, getCoeff_listSmul, getCoeff_listAdd, K.left_distrib,
        getCoeff_listAdd, getCoeff_listAdd, getCoeff_listAdd,
        getCoeff_listSmul, getCoeff_listSmul]
    cases n with
    | zero =>
      change K.add (K.add (K.mul a (getCoeff u 0)) (K.mul a (getCoeff v 0))) K.zero =
        K.add (K.add (K.mul a (getCoeff u 0)) K.zero) (K.add (K.mul a (getCoeff v 0)) K.zero)
      rw [K.add_zero, K.add_zero, K.add_zero]
    | succ m =>
      change K.add (K.add (K.mul a (getCoeff u (m + 1))) (K.mul a (getCoeff v (m + 1))))
          (getCoeff (listMul r (listAdd u v)) m) =
        K.add (K.add (K.mul a (getCoeff u (m + 1))) (getCoeff (listMul r u) m))
          (K.add (K.mul a (getCoeff v (m + 1))) (getCoeff (listMul r v) m))
      rw [ih m, getCoeff_listAdd, K.add_assoc, K.add_assoc,
          ← K.add_assoc (K.mul a (getCoeff v (m + 1))),
          K.add_comm (K.mul a (getCoeff v (m + 1))), K.add_assoc (getCoeff (listMul r u) m)]

private lemma polyRel_listMul_smul_right (c : K.carrier) (l u : List K.carrier) :
    polyRel K (listMul l (listSmul c u)) (listSmul c (listMul l u)) := by
  induction l with
  | nil =>
    intro n
    rfl
  | cons a r ih =>
    intro n
    change getCoeff (listAdd (listSmul a (listSmul c u)) (K.zero :: listMul r (listSmul c u))) n =
      getCoeff (listSmul c (listAdd (listSmul a u) (K.zero :: listMul r u))) n
    rw [getCoeff_listAdd, getCoeff_listSmul, getCoeff_listSmul,
        getCoeff_listSmul, getCoeff_listAdd, getCoeff_listSmul, K.left_distrib,
        ← K.mul_assoc, K.mul_comm a c, K.mul_assoc]
    cases n with
    | zero =>
      change K.add (K.mul c (K.mul a (getCoeff u 0))) K.zero =
        K.add (K.mul c (K.mul a (getCoeff u 0))) (K.mul c K.zero)
      rw [k_mul_zero]
    | succ m =>
      change K.add (K.mul c (K.mul a (getCoeff u (m + 1))))
          (getCoeff (listMul r (listSmul c u)) m) =
        K.add (K.mul c (K.mul a (getCoeff u (m + 1))))
          (K.mul c (getCoeff (listMul r u) m))
      rw [ih m, getCoeff_listSmul]

private lemma polyRel_listMul_comm (l₁ l₂ : List K.carrier) :
    polyRel K (listMul l₁ l₂) (listMul l₂ l₁) := by
  induction l₁ with
  | nil => exact fun n => (polyRel_listMul_nil_right l₂ n).symm
  | cons a r ih =>
    intro n
    have hsplit : polyRel K (a :: r) (listAdd [a] (K.zero :: r)) := by
      intro m
      rw [getCoeff_listAdd]
      cases m with
      | zero => exact (K.add_zero a).symm
      | succ j => exact (K.zero_add (getCoeff r j)).symm
    have hrhs : polyRel K (listMul l₂ (a :: r))
        (listAdd (listMul l₂ [a]) (K.zero :: listMul l₂ r)) := by
      intro m
      rw [polyRel_listMul (fun _ => rfl) hsplit m,
          polyRel_listMul_add_right l₂ [a] (K.zero :: r) m,
          getCoeff_listAdd, getCoeff_listAdd,
          polyRel_listMul_zero_cons_right l₂ r m]
    have h1 : polyRel K (listMul l₂ [a]) (listSmul a l₂) := by
      clear ih hrhs
      induction l₂ with
      | nil => intro _; rfl
      | cons b s ihs =>
        intro m
        change getCoeff (listAdd (listSmul b [a]) (K.zero :: listMul s [a])) m =
          getCoeff (K.mul a b :: listSmul a s) m
        cases m with
        | zero =>
          change K.add (K.mul b a) K.zero = K.mul a b
          rw [K.add_zero, K.mul_comm]
        | succ j =>
          rw [getCoeff_listAdd, getCoeff_listSmul]
          change K.add (K.mul b K.zero) (getCoeff (listMul s [a]) j) = getCoeff (listSmul a s) j
          rw [k_mul_zero, K.zero_add, ihs j]
    rw [hrhs n, getCoeff_listAdd, h1 n]
    change getCoeff (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) n = _
    rw [getCoeff_listAdd]
    cases n with
    | zero => rfl
    | succ m =>
      change K.add (getCoeff (listSmul a l₂) (m + 1)) (getCoeff (listMul r l₂) m) =
        K.add (getCoeff (listSmul a l₂) (m + 1)) (getCoeff (listMul l₂ r) m)
      rw [ih m]

private lemma polyRel_listMul_add_left (u v l : List K.carrier) :
    polyRel K (listMul (listAdd u v) l) (listAdd (listMul u l) (listMul v l)) := fun n => by
  rw [polyRel_listMul_comm (listAdd u v) l n,
      polyRel_listMul_add_right l u v n,
      getCoeff_listAdd, getCoeff_listAdd,
      polyRel_listMul_comm l u n, polyRel_listMul_comm l v n]

private lemma polyRel_listMul_smul_left (c : K.carrier) (u l : List K.carrier) :
    polyRel K (listMul (listSmul c u) l) (listSmul c (listMul u l)) := fun n => by
  rw [polyRel_listMul_comm (listSmul c u) l n,
      polyRel_listMul_smul_right c l u n,
      getCoeff_listSmul, getCoeff_listSmul, polyRel_listMul_comm l u n]

private lemma polyRel_listMul_assoc (l₁ l₂ l₃ : List K.carrier) :
    polyRel K (listMul (listMul l₁ l₂) l₃) (listMul l₁ (listMul l₂ l₃)) := by
  induction l₁ with
  | nil => intro _; rfl
  | cons a r ih =>
    intro n
    change getCoeff (listMul (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) l₃) n =
      getCoeff (listAdd (listSmul a (listMul l₂ l₃)) (K.zero :: listMul r (listMul l₂ l₃))) n
    rw [polyRel_listMul_add_left _ _ l₃ n, getCoeff_listAdd, getCoeff_listAdd,
        polyRel_listMul_smul_left a l₂ l₃ n]
    have hshift : getCoeff (listMul (K.zero :: listMul r l₂) l₃) n =
        getCoeff (K.zero :: listMul r (listMul l₂ l₃)) n := by
      change getCoeff (listAdd (listSmul K.zero l₃) (K.zero :: listMul (listMul r l₂) l₃)) n = _
      rw [getCoeff_listAdd, getCoeff_listSmul, k_zero_mul, K.zero_add]
      cases n with
      | zero => rfl
      | succ m => exact ih m
    rw [hshift]

private lemma polyRel_listDeriv_zero_cons (h : List K.carrier) :
    polyRel K (listDeriv (K.zero :: h)) (listAdd h (K.zero :: listDeriv h)) := by
  intro n
  rw [getCoeff_listDeriv, getCoeff_listAdd]
  cases n with
  | zero =>
    change K.mul (K.add K.zero K.one) (getCoeff h 0) = K.add (getCoeff h 0) K.zero
    rw [K.zero_add, K.one_mul, K.add_zero]
  | succ m =>
    change K.mul (K.add (K.ofNat (m + 1)) K.one) (getCoeff h (m + 1)) =
      K.add (getCoeff h (m + 1)) (getCoeff (listDeriv h) m)
    rw [k_right_distrib, K.one_mul, K.add_comm, getCoeff_listDeriv]

private lemma polyRel_listDeriv_add (u v : List K.carrier) :
    polyRel K (listDeriv (listAdd u v)) (listAdd (listDeriv u) (listDeriv v)) := fun n => by
  rw [getCoeff_listDeriv, getCoeff_listAdd, getCoeff_listAdd,
      getCoeff_listDeriv, getCoeff_listDeriv, K.left_distrib]

private lemma polyRel_listDeriv_smul (c : K.carrier) (u : List K.carrier) :
    polyRel K (listDeriv (listSmul c u)) (listSmul c (listDeriv u)) := fun n => by
  rw [getCoeff_listDeriv, getCoeff_listSmul, getCoeff_listSmul, getCoeff_listDeriv,
      ← K.mul_assoc, K.mul_comm (K.ofNat (n + 1)) c, K.mul_assoc]

private lemma polyRel_leibniz (l₁ l₂ : List K.carrier) :
    polyRel K (listDeriv (listMul l₁ l₂))
      (listAdd (listMul l₂ (listDeriv l₁)) (listMul l₁ (listDeriv l₂))) := by
  induction l₁ with
  | nil =>
    intro n
    rw [getCoeff_listAdd]
    change K.zero = K.add (getCoeff (listMul l₂ []) n) K.zero
    rw [polyRel_listMul_nil_right l₂ n]
    exact (K.zero_add K.zero).symm
  | cons a r ih =>
    intro n
    have hsplit : polyRel K (a :: r) (listAdd [a] (K.zero :: r)) := by
      intro m; rw [getCoeff_listAdd]
      cases m with
      | zero => exact (K.add_zero a).symm
      | succ j => exact (K.zero_add (getCoeff r j)).symm
    have hda : polyRel K (listDeriv (a :: r)) (listAdd r (K.zero :: listDeriv r)) := by
      intro m
      rw [polyRel_listDeriv hsplit m, polyRel_listDeriv_add [a] (K.zero :: r) m,
          getCoeff_listAdd, polyRel_listDeriv_zero_cons r m]
      have hd_const : getCoeff (listDeriv [a]) m = K.zero := by
        rw [getCoeff_listDeriv]; exact k_mul_zero _
      rw [hd_const, K.zero_add]
    change getCoeff (listDeriv (listAdd (listSmul a l₂) (K.zero :: listMul r l₂))) n = _
    rw [polyRel_listDeriv_add _ _ n, getCoeff_listAdd,
        polyRel_listDeriv_smul a l₂ n,
        polyRel_listDeriv_zero_cons (listMul r l₂) n, getCoeff_listAdd]
    have h1 : getCoeff (K.zero :: listDeriv (listMul r l₂)) n =
        getCoeff (listAdd (K.zero :: listMul l₂ (listDeriv r))
          (K.zero :: listMul r (listDeriv l₂))) n := by
      rw [getCoeff_listAdd]
      cases n with
      | zero => exact (K.zero_add K.zero).symm
      | succ m =>
        change getCoeff (listDeriv (listMul r l₂)) m = _
        rw [ih m, getCoeff_listAdd]
        rfl
    rw [h1, getCoeff_listAdd]
    -- RHS: l₂ * (r + t * deriv r) + (a + t * r) * deriv l₂
    rw [getCoeff_listAdd,
        polyRel_listMul (fun _ => rfl) hda n,
        polyRel_listMul_add_right l₂ r (K.zero :: listDeriv r) n,
        getCoeff_listAdd, polyRel_listMul_zero_cons_right l₂ (listDeriv r) n,
        polyRel_listMul_comm l₂ r n]
    change K.add (getCoeff (listSmul a (listDeriv l₂)) n)
        (K.add (getCoeff (listMul r l₂) n)
          (K.add (getCoeff (K.zero :: listMul l₂ (listDeriv r)) n)
            (getCoeff (K.zero :: listMul r (listDeriv l₂)) n))) =
      K.add (K.add (getCoeff (listMul r l₂) n) (getCoeff (K.zero :: listMul l₂ (listDeriv r)) n))
        (getCoeff (listAdd (listSmul a (listDeriv l₂)) (K.zero :: listMul r (listDeriv l₂))) n)
    rw [getCoeff_listAdd]
    have hrearr : ∀ A B C D : K.carrier,
        K.add A (K.add B (K.add C D)) = K.add (K.add B C) (K.add A D) := fun A B C D => by
      rw [← K.add_assoc B C D, ← K.add_assoc A, K.add_comm A (K.add B C), K.add_assoc]
    exact hrearr _ _ _ _

private def polyZero : Poly K := Quotient.mk (polySetoid K) []
private def polyOne : Poly K := Quotient.mk (polySetoid K) [K.one]
private def polyConst (c : K.carrier) : Poly K := Quotient.mk (polySetoid K) [c]

private def polyAdd : Poly K → Poly K → Poly K :=
  Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (polySetoid K) (listAdd l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (polyRel_listAdd h₁ h₂))

private def polyNeg : Poly K → Poly K :=
  Quotient.lift (fun l => Quotient.mk (polySetoid K) (listNeg l))
    (fun _ _ h => Quotient.sound (polyRel_listNeg h))

private def polySmul (c : K.carrier) : Poly K → Poly K :=
  Quotient.lift (fun l => Quotient.mk (polySetoid K) (listSmul c l))
    (fun _ _ h => Quotient.sound (polyRel_listSmul c h))

private def polyMul : Poly K → Poly K → Poly K :=
  Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (polySetoid K) (listMul l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (polyRel_listMul h₁ h₂))

private def polyDeriv : Poly K → Poly K :=
  Quotient.lift (fun l => Quotient.mk (polySetoid K) (listDeriv l))
    (fun _ _ h => Quotient.sound (polyRel_listDeriv h))

private def polyInteg : Poly K → Poly K :=
  Quotient.lift (fun l => Quotient.mk (polySetoid K) (listInteg l))
    (fun _ _ h => Quotient.sound (polyRel_listInteg h))

private def polyEv0 : Poly K → K.carrier :=
  Quotient.lift (fun l => getCoeff l 0) (fun _ _ h => h 0)

private def polyEv1 : Poly K → K.carrier :=
  Quotient.lift listSum (fun _ _ h => listSum_resp h)

private def polyKMod (K : CharZeroField) : KMod K where
  carrier := Poly K
  zero := polyZero
  add := polyAdd
  neg := polyNeg
  smul := polySmul
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c =>
    Quotient.sound (fun n => by simp only [getCoeff_listAdd, K.add_assoc]))
  zero_add := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getCoeff_listAdd, getCoeff_nil, K.zero_add]))
  add_zero := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getCoeff_listAdd, getCoeff_nil, K.add_zero]))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by rw [getCoeff_listAdd, getCoeff_listAdd, K.add_comm]))
  add_left_neg := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getCoeff_listAdd, getCoeff_listNeg, K.add_left_neg]; rfl))
  smul_add := fun c x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      rw [getCoeff_listSmul, getCoeff_listAdd, getCoeff_listAdd,
          getCoeff_listSmul, getCoeff_listSmul, K.left_distrib]))
  add_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getCoeff_listSmul, getCoeff_listAdd, getCoeff_listSmul,
          getCoeff_listSmul, k_right_distrib]))
  mul_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getCoeff_listSmul, getCoeff_listSmul, getCoeff_listSmul, K.mul_assoc]))
  one_smul := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getCoeff_listSmul, K.one_mul]))

private def buildOmega1Path (K : CharZeroField) : Omega1PathSpec K where
  zeroMod := polyKMod K
  oneMod := polyKMod K
  one0 := polyOne
  mul00 := polyMul
  mul01 := polyMul
  d0 :=
    { toFun := polyDeriv
      map_zero := Quotient.sound (fun n => by rw [getCoeff_listDeriv, getCoeff_nil, k_mul_zero]; rfl)
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
        Quotient.sound (polyRel_listDeriv_add a b))
      map_smul := fun c x => Quotient.inductionOn x (fun a =>
        Quotient.sound (polyRel_listDeriv_smul c a)) }
  c0 := polyConst
  ev0 := polyEv0
  ev1 := polyEv1
  integ :=
    { toFun := polyInteg
      map_zero := Quotient.sound (fun n => by
        cases n with
        | zero => rfl
        | succ m => rw [getCoeff_listInteg_succ, getCoeff_nil, k_mul_zero]; rfl)
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
        Quotient.sound (fun n => by
          cases n with
          | zero => exact (K.zero_add K.zero).symm
          | succ m =>
            rw [getCoeff_listInteg_succ, getCoeff_listAdd, getCoeff_listAdd,
                getCoeff_listInteg_succ, getCoeff_listInteg_succ, K.left_distrib]))
      map_smul := fun c x => Quotient.inductionOn x (fun a =>
        Quotient.sound (fun n => by
          cases n with
          | zero => exact (k_mul_zero c).symm
          | succ m =>
            rw [getCoeff_listInteg_succ, getCoeff_listSmul, getCoeff_listSmul,
                getCoeff_listInteg_succ, ← K.mul_assoc, K.mul_comm (K.invNat m) c, K.mul_assoc])) }
  mul00_assoc := fun f g h => Quotient.inductionOn₃ f g h (fun a b c =>
    Quotient.sound (polyRel_listMul_assoc a b c))
  mul00_comm := fun f g => Quotient.inductionOn₂ f g (fun a b =>
    Quotient.sound (polyRel_listMul_comm a b))
  one_mul00 := fun f => Quotient.inductionOn f (fun a =>
    Quotient.sound (fun n => by
      change getCoeff (listAdd (listSmul K.one a) (K.zero :: [])) n = getCoeff a n
      rw [getCoeff_listAdd, getCoeff_listSmul, K.one_mul]
      cases n with
      | zero => exact K.add_zero _
      | succ m => exact K.add_zero _))
  leibniz00 := fun f g => Quotient.inductionOn₂ f g (fun a b =>
    Quotient.sound (polyRel_leibniz a b))
  c0_mul := fun a b => Quotient.sound (fun n => by
    cases n with
    | zero =>
      change K.mul a b = K.add (K.mul a b) K.zero
      exact (K.add_zero _).symm
    | succ m =>
      change K.zero = getCoeff (listAdd (listSmul a [b]) (K.zero :: [])) (m + 1)
      rw [getCoeff_listAdd, getCoeff_listSmul]
      change K.zero = K.add (K.mul a K.zero) K.zero
      rw [k_mul_zero, K.zero_add])
  c0_d0 := fun a => Quotient.sound (fun n => by
    rw [getCoeff_listDeriv]; exact k_mul_zero _)
  ev0_mul := fun f g => Quotient.inductionOn₂ f g (fun a b => by
    cases a with
    | nil => exact (k_zero_mul _).symm
    | cons c r =>
      change getCoeff (listAdd (listSmul c b) (K.zero :: listMul r b)) 0 = K.mul c (getCoeff b 0)
      rw [getCoeff_listAdd, getCoeff_listSmul]; exact K.add_zero _)
  ev1_mul := fun f g => Quotient.inductionOn₂ f g (fun a b => listSum_listMul a b)
  ev0_c0 := fun _ => rfl
  ev1_c0 := fun a => K.add_zero a
  contraction0 := fun f => Quotient.inductionOn f (fun a =>
    Quotient.sound (fun n => by
      rw [getCoeff_listAdd, getCoeff_listNeg]
      cases n with
      | zero =>
        rw [getCoeff_listInteg_zero]
        change K.zero = K.add (getCoeff a 0) (K.neg (getCoeff a 0))
        exact (k_add_right_neg _).symm
      | succ m =>
        rw [getCoeff_listInteg_succ, getCoeff_listDeriv, ← K.mul_assoc,
            k_invNat_mul_ofNat, K.one_mul]
        change getCoeff a (m + 1) = K.add (getCoeff a (m + 1)) (K.neg K.zero)
        rw [k_neg_zero, K.add_zero]))
  contraction1 := fun g => Quotient.inductionOn g (fun a =>
    Quotient.sound (fun n => by
      rw [getCoeff_listDeriv, getCoeff_listInteg_succ, ← K.mul_assoc,
          k_ofNat_mul_invNat, K.one_mul]))

end Part2_Omega1Path

/-! ## Part 3: Functorial Path Object `P(A) = A ⊗ Ω*(Δ¹)` -/

section Part3_FunctorialPath

variable {K : CharZeroField}

private def getModCoeff {M : KMod K} : List M.carrier → Nat → M.carrier
  | [], _ => M.zero
  | a :: _, 0 => a
  | _ :: r, n + 1 => getModCoeff r n

private def modPolyRel (M : KMod K) (l₁ l₂ : List M.carrier) : Prop :=
  ∀ n : Nat, getModCoeff l₁ n = getModCoeff l₂ n

private def modPolySetoid (M : KMod K) : Setoid (List M.carrier) where
  r := modPolyRel M
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h n => (h n).symm
      trans := fun h₁ h₂ n => (h₁ n).trans (h₂ n) }

private def ModPoly (M : KMod K) : Type := Quotient (modPolySetoid M)

private def mlAdd {M : KMod K} : List M.carrier → List M.carrier → List M.carrier
  | [], l => l
  | l, [] => l
  | a :: r₁, b :: r₂ => M.add a b :: mlAdd r₁ r₂

private def mlNeg {M : KMod K} : List M.carrier → List M.carrier
  | [] => []
  | a :: r => M.neg a :: mlNeg r

private def mlSmul {M : KMod K} (c : K.carrier) : List M.carrier → List M.carrier
  | [] => []
  | a :: r => M.smul c a :: mlSmul c r

private def mlDerivAux {M : KMod K} : Nat → List M.carrier → List M.carrier
  | _, [] => []
  | k, a :: r => M.smul (K.ofNat (k + 1)) a :: mlDerivAux (k + 1) r

private def mlDeriv {M : KMod K} : List M.carrier → List M.carrier
  | [] => []
  | _ :: r => mlDerivAux 0 r

private def mlIntegAux {M : KMod K} : Nat → List M.carrier → List M.carrier
  | _, [] => []
  | k, a :: r => M.smul (K.invNat k) a :: mlIntegAux (k + 1) r

private def mlInteg {M : KMod K} (l : List M.carrier) : List M.carrier :=
  M.zero :: mlIntegAux 0 l

private def mlSum {M : KMod K} : List M.carrier → M.carrier
  | [] => M.zero
  | a :: r => M.add a (mlSum r)

private def mlMap {M N : KMod K} (φ : KLinear M N) : List M.carrier → List N.carrier
  | [] => []
  | a :: r => φ.toFun a :: mlMap φ r

private lemma getModCoeff_mlAdd {M : KMod K} (l₁ l₂ : List M.carrier) (n : Nat) :
    getModCoeff (mlAdd l₁ l₂) n = M.add (getModCoeff l₁ n) (getModCoeff l₂ n) := by
  induction l₁ generalizing l₂ n with
  | nil => cases l₂ <;> simp [mlAdd, getModCoeff, M.zero_add]
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [mlAdd, getModCoeff, M.add_zero]
    | cons b r₂ =>
      cases n with
      | zero => rfl
      | succ m => exact ih r₂ m

private lemma getModCoeff_mlNeg {M : KMod K} (l : List M.carrier) (n : Nat) :
    getModCoeff (mlNeg l) n = M.neg (getModCoeff l n) := by
  induction l generalizing n with
  | nil => simp [mlNeg, getModCoeff, m_neg_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma getModCoeff_mlSmul {M : KMod K} (c : K.carrier) (l : List M.carrier) (n : Nat) :
    getModCoeff (mlSmul c l) n = M.smul c (getModCoeff l n) := by
  induction l generalizing n with
  | nil => simp [mlSmul, getModCoeff, m_smul_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma getModCoeff_mlDerivAux {M : KMod K} (k : Nat) (l : List M.carrier) (n : Nat) :
    getModCoeff (mlDerivAux k l) n = M.smul (K.ofNat (k + n + 1)) (getModCoeff l n) := by
  induction l generalizing k n with
  | nil => simp [mlDerivAux, getModCoeff, m_smul_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change getModCoeff (mlDerivAux (k + 1) r) m = _
      rw [ih (k + 1) m]
      have hk : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
      rw [hk]; rfl

private lemma getModCoeff_mlDeriv {M : KMod K} (l : List M.carrier) (n : Nat) :
    getModCoeff (mlDeriv l) n = M.smul (K.ofNat (n + 1)) (getModCoeff l (n + 1)) := by
  cases l with
  | nil => simp [mlDeriv, getModCoeff, m_smul_zero]
  | cons _ r =>
    change getModCoeff (mlDerivAux 0 r) n = _
    rw [getModCoeff_mlDerivAux 0 r n, Nat.zero_add]; rfl

private lemma getModCoeff_mlIntegAux {M : KMod K} (k : Nat) (l : List M.carrier) (n : Nat) :
    getModCoeff (mlIntegAux k l) n = M.smul (K.invNat (k + n)) (getModCoeff l n) := by
  induction l generalizing k n with
  | nil => simp [mlIntegAux, getModCoeff, m_smul_zero]
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change getModCoeff (mlIntegAux (k + 1) r) m = _
      rw [ih (k + 1) m]
      have hk : k + 1 + m = k + (m + 1) := by omega
      rw [hk]; rfl

private lemma getModCoeff_mlInteg_succ {M : KMod K} (l : List M.carrier) (n : Nat) :
    getModCoeff (mlInteg l) (n + 1) = M.smul (K.invNat n) (getModCoeff l n) := by
  change getModCoeff (mlIntegAux 0 l) n = _
  rw [getModCoeff_mlIntegAux 0 l n, Nat.zero_add]

private lemma getModCoeff_mlMap {M N : KMod K} (φ : KLinear M N) (l : List M.carrier) (n : Nat) :
    getModCoeff (mlMap φ l) n = φ.toFun (getModCoeff l n) := by
  induction l generalizing n with
  | nil => exact φ.map_zero.symm
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private def mlPrefixSum {M : KMod K} (l : List M.carrier) : Nat → M.carrier
  | 0 => M.zero
  | n + 1 => M.add (mlPrefixSum l n) (getModCoeff l n)

private lemma mlPrefixSum_cons {M : KMod K} (a : M.carrier) (r : List M.carrier) (n : Nat) :
    mlPrefixSum (a :: r) (n + 1) = M.add a (mlPrefixSum r n) := by
  induction n with
  | zero =>
    change M.add M.zero a = M.add a M.zero
    rw [M.zero_add, M.add_zero]
  | succ m ih =>
    change M.add (mlPrefixSum (a :: r) (m + 1)) (getModCoeff r m) =
      M.add a (M.add (mlPrefixSum r m) (getModCoeff r m))
    rw [ih, M.add_assoc]

private lemma mlPrefixSum_eq_mlSum {M : KMod K} (l : List M.carrier) :
    mlPrefixSum l l.length = mlSum l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change mlPrefixSum (a :: r) (r.length + 1) = M.add a (mlSum r)
    rw [mlPrefixSum_cons, ih]

private lemma getModCoeff_eq_zero_of_ge {M : KMod K} (l : List M.carrier) {n : Nat}
    (h : l.length ≤ n) : getModCoeff l n = M.zero := by
  induction l generalizing n with
  | nil => rfl
  | cons _ r ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => exact ih (Nat.le_of_succ_le_succ h)

private lemma mlPrefixSum_ge {M : KMod K} (l : List M.carrier) {n : Nat} (h : l.length ≤ n) :
    mlPrefixSum l n = mlSum l := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [← heq]; exact mlPrefixSum_eq_mlSum l
    | inr hlt =>
      have hle := Nat.le_of_lt_succ hlt
      change M.add (mlPrefixSum l m) (getModCoeff l m) = mlSum l
      rw [ih hle, getModCoeff_eq_zero_of_ge l hle, M.add_zero]

private lemma mlSum_resp {M : KMod K} {l₁ l₂ : List M.carrier} (h : modPolyRel M l₁ l₂) :
    mlSum l₁ = mlSum l₂ := by
  have hpref : ∀ n, mlPrefixSum l₁ n = mlPrefixSum l₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change M.add (mlPrefixSum l₁ m) (getModCoeff l₁ m) =
        M.add (mlPrefixSum l₂ m) (getModCoeff l₂ m)
      rw [ih, h m]
  let N := max l₁.length l₂.length
  rw [← mlPrefixSum_ge l₁ (Nat.le_max_left _ _), ← mlPrefixSum_ge l₂ (Nat.le_max_right _ _)]
  exact hpref N

private lemma mlSum_mlAdd {M : KMod K} (l₁ l₂ : List M.carrier) :
    mlSum (mlAdd l₁ l₂) = M.add (mlSum l₁) (mlSum l₂) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [mlAdd, mlSum, M.zero_add]
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [mlAdd, mlSum, M.add_zero]
    | cons b r₂ =>
      change M.add (M.add a b) (mlSum (mlAdd r₁ r₂)) =
        M.add (M.add a (mlSum r₁)) (M.add b (mlSum r₂))
      rw [ih r₂, M.add_assoc, M.add_assoc, ← M.add_assoc b, M.add_comm b (mlSum r₁),
          M.add_assoc (mlSum r₁)]

private lemma mlSum_mlSmul {M : KMod K} (c : K.carrier) (l : List M.carrier) :
    mlSum (mlSmul c l) = M.smul c (mlSum l) := by
  induction l with
  | nil => simp [mlSmul, mlSum, m_smul_zero]
  | cons a r ih =>
    change M.add (M.smul c a) (mlSum (mlSmul c r)) = M.smul c (M.add a (mlSum r))
    rw [ih, M.smul_add]

private lemma mlSum_mlMap {M N : KMod K} (φ : KLinear M N) (l : List M.carrier) :
    mlSum (mlMap φ l) = φ.toFun (mlSum l) := by
  induction l with
  | nil => exact φ.map_zero.symm
  | cons a r ih =>
    change N.add (φ.toFun a) (mlSum (mlMap φ r)) = φ.toFun (M.add a (mlSum r))
    rw [ih, φ.map_add]

private def modPolyKMod (M : KMod K) : KMod K where
  carrier := ModPoly M
  zero := Quotient.mk (modPolySetoid M) []
  add := Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (modPolySetoid M) (mlAdd l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (fun n => by
      rw [getModCoeff_mlAdd, getModCoeff_mlAdd, h₁ n, h₂ n]))
  neg := Quotient.lift (fun l => Quotient.mk (modPolySetoid M) (mlNeg l))
    (fun _ _ h => Quotient.sound (fun n => by
      rw [getModCoeff_mlNeg, getModCoeff_mlNeg, h n]))
  smul := fun c => Quotient.lift (fun l => Quotient.mk (modPolySetoid M) (mlSmul c l))
    (fun _ _ h => Quotient.sound (fun n => by
      rw [getModCoeff_mlSmul, getModCoeff_mlSmul, h n]))
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c =>
    Quotient.sound (fun n => by simp only [getModCoeff_mlAdd, M.add_assoc]))
  zero_add := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getModCoeff_mlAdd]; exact M.zero_add _))
  add_zero := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getModCoeff_mlAdd]; exact M.add_zero _))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by rw [getModCoeff_mlAdd, getModCoeff_mlAdd, M.add_comm]))
  add_left_neg := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getModCoeff_mlAdd, getModCoeff_mlNeg, M.add_left_neg]; rfl))
  smul_add := fun c x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlSmul, getModCoeff_mlAdd, getModCoeff_mlAdd,
          getModCoeff_mlSmul, getModCoeff_mlSmul, M.smul_add]))
  add_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlSmul, getModCoeff_mlAdd, getModCoeff_mlSmul,
          getModCoeff_mlSmul, M.add_smul]))
  mul_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlSmul, getModCoeff_mlSmul, getModCoeff_mlSmul, M.mul_smul]))
  one_smul := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [getModCoeff_mlSmul, M.one_smul]))

private def mpConst (M : KMod K) : KLinear M (modPolyKMod M) where
  toFun := fun x => Quotient.mk (modPolySetoid M) [x]
  map_zero := Quotient.sound (fun n => by cases n <;> rfl)
  map_add := fun x y => Quotient.sound (fun n => by
    rw [getModCoeff_mlAdd]
    cases n with
    | zero => rfl
    | succ _ => exact (M.zero_add M.zero).symm)
  map_smul := fun c x => Quotient.sound (fun n => by
    rw [getModCoeff_mlSmul]
    cases n with
    | zero => rfl
    | succ _ => exact (m_smul_zero M c).symm)

private def mpEv0 (M : KMod K) : KLinear (modPolyKMod M) M where
  toFun := Quotient.lift (fun l => getModCoeff l 0) (fun _ _ h => h 0)
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => getModCoeff_mlAdd a b 0)
  map_smul := fun c x => Quotient.inductionOn x (fun a => getModCoeff_mlSmul c a 0)

private def mpEv1 (M : KMod K) : KLinear (modPolyKMod M) M where
  toFun := Quotient.lift mlSum (fun _ _ h => mlSum_resp h)
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => mlSum_mlAdd a b)
  map_smul := fun c x => Quotient.inductionOn x (fun a => mlSum_mlSmul c a)

private def mpDeriv (M : KMod K) : KLinear (modPolyKMod M) (modPolyKMod M) where
  toFun := Quotient.lift (fun l => Quotient.mk (modPolySetoid M) (mlDeriv l))
    (fun _ _ h => Quotient.sound (fun n => by
      rw [getModCoeff_mlDeriv, getModCoeff_mlDeriv, h (n + 1)]))
  map_zero := Quotient.sound (fun n => by rw [getModCoeff_mlDeriv]; exact m_smul_zero M _)
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlDeriv, getModCoeff_mlAdd, getModCoeff_mlAdd,
          getModCoeff_mlDeriv, getModCoeff_mlDeriv, M.smul_add]))
  map_smul := fun c x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlDeriv, getModCoeff_mlSmul, getModCoeff_mlSmul,
          getModCoeff_mlDeriv, ← M.mul_smul, ← M.mul_smul, K.mul_comm]))

private def mpInteg (M : KMod K) : KLinear (modPolyKMod M) (modPolyKMod M) where
  toFun := Quotient.lift (fun l => Quotient.mk (modPolySetoid M) (mlInteg l))
    (fun _ _ h => Quotient.sound (fun n => by
      cases n with
      | zero => rfl
      | succ m => rw [getModCoeff_mlInteg_succ, getModCoeff_mlInteg_succ, h m]))
  map_zero := Quotient.sound (fun n => by
    cases n with
    | zero => rfl
    | succ m => rw [getModCoeff_mlInteg_succ]; exact m_smul_zero M _)
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      cases n with
      | zero => exact (M.zero_add M.zero).symm
      | succ m =>
        rw [getModCoeff_mlInteg_succ, getModCoeff_mlAdd, getModCoeff_mlAdd,
            getModCoeff_mlInteg_succ, getModCoeff_mlInteg_succ, M.smul_add]))
  map_smul := fun c x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      cases n with
      | zero => exact (m_smul_zero M c).symm
      | succ m =>
        rw [getModCoeff_mlInteg_succ, getModCoeff_mlSmul, getModCoeff_mlSmul,
            getModCoeff_mlInteg_succ, ← M.mul_smul, ← M.mul_smul, K.mul_comm]))

private def mpMap {M N : KMod K} (φ : KLinear M N) : KLinear (modPolyKMod M) (modPolyKMod N) where
  toFun := Quotient.lift (fun l => Quotient.mk (modPolySetoid N) (mlMap φ l))
    (fun _ _ h => Quotient.sound (fun n => by
      rw [getModCoeff_mlMap, getModCoeff_mlMap, h n]))
  map_zero := rfl
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlMap, getModCoeff_mlAdd, getModCoeff_mlAdd,
          getModCoeff_mlMap, getModCoeff_mlMap, φ.map_add]))
  map_smul := fun c x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [getModCoeff_mlMap, getModCoeff_mlSmul, getModCoeff_mlSmul,
          getModCoeff_mlMap, φ.map_smul]))

private lemma mpDeriv_mpInteg {M : KMod K} (g : (modPolyKMod M).carrier) :
    (mpDeriv M).toFun ((mpInteg M).toFun g) = g :=
  Quotient.inductionOn g (fun a => Quotient.sound (fun n => by
    rw [getModCoeff_mlDeriv, getModCoeff_mlInteg_succ, ← M.mul_smul,
        k_ofNat_mul_invNat, M.one_smul]))

private lemma mpInteg_mpDeriv {M : KMod K} (f : (modPolyKMod M).carrier) :
    (mpInteg M).toFun ((mpDeriv M).toFun f) =
      (modPolyKMod M).sub f ((mpConst M).toFun ((mpEv0 M).toFun f)) :=
  Quotient.inductionOn f (fun a => Quotient.sound (fun n => by
    rw [getModCoeff_mlAdd, getModCoeff_mlNeg]
    cases n with
    | zero =>
      change M.zero = M.add (getModCoeff a 0) (M.neg (getModCoeff a 0))
      exact (m_add_right_neg M _).symm
    | succ m =>
      rw [getModCoeff_mlInteg_succ, getModCoeff_mlDeriv, ← M.mul_smul,
          k_invNat_mul_ofNat, M.one_smul]
      change getModCoeff a (m + 1) = M.add (getModCoeff a (m + 1)) (M.neg M.zero)
      rw [m_neg_zero, M.add_zero]))

private lemma mpMap_mpDeriv {M N : KMod K} (φ : KLinear M N) (f : (modPolyKMod M).carrier) :
    (mpMap φ).toFun ((mpDeriv M).toFun f) = (mpDeriv N).toFun ((mpMap φ).toFun f) :=
  Quotient.inductionOn f (fun a => Quotient.sound (fun n => by
    rw [getModCoeff_mlMap, getModCoeff_mlDeriv, getModCoeff_mlDeriv,
        getModCoeff_mlMap, φ.map_smul]))

private lemma mpMap_mpInteg {M N : KMod K} (φ : KLinear M N) (f : (modPolyKMod M).carrier) :
    (mpMap φ).toFun ((mpInteg M).toFun f) = (mpInteg N).toFun ((mpMap φ).toFun f) :=
  Quotient.inductionOn f (fun a => Quotient.sound (fun n => by
    cases n with
    | zero => exact φ.map_zero
    | succ m =>
      rw [getModCoeff_mlMap, getModCoeff_mlInteg_succ, getModCoeff_mlInteg_succ,
          getModCoeff_mlMap, φ.map_smul]))

private lemma mpMap_comp {M N P : KMod K} (ψ : KLinear N P) (φ : KLinear M N) (f : ModPoly M) :
    (mpMap ψ).toFun ((mpMap φ).toFun f) =
      (mpMap { toFun := fun x => ψ.toFun (φ.toFun x)
               map_zero := by rw [φ.map_zero, ψ.map_zero]
               map_add := fun x y => by rw [φ.map_add, ψ.map_add]
               map_smul := fun c x => by rw [φ.map_smul, ψ.map_smul] }).toFun f :=
  Quotient.inductionOn f (fun a => Quotient.sound (fun n => by
    rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap]))

private def prodKMod (M N : KMod K) : KMod K where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add := fun x y => (M.add x.1 y.1, N.add x.2 y.2)
  neg := fun x => (M.neg x.1, N.neg x.2)
  smul := fun c x => (M.smul c x.1, N.smul c x.2)
  add_assoc := fun x y z => Prod.ext (M.add_assoc x.1 y.1 z.1) (N.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (M.zero_add x.1) (N.zero_add x.2)
  add_zero := fun x => Prod.ext (M.add_zero x.1) (N.add_zero x.2)
  add_comm := fun x y => Prod.ext (M.add_comm x.1 y.1) (N.add_comm x.2 y.2)
  add_left_neg := fun x => Prod.ext (M.add_left_neg x.1) (N.add_left_neg x.2)
  smul_add := fun c x y => Prod.ext (M.smul_add c x.1 y.1) (N.smul_add c x.2 y.2)
  add_smul := fun c₁ c₂ x => Prod.ext (M.add_smul c₁ c₂ x.1) (N.add_smul c₁ c₂ x.2)
  mul_smul := fun c₁ c₂ x => Prod.ext (M.mul_smul c₁ c₂ x.1) (N.mul_smul c₁ c₂ x.2)
  one_smul := fun x => Prod.ext (M.one_smul x.1) (N.one_smul x.2)

private def castObj (F : Int → KMod K) {a b : Int} (h : a = b) : KLinear (F a) (F b) :=
  h ▸ { toFun := fun x => x
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }

private lemma castObj_comm_map {F G : Int → KMod K}
    (φ : ∀ n, KLinear (F n) (G n)) {a b : Int} (h : a = b) (x : (F a).carrier) :
    (castObj G h).toFun ((φ a).toFun x) = (φ b).toFun ((castObj F h).toFun x) := by
  cases h; rfl

private lemma castObj_trans (F : Int → KMod K) {a b c : Int} (h₁ : a = b) (h₂ : b = c)
    (x : (F a).carrier) :
    (castObj F h₂).toFun ((castObj F h₁).toFun x) = (castObj F (h₁.trans h₂)).toFun x := by
  cases h₁; cases h₂; rfl

private lemma castObj_refl (F : Int → KMod K) {a : Int} (h : a = a) (x : (F a).carrier) :
    (castObj F h).toFun x = x := rfl

private def pathObj (A : CochainComplex K) : CochainComplex K where
  obj := fun n => prodKMod (modPolyKMod (A.obj n)) (modPolyKMod (A.obj (n - 1)))
  d := fun n =>
    let d1 : KLinear (modPolyKMod (A.obj n)) (modPolyKMod (A.obj (n + 1))) := mpMap (A.d n)
    let cast1 : KLinear (A.obj ((n - 1) + 1)) (A.obj ((n + 1) - 1)) :=
      castObj A.obj (by omega)
    let cast2 : KLinear (A.obj n) (A.obj ((n + 1) - 1)) :=
      castObj A.obj (by omega)
    let d2a : KLinear (modPolyKMod (A.obj (n - 1))) (modPolyKMod (A.obj ((n + 1) - 1))) :=
      { toFun := fun g => (mpMap cast1).toFun ((mpMap (A.d (n - 1))).toFun g)
        map_zero := by rw [(mpMap _).map_zero, (mpMap _).map_zero]
        map_add := fun x y => by rw [(mpMap _).map_add, (mpMap _).map_add]
        map_smul := fun c x => by rw [(mpMap _).map_smul, (mpMap _).map_smul] }
    let d2b : KLinear (modPolyKMod (A.obj n)) (modPolyKMod (A.obj ((n + 1) - 1))) :=
      { toFun := fun f =>
          (modPolyKMod (A.obj ((n + 1) - 1))).signSmul n
            ((mpMap cast2).toFun ((mpDeriv (A.obj n)).toFun f))
        map_zero := by rw [(mpDeriv _).map_zero, (mpMap _).map_zero, signSmul_zero]
        map_add := fun x y => by rw [(mpDeriv _).map_add, (mpMap _).map_add, signSmul_add]
        map_smul := fun c x => by rw [(mpDeriv _).map_smul, (mpMap _).map_smul, signSmul_smul] }
    { toFun := fun p => (d1.toFun p.1, (modPolyKMod _).add (d2a.toFun p.2) (d2b.toFun p.1))
      map_zero := by
        dsimp only [prodKMod]
        exact Prod.ext d1.map_zero (by rw [d2a.map_zero, d2b.map_zero, (modPolyKMod _).zero_add])
      map_add := fun x y => by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        dsimp only [prodKMod]
        exact Prod.ext (d1.map_add x1 y1) (by
          rw [d2a.map_add, d2b.map_add]
          have h4 : ∀ (M : KMod K) (a1 a2 b1 b2 : M.carrier),
              M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2) := fun M a1 a2 b1 b2 => by
            rw [M.add_assoc, M.add_assoc, ← M.add_assoc a2, M.add_comm a2 b1, M.add_assoc b1]
          exact h4 (modPolyKMod (A.obj ((n + 1) - 1))) _ _ _ _)
      map_smul := fun c x => by
        rcases x with ⟨x1, x2⟩
        dsimp only [prodKMod]
        exact Prod.ext (d1.map_smul c x1) (by
          rw [d2a.map_smul, d2b.map_smul, (modPolyKMod _).smul_add]) }
  d_sq := fun n p => by
    have h1 : (mpMap (A.d (n + 1))).toFun ((mpMap (A.d n)).toFun p.1) =
        (modPolyKMod (A.obj ((n + 1) + 1))).zero := by
      refine Quotient.inductionOn p.1 (fun a => Quotient.sound (fun k => ?_))
      rw [getModCoeff_mlMap, getModCoeff_mlMap, A.d_sq n]
      rfl
    have h2 :
        (modPolyKMod (A.obj (((n + 1) + 1) - 1))).add
          ((mpMap (castObj A.obj (by omega : (((n + 1) - 1) + 1) = ((n + 1) + 1) - 1))).toFun
            ((mpMap (A.d ((n + 1) - 1))).toFun
              ((modPolyKMod (A.obj ((n + 1) - 1))).add
                ((mpMap (castObj A.obj (by omega : ((n - 1) + 1) = (n + 1) - 1))).toFun
                  ((mpMap (A.d (n - 1))).toFun p.2))
                ((modPolyKMod (A.obj ((n + 1) - 1))).signSmul n
                  ((mpMap (castObj A.obj (by omega : n = (n + 1) - 1))).toFun
                    ((mpDeriv (A.obj n)).toFun p.1))))))
          ((modPolyKMod (A.obj (((n + 1) + 1) - 1))).signSmul (n + 1)
            ((mpMap (castObj A.obj (by omega : n + 1 = ((n + 1) + 1) - 1))).toFun
              ((mpDeriv (A.obj (n + 1))).toFun ((mpMap (A.d n)).toFun p.1)))) =
        (modPolyKMod (A.obj (((n + 1) + 1) - 1))).zero := by
      rw [(mpMap _).map_add, (mpMap _).map_add]
      have hg :
          (mpMap (castObj A.obj (by omega : (((n + 1) - 1) + 1) = ((n + 1) + 1) - 1))).toFun
            ((mpMap (A.d ((n + 1) - 1))).toFun
              ((mpMap (castObj A.obj (by omega : ((n - 1) + 1) = (n + 1) - 1))).toFun
                ((mpMap (A.d (n - 1))).toFun p.2))) =
          (modPolyKMod (A.obj (((n + 1) + 1) - 1))).zero := by
        refine Quotient.inductionOn p.2 (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap]
        have hstep : ∀ {u v : Int} (huv : u + 1 = v) (x : (A.obj u).carrier),
            (A.d v).toFun ((castObj A.obj huv).toFun ((A.d u).toFun x)) = (A.obj (v + 1)).zero := by
          intro u v huv x
          cases huv
          exact A.d_sq u x
        rw [hstep (by omega : (n - 1) + 1 = (n + 1) - 1) (getModCoeff a k), (castObj _ _).map_zero]
        rfl
      rw [hg, (modPolyKMod _).zero_add]
      rw [kLinear_map_signSmul, kLinear_map_signSmul, signSmul_succ]
      have hf :
          (mpMap (castObj A.obj (by omega : (((n + 1) - 1) + 1) = ((n + 1) + 1) - 1))).toFun
            ((mpMap (A.d ((n + 1) - 1))).toFun
              ((mpMap (castObj A.obj (by omega : n = (n + 1) - 1))).toFun
                ((mpDeriv (A.obj n)).toFun p.1))) =
          (mpMap (castObj A.obj (by omega : n + 1 = ((n + 1) + 1) - 1))).toFun
            ((mpDeriv (A.obj (n + 1))).toFun ((mpMap (A.d n)).toFun p.1)) := by
        rw [← mpMap_mpDeriv]
        refine Quotient.inductionOn ((mpDeriv (A.obj n)).toFun p.1) (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap,
            getModCoeff_mlMap, getModCoeff_mlMap]
        have hcomm : ∀ {u v w : Int} (h1 : u = v) (h2 : v + 1 = w) (h3 : u + 1 = w)
            (x : (A.obj u).carrier),
            (castObj A.obj h2).toFun ((A.d v).toFun ((castObj A.obj h1).toFun x)) =
            (castObj A.obj h3).toFun ((A.d u).toFun x) := by
          intro u v w h1 h2 h3 x
          cases h1; cases h2; rfl
        exact hcomm (by omega) (by omega) (by omega) (getModCoeff a k)
      rw [hf]
      exact m_add_right_neg (modPolyKMod _) _
    exact Prod.ext h1 h2

private def pathC (A : CochainComplex K) : CochainMap A (pathObj A) where
  app := fun n =>
    { toFun := fun x => ((mpConst (A.obj n)).toFun x, (modPolyKMod _).zero)
      map_zero := Prod.ext (mpConst _).map_zero rfl
      map_add := fun x y => Prod.ext ((mpConst _).map_add x y) ((modPolyKMod _).zero_add _).symm
      map_smul := fun c x => Prod.ext ((mpConst _).map_smul c x) (m_smul_zero (modPolyKMod _) c).symm }
  comm_d := fun n x => by
    apply Prod.ext
    · exact Quotient.sound (fun k => by cases k <;> simp [mlMap, getModCoeff])
    · have hd0 : (mpDeriv (A.obj n)).toFun ((mpConst (A.obj n)).toFun x) = (modPolyKMod _).zero :=
        Quotient.sound (fun k => by rw [getModCoeff_mlDeriv]; exact m_smul_zero _ _)
      change (modPolyKMod _).add
          ((mpMap _).toFun ((mpMap _).toFun (modPolyKMod _).zero))
          ((modPolyKMod _).signSmul n ((mpMap _).toFun ((mpDeriv _).toFun ((mpConst _).toFun x)))) =
        (modPolyKMod _).zero
      rw [(mpMap _).map_zero, (mpMap _).map_zero, hd0, (mpMap _).map_zero,
          signSmul_zero, (modPolyKMod _).zero_add]

private def pathEv0 (A : CochainComplex K) : CochainMap (pathObj A) A where
  app := fun n =>
    { toFun := fun p => (mpEv0 (A.obj n)).toFun p.1
      map_zero := rfl
      map_add := fun x y => (mpEv0 _).map_add x.1 y.1
      map_smul := fun c x => (mpEv0 _).map_smul c x.1 }
  comm_d := fun n p => by
    rcases p with ⟨p1, _⟩
    exact Quotient.inductionOn p1 (fun a => (getModCoeff_mlMap (A.d n) a 0).symm)

private def pathEv1 (A : CochainComplex K) : CochainMap (pathObj A) A where
  app := fun n =>
    { toFun := fun p => (mpEv1 (A.obj n)).toFun p.1
      map_zero := rfl
      map_add := fun x y => (mpEv1 _).map_add x.1 y.1
      map_smul := fun c x => (mpEv1 _).map_smul c x.1 }
  comm_d := fun n p => by
    rcases p with ⟨p1, _⟩
    exact Quotient.inductionOn p1 (fun a => (mlSum_mlMap (A.d n) a).symm)

private def pathMap {A B : CochainComplex K} (f : CochainMap A B) :
    CochainMap (pathObj A) (pathObj B) where
  app := fun n =>
    { toFun := fun p => ((mpMap (f.app n)).toFun p.1, (mpMap (f.app (n - 1))).toFun p.2)
      map_zero := Prod.ext (mpMap _).map_zero (mpMap _).map_zero
      map_add := fun x y => Prod.ext ((mpMap _).map_add x.1 y.1) ((mpMap _).map_add x.2 y.2)
      map_smul := fun c x => Prod.ext ((mpMap _).map_smul c x.1) ((mpMap _).map_smul c x.2) }
  comm_d := fun n p => by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · refine Quotient.inductionOn p1 (fun a => Quotient.sound (fun k => ?_))
      rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap, f.comm_d n]
    · change (modPolyKMod _).add
          ((mpMap _).toFun ((mpMap _).toFun ((mpMap _).toFun p2)))
          ((modPolyKMod _).signSmul n ((mpMap _).toFun ((mpDeriv _).toFun ((mpMap _).toFun p1)))) =
        (mpMap _).toFun ((modPolyKMod _).add
          ((mpMap _).toFun ((mpMap _).toFun p2))
          ((modPolyKMod _).signSmul n ((mpMap _).toFun ((mpDeriv _).toFun p1))))
      rw [(mpMap _).map_add, kLinear_map_signSmul]
      apply congrArg₂ (modPolyKMod _).add
      · refine Quotient.inductionOn p2 (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap,
            getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap,
            f.comm_d (n - 1), castObj_comm_map f.app]
      · rw [← mpMap_mpDeriv]
        apply congrArg ((modPolyKMod _).signSmul n)
        refine Quotient.inductionOn ((mpDeriv _).toFun p1) (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap,
            castObj_comm_map f.app]

private def pathContraction (A : CochainComplex K) :
    ChainHomotopy (cochainComp (pathC A) (pathEv0 A)) (cochainId (pathObj A)) where
  h := fun n =>
    let castG : KLinear (A.obj ((n + 1) - 1)) (A.obj n) := castObj A.obj (by omega)
    { toFun := fun p =>
        ((modPolyKMod (A.obj n)).signSmul n ((mpInteg (A.obj n)).toFun ((mpMap castG).toFun p.2)),
         (modPolyKMod (A.obj (n - 1))).zero)
      map_zero := by
        dsimp only [pathObj, prodKMod]
        exact Prod.ext (by rw [(mpMap _).map_zero, (mpInteg _).map_zero, signSmul_zero]) rfl
      map_add := fun x y => by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        dsimp only [pathObj, prodKMod]
        exact Prod.ext
          (by rw [(mpMap _).map_add, (mpInteg _).map_add, signSmul_add])
          ((modPolyKMod _).zero_add _).symm
      map_smul := fun c x => by
        rcases x with ⟨x1, x2⟩
        dsimp only [pathObj, prodKMod]
        exact Prod.ext
          (by rw [(mpMap _).map_smul, (mpInteg _).map_smul, signSmul_smul])
          (m_smul_zero (modPolyKMod _) c).symm }
  homotopy_eq := fun n p => by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · -- First component: (-1)^n d(∫ g) + (-1)^{n+1} ∫(d g + (-1)^{n+1} f') = f - c(ev0 f)
      change (modPolyKMod _).add
          ((mpMap (A.d n)).toFun ((modPolyKMod _).signSmul n
            ((mpInteg _).toFun ((mpMap (castObj A.obj (by omega : (n + 1) - 1 = n))).toFun p2))))
          ((modPolyKMod _).signSmul (n + 1) ((mpInteg _).toFun
            ((mpMap (castObj A.obj (by omega : ((n + 1) + 1) - 1 = n + 1))).toFun
              ((modPolyKMod _).add
                ((mpMap (castObj A.obj (by omega : ((n + 1) - 1) + 1 = ((n + 1) + 1) - 1))).toFun
                  ((mpMap (A.d ((n + 1) - 1))).toFun p2))
                ((modPolyKMod _).signSmul (n + 1)
                  ((mpMap (castObj A.obj (by omega : n + 1 = ((n + 1) + 1) - 1))).toFun
                    ((mpDeriv (A.obj (n + 1))).toFun p1))))))) =
        (modPolyKMod _).sub p1 ((mpConst _).toFun ((mpEv0 _).toFun p1))
      rw [(mpMap _).map_add, (mpInteg _).map_add, signSmul_add,
          kLinear_map_signSmul (mpMap (A.d n)),
          kLinear_map_signSmul (mpMap _), kLinear_map_signSmul (mpInteg _),
          signSmul_idem]
      have hf_term :
          (mpInteg (A.obj (n + 1))).toFun
            ((mpMap (castObj A.obj (by omega : ((n + 1) + 1) - 1 = n + 1))).toFun
              ((mpMap (castObj A.obj (by omega : n + 1 = ((n + 1) + 1) - 1))).toFun
                ((mpDeriv (A.obj (n + 1))).toFun p1))) =
          (modPolyKMod (A.obj (n + 1))).sub p1 ((mpConst _).toFun ((mpEv0 _).toFun p1)) := by
        have hid : (mpMap (castObj A.obj (by omega : ((n + 1) + 1) - 1 = n + 1))).toFun
            ((mpMap (castObj A.obj (by omega : n + 1 = ((n + 1) + 1) - 1))).toFun
              ((mpDeriv (A.obj (n + 1))).toFun p1)) = (mpDeriv (A.obj (n + 1))).toFun p1 := by
          refine Quotient.inductionOn ((mpDeriv _).toFun p1) (fun a => Quotient.sound (fun k => ?_))
          rw [getModCoeff_mlMap, getModCoeff_mlMap, castObj_trans, castObj_refl]
        rw [hid, mpInteg_mpDeriv]
      have hg_term :
          (mpMap (A.d n)).toFun ((mpInteg (A.obj n)).toFun
            ((mpMap (castObj A.obj (by omega : (n + 1) - 1 = n))).toFun p2)) =
          (mpInteg (A.obj (n + 1))).toFun
            ((mpMap (castObj A.obj (by omega : ((n + 1) + 1) - 1 = n + 1))).toFun
              ((mpMap (castObj A.obj (by omega : ((n + 1) - 1) + 1 = ((n + 1) + 1) - 1))).toFun
                ((mpMap (A.d ((n + 1) - 1))).toFun p2))) := by
        rw [mpMap_mpInteg]
        apply congrArg (mpInteg (A.obj (n + 1))).toFun
        refine Quotient.inductionOn p2 (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap,
            getModCoeff_mlMap, getModCoeff_mlMap, castObj_trans]
        have hcomm : ∀ {u v : Int} (h1 : u = v) (h2 : u + 1 = v + 1) (x : (A.obj u).carrier),
            (A.d v).toFun ((castObj A.obj h1).toFun x) =
            (castObj A.obj h2).toFun ((A.d u).toFun x) := by
          intro u v h1 h2 x; cases h1; rfl
        exact hcomm (by omega) (by omega) (getModCoeff a k)
      rw [hf_term, ← hg_term, signSmul_succ, ← (modPolyKMod _).add_assoc,
          m_add_right_neg, (modPolyKMod _).zero_add]
    · -- Second component: 0 + (-1)^n (-1)^n (∫ g)' + 0 = g - 0
      change (modPolyKMod _).add
          ((modPolyKMod _).add
            ((mpMap _).toFun ((mpMap _).toFun (modPolyKMod _).zero))
            ((modPolyKMod _).signSmul n
              ((mpMap (castObj A.obj (by omega : n = (n + 1) - 1))).toFun
                ((mpDeriv (A.obj n)).toFun
                  ((modPolyKMod _).signSmul n
                    ((mpInteg (A.obj n)).toFun
                      ((mpMap (castObj A.obj (by omega : (n + 1) - 1 = n))).toFun p2)))))))
          (modPolyKMod _).zero =
        (modPolyKMod _).sub p2 (modPolyKMod _).zero
      rw [(mpMap _).map_zero, (mpMap _).map_zero, (modPolyKMod _).zero_add,
          (modPolyKMod _).add_zero, kLinear_map_signSmul (mpDeriv _),
          kLinear_map_signSmul (mpMap _), signSmul_idem, mpDeriv_mpInteg]
      have hback :
          (mpMap (castObj A.obj (by omega : n = (n + 1) - 1))).toFun
            ((mpMap (castObj A.obj (by omega : (n + 1) - 1 = n))).toFun p2) = p2 := by
        refine Quotient.inductionOn p2 (fun a => Quotient.sound (fun k => ?_))
        rw [getModCoeff_mlMap, getModCoeff_mlMap, castObj_trans, castObj_refl]
      rw [hback]
      unfold KMod.sub
      rw [m_neg_zero, (modPolyKMod _).add_zero]

private def buildFunctorialPath (K : CharZeroField) : FunctorialPathSpec K where
  P := pathObj
  mapP := fun f => pathMap f
  c := pathC
  ev0 := pathEv0
  ev1 := pathEv1
  ev0_comp_c := fun _ _ _ => rfl
  ev1_comp_c := fun A n x => (A.obj n).add_zero x
  contraction := pathContraction
  mapP_id := fun A n p => by
    rcases p with ⟨p1, p2⟩
    exact Prod.ext
      (Quotient.inductionOn p1 (fun a => Quotient.sound (fun k => getModCoeff_mlMap _ a k)))
      (Quotient.inductionOn p2 (fun a => Quotient.sound (fun k => getModCoeff_mlMap _ a k)))
  mapP_comp := fun g f n p => by
    rcases p with ⟨p1, p2⟩
    exact Prod.ext
      (Quotient.inductionOn p1 (fun a => Quotient.sound (fun k => by
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap]; rfl)))
      (Quotient.inductionOn p2 (fun a => Quotient.sound (fun k => by
        rw [getModCoeff_mlMap, getModCoeff_mlMap, getModCoeff_mlMap]; rfl)))
  mapP_c := fun f n x => Prod.ext
    (Quotient.sound (fun k => by cases k <;> simp [mlMap, getModCoeff]))
    rfl
  mapP_ev0 := fun f n p => by
    rcases p with ⟨p1, _⟩
    exact Quotient.inductionOn p1 (fun a => getModCoeff_mlMap (f.app n) a 0)
  mapP_ev1 := fun f n p => by
    rcases p with ⟨p1, _⟩
    exact Quotient.inductionOn p1 (fun a => mlSum_mlMap (f.app n) a)

end Part3_FunctorialPath

/-! ## Part 4: Explicit Functorial Cochain Cylinder `Cyl(V) = V ⊕ V' ⊕ sV` -/

section Part4_FunctorialCyl

variable {K : CharZeroField}

private def tripleKMod (M₁ M₂ M₃ : KMod K) : KMod K :=
  prodKMod M₁ (prodKMod M₂ M₃)

private def cochainCyl (V : CochainComplex K) : CochainComplex K where
  obj := fun n => tripleKMod (V.obj n) (V.obj n) (V.obj (n + 1))
  d := fun n =>
    { toFun := fun t =>
        ((V.obj (n + 1)).sub ((V.d n).toFun t.1) t.2.2,
         ((V.obj (n + 1)).add ((V.d n).toFun t.2.1) t.2.2,
          (V.obj ((n + 1) + 1)).neg ((V.d (n + 1)).toFun t.2.2)))
      map_zero := by
        dsimp only [tripleKMod, prodKMod, KMod.sub]
        apply Prod.ext
        · dsimp only; rw [(V.d n).map_zero, m_neg_zero, (V.obj _).zero_add]
        · apply Prod.ext
          · dsimp only; rw [(V.d n).map_zero, (V.obj _).zero_add]
          · dsimp only; rw [(V.d (n + 1)).map_zero, m_neg_zero]
      map_add := fun x y => by
        rcases x with ⟨x1, x2, x3⟩
        rcases y with ⟨y1, y2, y3⟩
        dsimp only [tripleKMod, prodKMod, KMod.sub]
        apply Prod.ext
        · dsimp only
          rw [(V.d n).map_add, m_neg_add]
          have h4 : ∀ (M : KMod K) (a1 a2 b1 b2 : M.carrier),
              M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2) := fun M a1 a2 b1 b2 => by
            rw [M.add_assoc, M.add_assoc, ← M.add_assoc a2, M.add_comm a2 b1, M.add_assoc b1]
          exact h4 (V.obj (n + 1)) _ _ _ _
        · apply Prod.ext
          · dsimp only
            rw [(V.d n).map_add]
            have h4 : ∀ (M : KMod K) (a1 a2 b1 b2 : M.carrier),
                M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2) := fun M a1 a2 b1 b2 => by
              rw [M.add_assoc, M.add_assoc, ← M.add_assoc a2, M.add_comm a2 b1, M.add_assoc b1]
            exact h4 (V.obj (n + 1)) _ _ _ _
          · dsimp only; rw [(V.d (n + 1)).map_add, m_neg_add]
      map_smul := fun c x => by
        rcases x with ⟨x1, x2, x3⟩
        dsimp only [tripleKMod, prodKMod, KMod.sub]
        apply Prod.ext
        · dsimp only; rw [(V.d n).map_smul, (V.obj _).smul_add, m_smul_neg]
        · apply Prod.ext
          · dsimp only; rw [(V.d n).map_smul, (V.obj _).smul_add]
          · dsimp only; rw [(V.d (n + 1)).map_smul, m_smul_neg] }
  d_sq := fun n t => by
    rcases t with ⟨t1, t2, t3⟩
    dsimp only [tripleKMod, prodKMod, KMod.sub]
    apply Prod.ext
    · dsimp only
      rw [(V.d (n + 1)).map_add, kLinear_map_neg, V.d_sq n t1,
          (V.obj _).zero_add, m_neg_neg, (V.obj _).add_left_neg]
    · apply Prod.ext
      · dsimp only
        rw [(V.d (n + 1)).map_add, V.d_sq n t2, (V.obj _).zero_add, m_add_right_neg]
      · dsimp only
        rw [kLinear_map_neg, V.d_sq (n + 1) t3, m_neg_zero, m_neg_zero]

private def cylI0 (V : CochainComplex K) : CochainMap V (cochainCyl V) where
  app := fun n =>
    { toFun := fun v => (v, ((V.obj n).zero, (V.obj (n + 1)).zero))
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl (Prod.ext ((V.obj n).zero_add _).symm ((V.obj _).zero_add _).symm)
      map_smul := fun c _ => Prod.ext rfl (Prod.ext (m_smul_zero _ c).symm (m_smul_zero _ c).symm) }
  comm_d := fun n v => by
    dsimp only [cochainCyl, tripleKMod, prodKMod, KMod.sub]
    apply Prod.ext
    · dsimp only; rw [m_neg_zero, (V.obj _).add_zero]
    · apply Prod.ext
      · dsimp only; rw [(V.d n).map_zero, (V.obj _).zero_add]
      · dsimp only; rw [(V.d (n + 1)).map_zero, m_neg_zero]

private def cylI1 (V : CochainComplex K) : CochainMap V (cochainCyl V) where
  app := fun n =>
    { toFun := fun v => ((V.obj n).zero, (v, (V.obj (n + 1)).zero))
      map_zero := rfl
      map_add := fun _ _ => Prod.ext ((V.obj n).zero_add _).symm (Prod.ext rfl ((V.obj _).zero_add _).symm)
      map_smul := fun c _ => Prod.ext (m_smul_zero _ c).symm (Prod.ext rfl (m_smul_zero _ c).symm) }
  comm_d := fun n v => by
    dsimp only [cochainCyl, tripleKMod, prodKMod, KMod.sub]
    apply Prod.ext
    · dsimp only; rw [(V.d n).map_zero, m_neg_zero, (V.obj _).zero_add]
    · apply Prod.ext
      · dsimp only; rw [(V.obj _).add_zero]
      · dsimp only; rw [(V.d (n + 1)).map_zero, m_neg_zero]

private def cylP (V : CochainComplex K) : CochainMap (cochainCyl V) V where
  app := fun n =>
    { toFun := fun t => (V.obj n).add t.1 t.2.1
      map_zero := (V.obj n).zero_add _
      map_add := fun x y => by
        have h4 : ∀ (M : KMod K) (a1 a2 b1 b2 : M.carrier),
            M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2) := fun M a1 a2 b1 b2 => by
          rw [M.add_assoc, M.add_assoc, ← M.add_assoc a2, M.add_comm a2 b1, M.add_assoc b1]
        exact h4 (V.obj n) _ _ _ _
      map_smul := fun c x => ((V.obj n).smul_add c x.1 x.2.1).symm }
  comm_d := fun n t => by
    change (V.d n).toFun ((V.obj n).add t.1 t.2.1) =
      (V.obj (n + 1)).add ((V.obj (n + 1)).sub ((V.d n).toFun t.1) t.2.2)
        ((V.obj (n + 1)).add ((V.d n).toFun t.2.1) t.2.2)
    unfold KMod.sub
    rw [(V.d n).map_add]
    have hcancel : ∀ (M : KMod K) (a b c : M.carrier),
        M.add a b = M.add (M.add a (M.neg c)) (M.add b c) := fun M a b c => by
      rw [M.add_assoc, ← M.add_assoc (M.neg c), M.add_comm (M.neg c) b,
          M.add_assoc b, M.add_left_neg, M.add_zero]
    exact hcancel (V.obj (n + 1)) _ _ _

private def cylMap {V W : CochainComplex K} (f : CochainMap V W) :
    CochainMap (cochainCyl V) (cochainCyl W) where
  app := fun n =>
    { toFun := fun t => ((f.app n).toFun t.1, ((f.app n).toFun t.2.1, (f.app (n + 1)).toFun t.2.2))
      map_zero := Prod.ext (f.app n).map_zero (Prod.ext (f.app n).map_zero (f.app (n + 1)).map_zero)
      map_add := fun x y => Prod.ext ((f.app n).map_add x.1 y.1)
        (Prod.ext ((f.app n).map_add x.2.1 y.2.1) ((f.app (n + 1)).map_add x.2.2 y.2.2))
      map_smul := fun c x => Prod.ext ((f.app n).map_smul c x.1)
        (Prod.ext ((f.app n).map_smul c x.2.1) ((f.app (n + 1)).map_smul c x.2.2)) }
  comm_d := fun n t => by
    rcases t with ⟨t1, t2, t3⟩
    dsimp only [cochainCyl, tripleKMod, prodKMod, KMod.sub]
    apply Prod.ext
    · dsimp only; rw [(f.app (n + 1)).map_add, kLinear_map_neg, f.comm_d n]
    · apply Prod.ext
      · dsimp only; rw [(f.app (n + 1)).map_add, f.comm_d n]
      · dsimp only; rw [kLinear_map_neg, f.comm_d (n + 1)]

private def cylContraction (V : CochainComplex K) :
    ChainHomotopy (cochainComp (cylI0 V) (cylP V)) (cochainId (cochainCyl V)) where
  h := fun n =>
    { toFun := fun t => ((V.obj n).zero, ((V.obj n).zero, t.2.1))
      map_zero := rfl
      map_add := fun _ _ => Prod.ext ((V.obj n).zero_add _).symm (Prod.ext ((V.obj n).zero_add _).symm rfl)
      map_smul := fun c _ => Prod.ext (m_smul_zero _ c).symm (Prod.ext (m_smul_zero _ c).symm rfl) }
  homotopy_eq := fun n t => by
    rcases t with ⟨t1, t2, t3⟩
    dsimp only [cochainCyl, tripleKMod, prodKMod, cylI0, cylP, cochainComp, cochainId, KMod.sub]
    apply Prod.ext
    · dsimp only
      rw [(V.d n).map_zero, (V.obj _).zero_add, (V.obj _).add_zero, m_neg_add,
          ← (V.obj _).add_assoc, m_add_right_neg, (V.obj _).zero_add]
    · apply Prod.ext
      · dsimp only
        rw [(V.d n).map_zero, (V.obj _).zero_add, (V.obj _).add_zero, m_neg_zero, (V.obj _).add_zero]
      · dsimp only
        rw [← (V.obj _).add_assoc, (V.obj _).add_left_neg, (V.obj _).zero_add,
            m_neg_zero, (V.obj _).add_zero]

private def cylToTriple {V W : CochainComplex K} (Φ : CochainMap (cochainCyl V) W) :
    HomotopyTriple V W where
  f0 := cochainComp Φ (cylI0 V)
  f1 := cochainComp Φ (cylI1 V)
  hom :=
    { h := fun n =>
        { toFun := fun x => (Φ.app n).toFun ((V.obj n).zero, ((V.obj n).zero, x))
          map_zero := (Φ.app n).map_zero
          map_add := fun x y => by
            have h := (Φ.app n).map_add
              ((V.obj n).zero, ((V.obj n).zero, x))
              ((V.obj n).zero, ((V.obj n).zero, y))
            simpa [cochainCyl, tripleKMod, prodKMod, (V.obj n).zero_add] using h
          map_smul := fun c x => by
            have h := (Φ.app n).map_smul c ((V.obj n).zero, ((V.obj n).zero, x))
            simpa [cochainCyl, tripleKMod, prodKMod, m_smul_zero] using h }
      homotopy_eq := fun n x => by
        let z0 : ((cochainCyl V).obj n).carrier := ((V.obj n).zero, ((V.obj n).zero, x))
        let z1 : ((cochainCyl V).obj (n + 1)).carrier :=
          ((V.obj (n + 1)).zero, ((V.obj (n + 1)).zero, (V.d (n + 1)).toFun x))
        change (W.obj (n + 1)).add ((W.d n).toFun ((Φ.app n).toFun z0)) ((Φ.app (n + 1)).toFun z1) =
          (W.obj (n + 1)).sub
            ((Φ.app (n + 1)).toFun (((cylI1 V).app (n + 1)).toFun x))
            ((Φ.app (n + 1)).toFun (((cylI0 V).app (n + 1)).toFun x))
        rw [Φ.comm_d n z0, ← (Φ.app (n + 1)).map_add]
        have hsum :
            ((cochainCyl V).obj (n + 1)).add (((cochainCyl V).d n).toFun z0) z1 =
            ((cochainCyl V).obj (n + 1)).sub
              (((cylI1 V).app (n + 1)).toFun x)
              (((cylI0 V).app (n + 1)).toFun x) := by
          dsimp only [z0, z1, cochainCyl, tripleKMod, prodKMod, cylI1, cylI0, KMod.sub]
          apply Prod.ext
          · dsimp only
            rw [(V.d n).map_zero, (V.obj _).zero_add, (V.obj _).add_zero]
          · apply Prod.ext
            · dsimp only
              rw [(V.d n).map_zero, (V.obj _).zero_add, (V.obj _).add_zero, m_neg_zero, (V.obj _).add_zero]
            · dsimp only
              rw [(V.obj _).add_left_neg, m_neg_zero, (V.obj _).zero_add]
        rw [hsum]
        unfold KMod.sub
        rw [(Φ.app (n + 1)).map_add, kLinear_map_neg] }

private def tripleToCyl {V W : CochainComplex K} (T : HomotopyTriple V W) :
    CochainMap (cochainCyl V) W where
  app := fun n =>
    { toFun := fun t =>
        (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun t.1) ((T.f1.app n).toFun t.2.1))
          ((T.hom.h n).toFun t.2.2)
      map_zero := by
        dsimp only [cochainCyl, tripleKMod, prodKMod]
        rw [(T.f0.app n).map_zero, (T.f1.app n).map_zero, (T.hom.h n).map_zero,
            (W.obj n).zero_add, (W.obj n).zero_add]
      map_add := fun x y => by
        rcases x with ⟨x1, x2, x3⟩
        rcases y with ⟨y1, y2, y3⟩
        dsimp only [cochainCyl, tripleKMod, prodKMod]
        rw [(T.f0.app n).map_add, (T.f1.app n).map_add, (T.hom.h n).map_add]
        have h6 : ∀ (M : KMod K) (a1 a2 b1 b2 c1 c2 : M.carrier),
            M.add (M.add (M.add a1 a2) (M.add b1 b2)) (M.add c1 c2) =
            M.add (M.add (M.add a1 b1) c1) (M.add (M.add a2 b2) c2) := fun M a1 a2 b1 b2 c1 c2 => by
          have h12 : M.add (M.add a1 a2) (M.add b1 b2) = M.add (M.add a1 b1) (M.add a2 b2) := by
            rw [M.add_assoc, M.add_assoc, ← M.add_assoc a2, M.add_comm a2 b1, M.add_assoc b1]
          rw [h12, M.add_assoc, M.add_assoc, ← M.add_assoc (M.add a2 b2),
              M.add_comm (M.add a2 b2) c1, M.add_assoc c1, ← M.add_assoc, ← M.add_assoc]
        exact h6 (W.obj n) _ _ _ _ _ _
      map_smul := fun c x => by
        rcases x with ⟨x1, x2, x3⟩
        dsimp only [cochainCyl, tripleKMod, prodKMod]
        rw [(T.f0.app n).map_smul, (T.f1.app n).map_smul, (T.hom.h n).map_smul,
            (W.obj n).smul_add, (W.obj n).smul_add] }
  comm_d := fun n t => by
    change (W.d n).toFun
        ((W.obj n).add ((W.obj n).add ((T.f0.app n).toFun t.1) ((T.f1.app n).toFun t.2.1))
          ((T.hom.h n).toFun t.2.2)) =
      (W.obj (n + 1)).add
        ((W.obj (n + 1)).add
          ((T.f0.app (n + 1)).toFun ((V.obj (n + 1)).sub ((V.d n).toFun t.1) t.2.2))
          ((T.f1.app (n + 1)).toFun ((V.obj (n + 1)).add ((V.d n).toFun t.2.1) t.2.2)))
        ((T.hom.h (n + 1)).toFun ((V.obj ((n + 1) + 1)).neg ((V.d (n + 1)).toFun t.2.2)))
    unfold KMod.sub
    rw [(W.d n).map_add, (W.d n).map_add, T.f0.comm_d n, T.f1.comm_d n,
        (T.f0.app (n + 1)).map_add, kLinear_map_neg,
        (T.f1.app (n + 1)).map_add, kLinear_map_neg]
    have hhom := T.hom.homotopy_eq n t.2.2
    unfold KMod.sub at hhom
    have hrearr : ∀ (M : KMod K) (A B X Y DH HD : M.carrier),
        M.add DH HD = M.add Y (M.neg X) →
        M.add (M.add A B) DH = M.add (M.add (M.add A (M.neg X)) (M.add B Y)) (M.neg HD) :=
      fun M A B X Y DH HD h => by
        have hdh : DH = M.add (M.add Y (M.neg X)) (M.neg HD) := by
          have h1 := congrArg (fun u => M.add u (M.neg HD)) h
          rw [M.add_assoc, m_add_right_neg, M.add_zero] at h1
          exact h1
        rw [hdh, ← M.add_assoc (M.add A B), M.add_assoc A B, ← M.add_assoc B Y,
            M.add_comm (M.add B Y) (M.neg X), ← M.add_assoc A (M.neg X)]
    exact hrearr (W.obj (n + 1)) _ _ _ _ _ _ hhom

private def buildFunctorialCyl (K : CharZeroField) : FunctorialCylSpec K where
  Cyl := cochainCyl
  mapCyl := fun f => cylMap f
  i0 := cylI0
  i1 := cylI1
  p := cylP
  p_comp_i0 := fun V n x => (V.obj n).add_zero x
  p_comp_i1 := fun V n x => (V.obj n).zero_add x
  coprod_inj := fun V n x₁ y₁ x₂ y₂ h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    change (V.obj n).add x₁ (V.obj n).zero = (V.obj n).add x₂ (V.obj n).zero at h1
    change (V.obj n).add (V.obj n).zero y₁ = (V.obj n).add (V.obj n).zero y₂ at h2
    rw [(V.obj n).add_zero, (V.obj n).add_zero] at h1
    rw [(V.obj n).zero_add, (V.obj n).zero_add] at h2
    exact ⟨h1, h2⟩
  contraction := cylContraction
  mapCyl_id := fun _ _ _ => rfl
  mapCyl_comp := fun _ _ _ _ => rfl
  mapCyl_i0 := fun f n _ => Prod.ext rfl (Prod.ext (f.app n).map_zero (f.app (n + 1)).map_zero)
  mapCyl_i1 := fun f n _ => Prod.ext (f.app n).map_zero (Prod.ext rfl (f.app (n + 1)).map_zero)
  mapCyl_p := fun f n t => ((f.app n).map_add t.1 t.2.1).symm
  universal := fun V W => ⟨
    { toFun := cylToTriple
      invFun := tripleToCyl
      left_inv := fun Φ => by
        apply cochainMap_ext
        intro n t
        rcases t with ⟨t1, t2, t3⟩
        let e1 : ((cochainCyl V).obj n).carrier := (t1, ((V.obj n).zero, (V.obj (n + 1)).zero))
        let e2 : ((cochainCyl V).obj n).carrier := ((V.obj n).zero, (t2, (V.obj (n + 1)).zero))
        let e3 : ((cochainCyl V).obj n).carrier := ((V.obj n).zero, ((V.obj n).zero, t3))
        change (W.obj n).add ((W.obj n).add ((Φ.app n).toFun e1) ((Φ.app n).toFun e2)) ((Φ.app n).toFun e3) =
          (Φ.app n).toFun (t1, (t2, t3))
        rw [← (Φ.app n).map_add e1 e2, ← (Φ.app n).map_add (((cochainCyl V).obj n).add e1 e2) e3]
        apply congrArg (Φ.app n).toFun
        apply Prod.ext
        · change (V.obj n).add ((V.obj n).add t1 (V.obj n).zero) (V.obj n).zero = t1
          rw [(V.obj n).add_zero, (V.obj n).add_zero]
        · apply Prod.ext
          · change (V.obj n).add ((V.obj n).add (V.obj n).zero t2) (V.obj n).zero = t2
            rw [(V.obj n).zero_add, (V.obj n).add_zero]
          · change (V.obj (n + 1)).add ((V.obj (n + 1)).add (V.obj (n + 1)).zero (V.obj (n + 1)).zero) t3 = t3
            rw [(V.obj _).zero_add, (V.obj _).zero_add]
      right_inv := fun T => by
        have hExt : ∀ {T₁ T₂ : HomotopyTriple V W},
            T₁.f0 = T₂.f0 → T₁.f1 = T₂.f1 →
            (∀ n x, (T₁.hom.h n).toFun x = (T₂.hom.h n).toFun x) → T₁ = T₂ := by
          intro T₁ T₂ h0 h1 hh
          cases T₁ with | mk f0₁ f1₁ hom₁ =>
          cases T₂ with | mk f0₂ f1₂ hom₂ =>
          dsimp only at h0 h1 hh
          subst h0; subst h1
          cases hom₁; cases hom₂
          have hfun : _ = _ := funext (fun n => kLinear_ext (hh n))
          cases hfun; rfl
        apply hExt
        · apply cochainMap_ext; intro n v
          change (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun v) ((T.f1.app n).toFun (V.obj n).zero))
              ((T.hom.h n).toFun (V.obj (n + 1)).zero) = (T.f0.app n).toFun v
          rw [(T.f1.app n).map_zero, (T.hom.h n).map_zero, (W.obj n).add_zero, (W.obj n).add_zero]
        · apply cochainMap_ext; intro n v
          change (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun (V.obj n).zero) ((T.f1.app n).toFun v))
              ((T.hom.h n).toFun (V.obj (n + 1)).zero) = (T.f1.app n).toFun v
          rw [(T.f0.app n).map_zero, (T.hom.h n).map_zero, (W.obj n).zero_add, (W.obj n).add_zero]
        · intro n x
          change (W.obj n).add ((W.obj n).add ((T.f0.app n).toFun (V.obj n).zero) ((T.f1.app n).toFun (V.obj n).zero))
              ((T.hom.h n).toFun x) = (T.hom.h n).toFun x
          rw [(T.f0.app n).map_zero, (T.f1.app n).map_zero, (W.obj n).zero_add, (W.obj n).zero_add] }⟩

end Part4_FunctorialCyl

/-! ## Part 5: Positive Witness `Cyl(K[x]) = K[x₀, x₁] ⊗ Λ(s)` & Negative Witness -/

section Part5_PolyCDGACyl

variable {K : CharZeroField}

private def polyX (K : CharZeroField) : Poly K :=
  Quotient.mk (polySetoid K) [K.zero, K.one]

private def polyMulLinear (u : Poly K) : KLinear (polyKMod K) (polyKMod K) where
  toFun := fun v => polyMul u v
  map_zero := Quotient.inductionOn u (fun a => Quotient.sound (polyRel_listMul_nil_right a))
  map_add := fun v₁ v₂ => Quotient.inductionOn₃ u v₁ v₂ (fun a b c =>
    Quotient.sound (polyRel_listMul_add_right a b c))
  map_smul := fun c v => Quotient.inductionOn₂ u v (fun a b =>
    Quotient.sound (polyRel_listMul_smul_right c a b))

private lemma polyAdd_assoc' (u v w : Poly K) :
    polyAdd (polyAdd u v) w = polyAdd u (polyAdd v w) := (polyKMod K).add_assoc u v w

private lemma polyZero_add' (u : Poly K) : polyAdd polyZero u = u := (polyKMod K).zero_add u
private lemma polyAdd_zero' (u : Poly K) : polyAdd u polyZero = u := (polyKMod K).add_zero u
private lemma polyAdd_comm' (u v : Poly K) : polyAdd u v = polyAdd v u := (polyKMod K).add_comm u v
private lemma polyAdd_left_neg' (u : Poly K) : polyAdd (polyNeg u) u = polyZero := (polyKMod K).add_left_neg u
private lemma polyAdd_right_neg' (u : Poly K) : polyAdd u (polyNeg u) = polyZero := m_add_right_neg (polyKMod K) u
private lemma polyNeg_zero' : polyNeg (K := K) polyZero = polyZero := m_neg_zero (polyKMod K)
private lemma polyNeg_add' (u v : Poly K) : polyNeg (polyAdd u v) = polyAdd (polyNeg u) (polyNeg v) :=
  m_neg_add (polyKMod K) u v
private lemma polySmul_zero' (c : K.carrier) : polySmul c (polyZero (K := K)) = polyZero :=
  m_smul_zero (polyKMod K) c
private lemma polySmul_add' (c : K.carrier) (u v : Poly K) :
    polySmul c (polyAdd u v) = polyAdd (polySmul c u) (polySmul c v) := (polyKMod K).smul_add c u v

private lemma polyMul_zero_left (v : Poly K) : polyMul polyZero v = polyZero :=
  Quotient.inductionOn v (fun _ => rfl)

private lemma polyMul_zero_right (u : Poly K) : polyMul u polyZero = polyZero :=
  (polyMulLinear u).map_zero

private lemma polyMul_add_left (u v w : Poly K) :
    polyMul (polyAdd u v) w = polyAdd (polyMul u w) (polyMul v w) :=
  Quotient.inductionOn₃ u v w (fun a b c => Quotient.sound (polyRel_listMul_add_left a b c))

private lemma polyMul_add_right (u v w : Poly K) :
    polyMul u (polyAdd v w) = polyAdd (polyMul u v) (polyMul u w) :=
  (polyMulLinear u).map_add v w

private lemma polyMul_assoc' (u v w : Poly K) :
    polyMul (polyMul u v) w = polyMul u (polyMul v w) :=
  Quotient.inductionOn₃ u v w (fun a b c => Quotient.sound (polyRel_listMul_assoc a b c))

private lemma polyMul_comm' (u v : Poly K) : polyMul u v = polyMul v u :=
  Quotient.inductionOn₂ u v (fun a b => Quotient.sound (polyRel_listMul_comm a b))

private lemma polyOne_mul' (u : Poly K) : polyMul polyOne u = u :=
  (buildOmega1Path K).one_mul00 u

private lemma polyMul_one' (u : Poly K) : polyMul u polyOne = u := by
  rw [polyMul_comm', polyOne_mul']

private lemma polyMul_neg_right (u v : Poly K) :
    polyMul u (polyNeg v) = polyNeg (polyMul u v) :=
  kLinear_map_neg (polyMulLinear u) v

private lemma polyMul_neg_left (u v : Poly K) :
    polyMul (polyNeg u) v = polyNeg (polyMul u v) := by
  rw [polyMul_comm', polyMul_neg_right, polyMul_comm']

private lemma polyMul_smul_right (c : K.carrier) (u v : Poly K) :
    polyMul u (polySmul c v) = polySmul c (polyMul u v) :=
  (polyMulLinear u).map_smul c v

private def blGet : List (Poly K) → Nat → Poly K
  | [], _ => polyZero
  | a :: _, 0 => a
  | _ :: r, n + 1 => blGet r n

private def bivRel (K : CharZeroField) (l₁ l₂ : List (Poly K)) : Prop :=
  ∀ n : Nat, blGet l₁ n = blGet l₂ n

private def bivSetoid (K : CharZeroField) : Setoid (List (Poly K)) where
  r := bivRel K
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h n => (h n).symm
      trans := fun h₁ h₂ n => (h₁ n).trans (h₂ n) }

private def BivPoly (K : CharZeroField) : Type := Quotient (bivSetoid K)

private def blAdd : List (Poly K) → List (Poly K) → List (Poly K)
  | [], l => l
  | l, [] => l
  | a :: r₁, b :: r₂ => polyAdd a b :: blAdd r₁ r₂

private def blNeg : List (Poly K) → List (Poly K)
  | [] => []
  | a :: r => polyNeg a :: blNeg r

private def blSmulK (c : K.carrier) : List (Poly K) → List (Poly K)
  | [] => []
  | a :: r => polySmul c a :: blSmulK c r

private def blSmul (u : Poly K) : List (Poly K) → List (Poly K)
  | [] => []
  | a :: r => polyMul u a :: blSmul u r

private def blMul : List (Poly K) → List (Poly K) → List (Poly K)
  | [], _ => []
  | a :: r, l₂ => blAdd (blSmul a l₂) (polyZero :: blMul r l₂)

private lemma blGet_blAdd (l₁ l₂ : List (Poly K)) (n : Nat) :
    blGet (blAdd l₁ l₂) n = polyAdd (blGet l₁ n) (blGet l₂ n) := by
  induction l₁ generalizing l₂ n with
  | nil => cases l₂ <;> simp [blAdd, blGet, polyZero_add']
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [blAdd, blGet, polyAdd_zero']
    | cons b r₂ =>
      cases n with
      | zero => rfl
      | succ m => exact ih r₂ m

private lemma blGet_blNeg (l : List (Poly K)) (n : Nat) :
    blGet (blNeg l) n = polyNeg (blGet l n) := by
  induction l generalizing n with
  | nil => simp [blNeg, blGet, polyNeg_zero']
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma blGet_blSmulK (c : K.carrier) (l : List (Poly K)) (n : Nat) :
    blGet (blSmulK c l) n = polySmul c (blGet l n) := by
  induction l generalizing n with
  | nil => simp [blSmulK, blGet, polySmul_zero']
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma blGet_blSmul (u : Poly K) (l : List (Poly K)) (n : Nat) :
    blGet (blSmul u l) n = polyMul u (blGet l n) := by
  induction l generalizing n with
  | nil => exact (polyMul_zero_right u).symm
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma blGet_eq_zero_of_ge (l : List (Poly K)) {n : Nat} (h : l.length ≤ n) :
    blGet l n = polyZero := by
  induction l generalizing n with
  | nil => rfl
  | cons _ r ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => exact ih (Nat.le_of_succ_le_succ h)

private def bivKMod (K : CharZeroField) : KMod K where
  carrier := BivPoly K
  zero := Quotient.mk (bivSetoid K) []
  add := Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (bivSetoid K) (blAdd l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (fun n => by rw [blGet_blAdd, blGet_blAdd, h₁ n, h₂ n]))
  neg := Quotient.lift (fun l => Quotient.mk (bivSetoid K) (blNeg l))
    (fun _ _ h => Quotient.sound (fun n => by rw [blGet_blNeg, blGet_blNeg, h n]))
  smul := fun c => Quotient.lift (fun l => Quotient.mk (bivSetoid K) (blSmulK c l))
    (fun _ _ h => Quotient.sound (fun n => by rw [blGet_blSmulK, blGet_blSmulK, h n]))
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c =>
    Quotient.sound (fun n => by simp only [blGet_blAdd, polyAdd_assoc']))
  zero_add := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [blGet_blAdd]; exact polyZero_add' _))
  add_zero := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [blGet_blAdd]; exact polyAdd_zero' _))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by rw [blGet_blAdd, blGet_blAdd, polyAdd_comm']))
  add_left_neg := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by rw [blGet_blAdd, blGet_blNeg, polyAdd_left_neg']; rfl))
  smul_add := fun c x y => Quotient.inductionOn₂ x y (fun a b =>
    Quotient.sound (fun n => by
      rw [blGet_blSmulK, blGet_blAdd, blGet_blAdd, blGet_blSmulK, blGet_blSmulK, polySmul_add']))
  add_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [blGet_blSmulK, blGet_blAdd, blGet_blSmulK, blGet_blSmulK]
      exact (polyKMod K).add_smul c₁ c₂ _))
  mul_smul := fun c₁ c₂ x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [blGet_blSmulK, blGet_blSmulK, blGet_blSmulK]
      exact (polyKMod K).mul_smul c₁ c₂ _))
  one_smul := fun x => Quotient.inductionOn x (fun a =>
    Quotient.sound (fun n => by
      rw [blGet_blSmulK]; exact (polyKMod K).one_smul _))

private def bivCauchy (l₁ l₂ : List (Poly K)) : Nat → Nat → Poly K
  | _, 0 => polyZero
  | n, k + 1 => polyAdd (bivCauchy l₁ l₂ n k) (polyMul (blGet l₁ k) (blGet l₂ (n - k)))

private lemma bivCauchy_cons (a : Poly K) (r l₂ : List (Poly K)) (n : Nat) :
    bivCauchy (a :: r) l₂ (n + 1) (n + 2) =
      polyAdd (polyMul a (blGet l₂ (n + 1))) (bivCauchy r l₂ n (n + 1)) := by
  have hshift : ∀ k, k ≤ n + 1 →
      bivCauchy (a :: r) l₂ (n + 1) (k + 1) =
        polyAdd (polyMul a (blGet l₂ (n + 1))) (bivCauchy r l₂ n k) := by
    intro k hk
    induction k with
    | zero =>
      change polyAdd polyZero (polyMul a (blGet l₂ (n + 1 - 0))) = polyAdd (polyMul a (blGet l₂ (n + 1))) polyZero
      rw [Nat.sub_zero, polyZero_add', polyAdd_zero']
    | succ m ih =>
      change polyAdd (bivCauchy (a :: r) l₂ (n + 1) (m + 1))
          (polyMul (blGet (a :: r) (m + 1)) (blGet l₂ (n + 1 - (m + 1)))) =
        polyAdd (polyMul a (blGet l₂ (n + 1)))
          (polyAdd (bivCauchy r l₂ n m) (polyMul (blGet r m) (blGet l₂ (n - m))))
      rw [ih (Nat.le_of_succ_le hk), polyAdd_assoc', Nat.succ_sub_succ]
      rfl
  exact hshift (n + 1) (Nat.le_refl _)

private lemma blGet_blMul (l₁ l₂ : List (Poly K)) (n : Nat) :
    blGet (blMul l₁ l₂) n = bivCauchy l₁ l₂ n (n + 1) := by
  induction l₁ generalizing n with
  | nil =>
    have hz : ∀ k, bivCauchy ([] : List (Poly K)) l₂ n k = polyZero := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        change polyAdd (bivCauchy [] l₂ n m) (polyMul polyZero _) = polyZero
        rw [ih, polyMul_zero_left, polyZero_add']
    rw [hz (n + 1)]; rfl
  | cons a r ih =>
    change blGet (blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) n = _
    rw [blGet_blAdd, blGet_blSmul]
    cases n with
    | zero =>
      change polyAdd (polyMul a _) polyZero = polyAdd polyZero (polyMul a _)
      rw [polyAdd_zero', polyZero_add']
    | succ m =>
      change polyAdd (polyMul a _) (blGet (blMul r l₂) m) = _
      rw [ih m, bivCauchy_cons]

private lemma blMul_resp {l₁ l₂ m₁ m₂ : List (Poly K)}
    (h₁ : bivRel K l₁ m₁) (h₂ : bivRel K l₂ m₂) :
    bivRel K (blMul l₁ l₂) (blMul m₁ m₂) := fun n => by
  rw [blGet_blMul, blGet_blMul]
  have hc : ∀ k, bivCauchy l₁ l₂ n k = bivCauchy m₁ m₂ n k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change polyAdd (bivCauchy l₁ l₂ n j) _ = polyAdd (bivCauchy m₁ m₂ n j) _
      rw [ih, h₁ j, h₂ (n - j)]
  exact hc (n + 1)

private lemma blMul_nil_right (l : List (Poly K)) : bivRel K (blMul l []) [] := by
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro n
    change blGet (blAdd (blSmul a []) (polyZero :: blMul r [])) n = polyZero
    rw [blGet_blAdd, blGet_blSmul]
    change polyAdd (polyMul a polyZero) _ = polyZero
    rw [polyMul_zero_right, polyZero_add']
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma blMul_zero_cons_right (l₁ l₂ : List (Poly K)) :
    bivRel K (blMul l₁ (polyZero :: l₂)) (polyZero :: blMul l₁ l₂) := by
  induction l₁ with
  | nil => intro n; cases n <;> rfl
  | cons a r ih =>
    intro n
    change blGet (blAdd (blSmul a (polyZero :: l₂)) (polyZero :: blMul r (polyZero :: l₂))) n =
      blGet (polyZero :: blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) n
    cases n with
    | zero =>
      change polyAdd (polyMul a polyZero) polyZero = polyZero
      rw [polyMul_zero_right, polyZero_add']
    | succ m =>
      rw [blGet_blAdd, blGet_blSmul]
      change polyAdd (polyMul a (blGet l₂ m)) (blGet (blMul r (polyZero :: l₂)) m) =
        blGet (blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) m
      rw [blGet_blAdd, blGet_blSmul, ih m]

private lemma blMul_add_right (l u v : List (Poly K)) :
    bivRel K (blMul l (blAdd u v)) (blAdd (blMul l u) (blMul l v)) := by
  induction l with
  | nil => intro n; rw [blGet_blAdd]; exact (polyZero_add' polyZero).symm
  | cons a r ih =>
    intro n
    change blGet (blAdd (blSmul a (blAdd u v)) (polyZero :: blMul r (blAdd u v))) n =
      blGet (blAdd (blAdd (blSmul a u) (polyZero :: blMul r u))
        (blAdd (blSmul a v) (polyZero :: blMul r v))) n
    rw [blGet_blAdd, blGet_blSmul, blGet_blAdd, polyMul_add_right,
        blGet_blAdd, blGet_blAdd, blGet_blAdd, blGet_blSmul, blGet_blSmul]
    cases n with
    | zero =>
      change polyAdd (polyAdd _ _) polyZero = polyAdd (polyAdd _ polyZero) (polyAdd _ polyZero)
      rw [polyAdd_zero', polyAdd_zero', polyAdd_zero']
    | succ m =>
      change polyAdd (polyAdd _ _) (blGet (blMul r (blAdd u v)) m) =
        polyAdd (polyAdd _ (blGet (blMul r u) m)) (polyAdd _ (blGet (blMul r v) m))
      rw [ih m, blGet_blAdd, polyAdd_assoc', polyAdd_assoc',
          ← polyAdd_assoc' (polyMul a (blGet v (m + 1))),
          polyAdd_comm' (polyMul a (blGet v (m + 1))), polyAdd_assoc' (blGet (blMul r u) m)]

private lemma blMul_blSmul_right (u : Poly K) (l v : List (Poly K)) :
    bivRel K (blMul l (blSmul u v)) (blSmul u (blMul l v)) := by
  induction l with
  | nil => intro n; rw [blGet_blSmul]; exact (polyMul_zero_right u).symm
  | cons a r ih =>
    intro n
    change blGet (blAdd (blSmul a (blSmul u v)) (polyZero :: blMul r (blSmul u v))) n =
      blGet (blSmul u (blAdd (blSmul a v) (polyZero :: blMul r v))) n
    rw [blGet_blAdd, blGet_blSmul, blGet_blSmul, blGet_blSmul, blGet_blAdd, blGet_blSmul,
        polyMul_add_right, ← polyMul_assoc', polyMul_comm' a u, polyMul_assoc']
    cases n with
    | zero =>
      change polyAdd _ polyZero = polyAdd _ (polyMul u polyZero)
      rw [polyMul_zero_right]
    | succ m =>
      change polyAdd _ (blGet (blMul r (blSmul u v)) m) =
        polyAdd _ (polyMul u (blGet (blMul r v) m))
      rw [ih m, blGet_blSmul]

private lemma blMul_comm (l₁ l₂ : List (Poly K)) : bivRel K (blMul l₁ l₂) (blMul l₂ l₁) := by
  induction l₁ with
  | nil => exact fun n => (blMul_nil_right l₂ n).symm
  | cons a r ih =>
    intro n
    have hsplit : bivRel K (a :: r) (blAdd [a] (polyZero :: r)) := by
      intro m; rw [blGet_blAdd]
      cases m with
      | zero => exact (polyAdd_zero' a).symm
      | succ j => exact (polyZero_add' _).symm
    have hrhs : bivRel K (blMul l₂ (a :: r)) (blAdd (blMul l₂ [a]) (polyZero :: blMul l₂ r)) := fun m => by
      rw [blMul_resp (fun _ => rfl) hsplit m, blMul_add_right l₂ [a] (polyZero :: r) m,
          blGet_blAdd, blGet_blAdd, blMul_zero_cons_right l₂ r m]
    have h1 : bivRel K (blMul l₂ [a]) (blSmul a l₂) := by
      clear ih hrhs
      induction l₂ with
      | nil => intro _; rfl
      | cons b s ihs =>
        intro m
        change blGet (blAdd (blSmul b [a]) (polyZero :: blMul s [a])) m =
          blGet (polyMul a b :: blSmul a s) m
        cases m with
        | zero =>
          change polyAdd (polyMul b a) polyZero = polyMul a b
          rw [polyAdd_zero', polyMul_comm']
        | succ j =>
          rw [blGet_blAdd, blGet_blSmul]
          change polyAdd (polyMul b polyZero) (blGet (blMul s [a]) j) = blGet (blSmul a s) j
          rw [polyMul_zero_right, polyZero_add', ihs j]
    rw [hrhs n, blGet_blAdd, h1 n]
    change blGet (blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) n = _
    rw [blGet_blAdd]
    cases n with
    | zero => rfl
    | succ m =>
      change polyAdd _ (blGet (blMul r l₂) m) = polyAdd _ (blGet (blMul l₂ r) m)
      rw [ih m]

private lemma blMul_add_left (u v l : List (Poly K)) :
    bivRel K (blMul (blAdd u v) l) (blAdd (blMul u l) (blMul v l)) := fun n => by
  rw [blMul_comm (blAdd u v) l n, blMul_add_right l u v n,
      blGet_blAdd, blGet_blAdd, blMul_comm l u n, blMul_comm l v n]

private lemma blMul_blSmul_left (u : Poly K) (v l : List (Poly K)) :
    bivRel K (blMul (blSmul u v) l) (blSmul u (blMul v l)) := fun n => by
  rw [blMul_comm (blSmul u v) l n, blMul_blSmul_right u l v n,
      blGet_blSmul, blGet_blSmul, blMul_comm l v n]

private lemma blMul_assoc (l₁ l₂ l₃ : List (Poly K)) :
    bivRel K (blMul (blMul l₁ l₂) l₃) (blMul l₁ (blMul l₂ l₃)) := by
  induction l₁ with
  | nil => intro _; rfl
  | cons a r ih =>
    intro n
    change blGet (blMul (blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) l₃) n =
      blGet (blAdd (blSmul a (blMul l₂ l₃)) (polyZero :: blMul r (blMul l₂ l₃))) n
    rw [blMul_add_left _ _ l₃ n, blGet_blAdd, blGet_blAdd, blMul_blSmul_left a l₂ l₃ n]
    have hshift : blGet (blMul (polyZero :: blMul r l₂) l₃) n =
        blGet (polyZero :: blMul r (blMul l₂ l₃)) n := by
      change blGet (blAdd (blSmul polyZero l₃) (polyZero :: blMul (blMul r l₂) l₃)) n = _
      rw [blGet_blAdd, blGet_blSmul, polyMul_zero_left, polyZero_add']
      cases n with
      | zero => rfl
      | succ m => exact ih m
    rw [hshift]

private def bivMul : BivPoly K → BivPoly K → BivPoly K :=
  Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (bivSetoid K) (blMul l₁ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (blMul_resp h₁ h₂))

private def bivOne (K : CharZeroField) : BivPoly K :=
  Quotient.mk (bivSetoid K) [polyOne]

private def bivX1SubX0 (K : CharZeroField) : BivPoly K :=
  Quotient.mk (bivSetoid K) [polyNeg (polyX K), polyOne]

private def blEval : List (Poly K) → Poly K
  | [] => polyZero
  | a :: r => polyAdd a (polyMul (polyX K) (blEval r))

private def polyXPow (K : CharZeroField) : Nat → Poly K
  | 0 => polyOne
  | k + 1 => polyMul (polyX K) (polyXPow K k)

private def blEvalPref (l : List (Poly K)) : Nat → Poly K
  | 0 => polyZero
  | n + 1 => polyAdd (blEvalPref l n) (polyMul (blGet l n) (polyXPow K n))

private lemma blEvalPref_cons (a : Poly K) (r : List (Poly K)) (n : Nat) :
    blEvalPref (a :: r) (n + 1) = polyAdd a (polyMul (polyX K) (blEvalPref r n)) := by
  induction n with
  | zero =>
    change polyAdd polyZero (polyMul a polyOne) = polyAdd a (polyMul (polyX K) polyZero)
    rw [polyZero_add', polyMul_one', polyMul_zero_right, polyAdd_zero']
  | succ m ih =>
    change polyAdd (blEvalPref (a :: r) (m + 1))
        (polyMul (blGet r m) (polyMul (polyX K) (polyXPow K m))) =
      polyAdd a (polyMul (polyX K) (polyAdd (blEvalPref r m) (polyMul (blGet r m) (polyXPow K m))))
    rw [ih, polyMul_add_right, polyAdd_assoc']
    apply congrArg (polyAdd a)
    apply congrArg (polyAdd (polyMul (polyX K) (blEvalPref r m)))
    rw [← polyMul_assoc', polyMul_comm' (blGet r m) (polyX K), polyMul_assoc']

private lemma blEvalPref_eq_blEval (l : List (Poly K)) : blEvalPref l l.length = blEval l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change blEvalPref (a :: r) (r.length + 1) = polyAdd a (polyMul (polyX K) (blEval r))
    rw [blEvalPref_cons, ih]

private lemma blEvalPref_ge (l : List (Poly K)) {n : Nat} (h : l.length ≤ n) :
    blEvalPref l n = blEval l := by
  induction n with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq => rw [← heq]; exact blEvalPref_eq_blEval l
    | inr hlt =>
      have hle := Nat.le_of_lt_succ hlt
      change polyAdd (blEvalPref l m) (polyMul (blGet l m) (polyXPow K m)) = blEval l
      rw [ih hle, blGet_eq_zero_of_ge l hle, polyMul_zero_left, polyAdd_zero']

private lemma blEval_resp {l₁ l₂ : List (Poly K)} (h : bivRel K l₁ l₂) :
    blEval l₁ = blEval l₂ := by
  have hp : ∀ n, blEvalPref l₁ n = blEvalPref l₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change polyAdd (blEvalPref l₁ m) _ = polyAdd (blEvalPref l₂ m) _
      rw [ih, h m]
  let N := max l₁.length l₂.length
  rw [← blEvalPref_ge l₁ (Nat.le_max_left _ _), ← blEvalPref_ge l₂ (Nat.le_max_right _ _)]
  exact hp N

private lemma blEval_blAdd (l₁ l₂ : List (Poly K)) :
    blEval (blAdd l₁ l₂) = polyAdd (blEval l₁) (blEval l₂) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [blAdd, blEval, polyZero_add']
  | cons a r₁ ih =>
    cases l₂ with
    | nil => simp [blAdd, blEval, polyAdd_zero']
    | cons b r₂ =>
      change polyAdd (polyAdd a b) (polyMul (polyX K) (blEval (blAdd r₁ r₂))) =
        polyAdd (polyAdd a (polyMul (polyX K) (blEval r₁)))
          (polyAdd b (polyMul (polyX K) (blEval r₂)))
      rw [ih r₂, polyMul_add_right, polyAdd_assoc', polyAdd_assoc',
          ← polyAdd_assoc' b, polyAdd_comm' b, polyAdd_assoc']

private lemma blEval_blSmulK (c : K.carrier) (l : List (Poly K)) :
    blEval (blSmulK c l) = polySmul c (blEval l) := by
  induction l with
  | nil => exact (polySmul_zero' c).symm
  | cons a r ih =>
    change polyAdd (polySmul c a) (polyMul (polyX K) (blEval (blSmulK c r))) =
      polySmul c (polyAdd a (polyMul (polyX K) (blEval r)))
    rw [ih, polyMul_smul_right, polySmul_add']

private lemma blEval_blSmul (u : Poly K) (l : List (Poly K)) :
    blEval (blSmul u l) = polyMul u (blEval l) := by
  induction l with
  | nil => exact (polyMul_zero_right u).symm
  | cons a r ih =>
    change polyAdd (polyMul u a) (polyMul (polyX K) (blEval (blSmul u r))) =
      polyMul u (polyAdd a (polyMul (polyX K) (blEval r)))
    rw [ih, polyMul_add_right, ← polyMul_assoc', polyMul_comm' (polyX K) u, polyMul_assoc']

private lemma blEval_blMul (l₁ l₂ : List (Poly K)) :
    blEval (blMul l₁ l₂) = polyMul (blEval l₁) (blEval l₂) := by
  induction l₁ with
  | nil => exact (polyMul_zero_left _).symm
  | cons a r ih =>
    change blEval (blAdd (blSmul a l₂) (polyZero :: blMul r l₂)) =
      polyMul (polyAdd a (polyMul (polyX K) (blEval r))) (blEval l₂)
    rw [blEval_blAdd, blEval_blSmul, polyMul_add_left]
    change polyAdd (polyMul a (blEval l₂)) (polyAdd polyZero (polyMul (polyX K) (blEval (blMul r l₂)))) = _
    rw [polyZero_add', ih, polyMul_assoc']

private def listToBiv1 : List K.carrier → List (Poly K)
  | [] => []
  | c :: r => polyConst c :: listToBiv1 r

private lemma blGet_listToBiv1 (l : List K.carrier) (n : Nat) :
    blGet (listToBiv1 l) n = polyConst (getCoeff l n) := by
  induction l generalizing n with
  | nil => exact Quotient.sound (fun k => by cases k <;> rfl)
  | cons c r ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma blEval_listToBiv1 (l : List K.carrier) :
    blEval (listToBiv1 l) = Quotient.mk (polySetoid K) l := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    change polyAdd (polyConst c) (polyMul (polyX K) (blEval (listToBiv1 r))) =
      Quotient.mk (polySetoid K) (c :: r)
    rw [ih]
    apply Quotient.sound
    intro n
    rw [getCoeff_listAdd]
    have hmulX : getCoeff (listMul [K.zero, K.one] r) n = getCoeff (K.zero :: r) n := by
      change getCoeff (listAdd (listSmul K.zero r)
        (K.zero :: listAdd (listSmul K.one r) (K.zero :: []))) n = _
      rw [getCoeff_listAdd, getCoeff_listSmul, k_zero_mul, K.zero_add]
      cases n with
      | zero => rfl
      | succ m =>
        change getCoeff (listAdd (listSmul K.one r) (K.zero :: [])) m = getCoeff r m
        rw [getCoeff_listAdd, getCoeff_listSmul, K.one_mul]
        cases m <;> exact K.add_zero _
    rw [hmulX]
    cases n with
    | zero => exact K.add_zero c
    | succ m => exact K.zero_add _

private lemma listToBiv1_mul (l₁ l₂ : List K.carrier) :
    bivRel K (listToBiv1 (listMul l₁ l₂)) (blMul (listToBiv1 l₁) (listToBiv1 l₂)) := by
  induction l₁ with
  | nil => intro _; rfl
  | cons a r ih =>
    intro n
    rw [blGet_listToBiv1]
    change polyConst (getCoeff (listAdd (listSmul a l₂) (K.zero :: listMul r l₂)) n) =
      blGet (blAdd (blSmul (polyConst a) (listToBiv1 l₂))
        (polyZero :: blMul (listToBiv1 r) (listToBiv1 l₂))) n
    rw [getCoeff_listAdd, getCoeff_listSmul, blGet_blAdd, blGet_blSmul, blGet_listToBiv1]
    have hconst_add : ∀ x y : K.carrier, polyConst (K.add x y) = polyAdd (polyConst x) (polyConst y) :=
      fun x y => Quotient.sound (fun k => by
        rw [getCoeff_listAdd]; cases k with | zero => rfl | succ _ => exact (K.zero_add K.zero).symm)
    have hconst_mul : ∀ x y : K.carrier, polyConst (K.mul x y) = polyMul (polyConst x) (polyConst y) :=
      (buildOmega1Path K).c0_mul
    rw [hconst_add, hconst_mul]
    cases n with
    | zero =>
      apply congrArg (polyAdd (polyMul (polyConst a) (polyConst (getCoeff l₂ 0))))
      exact Quotient.sound (fun k => by cases k <;> rfl)
    | succ m =>
      change polyAdd _ (polyConst (getCoeff (listMul r l₂) m)) =
        polyAdd _ (blGet (blMul (listToBiv1 r) (listToBiv1 l₂)) m)
      rw [← blGet_listToBiv1 (listMul r l₂) m, ih m]

private def blQ : List (Poly K) → List (Poly K)
  | [] => []
  | _ :: r => blAdd r (blSmul (polyX K) (blQ r))

private lemma blEval_drop_step (xs : List (Poly K)) (k : Nat) :
    blEval (xs.drop k) = polyAdd (blGet xs k) (polyMul (polyX K) (blEval (xs.drop (k + 1)))) := by
  induction xs generalizing k with
  | nil =>
    rw [List.drop_nil, List.drop_nil]
    change polyZero = polyAdd polyZero (polyMul (polyX K) polyZero)
    rw [polyMul_zero_right, polyZero_add']
  | cons b s ihs =>
    cases k with
    | zero => rfl
    | succ j => exact ihs j

private lemma blGet_blQ_sum (l : List (Poly K)) (n : Nat) :
    blGet (blQ l) n = blEval (l.drop (n + 1)) := by
  induction l generalizing n with
  | nil => rfl
  | cons a r ih =>
    change blGet (blAdd r (blSmul (polyX K) (blQ r))) n = blEval (r.drop n)
    rw [blGet_blAdd, blGet_blSmul, ih n]
    exact (blEval_drop_step r n).symm

private lemma blGet_drop (xs : List (Poly K)) (d k : Nat) :
    blGet (xs.drop d) k = blGet xs (d + k) := by
  induction d generalizing xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons _ s =>
      rw [List.drop_succ_cons, Nat.succ_add]
      exact ih s

private lemma blQ_resp {l₁ l₂ : List (Poly K)} (h : bivRel K l₁ l₂) :
    bivRel K (blQ l₁) (blQ l₂) := fun n => by
  rw [blGet_blQ_sum, blGet_blQ_sum]
  apply blEval_resp
  intro k
  rw [blGet_drop, blGet_drop, h (n + 1 + k)]

private lemma blQ_blAdd (l₁ l₂ : List (Poly K)) :
    bivRel K (blQ (blAdd l₁ l₂)) (blAdd (blQ l₁) (blQ l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => intro _; rfl
    | cons b r₂ => intro n; rw [blGet_blAdd]; exact (polyZero_add' _).symm
  | cons a r₁ ih =>
    cases l₂ with
    | nil => intro n; rw [blGet_blAdd]; exact (polyAdd_zero' _).symm
    | cons b r₂ =>
      intro n
      change blGet (blAdd (blAdd r₁ r₂) (blSmul (polyX K) (blQ (blAdd r₁ r₂)))) n =
        blGet (blAdd (blAdd r₁ (blSmul (polyX K) (blQ r₁))) (blAdd r₂ (blSmul (polyX K) (blQ r₂)))) n
      rw [blGet_blAdd, blGet_blAdd, blGet_blSmul, ih r₂ n, blGet_blAdd, polyMul_add_right,
          blGet_blAdd, blGet_blAdd, blGet_blAdd, blGet_blSmul, blGet_blSmul,
          polyAdd_assoc', polyAdd_assoc', ← polyAdd_assoc' (blGet r₂ n),
          polyAdd_comm' (blGet r₂ n), polyAdd_assoc' (polyMul (polyX K) _)]

private lemma blQ_blSmulK (c : K.carrier) (l : List (Poly K)) :
    bivRel K (blQ (blSmulK c l)) (blSmulK c (blQ l)) := by
  induction l with
  | nil => intro n; rw [blGet_blSmulK]; exact (polySmul_zero' c).symm
  | cons a r ih =>
    intro n
    change blGet (blAdd (blSmulK c r) (blSmul (polyX K) (blQ (blSmulK c r)))) n =
      blGet (blSmulK c (blAdd r (blSmul (polyX K) (blQ r)))) n
    rw [blGet_blAdd, blGet_blSmulK, blGet_blSmul, ih n, blGet_blSmulK,
        polyMul_smul_right, blGet_blSmulK, blGet_blAdd, blGet_blSmul, polySmul_add']

private lemma blMul_dx_eq (g : List (Poly K)) :
    bivRel K (blMul [polyNeg (polyX K), polyOne] g) (blAdd (blSmul (polyNeg (polyX K)) g) (polyZero :: g)) := by
  intro n
  change blGet (blAdd (blSmul (polyNeg (polyX K)) g)
      (polyZero :: blAdd (blSmul polyOne g) (polyZero :: []))) n = _
  rw [blGet_blAdd, blGet_blAdd]
  cases n with
  | zero => rfl
  | succ m =>
    change polyAdd _ (blGet (blAdd (blSmul polyOne g) (polyZero :: [])) m) = polyAdd _ (blGet g m)
    apply congrArg (polyAdd _)
    rw [blGet_blAdd, blGet_blSmul, polyOne_mul']
    cases m <;> exact polyAdd_zero' _

private lemma biv_homotopy0_list (l : List (Poly K)) :
    bivRel K (blMul [polyNeg (polyX K), polyOne] (blQ l)) (blAdd l (blNeg [blEval l])) := by
  intro n
  rw [blMul_dx_eq, blGet_blAdd, blGet_blSmul, blGet_blQ_sum, blGet_blAdd, blGet_blNeg]
  cases n with
  | zero =>
    change polyAdd (polyMul (polyNeg (polyX K)) (blEval (l.drop 1))) polyZero =
      polyAdd (blGet l 0) (polyNeg (blEval l))
    rw [polyAdd_zero']
    cases l with
    | nil =>
      change polyMul (polyNeg (polyX K)) polyZero = polyAdd polyZero (polyNeg polyZero)
      rw [polyMul_zero_right, polyNeg_zero', polyZero_add']
    | cons a r =>
      change polyMul (polyNeg (polyX K)) (blEval r) =
        polyAdd a (polyNeg (polyAdd a (polyMul (polyX K) (blEval r))))
      rw [polyNeg_add', ← polyAdd_assoc', polyAdd_right_neg', polyZero_add', polyMul_neg_left]
  | succ m =>
    change polyAdd (polyMul (polyNeg (polyX K)) (blEval (l.drop (m + 2)))) (blGet (blQ l) m) =
      polyAdd (blGet l (m + 1)) (polyNeg polyZero)
    rw [blGet_blQ_sum, polyNeg_zero', polyAdd_zero', blEval_drop_step l (m + 1),
        polyMul_neg_left, polyAdd_comm' (polyNeg _), polyAdd_assoc', polyAdd_right_neg', polyAdd_zero']

private lemma biv_homotopyNeg1_list (g : List (Poly K)) :
    bivRel K (blQ (blMul [polyNeg (polyX K), polyOne] g)) g := by
  intro n
  rw [blQ_resp (blMul_dx_eq g) n, blQ_blAdd _ _ n, blGet_blAdd]
  have hq_smul : ∀ (u : Poly K) (xs : List (Poly K)) (k : Nat),
      blGet (blQ (blSmul u xs)) k = polyMul u (blGet (blQ xs) k) := by
    intro u xs k
    induction xs generalizing k with
    | nil => exact (polyMul_zero_right u).symm
    | cons a s ihs =>
      change blGet (blAdd (blSmul u s) (blSmul (polyX K) (blQ (blSmul u s)))) k =
        polyMul u (blGet (blAdd s (blSmul (polyX K) (blQ s))) k)
      rw [blGet_blAdd, blGet_blSmul, blGet_blSmul, ihs k, blGet_blAdd, blGet_blSmul,
          polyMul_add_right, ← polyMul_assoc', polyMul_comm' (polyX K) u, polyMul_assoc']
  rw [hq_smul]
  change polyAdd (polyMul (polyNeg (polyX K)) (blGet (blQ g) n))
      (blGet (blAdd g (blSmul (polyX K) (blQ g))) n) = blGet g n
  rw [blGet_blAdd, blGet_blSmul, polyMul_neg_left, polyAdd_comm' (polyNeg _),
      polyAdd_assoc', polyAdd_right_neg', polyAdd_zero']

private lemma blSmulK_eq_blSmul (c : K.carrier) (l : List (Poly K)) :
    blSmulK c l = blSmul (polyConst c) l := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    change polySmul c p :: blSmulK c r = polyMul (polyConst c) p :: blSmul (polyConst c) r
    rw [ih]
    apply congrArg (fun u => u :: _)
    refine Quotient.inductionOn p (fun pl => Quotient.sound (fun k => ?_))
    change getCoeff (listSmul c pl) k = getCoeff (listAdd (listSmul c pl) (K.zero :: [])) k
    rw [getCoeff_listAdd]
    cases k <;> exact (K.add_zero _).symm

private def buildPolyCDGACyl (K : CharZeroField) : PolyCDGACylSpec K where
  baseMod := polyKMod K
  baseOne := polyOne
  baseMul := polyMul
  deg0Mod := bivKMod K
  degNeg1Mod := bivKMod K
  cylOne := bivOne K
  mul00 := bivMul
  mul0N1 := bivMul
  dNeg1 :=
    { toFun := fun g => bivMul (bivX1SubX0 K) g
      map_zero := Quotient.sound (blMul_nil_right [polyNeg (polyX K), polyOne])
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
        Quotient.sound (blMul_add_right _ a b))
      map_smul := fun c x => Quotient.inductionOn x (fun a =>
        Quotient.sound (fun n => by
          rw [blSmulK_eq_blSmul, blSmulK_eq_blSmul]
          exact blMul_blSmul_right (polyConst c) [polyNeg (polyX K), polyOne] a n)) }
  i0 :=
    { toFun := fun u => Quotient.mk (bivSetoid K) [u]
      map_zero := Quotient.sound (fun n => by cases n <;> rfl)
      map_add := fun x y => Quotient.sound (fun n => by
        rw [blGet_blAdd]; cases n with | zero => rfl | succ _ => exact (polyZero_add' polyZero).symm)
      map_smul := fun c x => Quotient.sound (fun n => by
        rw [blGet_blSmulK]; cases n with | zero => rfl | succ _ => exact (polySmul_zero' c).symm) }
  i1 :=
    { toFun := Quotient.lift (fun l => Quotient.mk (bivSetoid K) (listToBiv1 l))
        (fun _ _ h => Quotient.sound (fun n => by
          rw [blGet_listToBiv1, blGet_listToBiv1, h n]))
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b =>
        Quotient.sound (fun n => by
          rw [blGet_listToBiv1, getCoeff_listAdd, blGet_blAdd, blGet_listToBiv1, blGet_listToBiv1]
          exact Quotient.sound (fun k => by
            rw [getCoeff_listAdd]; cases k with | zero => rfl | succ _ => exact (K.zero_add K.zero).symm)))
      map_smul := fun c x => Quotient.inductionOn x (fun a =>
        Quotient.sound (fun n => by
          rw [blGet_listToBiv1, getCoeff_listSmul, blGet_blSmulK, blGet_listToBiv1]
          exact Quotient.sound (fun k => by
            rw [getCoeff_listSmul]; cases k with | zero => rfl | succ _ => exact (k_mul_zero c).symm))) }
  p0 :=
    { toFun := Quotient.lift blEval (fun _ _ h => blEval_resp h)
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => blEval_blAdd a b)
      map_smul := fun c x => Quotient.inductionOn x (fun a => blEval_blSmulK c a) }
  contraction :=
    { toFun := Quotient.lift (fun l => Quotient.mk (bivSetoid K) (blQ l))
        (fun _ _ h => Quotient.sound (blQ_resp h))
      map_zero := rfl
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => Quotient.sound (blQ_blAdd a b))
      map_smul := fun c x => Quotient.inductionOn x (fun a => Quotient.sound (blQ_blSmulK c a)) }
  mul00_assoc := fun f g h => Quotient.inductionOn₃ f g h (fun a b c =>
    Quotient.sound (blMul_assoc a b c))
  mul00_comm := fun f g => Quotient.inductionOn₂ f g (fun a b =>
    Quotient.sound (blMul_comm a b))
  one_mul00 := fun f => Quotient.inductionOn f (fun a =>
    Quotient.sound (fun n => by
      change blGet (blAdd (blSmul polyOne a) (polyZero :: [])) n = blGet a n
      rw [blGet_blAdd, blGet_blSmul, polyOne_mul']
      cases n <;> exact polyAdd_zero' _))
  leibniz0N1 := fun f g => Quotient.inductionOn₂ f g (fun a b => by
    dsimp only
    apply Quotient.sound
    intro n
    rw [← blMul_assoc [polyNeg (polyX K), polyOne] a b n,
        blMul_resp (blMul_comm [polyNeg (polyX K), polyOne] a) (fun _ => rfl) n,
        blMul_assoc a [polyNeg (polyX K), polyOne] b n])
  i0_mul := fun a b => by
    let a' : Poly K := a
    let b' : Poly K := b
    exact Quotient.sound (fun n => by
      cases n with
      | zero =>
        change polyMul a' b' = polyAdd (polyMul a' b') polyZero
        exact (polyAdd_zero' _).symm
      | succ m =>
        change polyZero = blGet (blAdd (blSmul a' [b']) (polyZero :: [])) (m + 1)
        rw [blGet_blAdd, blGet_blSmul]
        change polyZero = polyAdd (polyMul a' polyZero) polyZero
        rw [polyMul_zero_right, polyZero_add'])
  i1_mul := fun a b => Quotient.inductionOn₂ a b (fun l₁ l₂ =>
    Quotient.sound (listToBiv1_mul l₁ l₂))
  p0_mul := fun f g => Quotient.inductionOn₂ f g (fun a b => blEval_blMul a b)
  p0_dNeg1 := fun g => Quotient.inductionOn g (fun a => by
    change blEval (blMul [polyNeg (polyX K), polyOne] a) = polyZero
    rw [blEval_blMul]
    have h0 : blEval [polyNeg (polyX K), polyOne] = polyZero := by
      change polyAdd (polyNeg (polyX K)) (polyMul (polyX K) (polyAdd polyOne (polyMul (polyX K) polyZero))) =
        polyZero
      rw [polyMul_zero_right, polyAdd_zero', polyMul_one', polyAdd_left_neg']
    rw [h0, polyMul_zero_left])
  p0_i0 := fun a => by
    let a' : Poly K := a
    change polyAdd a' (polyMul (polyX K) polyZero) = a'
    rw [polyMul_zero_right, polyAdd_zero']
  p0_i1 := fun a => Quotient.inductionOn a blEval_listToBiv1
  homotopy0 := fun f => Quotient.inductionOn f (fun a => Quotient.sound (biv_homotopy0_list a))
  homotopyNeg1 := fun g => Quotient.inductionOn g (fun a => Quotient.sound (biv_homotopyNeg1_list a))
  coprod_separates := by
    refine ⟨polyX K, fun h => ?_⟩
    have hr := Quotient.exact h 1
    change polyZero = polyConst K.one at hr
    have hr0 := Quotient.exact hr 0
    exact K.one_ne_zero hr0.symm

private lemma buildFoldObstruction (K : CharZeroField) :
    FoldObstruction K (buildPolyCDGACyl K) := by
  let spec := buildPolyCDGACyl K
  obtain ⟨x, hx⟩ := spec.coprod_separates
  refine ⟨spec.deg0Mod.sub (spec.i1.toFun x) (spec.i0.toFun x), ?_, ?_, ?_⟩
  · intro h0
    have heq : spec.i0.toFun x = spec.i1.toFun x := by
      have h1 := congrArg (spec.deg0Mod.add (spec.i0.toFun x)) h0
      unfold KMod.sub at h1
      rw [spec.deg0Mod.add_comm (spec.i1.toFun x), ← spec.deg0Mod.add_assoc,
          m_add_right_neg spec.deg0Mod, spec.deg0Mod.zero_add, spec.deg0Mod.add_zero] at h1
      exact h1.symm
    exact hx heq
  · unfold KMod.sub
    rw [spec.p0.map_add, kLinear_map_neg, spec.p0_i1, spec.p0_i0, m_add_right_neg spec.baseMod]
  · intro P Φ _ hfact
    apply hfact
    unfold KMod.sub
    rw [spec.p0.map_add, kLinear_map_neg, spec.p0_i1, spec.p0_i0,
        m_add_right_neg spec.baseMod, spec.p0.map_zero]

end Part5_PolyCDGACyl

end OMA.P_mo_359038

theorem OMA.solution : type_of% @OMA.S_mo_359038.main :=
  ⟨OMA.P_mo_359038.QField,
   rfl,
   fun K => ⟨OMA.P_mo_359038.buildOmega1Path K⟩,
   fun K => ⟨OMA.P_mo_359038.buildFunctorialPath K⟩,
   fun K => ⟨OMA.P_mo_359038.buildFunctorialCyl K⟩,
   fun K => ⟨OMA.P_mo_359038.buildPolyCDGACyl K, OMA.P_mo_359038.buildFoldObstruction K⟩⟩
