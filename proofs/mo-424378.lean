import OMAStatements.S_mo_424378

open OMA.S_mo_424378

namespace OMA.P_mo_424378

/-! ### Section 1: Algebra of `UnitsF`, `AbGroup`, `TorusPt`, and `SplitRootDatum` -/

private theorem uMul_assoc {F : Type} [Field F] (a b c : UnitsF F) :
    uMul (uMul a b) c = uMul a (uMul b c) :=
  Subtype.ext (mul_assoc a.1 b.1 c.1)

private theorem uMul_comm {F : Type} [Field F] (a b : UnitsF F) :
    uMul a b = uMul b a :=
  Subtype.ext (mul_comm a.1 b.1)

private theorem uOne_mul {F : Type} [Field F] (a : UnitsF F) :
    uMul uOne a = a :=
  Subtype.ext (one_mul a.1)

private theorem uMul_one {F : Type} [Field F] (a : UnitsF F) :
    uMul a uOne = a :=
  Subtype.ext (mul_one a.1)

private theorem uMul_inv {F : Type} [Field F] (a : UnitsF F) :
    uMul a (uInv a) = uOne :=
  Subtype.ext (mul_inv_cancel₀ a.2)

private theorem uInv_mul {F : Type} [Field F] (a : UnitsF F) :
    uMul (uInv a) a = uOne :=
  Subtype.ext (inv_mul_cancel₀ a.2)

private theorem uInv_one {F : Type} [Field F] :
    uInv (uOne : UnitsF F) = uOne :=
  Subtype.ext inv_one

private theorem uInv_inv {F : Type} [Field F] (a : UnitsF F) :
    uInv (uInv a) = a :=
  Subtype.ext (inv_inv a.1)

private theorem uInv_mul_dist {F : Type} [Field F] (a b : UnitsF F) :
    uInv (uMul a b) = uMul (uInv a) (uInv b) :=
  Subtype.ext (by
    change (a.1 * b.1)⁻¹ = a.1⁻¹ * b.1⁻¹
    rw [mul_inv, mul_comm])

private theorem uMul_left_cancel {F : Type} [Field F] {a b c : UnitsF F}
    (h : uMul a b = uMul a c) : b = c := by
  have h1 := congrArg (uMul (uInv a)) h
  rw [← uMul_assoc, ← uMul_assoc, uInv_mul, uOne_mul, uOne_mul] at h1
  exact h1

private theorem uPowNat_zero {F : Type} [Field F] (a : UnitsF F) :
    uPowNat a 0 = uOne := rfl

private theorem uPowNat_one {F : Type} [Field F] (a : UnitsF F) :
    uPowNat a 1 = a :=
  uMul_one a

private theorem uPowNat_add {F : Type} [Field F] (a : UnitsF F) (m n : Nat) :
    uPowNat a (m + n) = uMul (uPowNat a m) (uPowNat a n) := by
  induction m with
  | zero => rw [Nat.zero_add, uPowNat_zero, uOne_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    change uMul a (uPowNat a (k + n)) = uMul (uMul a (uPowNat a k)) (uPowNat a n)
    rw [ih, uMul_assoc]

private theorem uPowNat_mul {F : Type} [Field F] (a : UnitsF F) (m n : Nat) :
    uPowNat a (m * n) = uPowNat (uPowNat a m) n := by
  induction n with
  | zero => simp [uPowNat]
  | succ k ih =>
    rw [Nat.mul_succ, uPowNat_add, ih]
    change uMul (uPowNat (uPowNat a m) k) (uPowNat a m) =
      uMul (uPowNat a m) (uPowNat (uPowNat a m) k)
    exact uMul_comm _ _

private theorem uPowNat_uMul {F : Type} [Field F] (a b : UnitsF F) (n : Nat) :
    uPowNat (uMul a b) n = uMul (uPowNat a n) (uPowNat b n) := by
  induction n with
  | zero => exact (uOne_mul uOne).symm
  | succ k ih =>
    change uMul (uMul a b) (uPowNat (uMul a b) k) =
      uMul (uMul a (uPowNat a k)) (uMul b (uPowNat b k))
    rw [ih]
    calc uMul (uMul a b) (uMul (uPowNat a k) (uPowNat b k))
        = uMul a (uMul b (uMul (uPowNat a k) (uPowNat b k))) := uMul_assoc _ _ _
      _ = uMul a (uMul (uMul b (uPowNat a k)) (uPowNat b k)) := by rw [← uMul_assoc b]
      _ = uMul a (uMul (uMul (uPowNat a k) b) (uPowNat b k)) := by rw [uMul_comm b]
      _ = uMul a (uMul (uPowNat a k) (uMul b (uPowNat b k))) := by rw [uMul_assoc]
      _ = uMul (uMul a (uPowNat a k)) (uMul b (uPowNat b k)) := (uMul_assoc _ _ _).symm

private theorem uPowNat_uOne {F : Type} [Field F] (n : Nat) :
    uPowNat (uOne : UnitsF F) n = uOne := by
  induction n with
  | zero => rfl
  | succ k ih => change uMul uOne (uPowNat uOne k) = uOne; rw [ih, uOne_mul]

private theorem uPowNat_uInv {F : Type} [Field F] (a : UnitsF F) (n : Nat) :
    uPowNat (uInv a) n = uInv (uPowNat a n) := by
  induction n with
  | zero => exact uInv_one.symm
  | succ k ih =>
    change uMul (uInv a) (uPowNat (uInv a) k) = uInv (uMul a (uPowNat a k))
    rw [ih, uInv_mul_dist]

private theorem uPow_zero {F : Type} [Field F] (a : UnitsF F) :
    uPow a 0 = uOne := rfl

private theorem uPow_one {F : Type} [Field F] (a : UnitsF F) :
    uPow a 1 = a := uPowNat_one a

private theorem uPow_neg {F : Type} [Field F] (a : UnitsF F) (z : Int) :
    uPow a (-z) = uInv (uPow a z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact uInv_one.symm
    | succ k => rfl
  | negSucc k =>
    change uPowNat a (k + 1) = uInv (uInv (uPowNat a (k + 1)))
    exact (uInv_inv _).symm

private theorem uPow_uInv {F : Type} [Field F] (a : UnitsF F) (z : Int) :
    uPow (uInv a) z = uInv (uPow a z) := by
  cases z with
  | ofNat n => exact uPowNat_uInv a n
  | negSucc k =>
    change uInv (uPowNat (uInv a) (k + 1)) = uInv (uInv (uPowNat a (k + 1)))
    rw [uPowNat_uInv]

private theorem uPow_uOne {F : Type} [Field F] (z : Int) :
    uPow (uOne : UnitsF F) z = uOne := by
  cases z with
  | ofNat n => exact uPowNat_uOne n
  | negSucc k =>
    change uInv (uPowNat uOne (k + 1)) = uOne
    rw [uPowNat_uOne, uInv_one]

private theorem uPow_uMul {F : Type} [Field F] (a b : UnitsF F) (z : Int) :
    uPow (uMul a b) z = uMul (uPow a z) (uPow b z) := by
  cases z with
  | ofNat n => exact uPowNat_uMul a b n
  | negSucc k =>
    change uInv (uPowNat (uMul a b) (k + 1)) =
      uMul (uInv (uPowNat a (k + 1))) (uInv (uPowNat b (k + 1)))
    rw [uPowNat_uMul, uInv_mul_dist]

private theorem uPow_sub_nat {F : Type} [Field F] (a : UnitsF F) (m n : Nat) :
    uPow a ((m : Int) - (n : Int)) = uMul (uPowNat a m) (uInv (uPowNat a n)) := by
  by_cases h : n ≤ m
  · have h1 : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [h1]
    change uPowNat a (m - n) = uMul (uPowNat a m) (uInv (uPowNat a n))
    have hm : m = (m - n) + n := by omega
    conv_rhs => rw [hm, uPowNat_add, uMul_assoc, uMul_inv, uMul_one]
  · have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [h1]
    have hn : n = m + (n - m - 1 + 1) := by omega
    change uInv (uPowNat a (n - m - 1 + 1)) = uMul (uPowNat a m) (uInv (uPowNat a n))
    conv_rhs => rw [hn, uPowNat_add, uInv_mul_dist, ← uMul_assoc, uMul_inv, uOne_mul]

private theorem uPow_add {F : Type} [Field F] (a : UnitsF F) (z w : Int) :
    uPow a (z + w) = uMul (uPow a z) (uPow a w) := by
  cases z with
  | ofNat m =>
    cases w with
    | ofNat n => exact uPowNat_add a m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = _; omega
      rw [h, uPow_sub_nat]
      rfl
  | negSucc m =>
    cases w with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = _; omega
      rw [h, uPow_sub_nat, uMul_comm]
      rfl
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change uInv (uPowNat a (m + n + 2)) =
        uMul (uInv (uPowNat a (m + 1))) (uInv (uPowNat a (n + 1)))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, uPowNat_add, uInv_mul_dist]

private theorem uPow_mul {F : Type} [Field F] (a : UnitsF F) (z w : Int) :
    uPow a (z * w) = uPow (uPow a z) w := by
  cases w with
  | ofNat n =>
    induction n with
    | zero => simp [uPow, uPowNat]
    | succ k ih =>
      have h : z * Int.ofNat (k + 1) = z + z * Int.ofNat k := by
        have h1 : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
          change ((k + 1 : Nat) : Int) = 1 + (k : Int); omega
        rw [h1, Int.mul_add, Int.mul_one]
      rw [h, uPow_add, ih]
      rfl
  | negSucc n =>
    have h : z * Int.negSucc n = -(z * Int.ofNat (n + 1)) := by
      have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := by
        change Int.negSucc n = -((n + 1 : Nat) : Int); omega
      rw [h1, Int.mul_neg]
    rw [h, uPow_neg]
    have hpos : uPow a (z * Int.ofNat (n + 1)) = uPowNat (uPow a z) (n + 1) := by
      induction (n + 1) with
      | zero => simp [uPow, uPowNat]
      | succ k ih =>
        have h2 : z * Int.ofNat (k + 1) = z + z * Int.ofNat k := by
          have h3 : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
            change ((k + 1 : Nat) : Int) = 1 + (k : Int); omega
          rw [h3, Int.mul_add, Int.mul_one]
        rw [h2, uPow_add, ih]
        rfl
    rw [hpos]
    rfl

private theorem prodUnits_congr {F : Type} [Field F] {n : Nat}
    {f g : Fin n → UnitsF F} (h : ∀ i, f i = g i) :
    prodUnits f = prodUnits g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodUnits]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem prodUnits_one {F : Type} [Field F] {n : Nat} :
    prodUnits (fun _ : Fin n => (uOne : UnitsF F)) = uOne := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodUnits]
    rw [ih, uOne_mul]

private theorem prodUnits_mul {F : Type} [Field F] {n : Nat}
    (f g : Fin n → UnitsF F) :
    prodUnits (fun i => uMul (f i) (g i)) = uMul (prodUnits f) (prodUnits g) := by
  induction n with
  | zero => exact (uOne_mul uOne).symm
  | succ k ih =>
    change uMul (uMul (f ⟨0, Nat.zero_lt_succ k⟩) (g ⟨0, Nat.zero_lt_succ k⟩))
      (prodUnits (fun i : Fin k => uMul (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
      uMul (uMul (f ⟨0, Nat.zero_lt_succ k⟩) (prodUnits (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
           (uMul (g ⟨0, Nat.zero_lt_succ k⟩) (prodUnits (fun i : Fin k => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
    rw [ih]
    let a := f ⟨0, Nat.zero_lt_succ k⟩
    let b := g ⟨0, Nat.zero_lt_succ k⟩
    let c := prodUnits (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let d := prodUnits (fun i : Fin k => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    calc uMul (uMul a b) (uMul c d)
        = uMul a (uMul b (uMul c d)) := uMul_assoc a b (uMul c d)
      _ = uMul a (uMul (uMul b c) d) := by rw [← uMul_assoc b c d]
      _ = uMul a (uMul (uMul c b) d) := by rw [uMul_comm b c]
      _ = uMul a (uMul c (uMul b d)) := by rw [uMul_assoc c b d]
      _ = uMul (uMul a c) (uMul b d) := (uMul_assoc a c (uMul b d)).symm

private theorem prodUnits_const {F : Type} [Field F] {n : Nat} (a : UnitsF F) :
    prodUnits (fun _ : Fin n => a) = uPowNat a n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodUnits]
    rw [ih]
    rfl

private theorem prodUnits_uPow_base {F : Type} [Field F] {n : Nat}
    (u : UnitsF F) (f : Fin n → Int) :
    prodUnits (fun i => uPow u (f i)) = uPow u (sumInt f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodUnits, sumInt]
    rw [ih, uPow_add]

private theorem evalChar_evalCochar {F : Type} [Field F] {r : Nat}
    (χ lam : Fin r → Int) (u : UnitsF F) :
    evalChar χ (evalCochar lam u) = uPow u (pairing χ lam) := by
  unfold evalChar evalCochar pairing
  calc prodUnits (fun i => uPow (uPow u (lam i)) (χ i))
      = prodUnits (fun i => uPow u (χ i * lam i)) := by
          apply prodUnits_congr
          intro i
          rw [← uPow_mul, Int.mul_comm]
    _ = uPow u (sumInt (fun i => χ i * lam i)) := prodUnits_uPow_base u _

private theorem evalChar_tOne {F : Type} [Field F] {r : Nat} (χ : Fin r → Int) :
    evalChar χ (tOne : TorusPt F r) = uOne := by
  unfold evalChar tOne
  calc prodUnits (fun i => uPow uOne (χ i))
      = prodUnits (fun _ => uOne) := prodUnits_congr (fun i => uPow_uOne (χ i))
    _ = uOne := prodUnits_one

private theorem evalChar_tMul {F : Type} [Field F] {r : Nat}
    (χ : Fin r → Int) (s t : TorusPt F r) :
    evalChar χ (tMul s t) = uMul (evalChar χ s) (evalChar χ t) := by
  unfold evalChar tMul
  calc prodUnits (fun i => uPow (uMul (s i) (t i)) (χ i))
      = prodUnits (fun i => uMul (uPow (s i) (χ i)) (uPow (t i) (χ i))) :=
          prodUnits_congr (fun i => uPow_uMul (s i) (t i) (χ i))
    _ = uMul (prodUnits (fun i => uPow (s i) (χ i)))
             (prodUnits (fun i => uPow (t i) (χ i))) := prodUnits_mul _ _

private def tInv {F : Type} [Field F] {r : Nat} (t : TorusPt F r) : TorusPt F r :=
  fun i => uInv (t i)

private theorem evalCochar_uInv {F : Type} [Field F] {r : Nat}
    (lam : Fin r → Int) (u : UnitsF F) :
    evalCochar lam (uInv u) = tInv (evalCochar lam u) := by
  funext i
  exact uPow_uInv u (lam i)

private theorem tMul_assoc {F : Type} [Field F] {r : Nat} (a b c : TorusPt F r) :
    tMul (tMul a b) c = tMul a (tMul b c) :=
  funext (fun i => uMul_assoc (a i) (b i) (c i))

private theorem tMul_one {F : Type} [Field F] {r : Nat} (a : TorusPt F r) :
    tMul a tOne = a :=
  funext (fun i => uMul_one (a i))

private theorem tOne_mul {F : Type} [Field F] {r : Nat} (a : TorusPt F r) :
    tMul tOne a = a :=
  funext (fun i => uOne_mul (a i))

private theorem tMul_inv {F : Type} [Field F] {r : Nat} (a : TorusPt F r) :
    tMul a (tInv a) = tOne :=
  funext (fun i => uMul_inv (a i))

private theorem tInv_mul {F : Type} [Field F] {r : Nat} (a : TorusPt F r) :
    tMul (tInv a) a = tOne :=
  funext (fun i => uInv_mul (a i))

private theorem ab_mul_one {A : Type} (ab : AbGroup A) (a : A) :
    ab.mul a ab.one = a := by
  rw [ab.mul_comm, ab.one_mul]

private theorem ab_inv_mul {A : Type} (ab : AbGroup A) (a : A) :
    ab.mul (ab.inv a) a = ab.one := by
  rw [ab.mul_comm, ab.mul_inv]

private theorem ab_mul_left_cancel {A : Type} (ab : AbGroup A) {a b c : A}
    (h : ab.mul a b = ab.mul a c) : b = c := by
  have h1 := congrArg (ab.mul (ab.inv a)) h
  rw [← ab.mul_assoc, ← ab.mul_assoc, ab_inv_mul, ab.one_mul, ab.one_mul] at h1
  exact h1

private theorem ab_inv_one {A : Type} (ab : AbGroup A) :
    ab.inv ab.one = ab.one := by
  apply ab_mul_left_cancel ab (a := ab.one)
  rw [ab.mul_inv, ab.one_mul]

private theorem ab_inv_eq_one {A : Type} (ab : AbGroup A) {a : A}
    (h : ab.inv a = ab.one) : a = ab.one := by
  have h1 := ab.mul_inv a
  rw [h, ab_mul_one] at h1
  exact h1

private theorem torusChar_inv {F : Type} [Field F] {r : Nat} {A : Type} {ab : AbGroup A}
    (θ : TorusChar F r ab) (t : TorusPt F r) :
    θ.toFun (tInv t) = ab.inv (θ.toFun t) := by
  apply ab_mul_left_cancel ab (a := θ.toFun t)
  rw [← θ.map_mul, tMul_inv, θ.map_one, ab.mul_inv]

private theorem groupChar_inv {G A : Type} {grp : GrpStruct G} {ab : AbGroup A}
    (χ : GroupChar grp ab) (g : G) :
    χ.toFun (grp.inv g) = ab.inv (χ.toFun g) := by
  apply ab_mul_left_cancel ab (a := χ.toFun g)
  rw [← χ.map_mul, grp.mul_inv, χ.map_one, ab.mul_inv]

/-! ### Section 2: Constructive Finite Field `UnitsF F` Theory -/

/-- Swap two indices in `Fin n`. -/
private def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private theorem finSwap_invol {n : Nat} (a b i : Fin n) :
    finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases h1 : i = a
  · subst h1; simp
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- A permutation of `Fin n` preserves `prodUnits`. -/
private theorem prodUnits_swap_zero {F : Type} [Field F] {n : Nat}
    (f : Fin (n + 1) → UnitsF F) (k : Fin (n + 1)) :
    prodUnits (fun i => f (finSwap ⟨0, Nat.zero_lt_succ n⟩ k i)) = prodUnits f := by
  induction n with
  | zero =>
    apply prodUnits_congr
    intro i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi; subst hk; simp [finSwap]
  | succ m ih =>
    by_cases hk0 : k = ⟨0, Nat.zero_lt_succ (m + 1)⟩
    · subst hk0
      apply prodUnits_congr
      intro i
      unfold finSwap
      by_cases hi : i = ⟨0, Nat.zero_lt_succ (m + 1)⟩
      · rw [if_pos hi, hi]
      · rw [if_neg hi, if_neg hi]
    · have hkpos : 0 < k.val := by
        cases hkv : k.val with
        | zero => exfalso; exact hk0 (Fin.ext hkv)
        | succ _ => exact Nat.zero_lt_succ _
      let k' : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      have hk_eq : k = ⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ := Fin.ext (by simp [k']; omega)
      change uMul (f (finSwap ⟨0, Nat.zero_lt_succ (m + 1)⟩ k ⟨0, Nat.zero_lt_succ (m + 1)⟩))
        (prodUnits (fun i : Fin (m + 1) =>
          f (finSwap ⟨0, Nat.zero_lt_succ (m + 1)⟩ k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
        uMul (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (prodUnits (fun i : Fin (m + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
      have h0 : finSwap ⟨0, Nat.zero_lt_succ (m + 1)⟩ k ⟨0, Nat.zero_lt_succ (m + 1)⟩ = k := by
        simp [finSwap]
      rw [h0]
      let g : Fin (m + 1) → UnitsF F := fun i =>
        if i = k' then f ⟨0, Nat.zero_lt_succ (m + 1)⟩
        else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have htail : (fun i : Fin (m + 1) =>
          f (finSwap ⟨0, Nat.zero_lt_succ (m + 1)⟩ k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = g := by
        funext i
        unfold finSwap g
        have hne0 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 2)) ≠ ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [if_neg hne0]
        by_cases hik : i = k'
        · subst hik
          rw [if_pos hk_eq.symm, if_pos rfl]
        · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 2)) ≠ k := by
            intro h; apply hik; apply Fin.ext; have := congrArg Fin.val h; simp [k'] at *; omega
          rw [if_neg hne, if_neg hik]
      rw [htail]
      rw [← ih g k', ← ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) k']
      simp only [prodUnits]
      have hg0 : g (finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨0, Nat.zero_lt_succ m⟩) =
          f ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        simp [finSwap, g]
      have hf0 : f ⟨(finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨0, Nat.zero_lt_succ m⟩).val + 1,
          Nat.succ_lt_succ (finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨0, Nat.zero_lt_succ m⟩).isLt⟩ = f k := by
        simp [finSwap, hk_eq]
      rw [hg0, hf0]
      have hrest : (fun i : Fin m =>
          g (finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
          (fun i : Fin m =>
          f ⟨(finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val + 1,
            Nat.succ_lt_succ (finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).isLt⟩) := by
        funext i
        dsimp only [g]
        have hne : finSwap ⟨0, Nat.zero_lt_succ m⟩ k' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ k' := by
          intro h
          have h2 := congrArg (finSwap ⟨0, Nat.zero_lt_succ m⟩ k') h
          rw [finSwap_invol] at h2
          unfold finSwap at h2
          by_cases hk'0 : k' = ⟨0, Nat.zero_lt_succ m⟩
          · rw [hk'0] at h2; simp at h2
          · rw [if_neg hk'0, if_pos rfl] at h2
            have := congrArg Fin.val h2; simp at this
        rw [if_neg hne]
      rw [hrest, ← uMul_assoc, ← uMul_assoc, uMul_comm (f k)]

private theorem prodUnits_perm {F : Type} [Field F] {n : Nat}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ i, σ (τ i) = i)
    (f : Fin n → UnitsF F) :
    prodUnits (fun i => f (σ i)) = prodUnits f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let z : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let k : Fin (m + 1) := τ z
    have hσk : σ k = z := hR z
    rw [← prodUnits_swap_zero (fun i => f (σ i)) k]
    simp only [prodUnits]
    have h0 : σ (finSwap z k z) = z := by simp [finSwap, hσk]
    rw [h0]
    congr 1
    have hσ_pos : ∀ i : Fin m, 0 < (σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val := by
      intro i
      cases hv : (σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val with
      | zero =>
        exfalso
        have heq : σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = z := Fin.ext hv
        have h1 := congrArg τ heq
        rw [hL] at h1
        have h2 := congrArg (finSwap z k) h1
        rw [finSwap_invol] at h2
        have h3 : finSwap z k (τ z) = z := by
          show finSwap z k k = z
          unfold finSwap
          by_cases hkz : k = z
          · simp [hkz]
          · rw [if_neg hkz, if_pos rfl]
        rw [h3] at h2
        have := congrArg Fin.val h2; simp [z] at this
      | succ _ => exact Nat.zero_lt_succ _
    have hτ_pos : ∀ j : Fin m, 0 < (finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val := by
      intro j
      cases hw : (finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val with
      | zero =>
        exfalso
        have heq : finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = z := Fin.ext hw
        have h1 := congrArg (finSwap z k) heq
        rw [finSwap_invol] at h1
        have h2 : finSwap z k z = k := by simp [finSwap]
        rw [h2] at h1
        have h3 := congrArg σ h1
        rw [hR, hσk] at h3
        have := congrArg Fin.val h3; simp [z] at this
      | succ _ => exact Nat.zero_lt_succ _
    let σ' : Fin m → Fin m := fun i =>
      let v := σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      ⟨v.val - 1, by have := hσ_pos i; omega⟩
    let τ' : Fin m → Fin m := fun j =>
      let w := finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      ⟨w.val - 1, by have := hτ_pos j; omega⟩
    have hL' : ∀ i : Fin m, τ' (σ' i) = i := by
      intro i
      apply Fin.ext
      dsimp only [τ', σ']
      have h1 : (⟨(σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val - 1 + 1,
          Nat.succ_lt_succ (σ' i).isLt⟩ : Fin (m + 1)) =
          σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        apply Fin.ext; have := hσ_pos i; dsimp; omega
      rw [h1, hL, finSwap_invol]
      simp
    have hR' : ∀ j : Fin m, σ' (τ' j) = j := by
      intro j
      apply Fin.ext
      dsimp only [σ', τ']
      have h1 : (⟨(finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val - 1 + 1,
          Nat.succ_lt_succ (τ' j).isLt⟩ : Fin (m + 1)) =
          finSwap z k (τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        apply Fin.ext; have := hτ_pos j; dsimp; omega
      rw [h1, finSwap_invol, hR]
      simp
    have hfun : (fun i : Fin m => f (σ (finSwap z k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
        (fun i : Fin m => f ⟨(σ' i).val + 1, Nat.succ_lt_succ (σ' i).isLt⟩) := by
      funext i
      congr 1
      apply Fin.ext
      have := hσ_pos i
      dsimp only [σ']
      omega
    rw [hfun]
    exact ih σ' τ' hL' hR' (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Construct an explicit bijection `UnitsF F ≃ Fin (q - 1)` from `FinBij F q`. -/
private def unitsBij {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq : 2 ≤ q) : FinBij (UnitsF F) (q - 1) := by
  let z0 : Fin q := e.toFun 0
  let p : Fin q → Fin q := fun i => finSwap ⟨0, by omega⟩ z0 i
  have hp_invol : ∀ i, p (p i) = i := fun i => finSwap_invol ⟨0, by omega⟩ z0 i
  have hp_z0 : p z0 = ⟨0, by omega⟩ := by
    dsimp only [p, finSwap]
    by_cases h : z0 = ⟨0, by omega⟩
    · simp [h]
    · rw [if_neg h, if_pos rfl]
  have hp_ne0 : ∀ u : UnitsF F, 0 < (p (e.toFun u.1)).val := by
    intro u
    cases hv : (p (e.toFun u.1)).val with
    | zero =>
      exfalso
      have h1 : p (e.toFun u.1) = ⟨0, by omega⟩ := Fin.ext hv
      have h2 := congrArg p h1
      rw [hp_invol] at h2
      have h3 : p ⟨0, by omega⟩ = z0 := by simp [p, finSwap]
      rw [h3] at h2
      have h4 := congrArg e.invFun h2
      rw [e.left_inv, e.left_inv] at h4
      exact u.2 h4
    | succ _ => exact Nat.zero_lt_succ _
  have hinv_ne0 : ∀ i : Fin (q - 1), e.invFun (p ⟨i.val + 1, by omega⟩) ≠ 0 := by
    intro i h0
    have h1 := congrArg e.toFun h0
    rw [e.right_inv] at h1
    have h2 := congrArg p h1
    rw [hp_invol, hp_z0] at h2
    have := congrArg Fin.val h2; simp at this
  exact
    { toFun := fun u => ⟨(p (e.toFun u.1)).val - 1, by have := hp_ne0 u; omega⟩
      invFun := fun i => ⟨e.invFun (p ⟨i.val + 1, by omega⟩), hinv_ne0 i⟩
      left_inv := fun u => by
        apply Subtype.ext
        have h1 : (⟨(p (e.toFun u.1)).val - 1 + 1, by have := hp_ne0 u; omega⟩ : Fin q) =
            p (e.toFun u.1) := by
          apply Fin.ext; have := hp_ne0 u; dsimp; omega
        change e.invFun (p ⟨(p (e.toFun u.1)).val - 1 + 1, by have := hp_ne0 u; omega⟩) = u.1
        rw [h1, hp_invol, e.left_inv]
      right_inv := fun i => by
        apply Fin.ext
        simp only [e.right_inv, hp_invol]
        omega }

/-- Constructive Fermat's Little Theorem / Lagrange's Theorem in `UnitsF F`:
    every `u ∈ Fˣ` satisfies `u^(q - 1) = 1`. -/
private theorem uPowNat_q_sub_one {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq : 2 ≤ q) (u : UnitsF F) :
    uPowNat u (q - 1) = uOne := by
  let eU := unitsBij e hq
  let σ : Fin (q - 1) → Fin (q - 1) := fun i => eU.toFun (uMul u (eU.invFun i))
  let τ : Fin (q - 1) → Fin (q - 1) := fun i => eU.toFun (uMul (uInv u) (eU.invFun i))
  have hL : ∀ i, τ (σ i) = i := by
    intro i; dsimp only [τ, σ]
    rw [eU.left_inv, ← uMul_assoc, uInv_mul, uOne_mul, eU.right_inv]
  have hR : ∀ i, σ (τ i) = i := by
    intro i; dsimp only [σ, τ]
    rw [eU.left_inv, ← uMul_assoc, uMul_inv, uOne_mul, eU.right_inv]
  let P := prodUnits (fun i => eU.invFun i)
  have hperm : prodUnits (fun i => eU.invFun (σ i)) = P :=
    prodUnits_perm σ τ hL hR (fun i => eU.invFun i)
  have hstep : prodUnits (fun i => eU.invFun (σ i)) = uMul (uPowNat u (q - 1)) P := by
    calc prodUnits (fun i => eU.invFun (σ i))
        = prodUnits (fun i => uMul u (eU.invFun i)) :=
            prodUnits_congr (fun i => eU.left_inv _)
      _ = uMul (prodUnits (fun _ : Fin (q - 1) => u)) P := prodUnits_mul _ _
      _ = uMul (uPowNat u (q - 1)) P := by rw [prodUnits_const]
  have hEq : uMul P (uPowNat u (q - 1)) = uMul P uOne := by
    rw [uMul_comm P (uPowNat u (q - 1)), ← hstep, hperm, uMul_one]
  exact uMul_left_cancel hEq

private theorem uPow_q_sub_one_mul {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq : 2 ≤ q) (u : UnitsF F) (k : Int) :
    uPow u (Int.ofNat (q - 1) * k) = uOne := by
  rw [uPow_mul]
  change uPow (uPowNat u (q - 1)) k = uOne
  rw [uPowNat_q_sub_one e hq u, uPow_uOne]

/-- Constructive extended Euclidean algorithm on `Nat`. -/
private def extGcdNat : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let r := a % (b + 1)
    let k := a / (b + 1)
    let p := extGcdNat (b + 1) r
    (p.2, p.1 - (k : Int) * p.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.zero_lt_succ b)

private theorem extGcdNat_spec (a b : Nat) :
    (a : Int) * (extGcdNat a b).1 + (b : Int) * (extGcdNat a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    cases b with
    | zero =>
      simp [extGcdNat, Nat.gcd_zero_right]
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.zero_lt_succ b')
      have hrec := ih (a % (b' + 1)) hlt (b' + 1)
      have hdiv : (a : Int) = ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) +
          ((a % (b' + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b' + 1)
        rw [Nat.mul_comm] at hnat
        have hint : (a : Int) = (((a / (b' + 1)) * (b' + 1) + a % (b' + 1) : Nat) : Int) := by
          exact congrArg (fun n : Nat => (n : Int)) hnat.symm
        rw [hint, Int.natCast_add, Int.natCast_mul]
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [extGcdNat]
      dsimp only
      rw [hgcd, ← hrec]
      have hsub : ((b' + 1 : Nat) : Int) * ((extGcdNat (b' + 1) (a % (b' + 1))).1 -
          ((a / (b' + 1) : Nat) : Int) * (extGcdNat (b' + 1) (a % (b' + 1))).2) =
          ((b' + 1 : Nat) : Int) * (extGcdNat (b' + 1) (a % (b' + 1))).1 -
          ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) *
            (extGcdNat (b' + 1) (a % (b' + 1))).2 := by
        rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm ((b' + 1 : Nat) : Int) ((a / (b' + 1) : Nat) : Int)]
      rw [hsub]
      have hmod : (a : Int) * (extGcdNat (b' + 1) (a % (b' + 1))).2 -
          ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) *
            (extGcdNat (b' + 1) (a % (b' + 1))).2 =
          ((a % (b' + 1) : Nat) : Int) * (extGcdNat (b' + 1) (a % (b' + 1))).2 := by
        rw [← Int.sub_mul]
        congr 1
        omega
      omega

/-- Constructive surjectivity of `v ↦ v^d` on `Fˣ` whenever `Nat.Coprime d (q - 1)`. -/
private theorem uPowNat_surj_of_coprime {F : Type} [Field F] [DecidableEq F] {q d : Nat}
    (e : FinBij F q) (hq : 2 ≤ q) (hcop : Nat.Coprime d (q - 1)) (u : UnitsF F) :
    ∃ v : UnitsF F, uPowNat v d = u := by
  let x := (extGcdNat d (q - 1)).1
  let y := (extGcdNat d (q - 1)).2
  have hbez : (d : Int) * x + ((q - 1 : Nat) : Int) * y = 1 := by
    have h := extGcdNat_spec d (q - 1)
    have hg : Nat.gcd d (q - 1) = 1 := hcop
    rw [hg] at h
    exact h
  refine ⟨uPow u x, ?_⟩
  change uPow (uPow u x) (Int.ofNat d) = u
  rw [← uPow_mul, Int.mul_comm]
  have h1 : Int.ofNat d * x = 1 + Int.ofNat (q - 1) * (-y) := by
    change (d : Int) * x = 1 + ((q - 1 : Nat) : Int) * (-y)
    rw [Int.mul_neg]
    omega
  rw [h1, uPow_add, uPow_one, uPow_q_sub_one_mul e hq u, uMul_one]

/-- If `q = p^f` with `p ≥ 2, f ≥ 1`, then `Nat.Coprime (p ^ m) (q - 1)` for all `m`. -/
private theorem coprime_pow_of_prime_pow {q p f m : Nat}
    (hp : 2 ≤ p) (hf : 1 ≤ f) (hq : q = p ^ f) :
    Nat.Coprime (p ^ m) (q - 1) := by
  have hp_cop : Nat.Coprime p (q - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd p (q - 1) ∣ p := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd p (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
    have hq_pos : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow f p (by omega)
    have hp_dvd_q : p ∣ q := by
      cases f with
      | zero => omega
      | succ f' =>
        rw [hq, Nat.pow_succ, Nat.mul_comm]
        exact Nat.dvd_mul_right p (p ^ f')
    have hd3 : Nat.gcd p (q - 1) ∣ q := Nat.dvd_trans hd1 hp_dvd_q
    have hd4 : Nat.gcd p (q - 1) ∣ 1 := by
      have hsub := Nat.dvd_sub hd3 hd2
      have : q - (q - 1) = 1 := by omega
      rwa [this] at hsub
    exact Nat.dvd_one.mp hd4
  exact Nat.Coprime.pow_left m hp_cop


/-! ### Section 2B: Quadratic Character and Non-Squares in Odd Finite Fields -/

/-- A fixed-point-free involution on `Fin n` forces `n` to be even. -/
private theorem even_of_fpf_invol : ∀ (n : Nat) (f : Fin n → Fin n),
    (∀ i, f (f i) = i) → (∀ i, f i ≠ i) → n % 2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hinv hne
    match n with
    | 0 => rfl
    | 1 =>
      exfalso
      have h0 : f ⟨0, Nat.zero_lt_succ 0⟩ = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      exact hne ⟨0, Nat.zero_lt_succ 0⟩ h0
    | m + 2 =>
      let z0 : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
      let z1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
      let k : Fin (m + 2) := f z0
      have hk0 : k ≠ z0 := hne z0
      let sw : Fin (m + 2) → Fin (m + 2) := finSwap z1 k
      have hsw_invol : ∀ i, sw (sw i) = i := fun i => finSwap_invol z1 k i
      have hsw_z0 : sw z0 = z0 := by
        dsimp only [sw, finSwap]
        have h01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
        rw [if_neg h01, if_neg hk0.symm]
      have hsw_z1 : sw z1 = k := by simp [sw, finSwap]
      have hsw_k : sw k = z1 := by
        dsimp only [sw, finSwap]
        by_cases h : k = z1
        · simp [h]
        · rw [if_neg h, if_pos rfl]
      let g : Fin (m + 2) → Fin (m + 2) := fun i => sw (f (sw i))
      have hg_inv : ∀ i, g (g i) = i := fun i => by
        dsimp only [g]; rw [hsw_invol, hinv, hsw_invol]
      have hg_ne : ∀ i, g i ≠ i := fun i h => by
        dsimp only [g] at h
        have h1 := congrArg sw h
        rw [hsw_invol] at h1
        exact hne (sw i) h1
      have hg_z0 : g z0 = z1 := by
        dsimp only [g]; rw [hsw_z0]; exact hsw_k
      have hg_z1 : g z1 = z0 := by
        dsimp only [g]; rw [hsw_z1]; change sw (f (f z0)) = z0; rw [hinv, hsw_z0]
      have hg_ge2 : ∀ i : Fin m, 2 ≤ (g ⟨i.val + 2, by omega⟩).val := by
        intro i
        let x : Fin (m + 2) := ⟨i.val + 2, by omega⟩
        have hx0 : g x ≠ z0 := by
          intro h
          have h1 := congrArg g h
          rw [hg_inv, hg_z0] at h1
          have := congrArg Fin.val h1; simp [x, z1] at this
        have hx1 : g x ≠ z1 := by
          intro h
          have h1 := congrArg g h
          rw [hg_inv, hg_z1] at h1
          have := congrArg Fin.val h1; simp [x, z0] at this
        have hval0 : (g x).val ≠ 0 := fun hv => hx0 (Fin.ext hv)
        have hval1 : (g x).val ≠ 1 := fun hv => hx1 (Fin.ext hv)
        change 2 ≤ (g x).val
        omega
      let g' : Fin m → Fin m := fun i =>
        ⟨(g ⟨i.val + 2, by omega⟩).val - 2, by have := hg_ge2 i; omega⟩
      have hg'_inv : ∀ i : Fin m, g' (g' i) = i := by
        intro i
        apply Fin.ext
        dsimp only [g']
        have h1 : (⟨(g ⟨i.val + 2, by omega⟩).val - 2 + 2, by have := hg_ge2 i; omega⟩ : Fin (m + 2)) =
            g ⟨i.val + 2, by omega⟩ := by
          apply Fin.ext; have := hg_ge2 i; dsimp; omega
        rw [h1, hg_inv]
        simp
      have hg'_ne : ∀ i : Fin m, g' i ≠ i := by
        intro i h
        have hval := congrArg Fin.val h
        dsimp only [g'] at hval
        have := hg_ge2 i
        have hgx : g ⟨i.val + 2, by omega⟩ = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hg_ne ⟨i.val + 2, by omega⟩ hgx
      have hm := ih m (by omega) g' hg'_inv hg'_ne
      omega

/-- In a finite field of odd cardinality `q`, `-1 ≠ 1`. -/
private theorem neg_one_ne_one_of_odd {F : Type} [Field F] {q : Nat}
    (e : FinBij F q) (hodd : q % 2 = 1) : (-1 : F) ≠ 1 := by
  intro heq
  have htwo : (1 : F) + 1 = 0 := by
    calc (1 : F) + 1 = -1 + 1 := by rw [heq]
      _ = 0 := neg_add_cancel 1
  let f : Fin q → Fin q := fun i => e.toFun (e.invFun i + 1)
  have hf_inv : ∀ i, f (f i) = i := fun i => by
    dsimp only [f]
    rw [e.left_inv, add_assoc, htwo, add_zero, e.right_inv]
  have hf_ne : ∀ i, f i ≠ i := fun i h => by
    dsimp only [f] at h
    have h1 := congrArg e.invFun h
    rw [e.left_inv] at h1
    have h2 : e.invFun i + 1 = e.invFun i + 0 := by rwa [add_zero]
    exact one_ne_zero (add_left_cancel h2)
  have heven := even_of_fpf_invol q f hf_inv hf_ne
  omega

/-- Minimal list-polynomial evaluation for root-counting bound. -/
private def pEval {F : Type} [Field F] : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * pEval cs x

/-- Constructive synthetic division of `p` by `(X - a)` returning `(q, p(a))`. -/
private def pDivLin {F : Type} [Field F] (a : F) : List F → List F × F
  | [] => ([], 0)
  | c :: cs =>
    let (q, r) := pDivLin a cs
    (r :: q, c + a * r)

private theorem pDivLin_rem {F : Type} [Field F] (a : F) (p : List F) :
    (pDivLin a p).2 = pEval p a := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [pDivLin, pEval, ← ih]

/-- For a nonempty polynomial `p` whose tail is nonzero, `pDivLin a p` removes the
    top zero entry; define trimmed quotient `pQuotLin a p` of length `p.length - 1`. -/
private def pQuotLin {F : Type} [Field F] (a : F) : List F → List F
  | [] => []
  | [_] => []
  | _ :: d :: cs =>
    let r := (pDivLin a (d :: cs)).2
    r :: pQuotLin a (d :: cs)

private theorem pQuotLin_len {F : Type} [Field F] (a : F) :
    ∀ p : List F, (pQuotLin a p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: d :: cs => by
    simp only [pQuotLin, List.length_cons, pQuotLin_len a (d :: cs)]
    simp

private theorem pQuotLin_eval {F : Type} [Field F] (a x : F) :
    ∀ p : List F, pEval p x = (x - a) * pEval (pQuotLin a p) x + pEval p a
  | [] => by simp [pQuotLin, pEval]
  | [c] => by simp [pQuotLin, pEval]
  | c :: d :: cs => by
    have ih := pQuotLin_eval a x (d :: cs)
    change c + x * pEval (d :: cs) x =
      (x - a) * ((pDivLin a (d :: cs)).2 + x * pEval (pQuotLin a (d :: cs)) x) +
      (c + a * pEval (d :: cs) a)
    rw [pDivLin_rem, ih]
    generalize pEval (pQuotLin a (d :: cs)) x = qv
    generalize pEval (d :: cs) a = rv
    have h1 : x * ((x - a) * qv + rv) = (x - a) * (x * qv) + x * rv := by
      rw [mul_add, mul_left_comm]
    have h2 : (x - a) * (rv + x * qv) + (c + a * rv) =
        c + ((x - a) * (x * qv) + ((x - a) * rv + a * rv)) := by
      rw [mul_add]
      simp only [add_assoc, add_comm]
    have h3 : (x - a) * rv + a * rv = x * rv := by
      rw [sub_mul, sub_add_cancel]
    rw [h1, h2, h3]

private def pLead {F : Type} [Field F] : List F → F
  | [] => 0
  | [c] => c
  | _ :: d :: cs => pLead (d :: cs)

private theorem pQuotLin_lead {F : Type} [Field F] (a : F) :
    ∀ (c d : F) (cs : List F), pLead (pQuotLin a (c :: d :: cs)) = pLead (c :: d :: cs)
  | _, d, [] => by simp [pQuotLin, pLead, pDivLin]
  | _, d, e :: rest => by
    have ih := pQuotLin_lead a d e rest
    change pLead ((pDivLin a (d :: e :: rest)).2 :: pQuotLin a (d :: e :: rest)) =
      pLead (d :: e :: rest)
    have hne : pQuotLin a (d :: e :: rest) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [pQuotLin_len] at hlen
      simp at hlen
    cases hq : pQuotLin a (d :: e :: rest) with
    | nil => exact absurd hq hne
    | cons u us =>
      rw [hq] at ih
      simpa [pLead] using ih

/-- A polynomial `p` with `pLead p ≠ 0` has at most `p.length - 1` distinct roots. -/
private theorem nodup_roots_le_deg {F : Type} [Field F] :
    ∀ (L : List F) (p : List F),
      L.Nodup → pLead p ≠ 0 → (∀ x ∈ L, pEval p x = 0) →
      L.length ≤ p.length - 1
  | [], _, _, _, _ => Nat.zero_le _
  | a :: rest, p, hnd, hlead, hroots => by
    cases p with
    | nil => exact absurd rfl hlead
    | cons c cs =>
      cases cs with
      | nil =>
        exfalso
        have ha := hroots a (List.mem_cons_self ..)
        simp [pEval] at ha
        exact hlead ha
      | cons d ds =>
        have ha : pEval (c :: d :: ds) a = 0 := hroots a (List.mem_cons_self ..)
        have hnd_pair := List.nodup_cons.mp hnd
        have hq_lead : pLead (pQuotLin a (c :: d :: ds)) ≠ 0 := by
          rw [pQuotLin_lead]; exact hlead
        have hq_roots : ∀ x ∈ rest, pEval (pQuotLin a (c :: d :: ds)) x = 0 := by
          intro x hx
          have hx_root := hroots x (List.mem_cons_of_mem a hx)
          rw [pQuotLin_eval a x (c :: d :: ds), ha, add_zero] at hx_root
          have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun heq => hnd_pair.1 (heq ▸ hx))
          rcases mul_eq_zero.mp hx_root with h0 | h0
          · exact absurd h0 hne
          · exact h0
        have ih := nodup_roots_le_deg rest (pQuotLin a (c :: d :: ds)) hnd_pair.2 hq_lead hq_roots
        rw [pQuotLin_len] at ih
        simp only [List.length_cons] at ih ⊢
        omega

/-- Polynomial `X^m - 1` as a list of length `m + 1`. -/
private def polyXpowSubOne {F : Type} [Field F] (m : Nat) : List F :=
  (-1 : F) :: (List.replicate (m - 1) (0 : F) ++ [1])

private theorem polyXpowSubOne_len {F : Type} [Field F] {m : Nat} (hm : 1 ≤ m) :
    (polyXpowSubOne (F := F) m).length = m + 1 := by
  simp [polyXpowSubOne]; omega

private theorem polyXpowSubOne_lead {F : Type} [Field F] (m : Nat) :
    pLead (polyXpowSubOne (F := F) m) = 1 := by
  have haux : ∀ (k : Nat) (a : F), pLead (a :: (List.replicate k (0 : F) ++ [1])) = 1 := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ j ih =>
      intro a
      change pLead (a :: 0 :: (List.replicate j (0 : F) ++ [1])) = 1
      exact ih 0
  exact haux (m - 1) (-1)

private theorem polyXpowSubOne_eval {F : Type} [Field F] {m : Nat} (hm : 1 ≤ m) (u : UnitsF F) :
    pEval (polyXpowSubOne (F := F) m) u.1 = (uPowNat u m).1 - 1 := by
  have hrep : ∀ k : Nat, pEval (List.replicate k (0 : F) ++ [1]) u.1 = (uPowNat u k).1 := by
    intro k
    induction k with
    | zero => simp [pEval, uPowNat, uOne]
    | succ j ih =>
      change (0 : F) + u.1 * pEval (List.replicate j (0 : F) ++ [1]) u.1 = u.1 * (uPowNat u j).1
      rw [zero_add, ih]
  unfold polyXpowSubOne
  simp only [pEval, hrep]
  have hm1 : m = (m - 1) + 1 := by omega
  have hpow : u.1 * (uPowNat u (m - 1)).1 = (uPowNat u m).1 := by
    conv_rhs => rw [hm1]
    rw [uPowNat_add, uPowNat_one, uMul_comm]
    rfl
  rw [hpow, add_comm, ← sub_eq_add_neg]

/-- In any finite field of odd cardinality `q ≥ 3`, there exists `u ∈ Fˣ` with `u^{(q-1)/2} ≠ 1`. -/
private theorem exists_non_square_of_odd {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    ∃ u : UnitsF F, uPowNat u ((q - 1) / 2) ≠ uOne := by
  have hq2 : 2 ≤ q := by omega
  let m := (q - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = q - 1 := by omega
  let eU := unitsBij e hq2
  by_contra hall
  have hall' : ∀ u : UnitsF F, uPowNat u m = uOne := by
    intro u
    by_cases h : uPowNat u m = uOne
    · exact h
    · exfalso; exact hall ⟨u, h⟩
  let L : List F := List.ofFn (fun i : Fin (q - 1) => (eU.invFun i).1)
  have hL_len : L.length = q - 1 := List.length_ofFn
  have hL_nd : L.Nodup := by
    have hnd_fn : ∀ {k : Nat} (g : Fin k → F),
        (∀ i j, g i = g j → i = j) → (List.ofFn g).Nodup := by
      intro k
      induction k with
      | zero => intro _ _; exact List.nodup_nil
      | succ s ihs =>
        intro g hinj
        rw [List.ofFn_succ, List.nodup_cons]
        refine ⟨?_, ihs (fun i => g i.succ) (fun i j h => Fin.succ_inj.mp (hinj _ _ h))⟩
        intro hmem
        rw [List.mem_ofFn] at hmem
        rcases hmem with ⟨i, hi⟩
        have h0 := hinj i.succ 0 hi
        exact Fin.succ_ne_zero i h0
    apply hnd_fn
    intro i j hij
    have hsub : eU.invFun i = eU.invFun j := Subtype.ext hij
    have := congrArg eU.toFun hsub
    rwa [eU.right_inv, eU.right_inv] at this
  have hL_roots : ∀ x ∈ L, pEval (polyXpowSubOne (F := F) m) x = 0 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    rw [polyXpowSubOne_eval hm1 (eU.invFun i), hall' (eU.invFun i)]
    exact sub_self 1
  have hlead : pLead (polyXpowSubOne (F := F) m) ≠ 0 := by
    rw [polyXpowSubOne_lead m]; exact one_ne_zero
  have hle := nodup_roots_le_deg L (polyXpowSubOne (F := F) m) hL_nd hlead hL_roots
  rw [hL_len, polyXpowSubOne_len hm1] at hle
  omega

/-- The quadratic (Legendre) character `Fˣ → {±1}` on an odd finite field. -/
private def quadChar {F : Type} [Field F] [DecidableEq F] (q : Nat) (u : UnitsF F) : Bool :=
  decide ((uPowNat u ((q - 1) / 2)).1 ≠ 1)

private theorem uPowNat_half_sq_eq_one {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u : UnitsF F) :
    (uPowNat u ((q - 1) / 2)).1 * (uPowNat u ((q - 1) / 2)).1 = 1 := by
  have hq2 : 2 ≤ q := by omega
  have h2m : (q - 1) / 2 + (q - 1) / 2 = q - 1 := by omega
  have h1 : uMul (uPowNat u ((q - 1) / 2)) (uPowNat u ((q - 1) / 2)) = uOne := by
    rw [← uPowNat_add, h2m]
    exact uPowNat_q_sub_one e hq2 u
  exact congrArg Subtype.val h1

private theorem uPowNat_half_eq_one_or_neg_one {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u : UnitsF F) :
    (uPowNat u ((q - 1) / 2)).1 = 1 ∨ (uPowNat u ((q - 1) / 2)).1 = -1 := by
  have hsq := uPowNat_half_sq_eq_one e hq3 hodd u
  have hfac : ((uPowNat u ((q - 1) / 2)).1 - 1) * ((uPowNat u ((q - 1) / 2)).1 + 1) = 0 := by
    let y : F := (uPowNat u ((q - 1) / 2)).1
    have hy : y * y = 1 := hsq
    change (y - 1) * (y + 1) = 0
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, hy]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [mul_one, ← add_assoc y, add_neg_cancel, zero_add, add_neg_cancel]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

private theorem quadChar_one {F : Type} [Field F] [DecidableEq F] (q : Nat) :
    quadChar (F := F) q uOne = false := by
  unfold quadChar
  rw [uPowNat_uOne]
  simp [uOne]

private theorem quadChar_mul {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u v : UnitsF F) :
    quadChar q (uMul u v) = xor (quadChar q u) (quadChar q v) := by
  have hne : (-1 : F) ≠ 1 := neg_one_ne_one_of_odd e hodd
  have hmul : (uPowNat (uMul u v) ((q - 1) / 2)).1 =
      (uPowNat u ((q - 1) / 2)).1 * (uPowNat v ((q - 1) / 2)).1 :=
    congrArg Subtype.val (uPowNat_uMul u v ((q - 1) / 2))
  rcases uPowNat_half_eq_one_or_neg_one e hq3 hodd u with hu | hu <;>
  rcases uPowNat_half_eq_one_or_neg_one e hq3 hodd v with hv | hv
  · simp [quadChar, hmul, hu, hv]
  · simp [quadChar, hmul, hu, hv, hne]
  · simp [quadChar, hmul, hu, hv, hne]
  · simp [quadChar, hmul, hu, hv, hne]

private theorem quadChar_inv {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u : UnitsF F) :
    quadChar q (uInv u) = quadChar q u := by
  have h1 := quadChar_mul e hq3 hodd u (uInv u)
  rw [uMul_inv, quadChar_one] at h1
  cases hqu : quadChar q u <;> cases hqi : quadChar q (uInv u) <;>
    simp [hqu, hqi] at h1 ⊢

private theorem quadChar_sq {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u : UnitsF F) :
    quadChar q (uMul u u) = false := by
  rw [quadChar_mul e hq3 hodd u u]
  cases quadChar q u <;> rfl

private theorem quadChar_uPow_even {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) (u : UnitsF F)
    {z : Int} (heven : (2 : Int) ∣ z) :
    quadChar q (uPow u z) = false := by
  rcases heven with ⟨k, rfl⟩
  rw [Int.mul_comm, uPow_mul]
  change quadChar q (uPowNat (uPow u k) 2) = false
  change quadChar q (uMul (uPow u k) (uMul (uPow u k) uOne)) = false
  rw [uMul_one]
  exact quadChar_sq e hq3 hodd (uPow u k)

private theorem exists_quadChar_true {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq3 : 3 ≤ q) (hodd : q % 2 = 1) :
    ∃ u : UnitsF F, quadChar q u = true := by
  rcases exists_non_square_of_odd e hq3 hodd with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  unfold quadChar
  rw [decide_eq_true_eq]
  intro h1
  exact hu (Subtype.ext h1)

/-! ### Section 3: Parts 1 and 2 (General Split Reductive Group Extension & Sharp Criterion) -/

private theorem torusChar_prodTorus_eq_one {F : Type} [Field F] {r : Nat}
    {A : Type} {ab : AbGroup A} (θ : TorusChar F r ab) :
    ∀ {n : Nat} (f : Fin n → TorusPt F r),
      (∀ j, θ.toFun (f j) = ab.one) → θ.toFun (prodTorus f) = ab.one
  | 0, _, _ => θ.map_one
  | k + 1, f, hf => by
    simp only [prodTorus]
    rw [θ.map_mul, hf ⟨0, Nat.zero_lt_succ k⟩, ab.one_mul]
    exact torusChar_prodTorus_eq_one θ (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Core vanishing lemma: under `AllRootsCoprime rd q`, every `W`-invariant character
    of `T(F)` vanishes on the coroot torus `T_sc(F)`. -/
private theorem coroot_vanish_of_coprime {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq : 2 ≤ q)
    {r nSimple : Nat} {rd : SplitRootDatum r nSimple}
    (hcop : AllRootsCoprime rd q)
    {A : Type} {ab : AbGroup A} (θ : TorusChar F r ab)
    (hW : IsWeylInvariant rd θ) :
    ∀ t : TorusPt F r, InCorootTorus rd t → θ.toFun t = ab.one := by
  have hsingle : ∀ (j : Fin nSimple) (u : UnitsF F),
      θ.toFun (evalCochar (rd.simpleCoroot j) u) = ab.one := by
    intro j u
    rcases hcop j with ⟨d, lam, hd_cop, hpair⟩
    rcases uPowNat_surj_of_coprime e hq hd_cop u with ⟨v, hv⟩
    let t := evalCochar lam v
    have heval : evalChar (rd.simpleRoot j) t = u := by
      dsimp only [t]
      rw [evalChar_evalCochar, hpair]
      exact hv
    have hinv := hW j t
    unfold weylRefl at hinv
    rw [heval, evalCochar_uInv, θ.map_mul, torusChar_inv] at hinv
    have h1 : ab.mul (θ.toFun t) (ab.inv (θ.toFun (evalCochar (rd.simpleCoroot j) u))) =
        ab.mul (θ.toFun t) ab.one := by
      rw [ab_mul_one]; exact hinv
    exact ab_inv_eq_one ab (ab_mul_left_cancel ab h1)
  intro t ⟨u, ht⟩
  rw [ht]
  exact torusChar_prodTorus_eq_one θ _ (fun j => hsingle j (u j))

/-- General extension from `T(F)` to `G(F)` whenever `θ` vanishes on `T_sc(F)`. -/
private theorem extend_of_coroot_vanish {F : Type} [Field F]
    {r nSimple : Nat} {rd : SplitRootDatum r nSimple}
    {G : Type} (srg : SplitReductiveGroup F r nSimple rd G)
    {A : Type} {ab : AbGroup A} (θ : TorusChar F r ab)
    (hvan : ∀ t, InCorootTorus rd t → θ.toFun t = ab.one) :
    ∃ χ : GroupChar srg.grp ab, Extends srg θ χ ∧ ∀ s, srg.Gsc s → χ.toFun s = ab.one := by
  have hιT_inv : ∀ t : TorusPt F r, srg.grp.inv (srg.ιT t) = srg.ιT (tInv t) := by
    intro t
    have h1 : srg.grp.mul (srg.ιT t) (srg.ιT (tInv t)) = srg.grp.one := by
      rw [← srg.ιT_mul, tMul_inv, srg.ιT_one]
    have h2 := congrArg (srg.grp.mul (srg.grp.inv (srg.ιT t))) h1
    rw [← srg.grp.mul_assoc, srg.grp.inv_mul, srg.grp.one_mul, srg.grp.mul_one] at h2
    exact h2.symm
  have hwell : ∀ (t1 t2 : TorusPt F r) (s1 s2 : G),
      srg.Gsc s1 → srg.Gsc s2 →
      srg.grp.mul (srg.ιT t1) s1 = srg.grp.mul (srg.ιT t2) s2 →
      θ.toFun t1 = θ.toFun t2 := by
    intro t1 t2 s1 s2 hs1 hs2 heq
    have hdiff : srg.ιT (tMul (tInv t2) t1) = srg.grp.mul s2 (srg.grp.inv s1) := by
      rw [srg.ιT_mul, ← hιT_inv]
      calc srg.grp.mul (srg.grp.inv (srg.ιT t2)) (srg.ιT t1)
          = srg.grp.mul (srg.grp.inv (srg.ιT t2))
              (srg.grp.mul (srg.grp.mul (srg.ιT t1) s1) (srg.grp.inv s1)) := by
                rw [srg.grp.mul_assoc, srg.grp.mul_inv, srg.grp.mul_one]
        _ = srg.grp.mul (srg.grp.inv (srg.ιT t2))
              (srg.grp.mul (srg.grp.mul (srg.ιT t2) s2) (srg.grp.inv s1)) := by rw [heq]
        _ = srg.grp.mul (srg.grp.mul (srg.grp.inv (srg.ιT t2)) (srg.ιT t2))
              (srg.grp.mul s2 (srg.grp.inv s1)) := by
                rw [← srg.grp.mul_assoc, ← srg.grp.mul_assoc, srg.grp.mul_assoc]
        _ = srg.grp.mul s2 (srg.grp.inv s1) := by rw [srg.grp.inv_mul, srg.grp.one_mul]
    have hgsc : srg.Gsc (srg.ιT (tMul (tInv t2) t1)) := by
      rw [hdiff]
      exact srg.Gsc_mul s2 (srg.grp.inv s1) hs2 (srg.Gsc_inv s1 hs1)
    have hcor : InCorootTorus rd (tMul (tInv t2) t1) := (srg.torus_inter_Gsc _).mp hgsc
    have h0 := hvan _ hcor
    rw [θ.map_mul, torusChar_inv] at h0
    have h1 := congrArg (ab.mul (θ.toFun t2)) h0
    rw [← ab.mul_assoc, ab.mul_inv, ab.one_mul, ab_mul_one] at h1
    exact h1
  let f : G → A := fun g => θ.toFun (Classical.choose (srg.bruhat_factor g))
  have hf_eq : ∀ (g : G) (t : TorusPt F r) (s : G),
      srg.Gsc s → g = srg.grp.mul (srg.ιT t) s → f g = θ.toFun t := by
    intro g t s hs hg
    dsimp only [f]
    have hspec := Classical.choose_spec (srg.bruhat_factor g)
    rcases hspec with ⟨s0, hs0, hg0⟩
    exact hwell _ t s0 s hs0 hs (hg0.symm.trans hg)
  refine ⟨⟨f, ?_, ?_⟩, ?_, ?_⟩
  · exact (hf_eq srg.grp.one tOne srg.grp.one srg.Gsc_one
      (by rw [srg.ιT_one, srg.grp.one_mul])).trans θ.map_one
  · intro x y
    rcases srg.bruhat_factor x with ⟨tx, sx, hsx, hx⟩
    rcases srg.bruhat_factor y with ⟨ty, sy, hsy, hy⟩
    have hfx := hf_eq x tx sx hsx hx
    have hfy := hf_eq y ty sy hsy hy
    let sconj := srg.grp.mul (srg.grp.mul (srg.grp.inv (srg.ιT ty)) sx)
      (srg.grp.inv (srg.grp.inv (srg.ιT ty)))
    have hinv_inv : ∀ a : G, srg.grp.inv (srg.grp.inv a) = a := fun a => by
      have h1 := congrArg (srg.grp.mul (srg.grp.inv (srg.grp.inv a))) (srg.grp.inv_mul a)
      rw [← srg.grp.mul_assoc, srg.grp.inv_mul, srg.grp.one_mul, srg.grp.mul_one] at h1
      exact h1.symm
    have hsconj : srg.Gsc sconj := srg.Gsc_normal (srg.grp.inv (srg.ιT ty)) sx hsx
    have hsxy : srg.Gsc (srg.grp.mul sconj sy) := srg.Gsc_mul sconj sy hsconj hsy
    have hprod : srg.grp.mul x y = srg.grp.mul (srg.ιT (tMul tx ty)) (srg.grp.mul sconj sy) := by
      rw [hx, hy, srg.ιT_mul]
      have hcomm : srg.grp.mul (srg.ιT ty) sconj = srg.grp.mul sx (srg.ιT ty) := by
        dsimp only [sconj]
        rw [hinv_inv, ← srg.grp.mul_assoc, ← srg.grp.mul_assoc, srg.grp.mul_inv, srg.grp.one_mul]
      calc srg.grp.mul (srg.grp.mul (srg.ιT tx) sx) (srg.grp.mul (srg.ιT ty) sy)
          = srg.grp.mul (srg.ιT tx) (srg.grp.mul (srg.grp.mul sx (srg.ιT ty)) sy) := by
              rw [srg.grp.mul_assoc, ← srg.grp.mul_assoc sx]
        _ = srg.grp.mul (srg.ιT tx) (srg.grp.mul (srg.grp.mul (srg.ιT ty) sconj) sy) := by
              rw [hcomm]
        _ = srg.grp.mul (srg.grp.mul (srg.ιT tx) (srg.ιT ty)) (srg.grp.mul sconj sy) := by
              rw [srg.grp.mul_assoc (srg.ιT ty), ← srg.grp.mul_assoc]
    rw [hf_eq (srg.grp.mul x y) (tMul tx ty) (srg.grp.mul sconj sy) hsxy hprod,
      θ.map_mul, hfx, hfy]
  · intro t
    exact hf_eq (srg.ιT t) t srg.grp.one srg.Gsc_one (by rw [srg.grp.mul_one])
  · intro s hs
    exact (hf_eq s tOne s hs (by rw [srg.ιT_one, srg.grp.one_mul])).trans θ.map_one

/-- Part 1: Full affirmative theorem for connected split reductive groups with connected centre. -/
private theorem part1_main :
    ∀ (F : Type) [Field F] [DecidableEq F] (q p f : Nat)
      (_ : FinBij F q) (_ : 2 ≤ p) (_ : 1 ≤ f) (_ : q = p ^ f)
      (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
      (srg : SplitReductiveGroup F r nSimple rd G)
      (_ : HasConnectedCentre rd p)
      (A : Type) (ab : AbGroup A),
      (∀ θ : TorusChar F r ab, IsWeylInvariant rd θ →
         (∀ t, InCorootTorus rd t → θ.toFun t = ab.one) ∧
         ∃ χ : GroupChar srg.grp ab, Extends srg θ χ ∧ ∀ s, srg.Gsc s → χ.toFun s = ab.one) ∧
      (∀ χ : GroupChar srg.grp ab,
         IsWeylInvariant rd
           ⟨fun t => χ.toFun (srg.ιT t),
            by rw [srg.ιT_one, χ.map_one],
            fun s t => by rw [srg.ιT_mul, χ.map_mul]⟩) ∧
      ((∀ (χ : GroupChar srg.grp ab) (s : G), srg.Gsc s → χ.toFun s = ab.one) →
         ∀ (θ : TorusChar F r ab) (χ1 χ2 : GroupChar srg.grp ab),
           Extends srg θ χ1 → Extends srg θ χ2 → ∀ g, χ1.toFun g = χ2.toFun g) := by
  intro F _ _ q p f e hp hf hq r nSimple rd G srg hconn A ab
  have hq2 : 2 ≤ q := by
    rw [hq]
    cases f with
    | zero => omega
    | succ f' =>
      have h1 : 1 ≤ p ^ f' := Nat.one_le_pow f' p (by omega)
      calc 2 ≤ p := hp
        _ = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p ^ f' := Nat.mul_le_mul_left p h1
        _ = p ^ (f' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hcop : AllRootsCoprime rd q := by
    intro j
    rcases hconn j with ⟨m, lam, hpair⟩
    exact ⟨p ^ m, lam, coprime_pow_of_prime_pow hp hf hq, hpair⟩
  refine ⟨?_, ?_, ?_⟩
  · intro θ hW
    have hvan := coroot_vanish_of_coprime e hq2 hcop θ hW
    exact ⟨hvan, extend_of_coroot_vanish srg θ hvan⟩
  · intro χ j t
    rcases srg.weyl_lift j with ⟨n, hn⟩
    dsimp only
    rw [← hn t, χ.map_mul, χ.map_mul, groupChar_inv, ab.mul_comm (χ.toFun n),
      ab.mul_assoc, ab.mul_inv, ab_mul_one]
  · intro hperf θ χ1 χ2 h1 h2 g
    rcases srg.bruhat_factor g with ⟨t, s, hs, rfl⟩
    rw [χ1.map_mul, χ2.map_mul, h1 t, h2 t, hperf χ1 s hs, hperf χ2 s hs]

/-- Part 2: Sharp coprimality criterion and non-extension obstruction when a simple root
    is divisible by 2 in `X^*(T)` over an odd finite field. -/
private theorem part2_main :
    (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
       (_ : FinBij F q) (_ : 2 ≤ q)
       (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
       (srg : SplitReductiveGroup F r nSimple rd G)
       (_ : AllRootsCoprime rd q)
       (A : Type) (ab : AbGroup A) (θ : TorusChar F r ab),
       IsWeylInvariant rd θ →
       ∃ χ : GroupChar srg.grp ab, Extends srg θ χ) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
       (_ : FinBij F q) (_ : 3 ≤ q) (_ : q % 2 = 1)
       (r nSimple : Nat) (rd : SplitRootDatum r nSimple) (G : Type)
       (srg : SplitReductiveGroup F r nSimple rd G)
       (j0 : Fin nSimple) (η : Fin r → Int)
       (_ : ∀ lam : Fin r → Int, (2 : Int) ∣ pairing (rd.simpleRoot j0) lam)
       (_ : pairing η (rd.simpleCoroot j0) = 1)
       (_ : ∀ k : Fin nSimple, k ≠ j0 → (2 : Int) ∣ pairing η (rd.simpleCoroot k))
       (_ : ∀ (χ : GroupChar srg.grp signAbGroup) (s : G), srg.Gsc s → χ.toFun s = false),
       ∃ θ : TorusChar F r signAbGroup,
         IsWeylInvariant rd θ ∧
         ¬ ∃ χ : GroupChar srg.grp signAbGroup, Extends srg θ χ) := by
  refine ⟨?_, ?_⟩
  · intro F _ _ q e hq r nSimple rd G srg hcop A ab θ hW
    have hvan := coroot_vanish_of_coprime e hq hcop θ hW
    rcases extend_of_coroot_vanish srg θ hvan with ⟨χ, hext, _⟩
    exact ⟨χ, hext⟩
  · intro F _ _ q e hq3 hodd r nSimple rd G srg j0 η heven0 hpair1 hevenk hperf
    let θ : TorusChar F r signAbGroup :=
      { toFun := fun t => quadChar q (evalChar η t)
        map_one := by rw [evalChar_tOne, quadChar_one]; rfl
        map_mul := fun s t => by rw [evalChar_tMul, quadChar_mul e hq3 hodd]; rfl }
    have hroot0_even : ∀ i : Fin r, (2 : Int) ∣ rd.simpleRoot j0 i := by
      intro i
      let ei : Fin r → Int := fun k => if k = i then 1 else 0
      have hpair_ei : pairing (rd.simpleRoot j0) ei = rd.simpleRoot j0 i := by
        have hsum : ∀ {m : Nat} (f : Fin m → Int) (idx : Fin m),
            sumInt (fun k => f k * (if k = idx then 1 else 0)) = f idx := by
          intro m
          induction m with
          | zero => intro _ idx; exact Fin.elim0 idx
          | succ k ih =>
            intro f idx
            simp only [sumInt]
            by_cases h0 : idx = ⟨0, Nat.zero_lt_succ k⟩
            · subst h0
              rw [if_pos rfl, Int.mul_one]
              have hzero : sumInt (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
                  (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0)) = 0 := by
                have hconst0 : ∀ {l : Nat} (g : Fin l → Int), (∀ a, g a = 0) → sumInt g = 0 := by
                  intro l; induction l with
                  | zero => intro _ _; rfl
                  | succ s ihs =>
                    intro g hg
                    simp only [sumInt, hg ⟨0, Nat.zero_lt_succ s⟩, Int.zero_add]
                    exact ihs _ (fun a => hg _)
                apply hconst0
                intro a
                have hne : (⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                rw [if_neg hne, Int.mul_zero]
              rw [hzero, Int.add_zero]
            · have hpos : 0 < idx.val := by
                cases hv : idx.val with
                | zero => exfalso; exact h0 (Fin.ext hv)
                | succ _ => exact Nat.zero_lt_succ _
              rw [if_neg (Ne.symm h0), Int.mul_zero, Int.zero_add]
              let idx' : Fin k := ⟨idx.val - 1, by omega⟩
              have hidx_eq : idx = ⟨idx'.val + 1, Nat.succ_lt_succ idx'.isLt⟩ :=
                Fin.ext (by simp [idx']; omega)
              have hfun : (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
                  (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) = idx then 1 else 0)) =
                  (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
                  (if i = idx' then 1 else 0)) := by
                funext i
                by_cases hi : i = idx'
                · subst hi; rw [if_pos hidx_eq.symm, if_pos rfl]
                · have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 1)) ≠ idx := by
                    intro h; apply hi; apply Fin.ext; have := congrArg Fin.val h; simp [idx'] at *; omega
                  rw [if_neg hne, if_neg hi]
              rw [hfun, ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) idx', ← hidx_eq]
        exact hsum (rd.simpleRoot j0) i
      rw [← hpair_ei]
      exact heven0 ei
    have heval0_quad : ∀ t : TorusPt F r, quadChar q (evalChar (rd.simpleRoot j0) t) = false := by
      intro t
      unfold evalChar
      have hprod : ∀ {m : Nat} (g : Fin m → UnitsF F),
          (∀ i, quadChar q (g i) = false) → quadChar q (prodUnits g) = false := by
        intro m
        induction m with
        | zero => intro _ _; exact quadChar_one q
        | succ k ih =>
          intro g hg
          simp only [prodUnits]
          rw [quadChar_mul e hq3 hodd, hg ⟨0, Nat.zero_lt_succ k⟩,
            ih _ (fun i => hg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
          rfl
      exact hprod _ (fun i => quadChar_uPow_even e hq3 hodd (t i) (hroot0_even i))
    have hW : IsWeylInvariant rd θ := by
      intro k t
      dsimp only [θ, weylRefl]
      rw [evalChar_tMul, evalChar_evalCochar, quadChar_mul e hq3 hodd]
      have hterm : quadChar q (uPow (uInv (evalChar (rd.simpleRoot k) t))
          (pairing η (rd.simpleCoroot k))) = false := by
        by_cases hkj : k = j0
        · subst hkj
          rw [hpair1, uPow_one, quadChar_inv e hq3 hodd]
          exact heval0_quad t
        · exact quadChar_uPow_even e hq3 hodd _ (hevenk k hkj)
      rw [hterm]
      cases quadChar q (evalChar η t) <;> rfl
    refine ⟨θ, hW, ?_⟩
    rintro ⟨χ, hext⟩
    rcases exists_quadChar_true e hq3 hodd with ⟨u, hu⟩
    let t0 := evalCochar (rd.simpleCoroot j0) u
    have hcor : InCorootTorus rd t0 := by
      refine ⟨fun k => if k = j0 then u else uOne, ?_⟩
      have hprodT : ∀ {m : Nat} (g : Fin m → TorusPt F r) (idx : Fin m),
          (∀ k, k ≠ idx → g k = tOne) → prodTorus g = g idx := by
        intro m
        induction m with
        | zero => intro _ idx _; exact Fin.elim0 idx
        | succ k ih =>
          intro g idx hrest
          simp only [prodTorus]
          by_cases h0 : idx = ⟨0, Nat.zero_lt_succ k⟩
          · subst h0
            have htail : prodTorus (fun i : Fin k => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = tOne := by
              have hconst : ∀ {l : Nat} (h : Fin l → TorusPt F r),
                  (∀ a, h a = tOne) → prodTorus h = tOne := by
                intro l; induction l with
                | zero => intro _ _; rfl
                | succ s ihs =>
                  intro h hh
                  simp only [prodTorus, hh ⟨0, Nat.zero_lt_succ s⟩, tOne_mul]
                  exact ihs _ (fun a => hh _)
              apply hconst
              intro a
              apply hrest
              intro h; have := congrArg Fin.val h; simp at this
            rw [htail, tMul_one]
          · have hpos : 0 < idx.val := by
              cases hv : idx.val with
              | zero => exfalso; exact h0 (Fin.ext hv)
              | succ _ => exact Nat.zero_lt_succ _
            rw [hrest ⟨0, Nat.zero_lt_succ k⟩ (Ne.symm h0), tOne_mul]
            let idx' : Fin k := ⟨idx.val - 1, by omega⟩
            have hidx_eq : idx = ⟨idx'.val + 1, Nat.succ_lt_succ idx'.isLt⟩ :=
              Fin.ext (by simp [idx']; omega)
            rw [ih (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) idx' (fun i hi => by
              apply hrest
              intro h; apply hi; apply Fin.ext; have := congrArg Fin.val h; simp [idx'] at *; omega)]
            rw [← hidx_eq]
      rw [hprodT _ j0 (fun k hk => by
        dsimp only
        rw [if_neg hk]
        funext i
        exact uPow_uOne _)]
      dsimp only
      rw [if_pos rfl]
    have hgsc : srg.Gsc (srg.ιT t0) := (srg.torus_inter_Gsc t0).mpr hcor
    have h0 : χ.toFun (srg.ιT t0) = false := hperf χ (srg.ιT t0) hgsc
    have h1 : χ.toFun (srg.ιT t0) = true := by
      rw [hext t0]
      dsimp only [θ, t0]
      rw [evalChar_evalCochar, hpair1, uPow_one]
      exact hu
    rw [h0] at h1
    exact Bool.noConfusion h1


/-! ### Section 4: Part 3 (Concrete `SL_2(F)` Counterexample for Odd `q` & Char-2 Contrast) -/

private theorem sl2_comm_eq_one {F : Type} [Field F] {A : Type} {ab : AbGroup A}
    (χ : GroupChar (sl2Grp F) ab) (x y : SL2 F) :
    χ.toFun (sl2Mul (sl2Mul x y) (sl2Mul (sl2Inv x) (sl2Inv y))) = ab.one := by
  change χ.toFun ((sl2Grp F).mul ((sl2Grp F).mul x y)
    ((sl2Grp F).mul ((sl2Grp F).inv x) ((sl2Grp F).inv y))) = ab.one
  rw [χ.map_mul, χ.map_mul, χ.map_mul, groupChar_inv, groupChar_inv]
  calc ab.mul (ab.mul (χ.toFun x) (χ.toFun y))
          (ab.mul (ab.inv (χ.toFun x)) (ab.inv (χ.toFun y)))
      = ab.mul (ab.mul (χ.toFun x) (ab.inv (χ.toFun x)))
          (ab.mul (χ.toFun y) (ab.inv (χ.toFun y))) := by
            rw [ab.mul_assoc, ← ab.mul_assoc (χ.toFun y), ab.mul_comm (χ.toFun y),
              ab.mul_assoc (ab.inv (χ.toFun x)), ← ab.mul_assoc]
    _ = ab.mul ab.one ab.one := by rw [ab.mul_inv, ab.mul_inv]
    _ = ab.one := ab.one_mul ab.one

private theorem sl2_conj_eq {F : Type} [Field F] {A : Type} {ab : AbGroup A}
    (χ : GroupChar (sl2Grp F) ab) (g x : SL2 F) :
    χ.toFun (sl2Mul (sl2Mul g x) (sl2Inv g)) = χ.toFun x := by
  change χ.toFun ((sl2Grp F).mul ((sl2Grp F).mul g x) ((sl2Grp F).inv g)) = χ.toFun x
  rw [χ.map_mul, χ.map_mul, groupChar_inv, ab.mul_comm (χ.toFun g), ab.mul_assoc,
    ab.mul_inv, ab_mul_one]

private def sl2Upper {F : Type} [Field F] (x : F) : SL2 F :=
  ⟨⟨1, x, 0, 1⟩, by unfold det2; simp⟩

private def sl2Lower {F : Type} [Field F] (x : F) : SL2 F :=
  ⟨⟨1, 0, x, 1⟩, by unfold det2; simp⟩

private def sl2Weyl {F : Type} [Field F] : SL2 F :=
  ⟨⟨0, 1, -1, 0⟩, by unfold det2; simp⟩

private theorem sl2_upper_comm {F : Type} [Field F] (a : UnitsF F) (y : F) :
    sl2Mul (sl2Mul (sl2Diag a) (sl2Upper y))
      (sl2Mul (sl2Inv (sl2Diag a)) (sl2Inv (sl2Upper y))) =
    sl2Upper ((a.1 * a.1 - 1) * y) := by
  apply Subtype.ext
  simp only [sl2Mul, sl2Diag, sl2Upper, sl2Inv, mat2Mul]
  congr 1
  · simp [mul_inv_cancel₀ a.2]
  · simp only [mul_zero, zero_mul, add_zero, mul_one, mul_neg, neg_zero]
    rw [zero_add, ← mul_assoc a.1 a.1⁻¹ y, mul_inv_cancel₀ a.2, one_mul, sub_mul, one_mul,
      add_comm (-y), ← sub_eq_add_neg, mul_right_comm]
  · simp
  · simp [inv_mul_cancel₀ a.2]

private theorem sl2_weyl_conj_upper {F : Type} [Field F] (x : F) :
    sl2Mul (sl2Mul sl2Weyl (sl2Upper (-x))) (sl2Inv sl2Weyl) = sl2Lower x := by
  apply Subtype.ext
  simp only [sl2Mul, sl2Weyl, sl2Upper, sl2Lower, sl2Inv, mat2Mul]
  congr 1 <;> simp

private theorem sl2_whitehead {F : Type} [Field F] (u : UnitsF F) :
    sl2Diag u =
    sl2Mul (sl2Mul (sl2Lower (u.1⁻¹ - 1)) (sl2Upper 1))
           (sl2Mul (sl2Lower (u.1 - 1)) (sl2Upper (-u.1⁻¹))) := by
  apply Subtype.ext
  simp only [sl2Mul, sl2Diag, sl2Lower, sl2Upper, mat2Mul]
  congr 1
  · simp only [mul_zero, add_zero, mul_one, one_mul]
    rw [add_comm, sub_add_cancel]
  · simp only [mul_zero, add_zero, mul_one, one_mul, mul_neg]
    rw [sub_mul, one_mul, mul_inv_cancel₀ u.2, sub_eq_add_neg, neg_add, neg_neg,
      add_comm (-1 : F), add_assoc, neg_add_cancel, add_zero, neg_add_cancel]
  · simp only [mul_zero, add_zero, mul_one]
    rw [sub_add_cancel, mul_sub, mul_one, inv_mul_cancel₀ u.2,
      sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_left_comm (-1 : F),
      ← add_assoc (1 : F), add_neg_cancel, zero_add, add_neg_cancel]
  · simp only [mul_zero, add_zero, mul_one, one_mul, mul_neg]
    have hmid : -((u.1 - 1) * u.1⁻¹) + 1 = u.1⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ u.2, sub_eq_add_neg, neg_add, neg_neg,
        add_comm (-1 : F), add_assoc, neg_add_cancel, add_zero]
    rw [sub_add_cancel, hmid, sub_mul, one_mul, sub_eq_add_neg, neg_add, neg_neg,
      add_comm (-(u.1⁻¹ * u.1⁻¹)), add_assoc, neg_add_cancel, add_zero]

private theorem exists_sq_ne_one_of_ge4 {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (hq4 : 4 ≤ q) :
    ∃ a : UnitsF F, a.1 * a.1 ≠ 1 := by
  have hq2 : 2 ≤ q := by omega
  let eU := unitsBij e hq2
  by_contra hall
  have hall' : ∀ u : UnitsF F, uPowNat u 2 = uOne := by
    intro u
    by_cases h : u.1 * u.1 = 1
    · apply Subtype.ext
      change u.1 * (u.1 * 1) = 1
      rw [mul_one]; exact h
    · exfalso; exact hall ⟨u, h⟩
  let L : List F := List.ofFn (fun i : Fin (q - 1) => (eU.invFun i).1)
  have hL_len : L.length = q - 1 := List.length_ofFn
  have hL_nd : L.Nodup := by
    have hnd_fn : ∀ {k : Nat} (g : Fin k → F),
        (∀ i j, g i = g j → i = j) → (List.ofFn g).Nodup := by
      intro k
      induction k with
      | zero => intro _ _; exact List.nodup_nil
      | succ s ihs =>
        intro g hinj
        rw [List.ofFn_succ, List.nodup_cons]
        refine ⟨?_, ihs (fun i => g i.succ) (fun i j h => Fin.succ_inj.mp (hinj _ _ h))⟩
        intro hmem
        rw [List.mem_ofFn] at hmem
        rcases hmem with ⟨i, hi⟩
        exact Fin.succ_ne_zero i (hinj i.succ 0 hi)
    apply hnd_fn
    intro i j hij
    have hsub : eU.invFun i = eU.invFun j := Subtype.ext hij
    have := congrArg eU.toFun hsub
    rwa [eU.right_inv, eU.right_inv] at this
  have hL_roots : ∀ x ∈ L, pEval (polyXpowSubOne (F := F) 2) x = 0 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    rw [polyXpowSubOne_eval (by omega) (eU.invFun i), hall' (eU.invFun i)]
    exact sub_self 1
  have hlead : pLead (polyXpowSubOne (F := F) 2) ≠ 0 := by
    rw [polyXpowSubOne_lead 2]; exact one_ne_zero
  have hle := nodup_roots_le_deg L (polyXpowSubOne (F := F) 2) hL_nd hlead hL_roots
  rw [hL_len, polyXpowSubOne_len (by omega)] at hle
  omega

private theorem one_add_one_eq_neg_one_of_card3 {F : Type} [Field F]
    (e : FinBij F 3) : (1 : F) + 1 = -1 := by
  have hne : (-1 : F) ≠ 1 := neg_one_ne_one_of_odd e rfl
  have hne01 : (0 : F) ≠ 1 := zero_ne_one
  have hne0m : (0 : F) ≠ -1 := fun h => one_ne_zero (neg_eq_zero.mp h.symm)
  have hne_idx01 : e.toFun 0 ≠ e.toFun 1 := fun h => hne01 (by
    have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this)
  have hne_idx0m : e.toFun 0 ≠ e.toFun (-1) := fun h => hne0m (by
    have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this)
  have hne_idx1m : e.toFun 1 ≠ e.toFun (-1) := fun h => hne (by
    have := congrArg e.invFun h; rw [e.left_inv, e.left_inv] at this; exact this.symm)
  have hall3 : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    have hfin : e.toFun x = e.toFun 0 ∨ e.toFun x = e.toFun 1 ∨ e.toFun x = e.toFun (-1) := by
      have h0 := (e.toFun 0).isLt
      have h1 := (e.toFun 1).isLt
      have hm := (e.toFun (-1)).isLt
      have hx := (e.toFun x).isLt
      have hv01 : (e.toFun 0).val ≠ (e.toFun 1).val := fun h => hne_idx01 (Fin.ext h)
      have hv0m : (e.toFun 0).val ≠ (e.toFun (-1)).val := fun h => hne_idx0m (Fin.ext h)
      have hv1m : (e.toFun 1).val ≠ (e.toFun (-1)).val := fun h => hne_idx1m (Fin.ext h)
      by_cases c1 : (e.toFun x).val = (e.toFun 0).val
      · left; exact Fin.ext c1
      · by_cases c2 : (e.toFun x).val = (e.toFun 1).val
        · right; left; exact Fin.ext c2
        · right; right; exact Fin.ext (by omega)
    rcases hfin with h | h | h
    · left; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
    · right; left; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
    · right; right; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
  rcases hall3 ((1 : F) + 1) with h0 | h1 | hm
  · exfalso
    exact hne (eq_neg_of_add_eq_zero_left h0).symm
  · exfalso
    have h2 : (1 : F) + 1 = 1 + 0 := by rwa [add_zero]
    exact one_ne_zero (add_left_cancel h2)
  · exact hm

/-- Part 3: Concrete `SL_2(F)` dichotomy (odd `q ≥ 3` counterexample vs. even `q` positive). -/
private theorem part3_main :
    (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
       (_ : FinBij F q) (_ : 3 ≤ q) (_ : q % 2 = 1),
       ∃ θ : UnitsF F → Bool,
         θ uOne = false ∧
         (∀ u v, θ (uMul u v) = xor (θ u) (θ v)) ∧
         (∀ u, θ (uInv u) = θ u) ∧
         (∃ u, θ u = true) ∧
         ¬ ∃ χ : GroupChar (sl2Grp F) signAbGroup, ∀ u, χ.toFun (sl2Diag u) = θ u) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (q : Nat)
       (_ : FinBij F q) (_ : 2 ≤ q) (_ : q % 2 = 0)
       (A : Type) (ab : AbGroup A) (θ : UnitsF F → A),
       θ uOne = ab.one →
       (∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v)) →
       (∀ u, θ (uInv u) = θ u) →
       (∀ u, θ u = ab.one) ∧
       ∃ χ : GroupChar (sl2Grp F) ab, ∀ u, χ.toFun (sl2Diag u) = θ u) := by
  refine ⟨?_, ?_⟩
  · intro F _ _ q e hq3 hodd
    refine ⟨quadChar q, quadChar_one q, quadChar_mul e hq3 hodd,
      quadChar_inv e hq3 hodd, exists_quadChar_true e hq3 hodd, ?_⟩
    rintro ⟨χ, hext⟩
    by_cases hq4 : 4 ≤ q
    · rcases exists_sq_ne_one_of_ge4 e hq4 with ⟨a, ha⟩
      have ha_sub : a.1 * a.1 - 1 ≠ 0 := sub_ne_zero.mpr ha
      have hupper : ∀ x : F, χ.toFun (sl2Upper x) = false := by
        intro x
        have heq : sl2Upper x =
            sl2Mul (sl2Mul (sl2Diag a) (sl2Upper ((a.1 * a.1 - 1)⁻¹ * x)))
                   (sl2Mul (sl2Inv (sl2Diag a)) (sl2Inv (sl2Upper ((a.1 * a.1 - 1)⁻¹ * x)))) := by
          rw [sl2_upper_comm, ← mul_assoc, mul_inv_cancel₀ ha_sub, one_mul]
        rw [heq]
        exact sl2_comm_eq_one χ (sl2Diag a) (sl2Upper ((a.1 * a.1 - 1)⁻¹ * x))
      have hlower : ∀ x : F, χ.toFun (sl2Lower x) = false := by
        intro x
        rw [← sl2_weyl_conj_upper x, sl2_conj_eq χ sl2Weyl (sl2Upper (-x))]
        exact hupper (-x)
      rcases exists_quadChar_true e hq3 hodd with ⟨u, hu⟩
      have h0 : χ.toFun (sl2Diag u) = false := by
        rw [sl2_whitehead u]
        change χ.toFun ((sl2Grp F).mul
          ((sl2Grp F).mul (sl2Lower (u.1⁻¹ - 1)) (sl2Upper 1))
          ((sl2Grp F).mul (sl2Lower (u.1 - 1)) (sl2Upper (-u.1⁻¹)))) = false
        rw [χ.map_mul, χ.map_mul, χ.map_mul, hlower, hupper, hlower, hupper]
        rfl
      rw [hext u, hu] at h0
      exact Bool.noConfusion h0
    · have hq_eq3 : q = 3 := by omega
      subst hq_eq3
      have htwo : (1 : F) + 1 = -1 := one_add_one_eq_neg_one_of_card3 e
      have hne : (-1 : F) ≠ 1 := neg_one_ne_one_of_odd e rfl
      let neg1 : UnitsF F := ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
      let B : SL2 F := ⟨⟨1, 1, 1, -1⟩, by
        unfold det2
        simp only [one_mul, sub_eq_add_neg]
        rw [← neg_add, htwo, neg_neg]⟩
      have hcomm : sl2Mul (sl2Mul sl2Weyl B) (sl2Mul (sl2Inv sl2Weyl) (sl2Inv B)) =
          sl2Diag neg1 := by
        apply Subtype.ext
        simp only [sl2Mul, sl2Weyl, B, sl2Inv, sl2Diag, neg1, mat2Mul]
        congr 1
        · simp only [one_mul, neg_mul, mul_one, mul_neg, zero_add, neg_neg, neg_zero]
          rw [add_zero, neg_neg]; exact htwo
        · simp only [mul_one, mul_neg, zero_add, add_zero, neg_neg, neg_zero]
          exact neg_add_cancel (1 : F)
        · simp only [one_mul, neg_mul, mul_one, mul_neg, add_zero, neg_neg, neg_zero]
          rw [zero_add]; exact neg_add_cancel (1 : F)
        · simp only [one_mul, neg_mul, mul_one, mul_neg, add_zero, neg_neg, neg_zero,
            inv_neg, inv_one]
          rw [zero_add, neg_neg]; exact htwo
      have h0 : χ.toFun (sl2Diag neg1) = false := by
        rw [← hcomm]
        exact sl2_comm_eq_one χ sl2Weyl B
      have h1 : χ.toFun (sl2Diag neg1) = true := by
        rw [hext neg1]
        unfold quadChar
        change decide (((-1 : F) * 1) ≠ 1) = true
        rw [mul_one, decide_eq_true_eq]
        exact hne
      rw [h0] at h1
      exact Bool.noConfusion h1
  · intro F _ _ q e hq2 heven A ab θ h1 hmul hinv
    have hcop2 : Nat.Coprime 2 (q - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd 2 (q - 1) ∣ 2 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd 2 (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
      have hle : Nat.gcd 2 (q - 1) ≤ 2 := Nat.le_of_dvd (by omega) hd1
      have hpos : 0 < Nat.gcd 2 (q - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      by_cases h2 : Nat.gcd 2 (q - 1) = 2
      · exfalso
        rw [h2] at hd2
        rcases hd2 with ⟨k, hk⟩
        omega
      · omega
    have htriv : ∀ u : UnitsF F, θ u = ab.one := by
      intro u
      rcases uPowNat_surj_of_coprime e hq2 hcop2 u with ⟨v, hv⟩
      have hsq : uMul v v = u := by
        rw [← hv]
        change uMul v v = uMul v (uMul v uOne)
        rw [uMul_one]
      rw [← hsq, hmul v v]
      calc ab.mul (θ v) (θ v)
          = ab.mul (θ v) (θ (uInv v)) := by rw [hinv v]
        _ = θ (uMul v (uInv v)) := (hmul v (uInv v)).symm
        _ = θ uOne := by rw [uMul_inv]
        _ = ab.one := h1
    refine ⟨htriv, ⟨fun _ => ab.one, rfl, fun _ _ => (ab.one_mul ab.one).symm⟩, ?_⟩
    intro u
    exact (htriv u).symm

/-! ### Section 5: Part 4 (Concrete Positive Families `PGL_2(F)`, `GL_n(F)`, and `SL_n(F)`) -/

private theorem det2_mat2Mul {F : Type} [Field F] (x y : Mat2 F) :
    det2 (mat2Mul x y) = det2 x * det2 y := by
  unfold det2 mat2Mul
  have h1 : (x.a * y.a) * (x.c * y.b) = (x.a * y.b) * (x.c * y.a) := by
    simp only [mul_left_comm, mul_comm]
  have h2 : (x.b * y.c) * (x.d * y.d) = (x.b * y.d) * (x.d * y.c) := by
    simp only [mul_left_comm, mul_comm]
  have h3 : (x.a * y.a) * (x.d * y.d) = (x.a * x.d) * (y.a * y.d) := by
    simp only [mul_left_comm, mul_comm]
  have h4 : (x.b * y.c) * (x.c * y.b) = (x.b * x.c) * (y.b * y.c) := by
    simp only [mul_left_comm, mul_comm]
  have h5 : (x.a * y.b) * (x.d * y.c) = (x.a * x.d) * (y.b * y.c) := by
    simp only [mul_left_comm, mul_comm]
  have h6 : (x.b * y.d) * (x.c * y.a) = (x.b * x.c) * (y.a * y.d) := by
    simp only [mul_left_comm, mul_comm]
  simp only [add_mul, mul_add, sub_mul, mul_sub, h1, h2, h3, h4, h5, h6]
  generalize (x.a * y.b) * (x.c * y.a) = t1
  generalize (x.b * y.d) * (x.d * y.c) = t2
  generalize (x.a * x.d) * (y.a * y.d) = t3
  generalize (x.b * x.c) * (y.b * y.c) = t4
  generalize (x.a * x.d) * (y.b * y.c) = t5
  generalize (x.b * x.c) * (y.a * y.d) = t6
  rw [sub_eq_add_neg]
  calc (t1 + t4 + (t3 + t2)) + -((t1 + t6) + (t5 + t2))
      = (t1 + t4 + (t3 + t2)) + ((-t1 + -t6) + (-t5 + -t2)) := by rw [neg_add, neg_add, neg_add]
    _ = (t1 + -t1) + (t2 + -t2) + ((t3 + -t6) + (-t5 + t4)) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = (t3 + -t6) + (-t5 + t4) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
    _ = (t3 - t6) - (t5 - t4) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]

private def eBasis {F : Type} [Field F] {n : Nat} (i : Fin n) (u : UnitsF F) : TorusPt F n :=
  fun k => if k = i then u else uOne

private theorem swapCoord_eBasis {F : Type} [Field F] {n : Nat}
    (i j : Fin n) (u : UnitsF F) :
    swapCoord i j (eBasis i u) = eBasis j u := by
  funext k
  unfold swapCoord eBasis
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

private theorem torusPt_eq_prod_eBasis {F : Type} [Field F] :
    ∀ {n : Nat} (t : TorusPt F n),
      t = prodTorus (fun i : Fin n => eBasis i (t i))
  | 0, t => funext (fun i => Fin.elim0 i)
  | m + 1, t => by
    funext k
    simp only [prodTorus]
    have htail : (fun i : Fin m => t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        prodTorus (fun i : Fin m => eBasis i (t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) :=
      torusPt_eq_prod_eBasis (fun i : Fin m => t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hcoord : ∀ {r l : Nat} (f : Fin l → TorusPt F r) (idx : Fin r),
        (prodTorus f) idx = prodUnits (fun j => f j idx) := by
      intro r l
      induction l with
      | zero => intro _ _; rfl
      | succ s ihs =>
        intro f idx
        simp only [prodTorus, prodUnits, tMul]
        rw [ihs]
    change t k = uMul (eBasis ⟨0, Nat.zero_lt_succ m⟩ (t ⟨0, Nat.zero_lt_succ m⟩) k)
      ((prodTorus (fun i : Fin m =>
        eBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (t ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) k)
    rw [hcoord]
    cases hk : k.val with
    | zero =>
      have hk0 : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk
      subst hk0
      unfold eBasis
      rw [if_pos rfl]
      have hones : prodUnits (fun j : Fin m =>
          if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          then t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else uOne) = uOne := by
        calc prodUnits _
            = prodUnits (fun _ : Fin m => (uOne : UnitsF F)) := by
                apply prodUnits_congr
                intro j
                have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠
                    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                rw [if_neg hne]
          _ = uOne := prodUnits_one
      rw [hones, uMul_one]
    | succ k' =>
      have hk_ne0 : k ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
        intro h; have := congrArg Fin.val h; simp [hk] at this
      have hk'_lt : k' < m := by have := k.isLt; omega
      let kf : Fin m := ⟨k', hk'_lt⟩
      have hk_eq : k = ⟨kf.val + 1, Nat.succ_lt_succ kf.isLt⟩ := Fin.ext (by simp [kf, hk])
      have hfirst : eBasis ⟨0, Nat.zero_lt_succ m⟩ (t ⟨0, Nat.zero_lt_succ m⟩) k = uOne := by
        unfold eBasis; rw [if_neg hk_ne0]
      rw [hfirst, uOne_mul]
      have hrest := congrFun htail kf
      rw [hcoord] at hrest
      have hfun : (fun j : Fin m =>
          eBasis ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            (t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) k) =
          (fun j : Fin m =>
          eBasis j (t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) kf) := by
        funext j
        unfold eBasis
        by_cases hj : kf = j
        · subst hj; rw [if_pos hk_eq, if_pos rfl]
        · have hne : k ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp [kf, hk] at *; omega
          rw [if_neg hne, if_neg hj]
      rw [hfun, ← hrest, ← hk_eq]

private def elemSL {F : Type} [Field F] {n : Nat} (i j : Fin n) (u : UnitsF F) : TorusPt F n :=
  tMul (eBasis i u) (eBasis j (uInv u))

private theorem prodUnits_eBasis {F : Type} [Field F] {n : Nat} (i : Fin n) (u : UnitsF F) :
    prodUnits (eBasis i u) = u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [prodUnits]
    by_cases h0 : i = ⟨0, Nat.zero_lt_succ m⟩
    · subst h0
      have hfirst : eBasis ⟨0, Nat.zero_lt_succ m⟩ u ⟨0, Nat.zero_lt_succ m⟩ = u := by
        simp [eBasis]
      rw [hfirst]
      have hrest : prodUnits (fun k : Fin m =>
          eBasis ⟨0, Nat.zero_lt_succ m⟩ u ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = uOne := by
        calc prodUnits _
            = prodUnits (fun _ : Fin m => (uOne : UnitsF F)) := by
                apply prodUnits_congr; intro k
                unfold eBasis
                have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 1)) ≠
                    ⟨0, Nat.zero_lt_succ m⟩ := by
                  intro h; have := congrArg Fin.val h; simp at this
                rw [if_neg hne]
          _ = uOne := prodUnits_one
      rw [hrest, uMul_one]
    · have hpos : 0 < i.val := by
        cases hv : i.val with
        | zero => exfalso; exact h0 (Fin.ext hv)
        | succ _ => exact Nat.zero_lt_succ _
      have hfirst : eBasis i u ⟨0, Nat.zero_lt_succ m⟩ = uOne := by
        unfold eBasis; rw [if_neg (Ne.symm h0)]
      rw [hfirst, uOne_mul]
      let i' : Fin m := ⟨i.val - 1, by omega⟩
      have hi_eq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by simp [i']; omega)
      have hfun : (fun k : Fin m => eBasis i u ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
          eBasis i' u := by
        funext k
        unfold eBasis
        by_cases hk : k = i'
        · subst hk; rw [if_pos hi_eq.symm, if_pos rfl]
        · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 1)) ≠ i := by
            intro h; apply hk; apply Fin.ext; have := congrArg Fin.val h; simp [i'] at *; omega
          rw [if_neg hne, if_neg hk]
      rw [hfun, ih i']

private theorem prodUnits_elemSL {F : Type} [Field F] {n : Nat} (i j : Fin n) (u : UnitsF F) :
    prodUnits (elemSL i j u) = uOne := by
  change prodUnits (fun k => uMul (eBasis i u k) (eBasis j (uInv u) k)) = uOne
  rw [prodUnits_mul (eBasis i u) (eBasis j (uInv u)),
    prodUnits_eBasis, prodUnits_eBasis, uMul_inv]

/-- Part 4: Concrete positive families `PGL_2(F)`, `GL_n(F)`, and `SL_n(F)` (`n ≥ 3`). -/
private theorem part4_main :
    (∀ (F : Type) [Field F] (A : Type) (ab : AbGroup A) (θ : UnitsF F → A),
       θ uOne = ab.one →
       (∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v)) →
       (∀ u, θ (uInv u) = θ u) →
       ∃ χ : GroupChar (pgl2Grp F) ab, ∀ u, χ.toFun (pgl2Diag u) = θ u) ∧
    (∀ (F : Type) [Field F] (n : Nat) (_ : 1 ≤ n)
       (G : Type) (grp : GrpStruct G)
       (detG : G → UnitsF F)
       (_ : detG grp.one = uOne)
       (_ : ∀ x y, detG (grp.mul x y) = uMul (detG x) (detG y))
       (diagG : TorusPt F n → G)
       (_ : ∀ t, detG (diagG t) = prodUnits t)
       (A : Type) (ab : AbGroup A) (θ : TorusChar F n ab),
       (∀ (i j : Fin n) (t : TorusPt F n), θ.toFun (swapCoord i j t) = θ.toFun t) →
       ∃ χ : GroupChar grp ab, ∀ t, χ.toFun (diagG t) = θ.toFun t) ∧
    (∀ (F : Type) [Field F] (n : Nat) (_ : 3 ≤ n)
       (A : Type) (ab : AbGroup A)
       (θ : { t : TorusPt F n // prodUnits t = uOne } → A),
       (∀ s t h1 h2 h3, θ ⟨tMul s t, h3⟩ = ab.mul (θ ⟨s, h1⟩) (θ ⟨t, h2⟩)) →
       (∀ (i j : Fin n) (t : TorusPt F n) (ht : prodUnits t = uOne)
          (hswap : prodUnits (swapCoord i j t) = uOne),
          θ ⟨swapCoord i j t, hswap⟩ = θ ⟨t, ht⟩) →
       ∀ t : { t : TorusPt F n // prodUnits t = uOne }, θ t = ab.one) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 4A: PGL_2(F)
    intro F _ A ab θ h1 hmul hinv
    have hsq : ∀ c : UnitsF F, θ (uMul c c) = ab.one := by
      intro c
      calc θ (uMul c c)
          = ab.mul (θ c) (θ c) := hmul c c
        _ = ab.mul (θ c) (θ (uInv c)) := by rw [hinv c]
        _ = θ (uMul c (uInv c)) := (hmul c (uInv c)).symm
        _ = θ uOne := by rw [uMul_inv]
        _ = ab.one := h1
    let f : PGL2 F → A := Quotient.lift (fun x : GL2 F => θ ⟨det2 x.1, x.2⟩) (by
      intro x y ⟨c, ha, hb, hc, hd⟩
      have hdy : (⟨det2 y.1, y.2⟩ : UnitsF F) = uMul (uMul c c) ⟨det2 x.1, x.2⟩ := by
        apply Subtype.ext
        change det2 y.1 = c.1 * c.1 * det2 x.1
        unfold det2; rw [ha, hb, hc, hd, mul_sub]
        congr 1 <;> simp only [mul_left_comm, mul_comm]
      rw [hdy, hmul (uMul c c) ⟨det2 x.1, x.2⟩, hsq c, ab.one_mul])
    refine ⟨⟨f, ?_, ?_⟩, ?_⟩
    · change θ ⟨det2 gl2One.1, gl2One.2⟩ = ab.one
      have hdet1 : (⟨det2 gl2One.1, gl2One.2⟩ : UnitsF F) = uOne := by
        apply Subtype.ext; unfold det2 gl2One mat2One; simp [uOne]
      rw [hdet1, h1]
    · intro x y
      refine Quotient.inductionOn₂ x y (fun a b => ?_)
      change θ ⟨det2 (gl2Mul a b).1, (gl2Mul a b).2⟩ =
        ab.mul (θ ⟨det2 a.1, a.2⟩) (θ ⟨det2 b.1, b.2⟩)
      have hdet : (⟨det2 (gl2Mul a b).1, (gl2Mul a b).2⟩ : UnitsF F) =
          uMul ⟨det2 a.1, a.2⟩ ⟨det2 b.1, b.2⟩ := Subtype.ext (det2_mat2Mul a.1 b.1)
      rw [hdet, hmul ⟨det2 a.1, a.2⟩ ⟨det2 b.1, b.2⟩]
    · intro u
      change θ ⟨det2 (gl2Diag1 u).1, (gl2Diag1 u).2⟩ = θ u
      have hdet : (⟨det2 (gl2Diag1 u).1, (gl2Diag1 u).2⟩ : UnitsF F) = u := by
        apply Subtype.ext; unfold det2 gl2Diag1; simp
      rw [hdet]
  · -- Part 4B: GL_n(F)
    intro F _ n hn G grp detG hdet1 hdetMul diagG hdiagDet A ab θ hswap
    let z0 : Fin n := ⟨0, by omega⟩
    let φ : UnitsF F → A := fun u => θ.toFun (eBasis z0 u)
    have hφ_one : φ uOne = ab.one := by
      dsimp only [φ]
      have h : eBasis z0 (uOne : UnitsF F) = tOne := by
        funext k; unfold eBasis tOne; by_cases hk : k = z0 <;> simp [hk]
      rw [h, θ.map_one]
    have hφ_mul : ∀ u v : UnitsF F, φ (uMul u v) = ab.mul (φ u) (φ v) := by
      intro u v
      dsimp only [φ]
      have h : eBasis z0 (uMul u v) = tMul (eBasis z0 u) (eBasis z0 v) := by
        funext k; unfold eBasis tMul
        by_cases hk : k = z0
        · simp [hk]
        · simp [hk, uOne_mul]
      rw [h, θ.map_mul]
    have hbasis : ∀ (i : Fin n) (u : UnitsF F), θ.toFun (eBasis i u) = φ u := by
      intro i u
      dsimp only [φ]
      rw [← swapCoord_eBasis i z0 u, hswap i z0]
    have hfactor : ∀ t : TorusPt F n, θ.toFun t = φ (prodUnits t) := by
      intro t
      conv_lhs => rw [torusPt_eq_prod_eBasis t]
      have hgen : ∀ {m : Nat} (f : Fin m → TorusPt F n) (g : Fin m → UnitsF F),
          (∀ j, θ.toFun (f j) = φ (g j)) → θ.toFun (prodTorus f) = φ (prodUnits g) := by
        intro m
        induction m with
        | zero => intro _ _ _; change θ.toFun tOne = φ uOne; rw [θ.map_one, hφ_one]
        | succ k ih =>
          intro f g hfg
          simp only [prodTorus, prodUnits]
          rw [θ.map_mul, hfg ⟨0, Nat.zero_lt_succ k⟩, ih _ _ (fun j => hfg _), hφ_mul]
      exact hgen (fun i => eBasis i (t i)) t (fun i => hbasis i (t i))
    refine ⟨⟨fun g => φ (detG g), by rw [hdet1, hφ_one],
      fun x y => by rw [hdetMul, hφ_mul]⟩, ?_⟩
    intro t
    dsimp only
    rw [hdiagDet t, hfactor t]
  · -- Part 4C: SL_n(F), n ≥ 3
    intro F _ n hn A ab θ hmul hswap t
    have h1_one : prodUnits (tOne : TorusPt F n) = uOne := prodUnits_one
    have hθ_one : θ ⟨tOne, h1_one⟩ = ab.one := by
      have h := hmul tOne tOne h1_one h1_one (by rw [tOne_mul]; exact h1_one)
      have heq : (⟨tMul tOne tOne, by rw [tOne_mul]; exact h1_one⟩ :
          { x : TorusPt F n // prodUnits x = uOne }) = ⟨tOne, h1_one⟩ :=
        Subtype.ext (tOne_mul tOne)
      rw [heq] at h
      have h2 : ab.mul (θ ⟨tOne, h1_one⟩) ab.one = ab.mul (θ ⟨tOne, h1_one⟩) (θ ⟨tOne, h1_one⟩) := by
        rw [ab_mul_one]; exact h
      exact (ab_mul_left_cancel ab h2).symm
    have hθ_inv : ∀ (s : TorusPt F n) (hs : prodUnits s = uOne)
        (hsi : prodUnits (tInv s) = uOne),
        θ ⟨tInv s, hsi⟩ = ab.inv (θ ⟨s, hs⟩) := by
      intro s hs hsi
      apply ab_mul_left_cancel ab (a := θ ⟨s, hs⟩)
      rw [← hmul s (tInv s) hs hsi (by rw [tMul_inv]; exact h1_one)]
      have heq : (⟨tMul s (tInv s), by rw [tMul_inv]; exact h1_one⟩ :
          { x : TorusPt F n // prodUnits x = uOne }) = ⟨tOne, h1_one⟩ :=
        Subtype.ext (tMul_inv s)
      rw [heq, hθ_one, ab.mul_inv]
    have hθ_elem : ∀ (i j : Fin n) (u : UnitsF F),
        θ ⟨elemSL i j u, prodUnits_elemSL i j u⟩ = ab.one := by
      intro i j u
      by_cases hij : i = j
      · subst hij
        have heq : (⟨elemSL i i u, prodUnits_elemSL i i u⟩ :
            { x : TorusPt F n // prodUnits x = uOne }) = ⟨tOne, h1_one⟩ := by
          apply Subtype.ext
          funext k
          unfold elemSL eBasis tMul tOne
          by_cases hk : k = i
          · simp [hk, uMul_inv]
          · simp [hk, uOne_mul]
        rw [heq, hθ_one]
      · -- Since n ≥ 3, pick a third index k ∉ {i, j}
        have hexk : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
          let f0 : Fin n := ⟨0, by omega⟩
          let f1 : Fin n := ⟨1, by omega⟩
          let f2 : Fin n := ⟨2, by omega⟩
          by_cases h0 : f0 ≠ i ∧ f0 ≠ j
          · exact ⟨f0, h0⟩
          · by_cases h1 : f1 ≠ i ∧ f1 ≠ j
            · exact ⟨f1, h1⟩
            · refine ⟨f2, ?_, ?_⟩
              · intro h; subst h
                have h0' : f0 = j := by
                  by_contra hne; exact h0 ⟨by intro heq; have := congrArg Fin.val heq; simp [f0, f2] at this, hne⟩
                have h1' : f1 = j := by
                  by_contra hne; exact h1 ⟨by intro heq; have := congrArg Fin.val heq; simp [f1, f2] at this, hne⟩
                have := congrArg Fin.val (h0'.trans h1'.symm); simp [f0, f1] at this
              · intro h; subst h
                have h0' : f0 = i := by
                  by_contra hne; exact h0 ⟨hne, by intro heq; have := congrArg Fin.val heq; simp [f0, f2] at this⟩
                have h1' : f1 = i := by
                  by_contra hne; exact h1 ⟨hne, by intro heq; have := congrArg Fin.val heq; simp [f1, f2] at this⟩
                have := congrArg Fin.val (h0'.trans h1'.symm); simp [f0, f1] at this
        rcases hexk with ⟨k, hki, hkj⟩
        let x : TorusPt F n := elemSL i k u
        have hx : prodUnits x = uOne := prodUnits_elemSL i k u
        have hsw_eq : swapCoord i j x = elemSL j k u := by
          funext m
          dsimp only [swapCoord, x, elemSL, eBasis, tMul]
          by_cases hmi : m = i
          · subst hmi
            simp [hij, Ne.symm hij, Ne.symm hkj, Ne.symm hki]
          · by_cases hmj : m = j
            · subst hmj
              simp [hmi, Ne.symm hki, Ne.symm hkj]
            · simp [hmi, hmj]
        have hsw_det : prodUnits (swapCoord i j x) = uOne := by
          rw [hsw_eq]; exact prodUnits_elemSL j k u
        have hdiff : elemSL i j u = tMul x (tInv (swapCoord i j x)) := by
          rw [hsw_eq]
          funext m
          dsimp only [x, elemSL, eBasis, tMul, tInv]
          by_cases hmi : m = i
          · subst hmi
            simp [hij, Ne.symm hki, uMul_one, uInv_one]
          · by_cases hmj : m = j
            · subst hmj
              simp [hmi, Ne.symm hkj, uMul_one, uOne_mul]
            · by_cases hmk : m = k
              · subst hmk
                simp [hmi, hmj, uOne_mul, uInv_inv, uInv_mul]
              · simp [hmi, hmj, hmk, uOne_mul, uInv_one]
        have hinv_det : prodUnits (tInv (swapCoord i j x)) = uOne := by
          have h1 := prodUnits_mul (swapCoord i j x) (tInv (swapCoord i j x))
          have h2 : prodUnits (tMul (swapCoord i j x) (tInv (swapCoord i j x))) = uOne := by
            rw [tMul_inv]; exact h1_one
          change prodUnits (tMul (swapCoord i j x) (tInv (swapCoord i j x))) = _ at h1
          rw [h2, hsw_det, uOne_mul] at h1
          exact h1.symm
        have heq : (⟨elemSL i j u, prodUnits_elemSL i j u⟩ :
            { s : TorusPt F n // prodUnits s = uOne }) =
            ⟨tMul x (tInv (swapCoord i j x)), by rw [← hdiff]; exact prodUnits_elemSL i j u⟩ :=
          Subtype.ext hdiff
        rw [heq, hmul x (tInv (swapCoord i j x)) hx hinv_det,
          hθ_inv (swapCoord i j x) hsw_det hinv_det, hswap i j x hx hsw_det, ab.mul_inv]
    -- Express t as a product of elemSL i z0 (t i)
    rcases t with ⟨tv, htv⟩
    let z0 : Fin n := ⟨0, by omega⟩
    have hprod_eq : tv = prodTorus (fun i : Fin n => elemSL i z0 (tv i)) := by
      have hsep : prodTorus (fun i : Fin n => elemSL i z0 (tv i)) =
          tMul (prodTorus (fun i : Fin n => eBasis i (tv i)))
               (prodTorus (fun i : Fin n => eBasis z0 (uInv (tv i)))) := by
        have hdist : ∀ {m : Nat} (f g : Fin m → TorusPt F n),
            prodTorus (fun i => tMul (f i) (g i)) = tMul (prodTorus f) (prodTorus g) := by
          intro m
          induction m with
          | zero => intro _ _; exact (tOne_mul tOne).symm
          | succ k ih =>
            intro f g
            simp only [prodTorus]
            rw [ih]
            funext idx
            simp only [tMul]
            let a := f ⟨0, Nat.zero_lt_succ k⟩ idx
            let b := g ⟨0, Nat.zero_lt_succ k⟩ idx
            let c := (prodTorus (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) idx
            let d := (prodTorus (fun i : Fin k => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) idx
            calc uMul (uMul a b) (uMul c d)
                = uMul a (uMul b (uMul c d)) := uMul_assoc a b (uMul c d)
              _ = uMul a (uMul (uMul b c) d) := by rw [← uMul_assoc b c d]
              _ = uMul a (uMul (uMul c b) d) := by rw [uMul_comm b c]
              _ = uMul a (uMul c (uMul b d)) := by rw [uMul_assoc c b d]
              _ = uMul (uMul a c) (uMul b d) := (uMul_assoc a c (uMul b d)).symm
        exact hdist _ _
      have hinv_prod : prodTorus (fun i : Fin n => eBasis z0 (uInv (tv i))) = tOne := by
        have hconst_e : ∀ {m : Nat} (g : Fin m → UnitsF F),
            prodTorus (fun i : Fin m => eBasis z0 (g i)) = eBasis z0 (prodUnits g) := by
          intro m
          induction m with
          | zero =>
            intro _; funext k; unfold prodTorus prodUnits eBasis tOne
            by_cases hk : k = z0 <;> simp [hk]
          | succ k ih =>
            intro g
            simp only [prodTorus, prodUnits]
            rw [ih]
            funext idx
            unfold eBasis tMul
            by_cases h : idx = z0
            · simp [h]
            · simp [h, uOne_mul]
        rw [hconst_e]
        have hpu_inv : prodUnits (fun i => uInv (tv i)) = uInv (prodUnits tv) := by
          have h1 := prodUnits_mul tv (fun i => uInv (tv i))
          have h2 : prodUnits (fun i => uMul (tv i) (uInv (tv i))) = uOne := by
            calc prodUnits _ = prodUnits (fun _ => (uOne : UnitsF F)) :=
                  prodUnits_congr (fun i => uMul_inv (tv i))
              _ = uOne := prodUnits_one
          rw [h2] at h1
          apply uMul_left_cancel (a := prodUnits tv)
          rw [← h1, uMul_inv]
        rw [hpu_inv, htv, uInv_one]
        funext k; unfold eBasis tOne; by_cases hk : k = z0 <;> simp [hk]
      rw [hsep, ← torusPt_eq_prod_eBasis tv, hinv_prod, tMul_one]
    have hprod_triv : ∀ {m : Nat} (f : Fin m → TorusPt F n)
        (hf : ∀ i, prodUnits (f i) = uOne)
        (hθf : ∀ i, θ ⟨f i, hf i⟩ = ab.one)
        (hp : prodUnits (prodTorus f) = uOne),
        θ ⟨prodTorus f, hp⟩ = ab.one := by
      intro m
      induction m with
      | zero =>
        intro _ _ _ hp
        have heq : (⟨prodTorus (fun i : Fin 0 => _), hp⟩ :
            { s : TorusPt F n // prodUnits s = uOne }) = ⟨tOne, h1_one⟩ := Subtype.ext rfl
        rw [heq, hθ_one]
      | succ k ih =>
        intro f hf hθf hp
        have htail_det : prodUnits (prodTorus (fun i : Fin k =>
            f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = uOne := by
          have hmul_p := prodUnits_mul (f ⟨0, Nat.zero_lt_succ k⟩)
            (prodTorus (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
          change prodUnits (tMul _ _) = _ at hmul_p
          have hp' : prodUnits (tMul (f ⟨0, Nat.zero_lt_succ k⟩)
              (prodTorus (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) = uOne := hp
          rw [hp', hf ⟨0, Nat.zero_lt_succ k⟩, uOne_mul] at hmul_p
          exact hmul_p.symm
        have heq : (⟨prodTorus f, hp⟩ : { s : TorusPt F n // prodUnits s = uOne }) =
            ⟨tMul (f ⟨0, Nat.zero_lt_succ k⟩)
              (prodTorus (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)), hp⟩ :=
          Subtype.ext rfl
        rw [heq, hmul _ _ (hf ⟨0, Nat.zero_lt_succ k⟩) htail_det hp,
          hθf ⟨0, Nat.zero_lt_succ k⟩, ab.one_mul]
        exact ih _ (fun i => hf _) (fun i => hθf _) htail_det
    have heq_t : (⟨tv, htv⟩ : { s : TorusPt F n // prodUnits s = uOne }) =
        ⟨prodTorus (fun i : Fin n => elemSL i z0 (tv i)), by rw [← hprod_eq]; exact htv⟩ :=
      Subtype.ext hprod_eq
    rw [heq_t]
    exact hprod_triv (fun i => elemSL i z0 (tv i))
      (fun i => prodUnits_elemSL i z0 (tv i))
      (fun i => hθ_elem i z0 (tv i))
      (by rw [← hprod_eq]; exact htv)

end OMA.P_mo_424378

theorem OMA.solution : type_of% @OMA.S_mo_424378.main :=
  ⟨OMA.P_mo_424378.part1_main,
   OMA.P_mo_424378.part2_main,
   OMA.P_mo_424378.part3_main,
   OMA.P_mo_424378.part4_main⟩
