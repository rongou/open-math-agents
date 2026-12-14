import OMAStatements.S_mo_244082
import Mathlib

-- Problem: mo-244082
-- Upstream: https://mathoverflow.net/questions/244082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_244082

open OMA.S_mo_244082
open Polynomial

noncomputable instance kField (K : Char7Field) : Field K.E := by
  classical
  letI : Add K.E := ⟨K.add⟩
  letI : Mul K.E := ⟨K.mul⟩
  letI : Neg K.E := ⟨K.neg⟩
  letI : Zero K.E := ⟨K.zero⟩
  letI : One K.E := ⟨K.one⟩
  letI : Inv K.E := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  apply Field.ofMinimalAxioms K.E K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul
  · intro a ha
    change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    change a ≠ K.zero at ha
    rw [if_neg ha]
    exact K.mul_inv_cancel a ha
  · change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero
    simp
  · exact K.mul_add
  · exact ⟨K.one, K.zero, K.one_ne_zero⟩

theorem kz (K : Char7Field) : K.zero = (0 : K.E) := rfl
theorem ko (K : Char7Field) : K.one = (1 : K.E) := rfl
theorem ka (K : Char7Field) (a b : K.E) : K.add a b = a + b := rfl
theorem km (K : Char7Field) (a b : K.E) : K.mul a b = a * b := rfl
theorem kn (K : Char7Field) (a : K.E) : K.neg a = -a := rfl
theorem ki (K : Char7Field) (a : K.E) (ha : a ≠ 0) : K.inv a = a⁻¹ := by
  classical
  change K.inv a = if a = K.zero then K.zero else K.inv a
  change a ≠ K.zero at ha
  rw [if_neg ha]

theorem kpow (K : Char7Field) (a : K.E) (n : Nat) : powK K a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powK, km, ih, pow_succ]

theorem knat (K : Char7Field) (n : Nat) : ofNatK K n = (n : K.E) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ofNatK, ka, ko, ih, Nat.cast_succ]


noncomputable def listPoly (K : Char7Field) : List K.E → Polynomial K.E
  | [] => 0
  | a :: p => C a + X * listPoly K p

theorem listPoly_coeff (K : Char7Field) (p : List K.E) (n : Nat) :
    (listPoly K p).coeff n = polyCoeff K p n := by
  induction p generalizing n with
  | nil => simp [listPoly, polyCoeff, kz]
  | cons a p ih =>
    cases n with
    | zero => simp [listPoly, polyCoeff]
    | succ n =>
      simp [listPoly, polyCoeff, coeff_X_mul, ih]

theorem listPoly_add (K : Char7Field) (p q : List K.E) :
    listPoly K (polyAdd K p q) = listPoly K p + listPoly K q := by
  induction p generalizing q with
  | nil => simp [polyAdd, listPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, listPoly]
    | cons b q =>
      simp only [polyAdd, listPoly, ka, map_add, ih]
      ring

theorem listPoly_scale (K : Char7Field) (c : K.E) (p : List K.E) :
    listPoly K (polyScale K c p) = C c * listPoly K p := by
  induction p with
  | nil => simp [polyScale, listPoly]
  | cons a p ih =>
    simp only [polyScale, listPoly, km, map_mul, ih]
    ring

theorem listPoly_mul (K : Char7Field) (p q : List K.E) :
    listPoly K (polyMul K p q) = listPoly K p * listPoly K q := by
  induction p with
  | nil => simp [polyMul, listPoly]
  | cons a p ih =>
    simp only [polyMul, listPoly_add, listPoly_scale, listPoly, kz, map_zero, zero_add, ih]
    ring

theorem listPoly_pow (K : Char7Field) (p : List K.E) (n : Nat) :
    listPoly K (polyPow K p n) = listPoly K p ^ n := by
  induction n with
  | zero => simp [polyPow, listPoly, ko]
  | succ n ih => rw [polyPow, listPoly_mul, ih, pow_succ]

theorem listPoly_x7 (K : Char7Field) :
    listPoly K (x7SubXPoly K) = (X : Polynomial K.E)^7 - X := by
  simp only [x7SubXPoly, listPoly, kz, ko, kn, map_zero, map_neg, map_one, zero_add, mul_zero, add_zero]
  ring

theorem trailing_pow (K : Char7Field) (p : Polynomial K.E) (hp : p ≠ 0) (n : Nat) :
    (p ^ n).natTrailingDegree = n * p.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, natTrailingDegree_mul (pow_ne_zero n hp) hp, ih, Nat.succ_mul]

theorem poly_neq (K : Char7Field) (r q : List K.E)
    (hq : ∃ i, polyCoeff K q i ≠ K.zero) :
    polyMul K (polyPow K r 7) (polyPow K (x7SubXPoly K) 3) ≠ polyPow K q 7 := by
  intro h
  have hh := congrArg (listPoly K) h
  rw [listPoly_mul, listPoly_pow, listPoly_pow, listPoly_pow, listPoly_x7] at hh
  have hq' : listPoly K q ≠ 0 := by
    obtain ⟨i, hi⟩ := hq
    intro hzero
    apply hi
    rw [← listPoly_coeff, hzero, coeff_zero, kz]
  have hr : listPoly K r ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by decide : 7 ≠ 0), zero_mul] at hh
    exact (pow_ne_zero 7 hq') hh.symm
  let p : Polynomial K.E := X^7 - X
  have hc1 : p.coeff 1 = -1 := by
    simp [p, coeff_sub, coeff_X_pow, coeff_X]
  have hc0 : p.coeff 0 = 0 := by simp [p, coeff_sub, coeff_X_pow, coeff_X]
  have hp : p ≠ 0 := by
    intro hzero
    rw [hzero, coeff_zero] at hc1
    exact neg_ne_zero.mpr one_ne_zero hc1.symm
  have hpd : p.natTrailingDegree = 1 := by
    apply le_antisymm
    · apply natTrailingDegree_le_of_ne_zero
      rw [hc1]
      exact neg_ne_zero.mpr one_ne_zero
    · apply le_natTrailingDegree hp
      intro m hm
      have : m = 0 := by omega
      simpa [this] using hc0
  change listPoly K r ^ 7 * p ^ 3 = listPoly K q ^ 7 at hh
  have hd := congrArg natTrailingDegree hh
  rw [natTrailingDegree_mul (pow_ne_zero 7 hr) (pow_ne_zero 3 hp),
    trailing_pow K _ hr, trailing_pow K _ hp, trailing_pow K _ hq', hpd] at hd
  omega


theorem glue (K : Char7Field) (x y : K.E)
    (h : K.mul y y = K.add (powK K x 7) (K.neg x))
    (hx : x ≠ K.zero) (hy : y ≠ K.zero) :
    let s := K.mul (powK K x 3) (K.inv y)
    let t := K.inv x
    inftyCurveEq K s t = K.zero ∧
      K.add y (K.neg (f1Infty K s t)) = powK K (K.mul y (K.inv (powK K x 3))) 7 := by
  simp only [kz, km, ka, kn, kpow] at *
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
  simp only [ki K x hx, ki K y hy, ki K (x ^ 3) hx3,
    inftyCurveEq, f1Infty, ko, km, ka, kn, kpow, knat, Nat.cast_ofNat]
  have hrel : 1 - (x⁻¹)^6 = y^2 * (x⁻¹)^7 := by
    field_simp
    linear_combination -h
  have hs : (x ^ 3 * y⁻¹)^2 * (y^2 * (x⁻¹)^7) = x⁻¹ := by
    field_simp
  have hs2 : x ^ 3 * y⁻¹ * (x⁻¹)^2 * (y^2 * (x⁻¹)^7) = y * (x⁻¹)^6 := by
    field_simp
  have hp : (y * (x ^ 3)⁻¹)^7 = y * (y^2 * (x⁻¹)^7)^3 := by
    field_simp
  constructor
  · rw [← sub_eq_add_neg, ← sub_eq_add_neg, hrel, hs, sub_self]
  · rw [← sub_eq_add_neg, ← sub_eq_add_neg, hrel, hp]
    have haux : x ^ 3 * y⁻¹ * (x⁻¹)^2 *
        (y^2 * (x⁻¹)^7 * (3 + (-(3 * (x⁻¹)^6) + (x⁻¹)^12))) =
        y * (x⁻¹)^6 * (3 + (-(3 * (x⁻¹)^6) + (x⁻¹)^12)) := by
      rw [← mul_assoc, hs2]
    rw [haux, ← hrel]
    ring

theorem singular (K : Char7Field) (P : CurvePoint K) :
    IsSingularOnY K P ↔ P = .infty := by
  cases P with
  | affine x y h =>
    simp [IsSingularOnY, IsRank2, kz, ko, ka, km, kn]
  | infty =>
    simp [IsSingularOnY, IsRank2, dg_ds, dg_dt, df1_ds, df1_dt,
      kz, ko, ka, km, kn, kpow]

theorem sum_ones (n : Nat) (f : Fin n → Nat) (hf : ∀ i, f i = 1) :
    sumNat n f = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat, ih _ (fun i => hf i.castSucc), hf]

theorem field_exists : Nonempty Char7Field := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨{
    E := ZMod 7
    zero := 0
    one := 1
    add := (· + ·)
    neg := Neg.neg
    mul := (· * ·)
    inv := Inv.inv
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_left_neg := neg_add_cancel
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    mul_add := mul_add
    mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
    one_ne_zero := one_ne_zero
    char_seven := by decide }⟩

end OMA.Aux_mo_244082

open OMA.S_mo_244082 OMA.Aux_mo_244082 in
theorem OMA.solution : type_of% @OMA.S_mo_244082.main := by
  refine ⟨?_, ?_, field_exists⟩
  · intro g n mult hm hs
    constructor
    · intro hg
      by_contra hn
      have hn' : n = 0 := by omega
      subst n
      simp only [sumNat] at hs
      omega
    · intro h
      rw [sum_ones n mult h] at hs
      exact hs
  · intro K
    refine ⟨?_, glue K, poly_neq K, singular K⟩
    simp [dg_dt, kz, ko, ka, km, kpow]
