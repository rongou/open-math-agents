import OMAStatements.S_mo_393300

open OMA.S_mo_393300 Matrix
open scoped MatrixGroups

namespace MO393300

/-- an element of the prime field of a given order dividing `ℓ - 1` -/
lemma exists_elem_order (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hn : n ∣ ℓ - 1) :
    ∃ a : ZMod ℓ, orderOf a = n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  have hcard : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]
  rw [hcard] at hg
  obtain ⟨m, hm⟩ := hn
  have hℓ : 0 < ℓ - 1 := by
    rcases Nat.eq_zero_or_pos (ℓ - 1) with h | h
    · have := (Fact.out : ℓ.Prime).two_le
      omega
    · exact h
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hm; omega
    · exact h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; omega
    · exact h
  refine ⟨((g ^ m : (ZMod ℓ)ˣ) : ZMod ℓ), ?_⟩
  rw [orderOf_units, orderOf_pow' _ hm0.ne', hg, hm, Nat.gcd_eq_right (dvd_mul_left m n),
    Nat.mul_div_cancel _ hm0]

variable {F : Type} [Field F]

/-- powers of the upper triangular generator -/
lemma upper_pow (a : F) (X : GL (Fin 2) F)
    (hX : (X : Matrix (Fin 2) (Fin 2) F) = !![a, 1; 0, a⁻¹]) (k : ℕ) :
    ∃ s : F, ((X ^ k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![a ^ k, s; 0, (a⁻¹) ^ k] ∧
      (a - a⁻¹) * s = a ^ k - (a⁻¹) ^ k := by
  induction k with
  | zero => exact ⟨0, by simp [Matrix.one_fin_two], by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hs2⟩ := ih
    refine ⟨a ^ k + s * a⁻¹, ?_, ?_⟩
    · rw [pow_succ, Units.val_mul, hs, hX]
      simp [pow_succ]
    · have : (a - a⁻¹) * (a ^ k + s * a⁻¹) = (a - a⁻¹) * a ^ k + a⁻¹ * ((a - a⁻¹) * s) := by ring
      rw [this, hs2]
      ring

/-- powers of the lower triangular generator -/
lemma lower_pow (b c : F) (Y : GL (Fin 2) F)
    (hY : (Y : Matrix (Fin 2) (Fin 2) F) = !![b, 0; c, b⁻¹]) (k : ℕ) :
    ∃ s : F, ((Y ^ k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![b ^ k, 0; s, (b⁻¹) ^ k] ∧
      (b - b⁻¹) * s = c * (b ^ k - (b⁻¹) ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [Matrix.one_fin_two], by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hs2⟩ := ih
    refine ⟨s * b + (b⁻¹) ^ k * c, ?_, ?_⟩
    · rw [pow_succ, Units.val_mul, hs, hY]
      simp [pow_succ]
    · have : (b - b⁻¹) * (s * b + (b⁻¹) ^ k * c) =
          b * ((b - b⁻¹) * s) + (b⁻¹) ^ k * c * (b - b⁻¹) := by ring
      rw [this, hs2]
      ring

lemma center_entries (M : GL (Fin 2) F) (h : M ∈ Subgroup.center (GL (Fin 2) F)) :
    (M : Matrix (Fin 2) (Fin 2) F) 0 0 = (M : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
    (M : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  obtain ⟨r, hr⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h
  rw [← hr]
  simp [Matrix.scalar_apply]

lemma ne_zero_of_order (a : F) (n : ℕ) (hn : 0 < n) (ha : orderOf a = n) : a ≠ 0 := by
  intro h0
  have := pow_orderOf_eq_one a
  rw [ha, h0, zero_pow hn.ne'] at this
  exact zero_ne_one this

lemma sub_inv_ne_zero (a : F) (p : ℕ) (hp : 3 ≤ p) (ha : orderOf a = 2 * p) : a - a⁻¹ ≠ 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_order a (2 * p) (by omega) ha
  intro h
  have h1 : a = a⁻¹ := sub_eq_zero.mp h
  have h2 : a ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel₀ ha0
  have := Nat.le_of_dvd (by norm_num) (ha ▸ orderOf_dvd_of_pow_eq_one h2)
  omega

lemma pow_eq_inv_pow (a : F) (p : ℕ) (ha : orderOf a = 2 * p) (ha0 : a ≠ 0) :
    a ^ p = (a⁻¹) ^ p := by
  have h1 : a ^ p * a ^ p = 1 := by
    rw [← pow_add, ← two_mul, ← ha]
    exact pow_orderOf_eq_one a
  have h2 : a ^ p * (a⁻¹) ^ p = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha0, one_pow]
  have hne : a ^ p ≠ 0 := pow_ne_zero _ ha0
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma pow_eq_inv_pow_imp (a : F) (m n : ℕ) (hn : 0 < m) (ha : orderOf a = 2 * n) (ha0 : a ≠ 0)
    (h : a ^ m = (a ^ m)⁻¹) : n ≤ m := by
  have h2 : a ^ (2 * m) = 1 := by
    rw [two_mul, pow_add]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (pow_ne_zero _ ha0)
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2)
    (by rw [← ha]; exact orderOf_dvd_of_pow_eq_one h2 : 2 * n ∣ 2 * m))
  exact this

lemma upper_order (a : F) (p : ℕ) (hp : 3 ≤ p) (ha : orderOf a = 2 * p) (X : GL (Fin 2) F)
    (hX : (X : Matrix (Fin 2) (Fin 2) F) = !![a, 1; 0, a⁻¹]) :
    orderOf (Matrix.ProjGenLinGroup.mk X) = p := by
  have ha0 : a ≠ 0 := ne_zero_of_order a (2 * p) (by omega) ha
  have hne := sub_inv_ne_zero a p hp ha
  rw [orderOf_eq_iff (by omega)]
  constructor
  · rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    obtain ⟨s, hs, hs2⟩ := upper_pow a X hX p
    rw [← pow_eq_inv_pow a p ha ha0, sub_self] at hs2
    have hs0 : s = 0 := by
      rcases mul_eq_zero.mp hs2 with h | h
      · exact absurd h hne
      · exact h
    refine ⟨a ^ p, ?_⟩
    rw [hs, hs0, ← pow_eq_inv_pow a p ha ha0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · intro m hm hm0
    rw [← map_pow, Ne, Matrix.ProjGenLinGroup.mk_eq_one]
    intro hc
    obtain ⟨s, hs, _⟩ := upper_pow a X hX m
    have := (center_entries _ hc).1
    rw [hs] at this
    simp at this
    have := pow_eq_inv_pow_imp a m p hm0 ha ha0 this
    omega

lemma lower_order (b c : F) (q : ℕ) (hq : 3 ≤ q) (hb : orderOf b = 2 * q) (Y : GL (Fin 2) F)
    (hY : (Y : Matrix (Fin 2) (Fin 2) F) = !![b, 0; c, b⁻¹]) :
    orderOf (Matrix.ProjGenLinGroup.mk Y) = q := by
  have hb0 : b ≠ 0 := ne_zero_of_order b (2 * q) (by omega) hb
  have hne := sub_inv_ne_zero b q hq hb
  rw [orderOf_eq_iff (by omega)]
  constructor
  · rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    obtain ⟨s, hs, hs2⟩ := lower_pow b c Y hY q
    rw [← pow_eq_inv_pow b q hb hb0, sub_self, mul_zero] at hs2
    have hs0 : s = 0 := by
      rcases mul_eq_zero.mp hs2 with h | h
      · exact absurd h hne
      · exact h
    refine ⟨b ^ q, ?_⟩
    rw [hs, hs0, ← pow_eq_inv_pow b q hb hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · intro m hm hm0
    rw [← map_pow, Ne, Matrix.ProjGenLinGroup.mk_eq_one]
    intro hc
    obtain ⟨s, hs, _⟩ := lower_pow b c Y hY m
    have := (center_entries _ hc).1
    rw [hs] at this
    simp at this
    have := pow_eq_inv_pow_imp b m q hm0 hb hb0 this
    omega

lemma prod_order (a b : F) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (X Y : GL (Fin 2) F)
    (hX : (X : Matrix (Fin 2) (Fin 2) F) = !![a, 1; 0, a⁻¹])
    (hY : (Y : Matrix (Fin 2) (Fin 2) F) = !![b, 0; -(a * b + (a * b)⁻¹), b⁻¹]) :
    orderOf (Matrix.ProjGenLinGroup.mk X * Matrix.ProjGenLinGroup.mk Y) = 2 := by
  rw [← map_mul]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨-1, ?_⟩
    rw [pow_two, Units.val_mul, Units.val_mul, hX, hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply] <;>
      field_simp <;> ring
  · rw [Ne, Matrix.ProjGenLinGroup.mk_eq_one]
    intro hc
    have := (center_entries _ hc).2.1
    rw [Units.val_mul, hX, hY] at this
    simp at this
    exact hb0 this

end MO393300

open MO393300 in
theorem OMA.solution : type_of% @OMA.S_mo_393300.main := by
  intro p q hp hq
  obtain ⟨ℓ, hℓ, -, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 2 * p * q) 0 (by positivity)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hdvd : 2 * p * q ∣ ℓ - 1 :=
    (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  obtain ⟨a, ha⟩ := exists_elem_order ℓ (2 * p) (dvd_trans ⟨q, by ring⟩ hdvd)
  obtain ⟨b, hb⟩ := exists_elem_order ℓ (2 * q) (dvd_trans ⟨p, by ring⟩ hdvd)
  have ha0 : a ≠ 0 := ne_zero_of_order a (2 * p) (by omega) ha
  have hb0 : b ≠ 0 := ne_zero_of_order b (2 * q) (by omega) hb
  let X : GL (Fin 2) (ZMod ℓ) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 1; 0, a⁻¹] (by simp [Matrix.det_fin_two, ha0])
  let Y : GL (Fin 2) (ZMod ℓ) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![b, 0; -(a * b + (a * b)⁻¹), b⁻¹]
      (by simp [Matrix.det_fin_two, hb0])
  have hX : (X : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![a, 1; 0, a⁻¹] := rfl
  have hY : (Y : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![b, 0; -(a * b + (a * b)⁻¹), b⁻¹] := rfl
  have h1 := upper_order a p hp ha X hX
  have h2 := lower_order b _ q hq hb Y hY
  have h3 := prod_order a b ha0 hb0 X Y hX hY
  set x := Matrix.ProjGenLinGroup.mk X with hxdef
  set y := Matrix.ProjGenLinGroup.mk Y with hydef
  have : Finite (GL (Fin 2) (ZMod ℓ)) := inferInstance
  have : Finite (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  have hxm : x ∈ Subgroup.closure ({x, y} : Set (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ))) :=
    Subgroup.subset_closure (by simp)
  have hym : y ∈ Subgroup.closure ({x, y} : Set (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ))) :=
    Subgroup.subset_closure (by simp)
  refine ⟨Subgroup.closure ({x, y} : Set (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ))), inferInstance,
    inferInstance, ⟨x, hxm⟩, ⟨y, hym⟩, ?_, ?_, ?_, ?_⟩
  · have := Subgroup.closure_closure_coe_preimage
      (k := ({x, y} : Set (Matrix.ProjGenLinGroup (Fin 2) (ZMod ℓ))))
    convert this using 2
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h)
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
  · rw [Subgroup.orderOf_mk]; exact h1
  · rw [Subgroup.orderOf_mk]; exact h2
  · rw [← Subgroup.orderOf_coe]; exact h3
