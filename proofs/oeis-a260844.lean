import OMAStatements.S_oeis_a260844
import Mathlib

namespace OMA.Aux260844
open OMA.S_oeis_a260844

set_option synthInstance.maxHeartbeats 400000 in
theorem x_succ_sq (n : ℕ) : x (n + 1) ^ 2 = x n * x (n + 1) + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ x n ^ 2 + 4 by positivity)
  show ((x n + Real.sqrt (x n ^ 2 + 4)) / 2) ^ 2 = x n * ((x n + Real.sqrt (x n ^ 2 + 4)) / 2) + 1
  nlinarith [h]
set_option synthInstance.maxHeartbeats 400000 in
theorem x_pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => show (0:ℝ) < 5; norm_num
  | succ n ih =>
    show 0 < (x n + Real.sqrt (x n ^ 2 + 4)) / 2
    have := Real.sqrt_nonneg (x n ^ 2 + 4)
    linarith
set_option synthInstance.maxHeartbeats 400000 in
theorem x_eq (n : ℕ) : x n = x (n + 1) - (x (n + 1))⁻¹ := by
  have hp := x_pos (n + 1)
  have h := x_succ_sq n
  field_simp
  nlinarith [h]

set_option synthInstance.maxHeartbeats 400000 in
theorem x_mem (n : ℕ) : x n ∈ K n := IntermediateField.subset_adjoin _ _ rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem K_le (n : ℕ) : K n ≤ K (n + 1) := by
  unfold K
  rw [IntermediateField.adjoin_simple_le_iff, x_eq n]
  have hm : x (n + 1) ∈ IntermediateField.adjoin ℚ {x (n + 1)} :=
    IntermediateField.subset_adjoin _ _ rfl
  exact sub_mem hm (inv_mem hm)

set_option synthInstance.maxHeartbeats 400000 in
noncomputable def g (n : ℕ) : K n := ⟨x n, x_mem n⟩

set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance algK (n : ℕ) : Algebra (K n) (K (n + 1)) :=
  (IntermediateField.inclusion (K_le n)).toRingHom.toAlgebra

set_option synthInstance.maxHeartbeats 400000 in
theorem algebraMap_K_apply (n : ℕ) (a : K n) :
    ((algebraMap (K n) (K (n + 1)) a : K (n + 1)) : ℝ) = (a : ℝ) := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact IntermediateField.coe_inclusion (K_le n) a

set_option synthInstance.maxHeartbeats 400000 in
instance towK (n : ℕ) : IsScalarTower ℚ (K n) (K (n + 1)) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

set_option synthInstance.maxHeartbeats 400000 in
instance finK (n : ℕ) : FiniteDimensional (K n) (K (n + 1)) :=
  Module.Finite.of_restrictScalars_finite ℚ (K n) (K (n + 1))

set_option synthInstance.maxHeartbeats 400000 in
theorem g_succ_sq (n : ℕ) :
    g (n + 1) ^ 2 = algebraMap (K n) (K (n + 1)) (g n) * g (n + 1) + 1 := by
  apply Subtype.ext
  simp only [IntermediateField.coe_pow, IntermediateField.coe_add, IntermediateField.coe_mul,
    IntermediateField.coe_one, algebraMap_K_apply]
  exact x_succ_sq n

set_option synthInstance.maxHeartbeats 400000 in
theorem f2_gcoe (n : ℕ) : ((g n : K n) : ℝ) = x n := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem f2_int (n : ℕ) : IsIntegral ℚ (x n) := by
  induction n with
  | zero => simpa [x] using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 5)
  | succ n ih =>
    have h4 : IsIntegral ℚ (4 : ℝ) := by
      simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 4)
    have h2 : IsIntegral ℚ (2⁻¹ : ℝ) := by
      simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 2⁻¹)
    have hy : IsIntegral ℚ (Real.sqrt (x n ^ 2 + 4)) := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [Real.sq_sqrt (by positivity)]
      exact (ih.pow 2).add h4
    show IsIntegral ℚ ((x n + Real.sqrt (x n ^ 2 + 4)) / 2)
    rw [div_eq_mul_inv]
    exact (ih.add hy).mul h2

set_option synthInstance.maxHeartbeats 400000 in
theorem f2_repr (n : ℕ) (y : ℝ) (hy : y ∈ K (n + 1)) :
    ∃ a b : K n, y = (a : ℝ) + (b : ℝ) * x (n + 1) := by
  have hy' : y ∈ (K (n + 1)).toSubalgebra := hy
  rw [K, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (f2_int (n + 1)).isAlgebraic] at hy'
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨algebraMap ℚ (K n) r, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, b, rfl⟩ := hu
    obtain ⟨c, d, rfl⟩ := hv
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a, b, rfl⟩ := hu
    obtain ⟨c, d, rfl⟩ := hv
    refine ⟨a * c + b * d, a * d + b * c + b * d * g n, ?_⟩
    push_cast
    rw [f2_gcoe]
    linear_combination ((b : ℝ) * (d : ℝ)) * x_succ_sq n

set_option synthInstance.maxHeartbeats 400000 in
theorem span_top (n : ℕ) :
    (⊤ : Submodule (K n) (K (n + 1))) ≤ Submodule.span (K n) (Set.range ![1, g (n + 1)]) := by
  intro y _
  obtain ⟨a, b, h⟩ := f2_repr n y y.2
  have hy : y = a • (1 : K (n + 1)) + b • g (n + 1) := by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
      algebraMap_K_apply, mul_one, f2_gcoe]
    exact h
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_mul (n : ℕ) :
    Module.finrank ℚ (K (n + 1)) = Module.finrank ℚ (K n) * Module.finrank (K n) (K (n + 1)) :=
  (Module.finrank_mul_finrank ℚ (K n) (K (n + 1))).symm

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_K0 : Module.finrank ℚ (K 0) = 1 := by
  have h : K 0 = ⊥ := by
    unfold K
    rw [IntermediateField.adjoin_simple_eq_bot_iff]
    show (5 : ℝ) ∈ (⊥ : IntermediateField ℚ ℝ)
    exact IntermediateField.mem_bot.mpr ⟨5, by norm_num⟩
  rw [h]; exact IntermediateField.finrank_bot

set_option synthInstance.maxHeartbeats 400000 in
open Module in
theorem f3_norm_quad {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (α : E) (c : F) (hα : α ^ 2 = algebraMap F E c * α + 1)
    (hspan : ⊤ ≤ Submodule.span F (Set.range ![1, α])) (h2 : finrank F E = 2) (p q : F) :
    Algebra.norm F (algebraMap F E p + algebraMap F E q * α) = p * (p + q * c) - q ^ 2 := by
  let b : Basis (Fin 2) F E := basisOfTopLeSpanOfCardEqFinrank ![1, α] hspan (by simp [h2])
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = α := by simp [b]
  have key : ∀ u v : F, b.repr (algebraMap F E u + algebraMap F E v * α) = Finsupp.single 0 u + Finsupp.single 1 v := by
    intro u v
    have : algebraMap F E u + algebraMap F E v * α = u • b 0 + v • b 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [this, map_add, map_smul, map_smul, b.repr_self, b.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have e0 : (Algebra.lmul F E (algebraMap F E p + algebraMap F E q * α)) (b 0)
      = algebraMap F E p + algebraMap F E q * α := by
    rw [hb0]; simp
  have e1 : (Algebra.lmul F E (algebraMap F E p + algebraMap F E q * α)) (b 1)
      = algebraMap F E q + algebraMap F E (p + q * c) * α := by
    rw [hb1, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', add_mul, mul_assoc, ← sq, hα, map_add, map_mul]; ring
  simp only [LinearMap.toMatrix_apply, e0, e1, key]
  simp
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem norm_step (n : ℕ) (h2 : Module.finrank (K n) (K (n + 1)) = 2) (A B : ℚ) :
    Algebra.norm (K n) ((A : K (n + 1)) + (B : K (n + 1)) * g (n + 1) ^ 2)
      = ((A + B) ^ 2 : ℚ) + ((A * B : ℚ) : K n) * g n ^ 2 := by
  have hc : ∀ r : ℚ, (r : K (n + 1)) = algebraMap (K n) (K (n + 1)) (r : K n) := fun r => by
    rw [map_ratCast]
  have he : (A : K (n + 1)) + (B : K (n + 1)) * g (n + 1) ^ 2
      = algebraMap (K n) (K (n + 1)) ((A + B : ℚ) : K n)
        + algebraMap (K n) (K (n + 1)) ((B : K n) * g n) * g (n + 1) := by
    rw [g_succ_sq, map_mul, ← hc, ← hc]; push_cast; ring
  rw [he, f3_norm_quad (g (n + 1)) (g n) (g_succ_sq n) (span_top n) h2]
  push_cast; ring


set_option synthInstance.maxHeartbeats 400000 in
theorem norm_mod8 (n : ℕ) (hdeg : ∀ k < n, Module.finrank (K k) (K (k + 1)) = 2)
    (A B : ℤ) (hA : A % 8 = 1) (hB : B % 8 = 4) :
    ∃ z : ℤ, z % 8 = 5 ∧
      Algebra.norm ℚ ((A : K n) + (B : K n) * g n ^ 2) = (z : ℚ) := by
  induction n generalizing A B with
  | zero =>
    refine ⟨A + 25 * B, by omega, ?_⟩
    have hg : g 0 = (5 : K 0) := Subtype.ext (by simp only [g, x]; rfl)
    have e : ((A : K 0) + (B : K 0) * g 0 ^ 2) = algebraMap ℚ (K 0) ((A + 25 * B : ℤ) : ℚ) := by
      rw [hg, map_intCast]; push_cast; ring
    rw [e, Algebra.norm_algebraMap, finrank_K0, pow_one]
  | succ n ih =>
    have h2 := hdeg n (Nat.lt_succ_self n)
    have hstep := norm_step n h2 (A : ℚ) (B : ℚ)
    have hA' : ((A + B) ^ 2) % 8 = 1 := by
      rw [sq, Int.mul_emod, Int.add_emod, hA, hB]; norm_num
    have hB' : (A * B) % 8 = 4 := by
      rw [Int.mul_emod, hA, hB]; norm_num
    obtain ⟨z, hz, hN⟩ := ih (fun k hk => hdeg k (by omega)) ((A + B) ^ 2) (A * B) hA' hB'
    refine ⟨z, hz, ?_⟩
    rw [← Algebra.norm_norm (S := K n)]
    have e : ((A : K (n + 1)) + (B : K (n + 1)) * g (n + 1) ^ 2)
        = ((A : ℚ) : K (n + 1)) + ((B : ℚ) : K (n + 1)) * g (n + 1) ^ 2 := by
      push_cast; rfl
    rw [e, hstep, ← hN]
    congr 2
    · push_cast; rfl
    · push_cast; rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem not_sq_four (n : ℕ) (hdeg : ∀ k < n, Module.finrank (K k) (K (k + 1)) = 2) :
    ¬ IsSquare (g n ^ 2 + 4 : K n) := by
  rintro ⟨s, hs⟩
  obtain ⟨z, hz, hN⟩ : ∃ z : ℤ, z % 8 = 5 ∧ Algebra.norm ℚ (g n ^ 2 + 4 : K n) = (z : ℚ) := by
    cases n with
    | zero =>
      refine ⟨29, by norm_num, ?_⟩
      have hg : g 0 = (5 : K 0) := Subtype.ext (by simp only [g, x]; rfl)
      have e : (g 0 ^ 2 + 4 : K 0) = algebraMap ℚ (K 0) 29 := by
        rw [hg]; simp; norm_num
      rw [e, Algebra.norm_algebraMap, finrank_K0, pow_one]; norm_num
    | succ m =>
      obtain ⟨z, hz, hN⟩ := norm_mod8 m (fun k hk => hdeg k (by omega)) 25 4 (by norm_num)
        (by norm_num)
      refine ⟨z, hz, ?_⟩
      rw [← Algebra.norm_norm (S := K m)]
      have e : (g (m + 1) ^ 2 + 4 : K (m + 1))
          = ((4 : ℚ) : K (m + 1)) + ((1 : ℚ) : K (m + 1)) * g (m + 1) ^ 2 := by
        push_cast; ring
      rw [e, norm_step m (hdeg m (by omega)) 4 1, ← hN]
      push_cast; norm_num
  have hsq : IsSquare ((z : ℚ)) := ⟨Algebra.norm ℚ s, by rw [← hN, hs, map_mul]⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  obtain ⟨r, hr⟩ := hsq
  have h8 : z % 8 = ((r % 8) * (r % 8)) % 8 := by rw [hr, Int.mul_emod]
  have h0 := Int.emod_nonneg r (by norm_num : (8 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 8)
  generalize r % 8 = t at h8 h0 h1
  interval_cases t <;> omega

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_rel_le (n : ℕ) : Module.finrank (K n) (K (n + 1)) ≤ 2 := by
  have h : Submodule.span (K n) (Set.range ![1, g (n + 1)]) = ⊤ := top_le_iff.mp (span_top n)
  have := finrank_le_of_span_eq_top h
  simpa using this

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_rel_ge (n : ℕ) (h : ¬ IsSquare (g n ^ 2 + 4 : K n)) :
    2 ≤ Module.finrank (K n) (K (n + 1)) := by
  by_contra hlt
  have hpos : 0 < Module.finrank (K n) (K (n + 1)) := Module.finrank_pos
  have h1 : Module.finrank (K n) (K (n + 1)) = 1 := by omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K (n + 1)) one_ne_zero).mp h1 (g (n + 1))
  have hcR : (c : ℝ) = x (n + 1) := by
    have := congrArg (fun z : K (n + 1) => (z : ℝ)) hc
    simp only [Algebra.smul_def, algebraMap_K_apply, mul_one, f2_gcoe] at this
    exact this
  apply h
  refine ⟨c + c - g n, ?_⟩
  apply Subtype.ext
  have h4 : ((4 : K n) : ℝ) = 4 := by
    have : (4 : K n) = 1 + 1 + 1 + 1 := by norm_num
    rw [this]; push_cast; norm_num
  push_cast
  rw [f2_gcoe, hcR, h4]
  linear_combination (-4 : ℝ) * x_succ_sq n

set_option synthInstance.maxHeartbeats 400000 in
theorem rel_two : ∀ n, Module.finrank (K n) (K (n + 1)) = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact le_antisymm (finrank_rel_le n) (finrank_rel_ge n (not_sq_four n ih))

set_option synthInstance.maxHeartbeats 400000 in
theorem discr_pow_finrank_dvd_gen (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] :
    NumberField.discr F ^ Module.finrank F E ∣ NumberField.discr E := by
  open NumberField in
  rw [← Int.dvd_natAbs, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E),
    Nat.cast_mul, Nat.cast_pow, ← Int.mul_sign_self, mul_pow, ← mul_assoc,
    mul_comm _ (discr F ^ _), mul_assoc]
  exact Int.dvd_mul_right _ _

set_option synthInstance.maxHeartbeats 400000 in
theorem discr_pow_dvd (n : ℕ) :
    NumberField.discr (K n) ^ Module.finrank (K n) (K (n + 1)) ∣ NumberField.discr (K (n + 1)) :=
  discr_pow_finrank_dvd_gen (K n) (K (n + 1))

end OMA.Aux260844

set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260844.main := by
  intro n _
  have := OMA.Aux260844.discr_pow_dvd n
  rwa [OMA.Aux260844.rel_two n] at this
