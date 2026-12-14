import OMAStatements.S_mo_421499
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Maps.Proper.Basic

namespace MO421499Proof

open scoped Quaternion Topology BigOperators Classical
open Filter MeasureTheory OMA.S_mo_421499

/-- Standard ordered basis `1, i, j, k` of `ℍ`. -/
def qBasis : Fin 4 → ℍ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

/-- Real coordinate projection of a quaternion. -/
def qCoord (q : ℍ) : Fin 4 → ℝ
  | ⟨0, _⟩ => q.re
  | ⟨1, _⟩ => q.imI
  | ⟨2, _⟩ => q.imJ
  | ⟨3, _⟩ => q.imK

/-- Standard `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℍ`. -/
def quatEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ where
  toFun c := ⟨c 0, c 1, c 2, c 3⟩
  invFun := qCoord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    cases q
    rfl

lemma quatEquiv_single (α : Fin 4) : quatEquiv (Pi.single α (1 : ℝ)) = qBasis α := by
  fin_cases α <;> rfl

lemma qNorm_sq (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [← sq] at h
  rw [← h, Quaternion.normSq_def']

/-- Squared Euclidean norm of the imaginary part of a quaternion. -/
def imNormSq (q : ℍ) : ℝ := q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

lemma imNormSq_nonneg (q : ℍ) : 0 ≤ imNormSq q := by
  unfold imNormSq
  positivity

lemma qNorm_sq_sub_int (q : ℍ) (m : ℤ) :
    ‖q - (m : ℍ)‖ ^ 2 = (q.re - (m : ℝ)) ^ 2 + imNormSq q := by
  rw [qNorm_sq]
  simp [imNormSq]
  ring

lemma star_q_mul_q (q : ℍ) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

lemma norm_star_q (q : ℍ) : ‖star q‖ = ‖q‖ := by
  have h1 : ‖star q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [qNorm_sq, qNorm_sq]
    simp
  nlinarith [norm_nonneg (star q), norm_nonneg q]

lemma q_mul_star_q (q : ℍ) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  have h := star_q_mul_q (star q)
  rw [star_star, norm_star_q] at h
  exact h

lemma int_natAbs_cast_eq_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  have h : ((n.natAbs : ℤ) : ℝ) = |(n : ℝ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  simp only [Int.cast_natCast] at h
  exact h

lemma qBasis_inner_sum (z : ℍ) :
    ∑ α : Fin 4, (inner ℝ z (qBasis α)) • qBasis α = z := by
  rw [Fin.sum_univ_four]
  have h0 : inner ℝ z (qBasis 0) = z.re := by
    rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    simp [qBasis]
  have h1 : inner ℝ z (qBasis 1) = z.imI := by
    rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    simp [qBasis]
  have h2 : inner ℝ z (qBasis 2) = z.imJ := by
    rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    simp [qBasis]
  have h3 : inner ℝ z (qBasis 3) = z.imK := by
    rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    simp [qBasis]
  rw [h0, h1, h2, h3]
  apply QuaternionAlgebra.ext
  · simp only [Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]; simp [qBasis]
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, smul_eq_mul]; simp [qBasis]
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, smul_eq_mul]; simp [qBasis]
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, smul_eq_mul]; simp [qBasis]

lemma qBasis_star_mul_sum :
    ∑ α : Fin 4, star (qBasis α) * qBasis α = (4 : ℝ) • (1 : ℍ) := by
  rw [Fin.sum_univ_four]
  apply QuaternionAlgebra.ext
  · simp only [Quaternion.re_add, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul, smul_eq_mul]
    simp [qBasis]; norm_num
  · simp only [Quaternion.imI_add, Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_smul, smul_eq_mul]
    simp [qBasis]
  · simp only [Quaternion.imJ_add, Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imJ_smul, smul_eq_mul]
    simp [qBasis]
  · simp only [Quaternion.imK_add, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imK_smul, smul_eq_mul]
    simp [qBasis]

lemma norm_kernelTerm (q : ℍ) (m : ℤ) : ‖kernelTerm q m‖ = (‖q - (m : ℍ)‖ ^ 3)⁻¹ := by
  unfold kernelTerm
  by_cases h : q - (m : ℍ) = 0
  · simp [h]
  · have hn : 0 < ‖q - (m : ℍ)‖ := norm_pos_iff.mpr h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_star_q]
    field_simp [hn.ne']

/-- Continuous `ℝ`-linear conjugation map on `ℍ`. -/
def starCLM : ℍ →L[ℝ] ℍ :=
  { toFun := star
    map_add' := star_add
    map_smul' := fun r x => by ext <;> simp
    cont := continuous_star }

lemma hasFDerivAt_star (q : ℍ) : HasFDerivAt (fun x : ℍ => star x) starCLM q :=
  starCLM.hasFDerivAt

/-- Explicit Fréchet derivative of `q ↦ kernelTerm q m` at `q ≠ m`. -/
noncomputable def kernelTermDeriv (q : ℍ) (m : ℤ) : ℍ →L[ℝ] ℍ :=
  let z := q - (m : ℍ)
  (‖z‖ ^ 4)⁻¹ • starCLM +
    ((-4 * (‖z‖ ^ 6)⁻¹) • (innerSL ℝ z)).smulRight (star z)

lemma hasFDerivAt_kernelTerm {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    HasFDerivAt (fun x => kernelTerm x m) (kernelTermDeriv q m) q := by
  set z : ℍ := q - (m : ℍ)
  have hz : z ≠ 0 := sub_ne_zero.mpr hq
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsub : HasFDerivAt (fun x : ℍ => x - (m : ℍ)) (ContinuousLinearMap.id ℝ ℍ) q :=
    (hasFDerivAt_id q).sub_const (m : ℍ)
  have hsq : HasFDerivAt (fun x : ℍ => ‖x - (m : ℍ)‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) q := by
    have h1 := HasFDerivAt.inner ℝ hsub hsub
    simp only [real_inner_self_eq_norm_sq] at h1
    have hd : fderivInnerCLM ℝ (z, z) ∘SL
        (ContinuousLinearMap.id ℝ ℍ).prod (ContinuousLinearMap.id ℝ ℍ) = (2 : ℝ) • innerSL ℝ z := by
      apply ContinuousLinearMap.ext
      intro h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, two_smul, add_apply,
        innerSL_apply_apply, z]
      rw [real_inner_comm (q - (m : ℍ)) h]
    rwa [hd] at h1
  have hpow4 : HasFDerivAt (fun x : ℍ => ‖x - (m : ℍ)‖ ^ 4)
      ((2 * ‖z‖ ^ 2) • ((2 : ℝ) • innerSL ℝ z)) q := by
    have h4 : (fun x : ℍ => (‖x - (m : ℍ)‖ ^ 2) ^ 2) = fun x : ℍ => ‖x - (m : ℍ)‖ ^ 4 := by
      funext x; ring
    have hp := hsq.pow 2
    rw [h4] at hp
    simpa [pow_one] using hp
  have hinv : HasFDerivAt (fun x : ℍ => (‖x - (m : ℍ)‖ ^ 4)⁻¹)
      ((-4 * (‖z‖ ^ 6)⁻¹) • innerSL ℝ z) q := by
    have hinv0 := (hasDerivAt_inv (by positivity : ‖z‖ ^ 4 ≠ 0)).comp_hasFDerivAt q hpow4
    have hd : (-((‖z‖ ^ 4) ^ 2)⁻¹) • ((2 * ‖z‖ ^ 2) • ((2 : ℝ) • innerSL ℝ z)) =
        ((-4 * (‖z‖ ^ 6)⁻¹) • innerSL ℝ z) := by
      apply ContinuousLinearMap.ext
      intro h
      simp only [smul_apply, smul_eq_mul]
      field_simp [hn.ne']
      ring
    rwa [hd] at hinv0
  have hst : HasFDerivAt (fun x : ℍ => star (x - (m : ℍ))) starCLM q := by
    have hcomp := (hasFDerivAt_star z).comp q hsub
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hmul := hinv.smul hst
  have hfn : ((fun x : ℍ => (‖x - (m : ℍ)‖ ^ 4)⁻¹) • fun x : ℍ => star (x - (m : ℍ))) =
      fun x : ℍ => kernelTerm x m := by
    funext x; rfl
  have hd : (‖z‖ ^ 4)⁻¹ • starCLM + ((-4 * (‖z‖ ^ 6)⁻¹) • innerSL ℝ z).smulRight (star z) =
      kernelTermDeriv q m := rfl
  rw [hfn, hd] at hmul
  exact hmul

/-- Each Cauchy–Fueter kernel term is right-regular off its pole `m`. -/
lemma kernelTermDeriv_rightFueter {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    ∑ α : Fin 4, kernelTermDeriv q m (qBasis α) * qBasis α = 0 := by
  set z : ℍ := q - (m : ℍ)
  have hz : z ≠ 0 := sub_ne_zero.mpr hq
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum :
      ∑ α : Fin 4, kernelTermDeriv q m (qBasis α) * qBasis α =
        (‖z‖ ^ 4)⁻¹ • (∑ α : Fin 4, star (qBasis α) * qBasis α) +
        (-4 * (‖z‖ ^ 6)⁻¹) • (star z * ∑ α : Fin 4, (inner ℝ z (qBasis α)) • qBasis α) := by
    simp only [kernelTermDeriv, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      starCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, add_mul,
      smul_mul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [smul_smul, smul_eq_mul]
  rw [hsum, qBasis_star_mul_sum, qBasis_inner_sum, star_q_mul_q]
  have hz2 : ((‖z‖ ^ 2 : ℝ) : ℍ) = (‖z‖ ^ 2) • (1 : ℍ) := by
    apply QuaternionAlgebra.ext
    · change ‖z‖ ^ 2 = ‖z‖ ^ 2 * 1; ring
    · change 0 = ‖z‖ ^ 2 * 0; ring
    · change 0 = ‖z‖ ^ 2 * 0; ring
    · change 0 = ‖z‖ ^ 2 * 0; ring
  rw [hz2, smul_smul, smul_smul, ← add_smul]
  have hcoeff : (‖z‖ ^ 4)⁻¹ * 4 + -4 * (‖z‖ ^ 6)⁻¹ * ‖z‖ ^ 2 = 0 := by
    field_simp [hn.ne']
    ring
  rw [hcoeff, zero_smul]

lemma norm_kernelTermDeriv_le {q : ℍ} {m : ℤ} (hq : q ≠ (m : ℍ)) :
    ‖kernelTermDeriv q m‖ ≤ 5 / ‖q - (m : ℍ)‖ ^ 4 := by
  set z : ℍ := q - (m : ℍ)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have h1 : ‖(‖z‖ ^ 4)⁻¹ • star h‖ ≤ (‖z‖ ^ 4)⁻¹ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_star_q]
  have h2 : ‖((-4 * (‖z‖ ^ 6)⁻¹) * inner ℝ z h) • star z‖ ≤ 4 * (‖z‖ ^ 4)⁻¹ * ‖h‖ := by
    have hneg_le : -4 * (‖z‖ ^ 6)⁻¹ ≤ 0 := by
      have : (0 : ℝ) ≤ 4 * (‖z‖ ^ 6)⁻¹ := by positivity
      linarith
    rw [norm_smul, Real.norm_eq_abs, norm_star_q, abs_mul, abs_of_nonpos hneg_le]
    have hin : |inner ℝ z h| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
    have hneg : -(-4 * (‖z‖ ^ 6)⁻¹) = 4 * (‖z‖ ^ 6)⁻¹ := by ring
    rw [hneg]
    calc
      4 * (‖z‖ ^ 6)⁻¹ * |inner ℝ z h| * ‖z‖
          ≤ 4 * (‖z‖ ^ 6)⁻¹ * (‖z‖ * ‖h‖) * ‖z‖ := by gcongr
      _ = 4 * (‖z‖ ^ 4)⁻¹ * ‖h‖ := by field_simp [hn.ne']
  calc
    ‖kernelTermDeriv q m h‖
        = ‖(‖z‖ ^ 4)⁻¹ • star h + ((-4 * (‖z‖ ^ 6)⁻¹) * inner ℝ z h) • star z‖ := rfl
    _ ≤ ‖(‖z‖ ^ 4)⁻¹ • star h‖ + ‖((-4 * (‖z‖ ^ 6)⁻¹) * inner ℝ z h) • star z‖ :=
        norm_add_le _ _
    _ ≤ (‖z‖ ^ 4)⁻¹ * ‖h‖ + 4 * (‖z‖ ^ 4)⁻¹ * ‖h‖ := add_le_add h1 h2
    _ = 5 / ‖z‖ ^ 4 * ‖h‖ := by ring

/-- Summability of `1 / |m|^p` over `ℤ` for `p > 1`. -/
lemma summable_int_inv_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun m : ℤ => ((|m| : ℝ) ^ p)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_pow_inv.mpr hp
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, ?_⟩
  have heq : (fun n : ℕ => ((|(-(n : ℤ))| : ℝ) ^ p)⁻¹) = fun n : ℕ => ((n : ℝ) ^ p)⁻¹ := by
    funext n; simp
  simpa using hnat

/-- Summability of shifted inverse powers `c / (m.natAbs - K)^p` over `ℤ` for `p > 1`. -/
lemma summable_int_shifted_inv_pow (K p : ℕ) (hp : 1 < p) (c : ℝ) :
    Summable (fun m : ℤ => c * (((m.natAbs - K : ℕ) : ℝ) ^ p)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_pow_inv.mpr hp
  have hshift : Summable (fun n : ℕ => c * (((n - K : ℕ) : ℝ) ^ p)⁻¹) := by
    rw [← summable_nat_add_iff K]
    simpa [Nat.add_sub_cancel] using hnat.mul_left c
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hshift, ?_⟩
  have heq : (fun n : ℕ => c * ((((-(n : ℤ)).natAbs - K : ℕ) : ℝ) ^ p)⁻¹) =
      fun n : ℕ => c * (((n - K : ℕ) : ℝ) ^ p)⁻¹ := by
    funext n; simp
  rw [heq]
  exact hshift

/-- Lower bound `‖q - m‖ ≥ |m| - B` whenever `‖q‖ ≤ B`. -/
lemma norm_sub_int_ge {q : ℍ} {B : ℝ} (hq : ‖q‖ ≤ B) (m : ℤ) :
    (m.natAbs : ℝ) - B ≤ ‖q - (m : ℍ)‖ := by
  have hm : ‖(m : ℍ)‖ = (m.natAbs : ℝ) := by
    have hsq : ‖(m : ℍ)‖ ^ 2 = (m.natAbs : ℝ) ^ 2 := by
      rw [qNorm_sq]
      simp
    nlinarith [norm_nonneg (m : ℍ), Nat.cast_nonneg (α := ℝ) m.natAbs]
  have htri := norm_sub_norm_le (m : ℍ) q
  rw [norm_sub_rev, hm] at htri
  linarith

lemma summable_kernelTerm_of_not_int (q : ℍ) : Summable (fun m : ℤ => kernelTerm q m) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖q‖ ≤ (K : ℝ) := exists_nat_ge ‖q‖
  have htail : Summable (fun m : ℤ => (1 : ℝ) * (((m.natAbs - K : ℕ) : ℝ) ^ 3)⁻¹) :=
    summable_int_shifted_inv_pow K 3 (by norm_num) 1
  have hdom : Summable (fun m : ℤ =>
      if m.natAbs ≤ K then ‖kernelTerm q m‖ else (((m.natAbs - K : ℕ) : ℝ) ^ 3)⁻¹) := by
    refine (by simpa using htail : Summable (fun m : ℤ => (((m.natAbs - K : ℕ) : ℝ) ^ 3)⁻¹)).congr_cofinite ?_
    have hfin : {m : ℤ | m.natAbs ≤ K}.Finite :=
      (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun m hm => by
        simp only [Set.mem_ofPred_eq] at hm
        simp only [Set.mem_Icc]
        omega
    filter_upwards [hfin.compl_mem_cofinite] with m hm
    have hgt : ¬ m.natAbs ≤ K := hm
    simp [hgt]
  refine Summable.of_norm_bounded hdom fun m => ?_
  by_cases hm : m.natAbs ≤ K
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [norm_kernelTerm]
    have hdiff : ((m.natAbs - K : ℕ) : ℝ) ≤ ‖q - (m : ℍ)‖ := by
      have h1 := norm_sub_int_ge hK m
      have hle : K ≤ m.natAbs := by omega
      rw [Nat.cast_sub hle]
      exact h1
    have hpos : (0 : ℝ) < ((m.natAbs - K : ℕ) : ℝ) := by
      have : 0 < m.natAbs - K := by omega
      exact_mod_cast this
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hdiff 3)

lemma summable_kernelTermDeriv {q : ℍ} (hq : ∀ m : ℤ, q ≠ (m : ℍ)) :
    Summable (fun m : ℤ => kernelTermDeriv q m) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖q‖ ≤ (K : ℝ) := exists_nat_ge ‖q‖
  have htail := summable_int_shifted_inv_pow K 4 (by norm_num) 5
  have hdom : Summable (fun m : ℤ =>
      if m.natAbs ≤ K then ‖kernelTermDeriv q m‖ else 5 * (((m.natAbs - K : ℕ) : ℝ) ^ 4)⁻¹) := by
    refine htail.congr_cofinite ?_
    have hfin : {m : ℤ | m.natAbs ≤ K}.Finite :=
      (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun m hm => by
        simp only [Set.mem_ofPred_eq] at hm
        simp only [Set.mem_Icc]
        omega
    filter_upwards [hfin.compl_mem_cofinite] with m hm
    have hgt : ¬ m.natAbs ≤ K := hm
    simp [hgt]
  have hbound : ∀ m : ℤ, ∀ _x ∈ ({q} : Set ℍ),
      ‖kernelTermDeriv q m‖ ≤
        if m.natAbs ≤ K then ‖kernelTermDeriv q m‖ else 5 * (((m.natAbs - K : ℕ) : ℝ) ^ 4)⁻¹ := by
    intro m _ _
    by_cases hm : m.natAbs ≤ K
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hdiff : ((m.natAbs - K : ℕ) : ℝ) ≤ ‖q - (m : ℍ)‖ := by
        have h1 := norm_sub_int_ge hK m
        have hle : K ≤ m.natAbs := by omega
        rw [Nat.cast_sub hle]
        exact h1
      have hpos : (0 : ℝ) < ((m.natAbs - K : ℕ) : ℝ) := by
        have : 0 < m.natAbs - K := by omega
        exact_mod_cast this
      calc
        ‖kernelTermDeriv q m‖ ≤ 5 / ‖q - (m : ℍ)‖ ^ 4 := norm_kernelTermDeriv_le (hq m)
        _ = 5 * (‖q - (m : ℍ)‖ ^ 4)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 5 * (((m.natAbs - K : ℕ) : ℝ) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hdiff 4))
              (by norm_num)
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℤ) (_ : ℍ) => ∑ m ∈ s, kernelTermDeriv q m)
      (fun (_ : ℍ) => ∑' m : ℤ, kernelTermDeriv q m) atTop ({q} : Set ℍ) :=
    tendstoUniformlyOn_tsum (f := fun m (_ : ℍ) => kernelTermDeriv q m) hdom hbound
  exact ⟨∑' m : ℤ, kernelTermDeriv q m, hunif.tendsto_at (Set.mem_singleton q)⟩

lemma hasFDerivAt_periodicKernel {q₀ : ℍ} (hq₀ : ∀ m : ℤ, q₀ ≠ (m : ℍ)) :
    HasFDerivAt periodicKernel (∑' m : ℤ, kernelTermDeriv q₀ m) q₀ := by
  set m0 : ℤ := round q₀.re
  have hdist_pos : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Metric.ball q₀ r, ∀ m : ℤ, r ≤ ‖q - (m : ℍ)‖ := by
    have h0 : 0 < ‖q₀ - (m0 : ℍ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq₀ m0))
    have h1 : 0 < ‖q₀ - ((m0 + 1 : ℤ) : ℍ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq₀ (m0 + 1)))
    have h2 : 0 < ‖q₀ - ((m0 - 1 : ℤ) : ℍ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq₀ (m0 - 1)))
    set ρ : ℝ := min (min ‖q₀ - (m0 : ℍ)‖ ‖q₀ - ((m0 + 1 : ℤ) : ℍ)‖)
      (min ‖q₀ - ((m0 - 1 : ℤ) : ℍ)‖ (1 / 2))
    have hρ : 0 < ρ := by positivity
    refine ⟨ρ / 2, by positivity, fun q hq m => ?_⟩
    have hq_dist : ‖q - q₀‖ < ρ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hq0_le : ρ ≤ ‖q₀ - (m : ℍ)‖ := by
      by_cases hm : m = m0 ∨ m = m0 + 1 ∨ m = m0 - 1
      · rcases hm with rfl | rfl | rfl
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · push Not at hm
        have hround : |q₀.re - (m0 : ℝ)| ≤ 1 / 2 := abs_sub_round q₀.re
        have hgap : (3 / 2 : ℝ) ≤ |q₀.re - (m : ℝ)| := by
          have hge2_nat : 2 ≤ (m - m0).natAbs := by omega
          have hge2 : (2 : ℝ) ≤ |(m : ℝ) - (m0 : ℝ)| := by
            have hcast : ((m - m0).natAbs : ℝ) = |(m : ℝ) - (m0 : ℝ)| := by
              rw [int_natAbs_cast_eq_abs, Int.cast_sub]
            rw [← hcast]
            exact_mod_cast hge2_nat
          have htri := abs_sub_abs_le_abs_sub ((m : ℝ) - (m0 : ℝ)) (q₀.re - (m0 : ℝ))
          have heq : (m : ℝ) - (m0 : ℝ) - (q₀.re - (m0 : ℝ)) = -(q₀.re - (m : ℝ)) := by ring
          rw [heq, abs_neg] at htri
          linarith
        have hnorm_ge : |q₀.re - (m : ℝ)| ≤ ‖q₀ - (m : ℍ)‖ := by
          have hsq : |q₀.re - (m : ℝ)| ^ 2 ≤ ‖q₀ - (m : ℍ)‖ ^ 2 := by
            rw [qNorm_sq_sub_int, sq_abs]
            linarith [imNormSq_nonneg q₀]
          nlinarith [abs_nonneg (q₀.re - (m : ℝ)), norm_nonneg (q₀ - (m : ℍ))]
        have hρ_half : ρ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
    have htri := norm_sub_norm_le (q₀ - (m : ℍ)) (q₀ - q)
    have hsub : (q₀ - (m : ℍ)) - (q₀ - q) = q - (m : ℍ) := by abel
    rw [hsub, norm_sub_rev q₀ q] at htri
    linarith
  rcases hdist_pos with ⟨r, hr, hball⟩
  set B : ℝ := ‖q₀‖ + r
  obtain ⟨K, hBK⟩ : ∃ K : ℕ, B ≤ (K : ℝ) := exists_nat_ge B
  set u : ℤ → ℝ := fun m =>
    if m.natAbs ≤ K then 5 / r ^ 4 else 5 * (((m.natAbs - K : ℕ) : ℝ) ^ 4)⁻¹
  have hu_summ : Summable u := by
    have htail := summable_int_shifted_inv_pow K 4 (by norm_num) 5
    refine htail.congr_cofinite ?_
    have hfin : {m : ℤ | m.natAbs ≤ K}.Finite :=
      (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun m hm => by
        simp only [Set.mem_ofPred_eq] at hm; simp only [Set.mem_Icc]; omega
    filter_upwards [hfin.compl_mem_cofinite] with m hm
    have hgt : ¬ m.natAbs ≤ K := hm
    simp [u, hgt]
  have hbound : ∀ m : ℤ, ∀ q ∈ Metric.ball q₀ r, ‖kernelTermDeriv q m‖ ≤ u m := by
    intro m q hq
    have hqm_ge : r ≤ ‖q - (m : ℍ)‖ := hball q hq m
    have hqm_ne : q ≠ (m : ℍ) := by
      intro heq
      rw [heq, sub_self, norm_zero] at hqm_ge
      linarith
    have hdle := norm_kernelTermDeriv_le hqm_ne
    by_cases hm : m.natAbs ≤ K
    · simp only [u, hm, ↓reduceIte]
      calc
        ‖kernelTermDeriv q m‖ ≤ 5 / ‖q - (m : ℍ)‖ ^ 4 := hdle
        _ ≤ 5 / r ^ 4 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact pow_le_pow_left₀ hr.le hqm_ge 4
    · simp only [u, hm, ↓reduceIte]
      have hqB : ‖q‖ ≤ (K : ℝ) := by
        have hq_dist : ‖q - q₀‖ < r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hq
        have hqle : ‖q‖ ≤ B := by
          have := norm_sub_norm_le q q₀
          linarith
        linarith
      have hdiff : ((m.natAbs - K : ℕ) : ℝ) ≤ ‖q - (m : ℍ)‖ := by
        have h1 := norm_sub_int_ge hqB m
        have hle : K ≤ m.natAbs := by omega
        rw [Nat.cast_sub hle]
        exact h1
      have hpos : (0 : ℝ) < ((m.natAbs - K : ℕ) : ℝ) := by
        have : 0 < m.natAbs - K := by omega
        exact_mod_cast this
      calc
        ‖kernelTermDeriv q m‖ ≤ 5 / ‖q - (m : ℍ)‖ ^ 4 := hdle
        _ = 5 * (‖q - (m : ℍ)‖ ^ 4)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 5 * (((m.natAbs - K : ℕ) : ℝ) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hdiff 4))
              (by norm_num)
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℤ) (q : ℍ) => ∑ m ∈ s, kernelTermDeriv q m)
      (fun q : ℍ => ∑' m : ℤ, kernelTermDeriv q m)
      atTop (Metric.ball q₀ r) :=
    tendstoUniformlyOn_tsum (f := fun m q => kernelTermDeriv q m) hu_summ hbound
  have hloc := hunif.tendstoLocallyUniformlyOn
  have hterm : ∀ (s : Finset ℤ), ∀ q ∈ Metric.ball q₀ r,
      HasFDerivAt (fun x => ∑ m ∈ s, kernelTerm x m) (∑ m ∈ s, kernelTermDeriv q m) q := by
    intro s q hq
    exact HasFDerivAt.fun_sum fun m _ => hasFDerivAt_kernelTerm (by
      intro heq
      have := hball q hq m
      rw [heq, sub_self, norm_zero] at this
      linarith)
  have hpt : ∀ q ∈ Metric.ball q₀ r,
      Tendsto (fun s : Finset ℤ => ∑ m ∈ s, kernelTerm q m) atTop (𝓝 (periodicKernel q)) := by
    intro q _
    exact (summable_kernelTerm_of_not_int q).hasSum
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn Metric.isOpen_ball hloc hterm hpt
    (Metric.mem_ball_self hr)

lemma differentiableAt_periodicKernel {q : ℍ} (hq : ∀ m : ℤ, q ≠ (m : ℍ)) :
    DifferentiableAt ℝ periodicKernel q :=
  (hasFDerivAt_periodicKernel hq).differentiableAt

/-- Continuous `ℝ`-linear evaluation followed by right multiplication on `ℍ →L[ℝ] ℍ`. -/
noncomputable def evalMulRightCLM (a b : ℍ) : (ℍ →L[ℝ] ℍ) →L[ℝ] ℍ :=
  { toFun := fun L => L a * b
    map_add' := fun L₁ L₂ => by simp [add_mul]
    map_smul' := fun r L => by simp
    cont := ((ContinuousLinearMap.apply ℝ ℍ a).continuous).mul continuous_const }

/-- Right Cauchy–Fueter equation for `periodicKernel` off `ℤ`. -/
lemma periodicKernel_rightFueter {q : ℍ} (hq : ∀ m : ℤ, q ≠ (m : ℍ)) :
    ∑ α : Fin 4, fderiv ℝ periodicKernel q (qBasis α) * qBasis α = 0 := by
  have hfd := (hasFDerivAt_periodicKernel hq).fderiv
  rw [hfd]
  have hsumm := summable_kernelTermDeriv hq
  have heval : ∀ α : Fin 4,
      (∑' m : ℤ, kernelTermDeriv q m) (qBasis α) * qBasis α =
        ∑' m : ℤ, kernelTermDeriv q m (qBasis α) * qBasis α := by
    intro α
    exact (evalMulRightCLM (qBasis α) (qBasis α)).map_tsum hsumm
  have hsumm_α : ∀ α : Fin 4,
      Summable (fun m : ℤ => kernelTermDeriv q m (qBasis α) * qBasis α) := by
    intro α
    exact (evalMulRightCLM (qBasis α) (qBasis α)).summable hsumm
  calc
    ∑ α : Fin 4, (∑' m : ℤ, kernelTermDeriv q m) (qBasis α) * qBasis α
        = ∑ α : Fin 4, ∑' m : ℤ, kernelTermDeriv q m (qBasis α) * qBasis α := by
            apply Finset.sum_congr rfl; intro α _; exact heval α
    _ = ∑' m : ℤ, ∑ α : Fin 4, kernelTermDeriv q m (qBasis α) * qBasis α :=
            (Summable.tsum_finsetSum (fun α _ => hsumm_α α)).symm
    _ = ∑' _m : ℤ, (0 : ℍ) := by
            congr 1; funext m; exact kernelTermDeriv_rightFueter (hq m)
    _ = 0 := tsum_zero

/-- Regular part of `periodicKernel` near an integer `m₀ ∈ ℤ`. -/
noncomputable def regularPart (m₀ : ℤ) (q : ℍ) : ℍ :=
  ∑' m : ℤ, if m = m₀ then 0 else kernelTerm q m

lemma periodicKernel_eq_add_regularPart (m₀ : ℤ) (q : ℍ) :
    periodicKernel q = kernelTerm q m₀ + regularPart m₀ q := by
  unfold periodicKernel regularPart
  have hsumm := summable_kernelTerm_of_not_int q
  have hsplit : (fun m : ℤ => kernelTerm q m) =
      (fun m : ℤ => (if m = m₀ then kernelTerm q m else 0) +
        (if m = m₀ then 0 else kernelTerm q m)) := by
    funext m; split_ifs <;> simp
  have hs1 : Summable (fun m : ℤ => if m = m₀ then kernelTerm q m else 0) :=
    summable_of_ne_finset_zero (s := {m₀}) fun m hm => by
      simp only [Finset.mem_singleton] at hm
      simp [hm]
  have hs2 : Summable (fun m : ℤ => if m = m₀ then 0 else kernelTerm q m) := by
    refine hsumm.congr_cofinite ?_
    filter_upwards [(Set.finite_singleton m₀).compl_mem_cofinite] with m hm
    have hne : m ≠ m₀ := hm
    simp [hne]
  rw [hsplit, Summable.tsum_add hs1 hs2]
  simp [tsum_ite_eq]

lemma continuousAt_regularPart (m₀ : ℤ) : ContinuousAt (regularPart m₀) (m₀ : ℍ) := by
  set r : ℝ := 1 / 2
  set u : ℤ → ℝ := fun m =>
    if m = m₀ then 0 else ((((m - m₀).natAbs : ℝ) - 1 / 2) ^ 3)⁻¹
  have hu : Summable u := by
    have hdom : Summable (fun m : ℤ => (8 : ℝ) * (((|m - m₀| : ℝ) ^ 3)⁻¹)) := by
      have h1 : Summable (fun k : ℤ => ((|k| : ℝ) ^ 3)⁻¹) := summable_int_inv_pow (by norm_num)
      have h2 := h1.comp_injective (add_left_injective (-m₀))
      simpa [sub_eq_add_neg, add_comm] using h2.mul_left 8
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hdom
    · by_cases hm : m = m₀
      · simp [u, hm]
      · simp only [u, hm, ↓reduceIte]
        have hge1 : (1 : ℝ) ≤ ((m - m₀).natAbs : ℝ) := by
          have : 1 ≤ (m - m₀).natAbs := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((m - m₀).natAbs : ℝ) - 1 / 2 := by linarith
        positivity
    · by_cases hm : m = m₀
      · simp [u, hm]
      · simp only [u, hm, ↓reduceIte]
        have hcast : ((m - m₀).natAbs : ℝ) = |(m : ℝ) - (m₀ : ℝ)| := by
          rw [int_natAbs_cast_eq_abs, Int.cast_sub]
        have hge1 : (1 : ℝ) ≤ ((m - m₀).natAbs : ℝ) := by
          have : 1 ≤ (m - m₀).natAbs := by omega
          exact_mod_cast this
        have hhalf : ((m - m₀).natAbs : ℝ) / 2 ≤ ((m - m₀).natAbs : ℝ) - 1 / 2 := by linarith
        have hpos : (0 : ℝ) < ((m - m₀).natAbs : ℝ) / 2 := by linarith
        rw [← hcast]
        calc
          ((((m - m₀).natAbs : ℝ) - 1 / 2) ^ 3)⁻¹
              ≤ ((((m - m₀).natAbs : ℝ) / 2) ^ 3)⁻¹ :=
                inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hhalf 3)
          _ = 8 * (((m - m₀).natAbs : ℝ) ^ 3)⁻¹ := by
                field_simp [hpos.ne']
                ring
  have hcont_ball : ContinuousOn (regularPart m₀) (Metric.ball (m₀ : ℍ) r) := by
    have hunif : TendstoUniformlyOn
        (fun (s : Finset ℤ) q => ∑ m ∈ s, if m = m₀ then 0 else kernelTerm q m)
        (regularPart m₀) atTop (Metric.ball (m₀ : ℍ) r) := by
      refine tendstoUniformlyOn_tsum
        (f := fun m q => if m = m₀ then 0 else kernelTerm q m) hu fun m q hq => ?_
      by_cases hm : m = m₀
      · simp [u, hm]
      · simp only [u, hm, ↓reduceIte]
        rw [norm_kernelTerm]
        have hq_dist : ‖q - (m₀ : ℍ)‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, r] using hq
        have hm_norm : ‖(m₀ : ℍ) - (m : ℍ)‖ = ((m - m₀).natAbs : ℝ) := by
          have hsq : ‖(m₀ : ℍ) - (m : ℍ)‖ ^ 2 = ((m - m₀).natAbs : ℝ) ^ 2 := by
            rw [qNorm_sq, int_natAbs_cast_eq_abs, Int.cast_sub, sq_abs]
            simp
            ring
          nlinarith [norm_nonneg ((m₀ : ℍ) - (m : ℍ)), Nat.cast_nonneg (α := ℝ) (m - m₀).natAbs]
        have htri := norm_sub_norm_le ((m₀ : ℍ) - (m : ℍ)) ((m₀ : ℍ) - q)
        have hsub : ((m₀ : ℍ) - (m : ℍ)) - ((m₀ : ℍ) - q) = q - (m : ℍ) := by abel
        rw [hsub, hm_norm, norm_sub_rev (m₀ : ℍ) q] at htri
        have hge : ((m - m₀).natAbs : ℝ) - 1 / 2 ≤ ‖q - (m : ℍ)‖ := by linarith
        have hpos : (0 : ℝ) < ((m - m₀).natAbs : ℝ) - 1 / 2 := by
          have : 1 ≤ (m - m₀).natAbs := by omega
          have : (1 : ℝ) ≤ ((m - m₀).natAbs : ℝ) := by exact_mod_cast this
          linarith
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hge 3)
    refine hunif.continuousOn (Eventually.of_forall fun s => ?_).frequently
    refine continuousOn_finsetSum _ fun m _ => ?_
    by_cases hm : m = m₀
    · simp only [hm, ↓reduceIte]; exact continuousOn_const
    · simp only [hm, ↓reduceIte]
      intro q hq
      have hne : q ≠ (m : ℍ) := by
        intro heq
        have hq_dist : ‖q - (m₀ : ℍ)‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, r] using hq
        rw [heq] at hq_dist
        have hsq : ‖(m : ℍ) - (m₀ : ℍ)‖ ^ 2 = ((m - m₀).natAbs : ℝ) ^ 2 := by
          rw [qNorm_sq, int_natAbs_cast_eq_abs, Int.cast_sub, sq_abs]
          simp
        have hge1 : (1 : ℝ) ≤ ((m - m₀).natAbs : ℝ) := by
          have : 1 ≤ (m - m₀).natAbs := by omega
          exact_mod_cast this
        have hge : 1 ≤ ‖(m : ℍ) - (m₀ : ℍ)‖ := by
          nlinarith [norm_nonneg ((m : ℍ) - (m₀ : ℍ))]
        linarith
      exact (hasFDerivAt_kernelTerm hne).continuousAt.continuousWithinAt
  exact hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

/-- Integer periodicity of `periodicKernel`. -/
lemma periodicKernel_add_int (q : ℍ) (k : ℤ) :
    periodicKernel (q + (k : ℍ)) = periodicKernel q := by
  unfold periodicKernel
  have heq : (fun m : ℤ => kernelTerm (q + (k : ℍ)) m) =
      (fun m : ℤ => kernelTerm q (m - k)) := by
    funext m
    unfold kernelTerm
    have hsub : q + (k : ℍ) - (m : ℍ) = q - ((m - k : ℤ) : ℍ) := by
      push_cast; abel
    rw [hsub]
  rw [heq]
  exact (Equiv.subRight k).tsum_eq (fun m => kernelTerm q m)

/-- Elementary telescoping tail sum bound: `∑_{j ≥ K} 1 / j^3 ≤ 2 / K^2` for `K ≥ 1`. -/
lemma tsum_nat_inv_cube_tail (K : ℕ) (hK : 1 ≤ K) :
    ∑' j : ℕ, (((j + K : ℕ) : ℝ) ^ 3)⁻¹ ≤ 2 / (K : ℝ) ^ 2 := by
  have h1 : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (((j + K : ℕ) : ℝ) ^ 3)⁻¹ ≤
        1 / (K : ℝ) ^ 3 + (1 / (K : ℝ) ^ 2 - 1 / ((n + K : ℕ) : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_self, add_zero]
      positivity
    | succ n ih =>
      rw [Finset.sum_range_succ]
      cases n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_add, Nat.cast_one]
        have hpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        have hstep : 0 ≤ 1 / (K : ℝ) ^ 2 - 1 / (1 + (K : ℝ)) ^ 2 := by
          rw [sub_nonneg]
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
        have hinv : ((K : ℝ) ^ 3)⁻¹ = 1 / (K : ℝ) ^ 3 := (one_div _).symm
        linarith
      | succ m =>
        have hpos : (0 : ℝ) < ((m + 1 + K : ℕ) : ℝ) := by positivity
        have hge2 : (2 : ℝ) ≤ ((m + 1 + K : ℕ) : ℝ) := by
          have : 2 ≤ m + 1 + K := by omega
          exact_mod_cast this
        have hstep2 : (((m + 1 + K : ℕ) : ℝ) ^ 3)⁻¹ ≤
            1 / ((m + 1 + K : ℕ) : ℝ) ^ 2 - 1 / ((m + 1 + 1 + K : ℕ) : ℝ) ^ 2 := by
          set x : ℝ := ((m + 1 + K : ℕ) : ℝ)
          have hcast2 : ((m + 1 + 1 + K : ℕ) : ℝ) = x + 1 := by
            simp only [x]; push_cast; ring
          rw [hcast2]
          have hx0 : x ≠ 0 := by linarith
          have hx1 : x + 1 ≠ 0 := by linarith
          rw [div_sub_div _ _ (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1), le_div_iff₀ (by positivity)]
          have hprod : (x ^ 3)⁻¹ * (x ^ 2 * (x + 1) ^ 2) = (x + 1) ^ 2 / x := by
            field_simp [hx0]
          rw [hprod, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
  have hsumm : Summable (fun j : ℕ => (((j + K : ℕ) : ℝ) ^ 3)⁻¹) :=
    (summable_nat_add_iff K).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  have hbound : ∀ n : ℕ, ∑ j ∈ Finset.range n, (((j + K : ℕ) : ℝ) ^ 3)⁻¹ ≤ 2 / (K : ℝ) ^ 2 := by
    intro n
    have hn := h1 n
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hcube : 1 / (K : ℝ) ^ 3 ≤ 1 / (K : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have hnonneg : 0 ≤ 1 / ((n + K : ℕ) : ℝ) ^ 2 := by positivity
    have h2 : 1 / (K : ℝ) ^ 2 + 1 / (K : ℝ) ^ 2 = 2 / (K : ℝ) ^ 2 := by ring
    linarith
  exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hbound)

/-- Explicit equivalence reindexing `ℤ \ [-K, K+1]` as `ℕ ⊕ ℕ`. -/
def tailEquiv (K : ℕ) : ℕ ⊕ ℕ ≃ {m : ℤ // m ∉ Finset.Icc (-(K : ℤ)) ((K : ℤ) + 1)} where
  toFun
    | Sum.inl j => ⟨((j + K + 2 : ℕ) : ℤ), by simp only [Finset.mem_Icc]; omega⟩
    | Sum.inr j => ⟨-((j + K + 1 : ℕ) : ℤ), by simp only [Finset.mem_Icc]; omega⟩
  invFun x :=
    if (K : ℤ) + 2 ≤ x.val then Sum.inl (x.val - (K : ℤ) - 2).toNat
    else Sum.inr (-(x.val + (K : ℤ) + 1)).toNat
  left_inv x := by
    cases x with
    | inl j =>
      dsimp only
      have h : (K : ℤ) + 2 ≤ ((j + K + 2 : ℕ) : ℤ) := by omega
      rw [if_pos h]
      congr 1; omega
    | inr j =>
      dsimp only
      have h : ¬ (K : ℤ) + 2 ≤ -((j + K + 1 : ℕ) : ℤ) := by omega
      rw [if_neg h]
      congr 1; omega
  right_inv x := by
    rcases x with ⟨m, hm⟩
    have hnot : m < -(K : ℤ) ∨ (K : ℤ) + 1 < m := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      exact hm
    dsimp only
    split_ifs with h
    · apply Subtype.ext; dsimp only; omega
    · apply Subtype.ext; dsimp only; omega

/-- Explicit equivalence splitting `ℤ` into `{1, 2, ...}` and `{0, -1, -2, ...}`. -/
def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl j => ((j + 1 : ℕ) : ℤ)
    | Sum.inr j => -((j : ℕ) : ℤ)
  invFun m := if 1 ≤ m then Sum.inl (m - 1).toNat else Sum.inr (-m).toNat
  left_inv x := by
    cases x with
    | inl j =>
      dsimp only
      have h : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by omega
      rw [if_pos h]
      congr 1; omega
    | inr j =>
      dsimp only
      have h : ¬ (1 : ℤ) ≤ -((j : ℕ) : ℤ) := by omega
      rw [if_neg h]
      congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs with h
    · dsimp only; omega
    · dsimp only; omega

/-- Uniform imaginary-part decay: for `imNormSq q ≥ 1`, `‖periodicKernel q‖ ≤ 10 / imNormSq q`. -/
lemma norm_periodicKernel_le_of_imNormSq_ge_one {q : ℍ} (hy : 1 ≤ imNormSq q) :
    ‖periodicKernel q‖ ≤ 10 / imNormSq q := by
  set k : ℤ := ⌊q.re⌋
  set q' : ℍ := q + ((-k : ℤ) : ℍ)
  have hper : periodicKernel q = periodicKernel q' := (periodicKernel_add_int q (-k)).symm
  rw [hper]
  have hq'_re : q'.re = q.re - (k : ℝ) := by
    simp only [q']
    change q.re + ((-k : ℤ) : ℝ) = q.re - (k : ℝ)
    push_cast; ring
  have hre0 : 0 ≤ q'.re := by
    rw [hq'_re]; linarith [Int.floor_le q.re]
  have hre1 : q'.re < 1 := by
    rw [hq'_re]; linarith [Int.lt_floor_add_one q.re]
  have him : imNormSq q' = imNormSq q := by simp [q', imNormSq]
  obtain ⟨y, hy_ge1, hy_sq⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ 2 = imNormSq q :=
    ⟨Real.sqrt (imNormSq q),
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hy),
      Real.sq_sqrt (by linarith)⟩
  obtain ⟨K, hK_ge_y, hK_le⟩ : ∃ K : ℕ, y ≤ (K : ℝ) ∧ (K : ℝ) ≤ y + 1 :=
    ⟨⌈y⌉₊, Nat.le_ceil y, le_of_lt (Nat.ceil_lt_add_one (by linarith : 0 ≤ y))⟩
  have hK_ge1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans hy_ge1 hK_ge_y
    exact_mod_cast this
  have hsumm := summable_kernelTerm_of_not_int q'
  have hnorm_le : ‖periodicKernel q'‖ ≤ ∑' m : ℤ, ‖kernelTerm q' m‖ :=
    norm_tsum_le_tsum_norm hsumm.norm
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) ((K : ℤ) + 1)
  have hsplit : ∑' m : ℤ, ‖kernelTerm q' m‖ =
      (∑ m ∈ S, ‖kernelTerm q' m‖) +
      (∑' m : ℤ, if m ∈ S then 0 else ‖kernelTerm q' m‖) := by
    have hs1 : Summable (fun m : ℤ => if m ∈ S then ‖kernelTerm q' m‖ else 0) :=
      summable_of_ne_finset_zero (s := S) fun m hm => by simp [hm]
    have hs2 : Summable (fun m : ℤ => if m ∈ S then 0 else ‖kernelTerm q' m‖) := by
      refine hsumm.norm.congr_cofinite ?_
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with m hm
      have hnot : m ∉ S := hm
      simp [hnot]
    have heq : (fun m : ℤ => ‖kernelTerm q' m‖) =
        (fun m : ℤ => (if m ∈ S then ‖kernelTerm q' m‖ else 0) +
          (if m ∈ S then 0 else ‖kernelTerm q' m‖)) := by
      funext m; split_ifs <;> simp
    rw [heq, Summable.tsum_add hs1 hs2]
    congr 1
    rw [tsum_eq_sum (s := S) (fun m hm => by simp [hm])]
    apply Finset.sum_congr rfl
    intro m hm; simp [hm]
  have hmid : ∑ m ∈ S, ‖kernelTerm q' m‖ ≤ (2 * (K : ℝ) + 2) / y ^ 3 := by
    have hterm : ∀ m ∈ S, ‖kernelTerm q' m‖ ≤ (y ^ 3)⁻¹ := by
      intro m _
      rw [norm_kernelTerm]
      have hge : y ≤ ‖q' - (m : ℍ)‖ := by
        have hsq : y ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
          rw [qNorm_sq_sub_int, him, hy_sq]
          linarith [sq_nonneg (q'.re - (m : ℝ))]
        nlinarith [norm_nonneg (q' - (m : ℍ))]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hge 3)
    calc
      ∑ m ∈ S, ‖kernelTerm q' m‖ ≤ ∑ _m ∈ S, (y ^ 3)⁻¹ := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (y ^ 3)⁻¹ := by simp
      _ = (2 * (K : ℝ) + 2) / y ^ 3 := by
          have hcard : S.card = 2 * K + 2 := by
            simp only [S, Int.card_Icc]
            omega
          rw [hcard]
          push_cast
          ring
  have htail_le : (∑' m : ℤ, if m ∈ S then 0 else ‖kernelTerm q' m‖) ≤ 4 / y ^ 2 := by
    let posTail : ℕ → ℝ := fun j => ‖kernelTerm q' ((j + K + 2 : ℕ) : ℤ)‖
    let negTail : ℕ → ℝ := fun j => ‖kernelTerm q' (-((j + K + 1 : ℕ) : ℤ))‖
    have hpos_le : ∀ j : ℕ, posTail j ≤ (((j + K : ℕ) : ℝ) ^ 3)⁻¹ := by
      intro j
      simp only [posTail, norm_kernelTerm]
      set m : ℤ := ((j + K + 2 : ℕ) : ℤ)
      have hge : ((j + K : ℕ) : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
        have hm_cast : (m : ℝ) = ((j + K : ℕ) : ℝ) + 2 := by simp [m]
        have hre : ((j + K : ℕ) : ℝ) ≤ -(q'.re - (m : ℝ)) := by linarith
        have hsq : ((j + K : ℕ) : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
          rw [qNorm_sq_sub_int]
          have : ((j + K : ℕ) : ℝ) ^ 2 ≤ (q'.re - (m : ℝ)) ^ 2 := by nlinarith
          linarith [imNormSq_nonneg q']
        nlinarith [norm_nonneg (q' - (m : ℍ))]
      have hpos : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by
        have : 0 < j + K := by omega
        exact_mod_cast this
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hge 3)
    have hneg_le : ∀ j : ℕ, negTail j ≤ (((j + K : ℕ) : ℝ) ^ 3)⁻¹ := by
      intro j
      simp only [negTail, norm_kernelTerm]
      set m : ℤ := -((j + K + 1 : ℕ) : ℤ)
      have hge : ((j + K : ℕ) : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
        have hm_cast : (m : ℝ) = -(((j + K : ℕ) : ℝ) + 1) := by simp [m]
        have hre : ((j + K : ℕ) : ℝ) ≤ q'.re - (m : ℝ) := by linarith
        have hsq : ((j + K : ℕ) : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
          rw [qNorm_sq_sub_int]
          have : ((j + K : ℕ) : ℝ) ^ 2 ≤ (q'.re - (m : ℝ)) ^ 2 := by nlinarith
          linarith [imNormSq_nonneg q']
        nlinarith [norm_nonneg (q' - (m : ℍ))]
      have hpos : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by
        have : 0 < j + K := by omega
        exact_mod_cast this
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hge 3)
    have h3 : Summable (fun j : ℕ => (((j + K : ℕ) : ℝ) ^ 3)⁻¹) :=
      (summable_nat_add_iff K).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    have hsp : Summable posTail := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos_le h3
    have hsn : Summable negTail := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg_le h3
    have htsum_eq : (∑' m : ℤ, if m ∈ S then 0 else ‖kernelTerm q' m‖) =
        (∑' j : ℕ, posTail j) + (∑' j : ℕ, negTail j) := by
      have h1 : (∑' m : ℤ, if m ∈ S then 0 else ‖kernelTerm q' m‖) =
          ∑' x : {m : ℤ // m ∉ S}, ‖kernelTerm q' x.val‖ := by
        rw [← tsum_subtype_eq_of_support_subset (s := {m : ℤ | m ∉ S})]
        · congr 1; funext ⟨m, hm⟩; simp [show m ∉ S from hm]
        · intro m hm
          simp only [Function.mem_support] at hm
          by_contra hmem
          simp only [Set.mem_ofPred_eq, not_not] at hmem
          simp [hmem] at hm
      have h2 := (tailEquiv K).tsum_eq (fun x : {m : ℤ // m ∉ S} => ‖kernelTerm q' x.val‖)
      rw [h1, ← h2]
      exact Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => ‖kernelTerm q' (tailEquiv K x).val‖) hsp hsn
    have hp_le : ∑' j : ℕ, posTail j ≤ 2 / (K : ℝ) ^ 2 :=
      le_trans (hsp.tsum_le_tsum hpos_le h3) (tsum_nat_inv_cube_tail K hK_ge1)
    have hn_le : ∑' j : ℕ, negTail j ≤ 2 / (K : ℝ) ^ 2 :=
      le_trans (hsn.tsum_le_tsum hneg_le h3) (tsum_nat_inv_cube_tail K hK_ge1)
    have h4K : 4 / (K : ℝ) ^ 2 ≤ 4 / y ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by linarith) hK_ge_y 2
    have hsum2 : 2 / (K : ℝ) ^ 2 + 2 / (K : ℝ) ^ 2 = 4 / (K : ℝ) ^ 2 := by ring
    rw [htsum_eq]
    linarith
  have hmid_le : (2 * (K : ℝ) + 2) / y ^ 3 ≤ 6 / y ^ 2 := by
    have hnum : 2 * (K : ℝ) + 2 ≤ 6 * y := by linarith
    have hpos3 : (0 : ℝ) < y ^ 3 := by positivity
    calc
      (2 * (K : ℝ) + 2) / y ^ 3 ≤ (6 * y) / y ^ 3 :=
        div_le_div_of_nonneg_right hnum hpos3.le
      _ = 6 / y ^ 2 := by
        have hy_ne : y ≠ 0 := by linarith
        field_simp [hy_ne]
  have h64 : 6 / y ^ 2 + 4 / y ^ 2 = 10 / y ^ 2 := by ring
  rw [← hy_sq]
  linarith

/-- Uniform bound on any half-integer vertical hyperplane `q.re = n + 1/2` (`n : ℤ`). -/
lemma norm_periodicKernel_le_on_half_int {q : ℍ} {n : ℤ} (hq : q.re = (n : ℝ) + 1 / 2) :
    ‖periodicKernel q‖ ≤ 50 / (1 + imNormSq q) := by
  by_cases hy : 1 ≤ imNormSq q
  · have h1 := norm_periodicKernel_le_of_imNormSq_ge_one hy
    have h2 : 10 / imNormSq q ≤ 20 / (1 + imNormSq q) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h3 : 20 / (1 + imNormSq q) ≤ 50 / (1 + imNormSq q) :=
      div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  · push Not at hy
    set q' : ℍ := q + ((-n : ℤ) : ℍ)
    have hper : periodicKernel q = periodicKernel q' := (periodicKernel_add_int q (-n)).symm
    rw [hper]
    have hre' : q'.re = 1 / 2 := by
      simp only [q']
      change q.re + ((-n : ℤ) : ℝ) = 1 / 2
      rw [hq]; push_cast; ring
    have hsumm := summable_kernelTerm_of_not_int q'
    have hnorm_le : ‖periodicKernel q'‖ ≤ ∑' m : ℤ, ‖kernelTerm q' m‖ :=
      norm_tsum_le_tsum_norm hsumm.norm
    have hpos_b : ∀ j : ℕ, ‖kernelTerm q' ((j + 1 : ℕ) : ℤ)‖ ≤
        if j = 0 then 8 else (((j : ℕ) : ℝ) ^ 3)⁻¹ := by
      intro j
      rw [norm_kernelTerm]
      set m : ℤ := ((j + 1 : ℕ) : ℤ)
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        have hge : (1 / 2 : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
            rw [qNorm_sq_sub_int, hre']
            have hm1 : (m : ℝ) = 1 := by simp [m]
            rw [hm1]
            nlinarith [imNormSq_nonneg q']
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hsq
        have := inv_anti₀ (by norm_num : (0 : ℝ) < (1 / 2) ^ 3)
          (pow_le_pow_left₀ (by norm_num) hge 3)
        norm_num at this ⊢
        exact this
      · simp only [hj, ↓reduceIte]
        have hge : (j : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
          have hsq : (j : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
            rw [qNorm_sq_sub_int, hre']
            have hm_cast : (m : ℝ) = (j : ℝ) + 1 := by simp [m]
            rw [hm_cast]
            nlinarith [imNormSq_nonneg q']
          nlinarith [norm_nonneg (q' - (m : ℍ))]
        have hpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hge 3)
    have hneg_b : ∀ j : ℕ, ‖kernelTerm q' (-((j : ℕ) : ℤ))‖ ≤
        if j = 0 then 8 else (((j : ℕ) : ℝ) ^ 3)⁻¹ := by
      intro j
      rw [norm_kernelTerm]
      set m : ℤ := -((j : ℕ) : ℤ)
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        have hge : (1 / 2 : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
          have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
            rw [qNorm_sq_sub_int, hre']
            have hm0 : (m : ℝ) = 0 := by simp [m]
            rw [hm0]
            nlinarith [imNormSq_nonneg q']
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hsq
        have := inv_anti₀ (by norm_num : (0 : ℝ) < (1 / 2) ^ 3)
          (pow_le_pow_left₀ (by norm_num) hge 3)
        norm_num at this ⊢
        exact this
      · simp only [hj, ↓reduceIte]
        have hge : (j : ℝ) ≤ ‖q' - (m : ℍ)‖ := by
          have hsq : (j : ℝ) ^ 2 ≤ ‖q' - (m : ℍ)‖ ^ 2 := by
            rw [qNorm_sq_sub_int, hre']
            have hm_cast : (m : ℝ) = -(j : ℝ) := by simp [m]
            rw [hm_cast]
            nlinarith [imNormSq_nonneg q']
          nlinarith [norm_nonneg (q' - (m : ℍ))]
        have hpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hge 3)
    let maj : ℕ → ℝ := fun j => if j = 0 then 8 else (((j : ℕ) : ℝ) ^ 3)⁻¹
    have hmaj_summ : Summable maj := by
      have h3 : Summable (fun j : ℕ => (((j : ℕ) : ℝ) ^ 3)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      refine h3.congr_cofinite ?_
      filter_upwards [(Set.finite_singleton (0 : ℕ)).compl_mem_cofinite] with j hj
      have hne : j ≠ 0 := hj
      simp [maj, hne]
    have hmaj_le : ∑' j : ℕ, maj j ≤ 10 := by
      rw [hmaj_summ.tsum_eq_zero_add]
      have htail : ∑' j : ℕ, maj (j + 1) ≤ 2 := by
        have h1 := tsum_nat_inv_cube_tail 1 le_rfl
        simpa [maj] using h1
      have h0 : maj 0 = 8 := by simp [maj]
      linarith
    have hsp : Summable (fun j : ℕ => ‖kernelTerm q' ((j + 1 : ℕ) : ℤ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpos_b hmaj_summ
    have hsn : Summable (fun j : ℕ => ‖kernelTerm q' (-((j : ℕ) : ℤ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hneg_b hmaj_summ
    have htot : ∑' m : ℤ, ‖kernelTerm q' m‖ ≤ 20 := by
      rw [← intSplitEquiv.tsum_eq (fun m => ‖kernelTerm q' m‖)]
      rw [Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => ‖kernelTerm q' (intSplitEquiv x)‖) hsp hsn]
      have hp : ∑' j : ℕ, ‖kernelTerm q' (intSplitEquiv (Sum.inl j))‖ ≤ ∑' j : ℕ, maj j :=
        hsp.tsum_le_tsum hpos_b hmaj_summ
      have hn : ∑' j : ℕ, ‖kernelTerm q' (intSplitEquiv (Sum.inr j))‖ ≤ ∑' j : ℕ, maj j :=
        hsn.tsum_le_tsum hneg_b hmaj_summ
      linarith
    have hfinal : (20 : ℝ) ≤ 50 / (1 + imNormSq q) := by
      rw [le_div_iff₀ (by linarith [imNormSq_nonneg q])]
      linarith
    linarith


noncomputable section

local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

/-- Clamp a real number into `[0, 1]`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

lemma clamp01_nonneg (s : ℝ) : 0 ≤ clamp01 s := le_max_left _ _

lemma clamp01_le_one (s : ℝ) : clamp01 s ≤ 1 := max_le (by norm_num) (min_le_left _ _)

lemma clamp01_eq_zero {s : ℝ} (hs : s ≤ 0) : clamp01 s = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left hs]

lemma clamp01_eq_one {s : ℝ} (hs : 1 ≤ s) : clamp01 s = 1 := by
  unfold clamp01
  rw [min_eq_left hs, max_eq_right (by norm_num)]

lemma clamp01_eq_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : clamp01 s = s := by
  unfold clamp01
  rw [min_eq_right hs1, max_eq_right hs0]

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Smooth `C¹` cubic Hermite cutoff transitioning from `0` on `(-∞, r₁]` to `1` on `[r₂, ∞)`. -/
def radialCutoff (r₁ r₂ t : ℝ) : ℝ :=
  let s := clamp01 ((t - r₁) / (r₂ - r₁))
  3 * s ^ 2 - 2 * s ^ 3

/-- Continuous derivative of `radialCutoff r₁ r₂`. -/
def radialCutoffDeriv (r₁ r₂ t : ℝ) : ℝ :=
  let s := clamp01 ((t - r₁) / (r₂ - r₁))
  6 * s * (1 - s) / (r₂ - r₁)

lemma continuous_radialCutoff (r₁ r₂ : ℝ) : Continuous (radialCutoff r₁ r₂) := by
  unfold radialCutoff
  have hs : Continuous (fun t : ℝ => clamp01 ((t - r₁) / (r₂ - r₁))) :=
    continuous_clamp01.comp ((continuous_id.sub continuous_const).div_const _)
  exact (continuous_const.mul (hs.pow 2)).sub (continuous_const.mul (hs.pow 3))

lemma continuous_radialCutoffDeriv (r₁ r₂ : ℝ) : Continuous (radialCutoffDeriv r₁ r₂) := by
  unfold radialCutoffDeriv
  have hs : Continuous (fun t : ℝ => clamp01 ((t - r₁) / (r₂ - r₁))) :=
    continuous_clamp01.comp ((continuous_id.sub continuous_const).div_const _)
  exact ((continuous_const.mul hs).mul (continuous_const.sub hs)).div_const _

lemma radialCutoff_eq_zero_of_le {r₁ r₂ t : ℝ} (h : r₁ < r₂) (ht : t ≤ r₁) :
    radialCutoff r₁ r₂ t = 0 := by
  unfold radialCutoff
  have hs : (t - r₁) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [clamp01_eq_zero hs]

lemma radialCutoff_eq_one_of_ge {r₁ r₂ t : ℝ} (h : r₁ < r₂) (ht : r₂ ≤ t) :
    radialCutoff r₁ r₂ t = 1 := by
  unfold radialCutoff
  have hs : 1 ≤ (t - r₁) / (r₂ - r₁) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  simp [clamp01_eq_one hs]
  norm_num

lemma radialCutoffDeriv_eq_zero_of_le {r₁ r₂ t : ℝ} (h : r₁ < r₂) (ht : t ≤ r₁) :
    radialCutoffDeriv r₁ r₂ t = 0 := by
  unfold radialCutoffDeriv
  have hs : (t - r₁) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [clamp01_eq_zero hs]

lemma radialCutoffDeriv_eq_zero_of_ge {r₁ r₂ t : ℝ} (h : r₁ < r₂) (ht : r₂ ≤ t) :
    radialCutoffDeriv r₁ r₂ t = 0 := by
  unfold radialCutoffDeriv
  have hs : 1 ≤ (t - r₁) / (r₂ - r₁) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  simp [clamp01_eq_one hs]

lemma radialCutoffDeriv_nonneg {r₁ r₂ : ℝ} (h : r₁ < r₂) (t : ℝ) :
    0 ≤ radialCutoffDeriv r₁ r₂ t := by
  unfold radialCutoffDeriv
  set s := clamp01 ((t - r₁) / (r₂ - r₁))
  have hs0 : 0 ≤ s := clamp01_nonneg _
  have hs1 : 0 ≤ 1 - s := by linarith [clamp01_le_one ((t - r₁) / (r₂ - r₁))]
  have hd : 0 < r₂ - r₁ := by linarith
  positivity

private lemma hasDerivAt_hermitePoly {r₁ r₂ : ℝ} (h : r₁ < r₂) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => 3 * ((x - r₁) / (r₂ - r₁)) ^ 2 - 2 * ((x - r₁) / (r₂ - r₁)) ^ 3)
      (6 * ((t - r₁) / (r₂ - r₁)) * (1 - (t - r₁) / (r₂ - r₁)) / (r₂ - r₁)) t := by
  have hd : r₂ - r₁ ≠ 0 := by linarith
  have hs : HasDerivAt (fun x : ℝ => (x - r₁) / (r₂ - r₁)) (1 / (r₂ - r₁)) t := by
    simpa using ((hasDerivAt_id t).sub_const r₁).div_const (r₂ - r₁)
  have h2 := (hs.pow 2).const_mul 3
  have h3 := (hs.pow 3).const_mul 2
  have hsub := h2.sub h3
  have hd_eq :
      3 * ((2 : ℕ) * ((t - r₁) / (r₂ - r₁)) ^ (2 - 1) * (1 / (r₂ - r₁))) -
        2 * ((3 : ℕ) * ((t - r₁) / (r₂ - r₁)) ^ (3 - 1) * (1 / (r₂ - r₁))) =
      6 * ((t - r₁) / (r₂ - r₁)) * (1 - (t - r₁) / (r₂ - r₁)) / (r₂ - r₁) := by
    push_cast
    ring
  rw [hd_eq] at hsub
  exact hsub

lemma hasDerivAt_radialCutoff {r₁ r₂ : ℝ} (h : r₁ < r₂) (t : ℝ) :
    HasDerivAt (radialCutoff r₁ r₂) (radialCutoffDeriv r₁ r₂ t) t := by
  have hpoly := hasDerivAt_hermitePoly h t
  by_cases h1 : t < r₁
  · rw [radialCutoffDeriv_eq_zero_of_le h h1.le]
    have hev : radialCutoff r₁ r₂ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact radialCutoff_eq_zero_of_le h (le_of_lt hx)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : r₂ < t
    · rw [radialCutoffDeriv_eq_zero_of_ge h h2.le]
      have hev : radialCutoff r₁ r₂ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h2] with x hx
        exact radialCutoff_eq_one_of_ge h (le_of_lt hx)
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases heq1 : t = r₁
      · rw [heq1]
        rw [radialCutoffDeriv_eq_zero_of_le h le_rfl]
        have hL : HasDerivWithinAt (radialCutoff r₁ r₂) 0 (Set.Iic r₁) r₁ := by
          refine (hasDerivWithinAt_const r₁ (Set.Iic r₁) (0 : ℝ)).congr
            (fun x hx => radialCutoff_eq_zero_of_le h hx) (radialCutoff_eq_zero_of_le h le_rfl)
        have hR : HasDerivWithinAt (radialCutoff r₁ r₂) 0 (Set.Ici r₁) r₁ := by
          have hp0 : HasDerivAt
              (fun x : ℝ => 3 * ((x - r₁) / (r₂ - r₁)) ^ 2 - 2 * ((x - r₁) / (r₂ - r₁)) ^ 3)
              0 r₁ := by
            rw [heq1] at hpoly
            simpa using hpoly
          refine hp0.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · have hmem : Set.Ico r₁ r₂ ∈ 𝓝[≥] r₁ := Ico_mem_nhdsGE h
            filter_upwards [hmem] with x hx
            unfold radialCutoff
            have hs0 : 0 ≤ (x - r₁) / (r₂ - r₁) :=
              div_nonneg (by linarith [hx.1]) (by linarith)
            have hs1 : (x - r₁) / (r₂ - r₁) ≤ 1 := by
              rw [div_le_one (by linarith)]
              linarith [hx.2]
            rw [clamp01_eq_self hs0 hs1]
          · simp [radialCutoff_eq_zero_of_le h le_rfl]
        have hunion := hL.union hR
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · by_cases heq2 : t = r₂
        · rw [heq2]
          rw [radialCutoffDeriv_eq_zero_of_ge h le_rfl]
          have hR : HasDerivWithinAt (radialCutoff r₁ r₂) 0 (Set.Ici r₂) r₂ := by
            refine (hasDerivWithinAt_const r₂ (Set.Ici r₂) (1 : ℝ)).congr
              (fun x hx => radialCutoff_eq_one_of_ge h hx) (radialCutoff_eq_one_of_ge h le_rfl)
          have hL : HasDerivWithinAt (radialCutoff r₁ r₂) 0 (Set.Iic r₂) r₂ := by
            have hd : r₂ - r₁ ≠ 0 := by linarith
            have hp0 : HasDerivAt
                (fun x : ℝ => 3 * ((x - r₁) / (r₂ - r₁)) ^ 2 - 2 * ((x - r₁) / (r₂ - r₁)) ^ 3)
                0 r₂ := by
              rw [heq2] at hpoly
              simpa [div_self hd] using hpoly
            refine hp0.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
            · have hmem : Set.Ioc r₁ r₂ ∈ 𝓝[≤] r₂ := Ioc_mem_nhdsLE h
              filter_upwards [hmem] with x hx
              unfold radialCutoff
              have hs0 : 0 ≤ (x - r₁) / (r₂ - r₁) :=
                div_nonneg (by linarith [hx.1]) (by linarith)
              have hs1 : (x - r₁) / (r₂ - r₁) ≤ 1 := by
                rw [div_le_one (by linarith)]
                linarith [hx.2]
              rw [clamp01_eq_self hs0 hs1]
            · simp [radialCutoff_eq_one_of_ge h le_rfl, div_self hd]
              norm_num
          have hunion := hL.union hR
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hlt1 : r₁ < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm heq1)
          have hlt2 : t < r₂ := lt_of_le_of_ne (not_lt.mp h2) heq2
          have hs0 : 0 ≤ (t - r₁) / (r₂ - r₁) := div_nonneg (by linarith) (by linarith)
          have hs1 : (t - r₁) / (r₂ - r₁) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          have hd_eq : radialCutoffDeriv r₁ r₂ t =
              6 * ((t - r₁) / (r₂ - r₁)) * (1 - (t - r₁) / (r₂ - r₁)) / (r₂ - r₁) := by
            unfold radialCutoffDeriv
            rw [clamp01_eq_self hs0 hs1]
          rw [hd_eq]
          refine hpoly.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hlt1 hlt2] with x hx
          unfold radialCutoff
          have hxs0 : 0 ≤ (x - r₁) / (r₂ - r₁) := div_nonneg (by linarith [hx.1]) (by linarith)
          have hxs1 : (x - r₁) / (r₂ - r₁) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith [hx.2]
          rw [clamp01_eq_self hxs0 hxs1]

lemma integral_radialCutoffDeriv {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    ∫ t in Set.Ioo r₁ r₂, radialCutoffDeriv r₁ r₂ t = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := radialCutoff r₁ r₂)
    (fun x _ => hasDerivAt_radialCutoff h x)
    ((continuous_radialCutoffDeriv r₁ r₂).intervalIntegrable r₁ r₂)]
  rw [radialCutoff_eq_one_of_ge h le_rfl, radialCutoff_eq_zero_of_le h le_rfl, sub_zero]

/-- Derivative of `q ↦ radialCutoff r₁ r₂ ‖q - c‖` on `ℍ`. -/
def radialBumpDeriv (c : ℍ) (r₁ r₂ : ℝ) (q : ℍ) : ℍ →L[ℝ] ℝ :=
  (radialCutoffDeriv r₁ r₂ ‖q - c‖ * ‖q - c‖⁻¹) • innerSL ℝ (q - c)

lemma hasFDerivAt_norm_sub {q c : ℍ} (hq : q ≠ c) :
    HasFDerivAt (fun x : ℍ => ‖x - c‖) (‖q - c‖⁻¹ • innerSL ℝ (q - c)) q := by
  set z : ℍ := q - c
  have hz : z ≠ 0 := sub_ne_zero.mpr hq
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsub : HasFDerivAt (fun x : ℍ => x - c) (ContinuousLinearMap.id ℝ ℍ) q :=
    (hasFDerivAt_id q).sub_const c
  have hsq : HasFDerivAt (fun x : ℍ => ‖x - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) q := by
    have h1 := HasFDerivAt.inner ℝ hsub hsub
    simp only [real_inner_self_eq_norm_sq] at h1
    have hd : fderivInnerCLM ℝ (z, z) ∘SL
        (ContinuousLinearMap.id ℝ ℍ).prod (ContinuousLinearMap.id ℝ ℍ) = (2 : ℝ) • innerSL ℝ z := by
      apply ContinuousLinearMap.ext
      intro h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, two_smul, add_apply,
        innerSL_apply_apply, z]
      rw [real_inner_comm (q - c) h]
    rwa [hd] at h1
  have hsqrt := Real.hasDerivAt_sqrt (by positivity : ‖z‖ ^ 2 ≠ 0)
  have hcomp := hsqrt.comp_hasFDerivAt q hsq
  have hfn : (Real.sqrt ∘ fun x : ℍ => ‖x - c‖ ^ 2) = fun x : ℍ => ‖x - c‖ := by
    funext x
    exact Real.sqrt_sq (norm_nonneg _)
  have hd : (1 / (2 * Real.sqrt (‖z‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ z) = ‖z‖⁻¹ • innerSL ℝ z := by
    rw [Real.sqrt_sq hn.le, smul_smul]
    congr 1
    field_simp [hn.ne']
  rw [hfn, hd] at hcomp
  exact hcomp

lemma hasFDerivAt_radialCutoff_norm {c : ℍ} {r₁ r₂ : ℝ} (hr1 : 0 < r₁) (h : r₁ < r₂) (q : ℍ) :
    HasFDerivAt (fun x : ℍ => radialCutoff r₁ r₂ ‖x - c‖) (radialBumpDeriv c r₁ r₂ q) q := by
  by_cases hq : q = c
  · rw [hq]
    have hd0 : radialBumpDeriv c r₁ r₂ c = 0 := by
      unfold radialBumpDeriv
      simp [radialCutoffDeriv_eq_zero_of_le h hr1.le]
    rw [hd0]
    have hev : (fun x : ℍ => radialCutoff r₁ r₂ ‖x - c‖) =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds c hr1] with x hx
      have hlt : ‖x - c‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      exact radialCutoff_eq_zero_of_le h hlt.le
    exact (hasFDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev
  · have hcomp := (hasDerivAt_radialCutoff h ‖q - c‖).comp_hasFDerivAt q (hasFDerivAt_norm_sub hq)
    simpa [radialBumpDeriv, Function.comp_def, smul_smul] using hcomp

/-- Continuous linear equivalence `(Fin 4 → ℝ) ≃L[ℝ] ℍ`. -/
def quatEquivCLM : (Fin 4 → ℝ) ≃L[ℝ] ℍ :=
  quatEquiv.toContinuousLinearEquiv

lemma finrank_quat : Module.finrank ℝ ℍ = 4 := by
  rw [← quatEquiv.finrank_eq, Module.finrank_fin_fun]

lemma isAddHaarMeasure_map_quatEquiv :
    (Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))).IsAddHaarMeasure := by
  refine Measure.isAddHaarMeasure_map (volume : Measure (Fin 4 → ℝ))
    quatEquivCLM.toAddMonoidHom quatEquivCLM.continuous quatEquivCLM.surjective ?_
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs ⊢
  rcases hs with ⟨K, hK, hKs⟩
  refine ⟨quatEquivCLM ⁻¹' K, quatEquivCLM.toHomeomorph.isProperMap.isCompact_preimage hK, ?_⟩
  intro x hx
  exact hKs hx

/-- Positive Haar scaling factor relating Lebesgue measure on `Fin 4 → ℝ` and `volume : Measure ℍ`. -/
def quatHaarFactor : ℝ :=
  ((Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))).addHaarScalarFactor
    (volume : Measure ℍ) : ℝ)

lemma quatHaarFactor_pos : 0 < quatHaarFactor := by
  have : (Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))).IsAddHaarMeasure :=
    isAddHaarMeasure_map_quatEquiv
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))) (volume : Measure ℍ)
  exact_mod_cast hpos

lemma map_quatEquiv_volume :
    Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ)) =
      ((Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))).addHaarScalarFactor
        (volume : Measure ℍ)) • (volume : Measure ℍ) := by
  have : (Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))).IsAddHaarMeasure :=
    isAddHaarMeasure_map_quatEquiv
  exact Measure.isAddLeftInvariant_eq_smul
    (Measure.map quatEquivCLM (volume : Measure (Fin 4 → ℝ))) (volume : Measure ℍ)

lemma integral_quatEquiv_eq (h : ℍ → ℍ) (hh : Continuous h) :
    ∫ x : Fin 4 → ℝ, h (quatEquiv x) = quatHaarFactor • ∫ q : ℍ, h q := by
  have hmap := integral_map quatEquivCLM.continuous.measurable.aemeasurable
    (hh.aestronglyMeasurable (μ := Measure.map quatEquivCLM volume))
  have hcoe : (fun x : Fin 4 → ℝ => h (quatEquiv x)) = (fun x => h (quatEquivCLM x)) := rfl
  rw [hcoe, ← hmap, map_quatEquiv_volume, integral_smul_nnreal_measure]
  rfl

lemma toSphere_univ_pos : 0 < (volume : Measure ℍ).toSphere.real Set.univ := by
  have hval : (volume : Measure ℍ).toSphere Set.univ =
      (4 : ENNReal) * (volume : Measure ℍ) (Metric.ball 0 1) := by
    have h := Measure.toSphere_apply_univ (volume : Measure ℍ)
    rw [finrank_quat] at h
    simpa using h
  have hpos : 0 < (volume : Measure ℍ) (Metric.ball 0 1) :=
    Metric.measure_ball_pos (volume : Measure ℍ) 0 zero_lt_one
  have hlt : (volume : Measure ℍ) (Metric.ball 0 1) < ⊤ :=
    measure_ball_lt_top
  rw [Measure.real, hval, ENNReal.toReal_mul]
  have h4 : ((4 : ENNReal)).toReal = 4 := by norm_num
  rw [h4]
  have hrpos : 0 < ((volume : Measure ℍ) (Metric.ball 0 1)).toReal :=
    ENNReal.toReal_pos hpos.ne' hlt.ne
  positivity

/-- Shell divergence integrand supported on the annulus `r₁ ≤ ‖q - c‖ ≤ r₂`. -/
def shellTerm (f : ℍ → ℍ) (c : ℍ) (r₁ r₂ : ℝ) (q : ℍ) : ℍ :=
  radialCutoffDeriv r₁ r₂ ‖q - c‖ • (periodicKernel q * (‖q - c‖⁻¹ • (q - c)) * f q)

lemma shellTerm_eq_zero_of_le {f : ℍ → ℍ} {c : ℍ} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {q : ℍ} (hq : ‖q - c‖ ≤ r₁) : shellTerm f c r₁ r₂ q = 0 := by
  simp [shellTerm, radialCutoffDeriv_eq_zero_of_le h hq]

lemma shellTerm_eq_zero_of_ge {f : ℍ → ℍ} {c : ℍ} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {q : ℍ} (hq : r₂ ≤ ‖q - c‖) : shellTerm f c r₁ r₂ q = 0 := by
  simp [shellTerm, radialCutoffDeriv_eq_zero_of_ge h hq]

lemma continuous_shellTerm {f : ℍ → ℍ} {c : ℍ} {r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (h : r₁ < r₂)
    (hf : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hg : ContinuousOn periodicKernel (Metric.closedBall c r₂ \ Metric.ball c r₁)) :
    Continuous (shellTerm f c r₁ r₂) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hlt : ‖q - c‖ < r₁
  · have hev : shellTerm f c r₁ r₂ =ᶠ[𝓝 q] fun _ => (0 : ℍ) := by
      have hopen : IsOpen {x : ℍ | ‖x - c‖ < r₁} :=
        isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact shellTerm_eq_zero_of_le h (le_of_lt hx)
    exact continuousAt_const.congr hev.symm
  · by_cases hgt : r₂ < ‖q - c‖
    · have hev : shellTerm f c r₁ r₂ =ᶠ[𝓝 q] fun _ => (0 : ℍ) := by
        have hopen : IsOpen {x : ℍ | r₂ < ‖x - c‖} :=
          isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
        filter_upwards [hopen.mem_nhds hgt] with x hx
        exact shellTerm_eq_zero_of_ge h (le_of_lt hx)
      exact continuousAt_const.congr hev.symm
    · have hge1 : r₁ ≤ ‖q - c‖ := not_lt.mp hlt
      have hle2 : ‖q - c‖ ≤ r₂ := not_lt.mp hgt
      have hmem : q ∈ Metric.closedBall c r₂ \ Metric.ball c r₁ := by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_closedBall, dist_eq_norm] using hle2
        · simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hge1
      have hq_ne : ‖q - c‖ ≠ 0 := by linarith
      have hinner : ContinuousWithinAt
          (fun x : ℍ => periodicKernel x * (‖x - c‖⁻¹ • (x - c)) * f x)
          (Metric.closedBall c r₂ \ Metric.ball c r₁) q := by
        have hinv : ContinuousAt (fun x : ℍ => ‖x - c‖⁻¹ • (x - c)) q :=
          (((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hq_ne).smul
            (continuous_id.sub continuous_const).continuousAt)
        exact ((hg q hmem).mul hinv.continuousWithinAt).mul (hf q hmem)
      -- Since `shellTerm` vanishes outside the annulus and `radialCutoffDeriv` vanishes on the boundary,
      -- show `ContinuousAt` via `Metric.tendsto_nhds` directly.
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hAnn_bound : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Metric.closedBall c r₂ \ Metric.ball c r₁,
          ‖periodicKernel x * (‖x - c‖⁻¹ • (x - c)) * f x‖ ≤ M := by
        have hcomp : IsCompact (Metric.closedBall c r₂ \ Metric.ball c r₁) :=
          (isCompact_closedBall c r₂).diff Metric.isOpen_ball
        have hcont_ann : ContinuousOn
            (fun x : ℍ => ‖periodicKernel x * (‖x - c‖⁻¹ • (x - c)) * f x‖)
            (Metric.closedBall c r₂ \ Metric.ball c r₁) := by
          intro x hx
          have hx1 : r₁ ≤ ‖x - c‖ := by
            simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
          have hxne : ‖x - c‖ ≠ 0 := by linarith
          have hinvx : ContinuousAt (fun y : ℍ => ‖y - c‖⁻¹ • (y - c)) x :=
            (((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hxne).smul
              (continuous_id.sub continuous_const).continuousAt)
          exact (((hg x hx).mul hinvx.continuousWithinAt).mul (hf x hx)).norm
        rcases hcomp.exists_bound_of_continuousOn hcont_ann with ⟨B, hB⟩
        refine ⟨max B 1, by positivity, fun x hx => ?_⟩
        have := hB x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact le_trans this (le_max_left _ _)
      by_cases hbdry : ‖q - c‖ = r₁ ∨ ‖q - c‖ = r₂
      · rcases hAnn_bound with ⟨M, hM, hMb⟩
        have hval0 : shellTerm f c r₁ r₂ q = 0 := by
          rcases hbdry with heq | heq
          · exact shellTerm_eq_zero_of_le h heq.le
          · exact shellTerm_eq_zero_of_ge h heq.symm.le
        have hcd0 : radialCutoffDeriv r₁ r₂ ‖q - c‖ = 0 := by
          rcases hbdry with heq | heq
          · exact radialCutoffDeriv_eq_zero_of_le h heq.le
          · exact radialCutoffDeriv_eq_zero_of_ge h heq.symm.le
        have hcont_cd : ContinuousAt (fun x : ℍ => radialCutoffDeriv r₁ r₂ ‖x - c‖) q :=
          ((continuous_radialCutoffDeriv r₁ r₂).comp
            (continuous_id.sub continuous_const).norm).continuousAt
        have hlt_cd : ∀ᶠ x in 𝓝 q, |radialCutoffDeriv r₁ r₂ ‖x - c‖| < ε / M := by
          have ht := hcont_cd.tendsto
          rw [hcd0, Metric.tendsto_nhds] at ht
          filter_upwards [ht (ε / M) (div_pos hε hM)] with x hx
          simpa [Real.dist_eq] using hx
        filter_upwards [hlt_cd] with x hx
        rw [hval0, dist_zero_right]
        by_cases hxann : x ∈ Metric.closedBall c r₂ \ Metric.ball c r₁
        · unfold shellTerm
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |radialCutoffDeriv r₁ r₂ ‖x - c‖| * ‖periodicKernel x * (‖x - c‖⁻¹ • (x - c)) * f x‖
                ≤ |radialCutoffDeriv r₁ r₂ ‖x - c‖| * M :=
                  mul_le_mul_of_nonneg_left (hMb x hxann) (abs_nonneg _)
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hx hM
            _ = ε := div_mul_cancel₀ ε hM.ne'
        · have hx0 : shellTerm f c r₁ r₂ x = 0 := by
            by_cases hx1 : ‖x - c‖ < r₁
            · exact shellTerm_eq_zero_of_le h hx1.le
            · have hx2 : r₂ < ‖x - c‖ := by
                by_contra hle
                push Not at hx1 hle
                exact hxann ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hle,
                  by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx1⟩
              exact shellTerm_eq_zero_of_ge h hx2.le
          rw [hx0, norm_zero]
          exact hε
      · push Not at hbdry
        have hopen_ann : Metric.closedBall c r₂ \ Metric.ball c r₁ ∈ 𝓝 q := by
          have h1 : r₁ < ‖q - c‖ := lt_of_le_of_ne hge1 (Ne.symm hbdry.1)
          have h2 : ‖q - c‖ < r₂ := lt_of_le_of_ne hle2 hbdry.2
          have hopen : IsOpen {x : ℍ | r₁ < ‖x - c‖ ∧ ‖x - c‖ < r₂} :=
            (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
              (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
          refine Filter.mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) fun x hx => ?_
          exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2.le,
            by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.1.le⟩
        have hcont_at : ContinuousAt (shellTerm f c r₁ r₂) q := by
          have hcd : ContinuousAt (fun x : ℍ => radialCutoffDeriv r₁ r₂ ‖x - c‖) q :=
            ((continuous_radialCutoffDeriv r₁ r₂).comp
              (continuous_id.sub continuous_const).norm).continuousAt
          exact hcd.smul (hinner.continuousAt hopen_ann)
        exact (Metric.tendsto_nhds.mp hcont_at.tendsto) ε hε

lemma integrable_shellTerm {f : ℍ → ℍ} {c : ℍ} {r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (h : r₁ < r₂)
    (hf : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hg : ContinuousOn periodicKernel (Metric.closedBall c r₂ \ Metric.ball c r₁)) :
    Integrable (shellTerm f c r₁ r₂) (volume : Measure ℍ) := by
  have hcont := continuous_shellTerm hr1 h hf hg
  have hsupp : HasCompactSupport (shellTerm f c r₁ r₂) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r₂) ?_
    intro q hq
    simp only [Function.mem_support] at hq
    by_contra hnot
    have hgt : r₂ < ‖q - c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
    exact hq (shellTerm_eq_zero_of_ge h hgt.le)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Polar-coordinate evaluation of `∫ q : ℍ, shellTerm f c r₁ r₂ q` in terms of `pairedFlux`. -/
lemma integral_shellTerm_eq {f : ℍ → ℍ} {c : ℍ} {r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (h : r₁ < r₂)
    (hf : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hg : ContinuousOn periodicKernel (Metric.closedBall c r₂ \ Metric.ball c r₁)) :
    ∫ q : ℍ, shellTerm f c r₁ r₂ q =
      ((volume : Measure ℍ).toSphere.real Set.univ) •
        ∫ r in Set.Ioo r₁ r₂, radialCutoffDeriv r₁ r₂ r • pairedFlux f c r := by
  set H : ℍ → ℍ := fun z => shellTerm f c r₁ r₂ (c + z)
  have hcont_s := continuous_shellTerm hr1 h hf hg
  have hcont_H : Continuous H := hcont_s.comp (continuous_const.add continuous_id)
  have hint_s : Integrable (shellTerm f c r₁ r₂) (volume : Measure ℍ) :=
    integrable_shellTerm hr1 h hf hg
  have htrans : ∫ q : ℍ, shellTerm f c r₁ r₂ q = ∫ z : ℍ, H z :=
    (integral_add_left_eq_self (shellTerm f c r₁ r₂) c).symm
  rw [htrans]
  have hcompl : ∫ z : ℍ, H z = ∫ z in ({(0 : ℍ)}ᶜ : Set ℍ), H z := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set ?_
    have h0 : (volume : Measure ℍ) {(0 : ℍ)} = 0 := measure_singleton 0
    exact (ae_eq_univ.mpr (by simp [h0])).symm
  rw [hcompl, ← integral_subtype_comap (measurableSet_singleton (0 : ℍ)).compl]
  set σ := (volume : Measure ℍ).toSphere
  set ν := Measure.volumeIoiPow (Module.finrank ℝ ℍ - 1)
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure ℍ)
  let e : ↥({(0 : ℍ)}ᶜ : Set ℍ) ≃ᵐ (Metric.sphere (0 : ℍ) 1 × Set.Ioi (0 : ℝ)) :=
    (homeomorphUnitSphereProd ℍ).toMeasurableEquiv
  have hcomp_eq :
      ∫ z : ↥({(0 : ℍ)}ᶜ : Set ℍ), H z.val ∂(Measure.comap Subtype.val volume) =
        ∫ p : Metric.sphere (0 : ℍ) 1 × Set.Ioi (0 : ℝ),
          H (p.2.val • (p.1 : ℍ)) ∂(σ.prod ν) := by
    have h1 := hmp.integral_comp' (f := e) (g := fun p => H (p.2.val • (p.1 : ℍ)))
    rw [← h1]
    congr 1
    funext z
    have hinv : ((e z).2.val • ((e z).1 : ℍ)) = z.val := by
      have hsym := homeomorphUnitSphereProd_symm_apply_coe ℍ (homeomorphUnitSphereProd ℍ z)
      simpa [e] using hsym.symm
    rw [hinv]
  rw [hcomp_eq]
  have hint_H : Integrable H (volume : Measure ℍ) := by
    simpa [H] using hint_s.comp_add_left c
  have hint_comap : Integrable (fun z : ↥({(0 : ℍ)}ᶜ : Set ℍ) => H z.val)
      (Measure.comap Subtype.val volume) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : ℍ)).compl).mp hint_H.integrableOn
  have hint_prod : Integrable (fun p : Metric.sphere (0 : ℍ) 1 × Set.Ioi (0 : ℝ) =>
      H (p.2.val • (p.1 : ℍ))) (σ.prod ν) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    convert hint_comap using 1
    funext z
    dsimp only [Function.comp_def]
    have hsym := homeomorphUnitSphereProd_symm_apply_coe ℍ (homeomorphUnitSphereProd ℍ z)
    rw [← hsym]
    simp
  rw [integral_prod_symm _ hint_prod]
  have hinner_eq : ∀ r : Set.Ioi (0 : ℝ),
      ∫ u : Metric.sphere (0 : ℍ) 1, H (r.val • (u : ℍ)) ∂σ =
        radialCutoffDeriv r₁ r₂ r.val •
          ∫ u : Metric.sphere (0 : ℍ) 1,
            periodicKernel (c + r.val • (u : ℍ)) * (u : ℍ) * f (c + r.val • (u : ℍ)) ∂σ := by
    intro r
    rw [← integral_smul]
    congr 1
    funext u
    have hrpos : 0 < r.val := r.property
    have hunorm : ‖(u : ℍ)‖ = 1 := by simp
    have hnorm : ‖r.val • (u : ℍ)‖ = r.val := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, hunorm, mul_one]
    simp only [H, shellTerm, add_sub_cancel_left, hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne',
      one_smul]
  simp_rw [hinner_eq]
  have hν_eq : ν = (Measure.comap Subtype.val volume).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 3)) := by
    simp [ν, Measure.volumeIoiPow, finrank_quat]
  rw [hν_eq]
  have hmeas_dens : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 3)) :=
    (measurable_subtype_coe.pow_const 3).ennreal_ofReal
  have hlt_top : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(Measure.comap Subtype.val volume),
      ENNReal.ofReal (r.val ^ 3) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens hlt_top]
  have htoReal : ∀ r : Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (r.val ^ 3)).toReal = r.val ^ 3 := fun r =>
    ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.property) 3)
  simp_rw [htoReal]
  rw [integral_subtype_comap measurableSet_Ioi
    (f := fun r : ℝ =>
      r ^ 3 • (radialCutoffDeriv r₁ r₂ r •
        ∫ u : Metric.sphere (0 : ℍ) 1,
          periodicKernel (c + r • (u : ℍ)) * (u : ℍ) * f (c + r • (u : ℍ)) ∂σ))]
  have hset_eq :
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 3 • (radialCutoffDeriv r₁ r₂ r •
          ∫ u : Metric.sphere (0 : ℍ) 1,
            periodicKernel (c + r • (u : ℍ)) * (u : ℍ) * f (c + r • (u : ℍ)) ∂σ) =
      ∫ r in Set.Ioo r₁ r₂,
        r ^ 3 • (radialCutoffDeriv r₁ r₂ r •
          ∫ u : Metric.sphere (0 : ℍ) 1,
            periodicKernel (c + r • (u : ℍ)) * (u : ℍ) * f (c + r • (u : ℍ)) ∂σ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext r
    by_cases hr : r ∈ Set.Ioo r₁ r₂
    · have hr0 : r ∈ Set.Ioi (0 : ℝ) := lt_trans hr1 hr.1
      simp [hr, hr0]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hle : r ≤ r₁
      · simp [Set.indicator, radialCutoffDeriv_eq_zero_of_le h hle]
      · have hge : r₂ ≤ r := by
          by_contra hlt
          exact hr ⟨lt_of_not_ge hle, lt_of_not_ge hlt⟩
        simp [Set.indicator, radialCutoffDeriv_eq_zero_of_ge h hge]
  rw [hset_eq, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  have hσ_ne : (volume : Measure ℍ).toSphere.real Set.univ ≠ 0 := toSphere_univ_pos.ne'
  simp only [pairedFlux, σ]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hσ_ne]


/-- Lower corner `(-N - 1/2, -M, -M, -M)` of the box `Ω_{N, M}`. -/
def boxMin (N : ℕ) (M : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => -((N : ℝ) + 1 / 2)
  | ⟨1, _⟩ => -M
  | ⟨2, _⟩ => -M
  | ⟨3, _⟩ => -M

/-- Upper corner `(N + 1/2, M, M, M)` of the box `Ω_{N, M}`. -/
def boxMax (N : ℕ) (M : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (N : ℝ) + 1 / 2
  | ⟨1, _⟩ => M
  | ⟨2, _⟩ => M
  | ⟨3, _⟩ => M

lemma boxMin_le_boxMax (N : ℕ) {M : ℝ} (hM : 0 < M) : boxMin N M ≤ boxMax N M := by
  intro i
  fin_cases i
  · dsimp only [boxMin, boxMax]; linarith [Nat.cast_nonneg (α := ℝ) N]
  · dsimp only [boxMin, boxMax]; linarith
  · dsimp only [boxMin, boxMax]; linarith
  · dsimp only [boxMin, boxMax]; linarith

/-- The paired Cauchy–Fueter vector field `α ↦ periodicKernel q * qBasis α * f q`. -/
def fueterField (f : ℍ → ℍ) (q : ℍ) (α : Fin 4) : ℍ :=
  periodicKernel q * qBasis α * f q

/-- Boundary flux of `fueterField f` across the 8 faces of `Ω_{N, M}`. -/
def boxBoundaryFlux (f : ℍ → ℍ) (N : ℕ) (M : ℝ) : ℍ :=
  ∑ i : Fin 4,
    ((∫ x : Fin 3 → ℝ in Set.Icc (boxMin N M ∘ i.succAbove) (boxMax N M ∘ i.succAbove),
        fueterField f (quatEquiv (i.insertNth (boxMax N M i) x)) i) -
      ∫ x : Fin 3 → ℝ in Set.Icc (boxMin N M ∘ i.succAbove) (boxMax N M ∘ i.succAbove),
        fueterField f (quatEquiv (i.insertNth (boxMin N M i) x)) i)

lemma fueter_eq_sum (f : ℍ → ℍ) (q : ℍ) :
    fueter f q = ∑ α : Fin 4, qBasis α * fderiv ℝ f q (qBasis α) := by
  rw [Fin.sum_univ_four]
  unfold fueter
  simp [qBasis]

/-- Noncommutative quaternionic product rule via `isBoundedBilinearMap_mul`. -/
lemma hasFDerivAt_quat_mul {a b : ℍ → ℍ} {a' b' : ℍ →L[ℝ] ℍ} {q : ℍ}
    (ha : HasFDerivAt a a' q) (hb : HasFDerivAt b b' q) :
    HasFDerivAt (fun x => a x * b x)
      ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℍ)).deriv (a q, b q) ∘L (a'.prod b')) q := by
  have h := ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℍ)).hasFDerivAt (a q, b q)).comp q (ha.prodMk hb)
  exact h

/-- Right multiplication by a constant quaternion as a continuous linear map. -/
def mulRightCLM (c : ℍ) : ℍ →L[ℝ] ℍ :=
  { toFun := fun x => x * c
    map_add' := fun x y => add_mul x y c
    map_smul' := fun r x => smul_mul_assoc r x c
    cont := continuous_id.mul continuous_const }

/-- Explicit Fréchet derivative of `q ↦ fueterField f q` at a regular point `q`. -/
def fueterFieldDeriv (f : ℍ → ℍ) (q : ℍ) : ℍ →L[ℝ] (Fin 4 → ℍ) :=
  ContinuousLinearMap.pi fun α =>
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℍ)).deriv (periodicKernel q * qBasis α, f q) ∘L
      (((mulRightCLM (qBasis α)).comp (fderiv ℝ periodicKernel q)).prod (fderiv ℝ f q))

lemma hasFDerivAt_fueterField {f : ℍ → ℍ} {q : ℍ}
    (hq_int : ∀ m : ℤ, q ≠ (m : ℍ)) (hf_diff : DifferentiableAt ℝ f q) :
    HasFDerivAt (fueterField f) (fueterFieldDeriv f q) q := by
  unfold fueterFieldDeriv
  refine hasFDerivAt_pi.mpr fun α => ?_
  have hg : HasFDerivAt periodicKernel (fderiv ℝ periodicKernel q) q :=
    (differentiableAt_periodicKernel hq_int).hasFDerivAt
  have hgα : HasFDerivAt (fun x => periodicKernel x * qBasis α)
      ((mulRightCLM (qBasis α)).comp (fderiv ℝ periodicKernel q)) q :=
    (mulRightCLM (qBasis α)).hasFDerivAt.comp q hg
  exact hasFDerivAt_quat_mul hgα hf_diff.hasFDerivAt

lemma fueterFieldDeriv_div_zero {f : ℍ → ℍ} {q : ℍ}
    (hq_int : ∀ m : ℤ, q ≠ (m : ℍ)) (hf_fueter : fueter f q = 0) :
    ∑ α : Fin 4, fueterFieldDeriv f q (qBasis α) α = 0 := by
  have hterm : ∀ α : Fin 4,
      fueterFieldDeriv f q (qBasis α) α =
        (fderiv ℝ periodicKernel q (qBasis α) * qBasis α) * f q +
          periodicKernel q * (qBasis α * fderiv ℝ f q (qBasis α)) := by
    intro α
    simp only [fueterFieldDeriv, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply, mulRightCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
    rw [add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [periodicKernel_rightFueter hq_int, ← fueter_eq_sum, hf_fueter, zero_mul, mul_zero, add_zero]

/-- Product of smooth radial cutoffs around all centers `c ∈ S`. -/
def totalCutoff (S : Finset ℍ) (r1 r2 : ℍ → ℝ) (q : ℍ) : ℝ :=
  ∏ c ∈ S, radialCutoff (r1 c) (r2 c) ‖q - c‖

/-- Cut-off vector field on `Fin 4 → ℝ` vanishing in small balls around `S`. -/
def cutoffField (f : ℍ → ℍ) (S : Finset ℍ) (r1 r2 : ℍ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℍ :=
  totalCutoff S r1 r2 (quatEquiv x) • fueterField f (quatEquiv x)

/-- Open interior of the box `Ω_{N, M}` in `ℍ`. -/
def openBoxQ (N : ℕ) (M : ℝ) : Set ℍ :=
  {q : ℍ | |q.re| < (N : ℝ) + 1 / 2 ∧ |q.imI| < M ∧ |q.imJ| < M ∧ |q.imK| < M}

lemma mem_openBoxQ_iff (N : ℕ) (M : ℝ) (x : Fin 4 → ℝ) :
    quatEquiv x ∈ openBoxQ N M ↔ x ∈ Set.univ.pi fun i => Set.Ioo (boxMin N M i) (boxMax N M i) := by
  simp only [openBoxQ, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left,
    Fin.forall_fin_succ, Fin.isValue, abs_lt]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, h2, h3, fun i => Fin.elim0 i⟩
  · rintro ⟨h0, h1, h2, h3, _⟩
    exact ⟨h0, h1, h2, h3⟩

lemma quatEquiv_mem_Icc_int_mem {N : ℕ} {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ Set.Icc (boxMin N M) (boxMax N M)) {m : ℤ} (hm : quatEquiv x = (m : ℍ)) :
    m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have hx0_lo : -((N : ℝ) + 1 / 2) ≤ x 0 := hx.1 0
  have hx0_hi : x 0 ≤ (N : ℝ) + 1 / 2 := hx.2 0
  have hre : (quatEquiv x).re = (m : ℝ) := by rw [hm]; simp
  change x 0 = (m : ℝ) at hre
  rw [hre] at hx0_lo hx0_hi
  simp only [Finset.mem_Icc]
  have h1 : (-(N : ℤ) : ℝ) - 1 < (m : ℝ) := by push_cast; linarith
  have h2 : (m : ℝ) < ((N : ℤ) : ℝ) + 1 := by push_cast; linarith
  have h1' : (-(N : ℤ) - 1 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < ((N : ℤ) + 1 : ℤ) := by exact_mod_cast h2
  omega

/-- Finite set of singularities inside `Ω_{N, M}`: poles `P` together with integers in `[-N, N]`. -/
def boxSingularities (P : Finset ℍ) (N : ℕ) : Finset ℍ :=
  P ∪ (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun m : ℤ => (m : ℍ))

lemma not_mem_boxSingularities_regular {P : Finset ℍ} {N : ℕ} {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ Set.Icc (boxMin N M) (boxMax N M))
    (hnot : quatEquiv x ∉ boxSingularities P N) :
    quatEquiv x ∉ P ∧ ∀ m : ℤ, quatEquiv x ≠ (m : ℍ) := by
  simp only [boxSingularities, Finset.mem_union, Finset.mem_image, not_or] at hnot
  refine ⟨hnot.1, fun m hm => ?_⟩
  have hm_mem := quatEquiv_mem_Icc_int_mem hx hm
  exact hnot.2 ⟨m, hm_mem, hm.symm⟩

/-- Pointwise differentiability and divergence computation for `cutoffField` on `Set.Icc`. -/
lemma cutoffField_hasFDerivAt_and_div
    {P : Finset ℍ} {f : ℍ → ℍ}
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {N : ℕ} {M : ℝ}
    {r1 r2 : ℍ → ℝ}
    (hr : ∀ c ∈ boxSingularities P N, 0 < r1 c ∧ r1 c < r2 c)
    (hdisj : ∀ c₁ ∈ boxSingularities P N, ∀ c₂ ∈ boxSingularities P N, c₁ ≠ c₂ →
      Disjoint (Metric.closedBall c₁ (r2 c₁)) (Metric.closedBall c₂ (r2 c₂)))
    {x : Fin 4 → ℝ} (hx : x ∈ Set.Icc (boxMin N M) (boxMax N M)) :
    ∃ L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℍ),
      HasFDerivAt (cutoffField f (boxSingularities P N) r1 r2) L x ∧
      ∑ α : Fin 4, L (Pi.single α 1) α =
        ∑ c ∈ boxSingularities P N, shellTerm f c (r1 c) (r2 c) (quatEquiv x) := by
  set S := boxSingularities P N
  set q := quatEquiv x
  by_cases hball : ∃ c ∈ S, ‖q - c‖ < r1 c
  · rcases hball with ⟨c₀, hc₀, hlt⟩
    refine ⟨0, ?_, ?_⟩
    · have hopen : IsOpen {y : Fin 4 → ℝ | ‖quatEquiv y - c₀‖ < r1 c₀} :=
        isOpen_lt ((quatEquivCLM.continuous.sub continuous_const).norm) continuous_const
      have hev : cutoffField f S r1 r2 =ᶠ[𝓝 x] fun _ => (0 : Fin 4 → ℍ) := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        have hrc0 : radialCutoff (r1 c₀) (r2 c₀) ‖quatEquiv y - c₀‖ = 0 :=
          radialCutoff_eq_zero_of_le (hr c₀ hc₀).2 (le_of_lt hy)
        have htot0 : totalCutoff S r1 r2 (quatEquiv y) = 0 :=
          Finset.prod_eq_zero hc₀ hrc0
        simp [cutoffField, htot0]
      exact (hasFDerivAt_const (0 : Fin 4 → ℍ) x).congr_of_eventuallyEq hev
    · simp only [zero_apply, Pi.zero_apply, Finset.sum_const_zero]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      by_cases hcc : c = c₀
      · subst hcc
        exact shellTerm_eq_zero_of_le (hr c hc).2 (le_of_lt hlt)
      · have hq_in : q ∈ Metric.closedBall c₀ (r2 c₀) := by
          simp only [Metric.mem_closedBall, dist_eq_norm]
          linarith [(hr c₀ hc₀).2]
        have hq_not : q ∉ Metric.closedBall c (r2 c) :=
          Set.disjoint_left.mp (hdisj c₀ hc₀ c hc (Ne.symm hcc)) hq_in
        have hgt : r2 c < ‖q - c‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hq_not
        exact shellTerm_eq_zero_of_ge (hr c hc).2 (le_of_lt hgt)
  · push Not at hball
    have hq_notS : q ∉ S := by
      intro hmem
      have hge := hball q hmem
      rw [sub_self, norm_zero] at hge
      linarith [(hr q hmem).1]
    have hreg := not_mem_boxSingularities_regular hx hq_notS
    have hf_reg := hf_fueter q hreg.1
    have hfd_V : HasFDerivAt (fun y : Fin 4 → ℝ => fueterField f (quatEquiv y))
        ((fueterFieldDeriv f q).comp quatEquivCLM.toContinuousLinearMap) x :=
      (hasFDerivAt_fueterField hreg.2 hf_reg.1).comp x quatEquivCLM.hasFDerivAt
    by_cases hcb : ∃ c ∈ S, ‖q - c‖ ≤ r2 c
    · rcases hcb with ⟨c₀, hc₀, hle2⟩
      have hother : ∀ c ∈ S, c ≠ c₀ → r2 c < ‖q - c‖ := by
        intro c hc hne
        have hq_in : q ∈ Metric.closedBall c₀ (r2 c₀) := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hle2
        have hq_not : q ∉ Metric.closedBall c (r2 c) :=
          Set.disjoint_left.mp (hdisj c₀ hc₀ c hc (Ne.symm hne)) hq_in
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hq_not
      have hU_mem : ∀ c ∈ S, c ≠ c₀ →
          {y : Fin 4 → ℝ | r2 c < ‖quatEquiv y - c‖} ∈ 𝓝 x := by
        intro c hc hne
        have hopen : IsOpen {y : Fin 4 → ℝ | r2 c < ‖quatEquiv y - c‖} :=
          isOpen_lt continuous_const ((quatEquivCLM.continuous.sub continuous_const).norm)
        exact hopen.mem_nhds (hother c hc hne)
      have hev_tot : (fun y : Fin 4 → ℝ => totalCutoff S r1 r2 (quatEquiv y)) =ᶠ[𝓝 x]
          ((fun z : ℍ => radialCutoff (r1 c₀) (r2 c₀) ‖z - c₀‖) ∘ quatEquivCLM) := by
        have hmem_all : ∀ᶠ y in 𝓝 x, ∀ c ∈ S.erase c₀, r2 c < ‖quatEquiv y - c‖ := by
          rw [Filter.eventually_all_finset]
          intro c hc
          rw [Finset.mem_erase] at hc
          exact hU_mem c hc.2 hc.1
        filter_upwards [hmem_all] with y hy
        unfold totalCutoff
        rw [← Finset.mul_prod_erase S _ hc₀]
        have hprod1 : ∏ c ∈ S.erase c₀, radialCutoff (r1 c) (r2 c) ‖quatEquiv y - c‖ = 1 := by
          apply Finset.prod_eq_one
          intro c hc
          have hmem : c ∈ S := Finset.mem_of_mem_erase hc
          exact radialCutoff_eq_one_of_ge (hr c hmem).2 (le_of_lt (hy c hc))
        rw [hprod1, mul_one]
        rfl
      have hfd_tot0 :=
        (hasFDerivAt_radialCutoff_norm (c := c₀) (hr c₀ hc₀).1 (hr c₀ hc₀).2 q).comp x
          quatEquivCLM.hasFDerivAt
      have hfd_tot : HasFDerivAt (fun y : Fin 4 → ℝ => totalCutoff S r1 r2 (quatEquiv y))
          ((radialBumpDeriv c₀ (r1 c₀) (r2 c₀) q).comp quatEquivCLM.toContinuousLinearMap) x :=
        hfd_tot0.congr_of_eventuallyEq hev_tot
      have hfd_smul := hfd_tot.smul hfd_V
      have htot_val : totalCutoff S r1 r2 q = radialCutoff (r1 c₀) (r2 c₀) ‖q - c₀‖ :=
        hev_tot.self_of_nhds
      refine ⟨_, hfd_smul, ?_⟩
      have hsum_L :
          ∑ α : Fin 4,
            (totalCutoff S r1 r2 q •
                ((fueterFieldDeriv f q).comp quatEquivCLM.toContinuousLinearMap) +
              ((radialBumpDeriv c₀ (r1 c₀) (r2 c₀) q).comp quatEquivCLM.toContinuousLinearMap).smulRight
                (fueterField f q))
              (Pi.single α 1) α =
            shellTerm f c₀ (r1 c₀) (r2 c₀) q := by
        have hterm : ∀ α : Fin 4,
            (totalCutoff S r1 r2 q •
                ((fueterFieldDeriv f q).comp quatEquivCLM.toContinuousLinearMap) +
              ((radialBumpDeriv c₀ (r1 c₀) (r2 c₀) q).comp quatEquivCLM.toContinuousLinearMap).smulRight
                (fueterField f q))
              (Pi.single α 1) α =
              totalCutoff S r1 r2 q • (fueterFieldDeriv f q (qBasis α) α) +
                (radialCutoffDeriv (r1 c₀) (r2 c₀) ‖q - c₀‖ * ‖q - c₀‖⁻¹) •
                  (periodicKernel q * ((inner ℝ (q - c₀) (qBasis α)) • qBasis α) * f q) := by
          intro α
          have hqsingle : (quatEquivCLM : (Fin 4 → ℝ) →L[ℝ] ℍ) (Pi.single α (1 : ℝ)) = qBasis α :=
            quatEquiv_single α
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, hqsingle,
            radialBumpDeriv, innerSL_apply_apply, fueterField]
          congr 1
          rw [smul_eq_mul, mul_smul, mul_smul_comm, smul_mul_assoc]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [fueterFieldDeriv_div_zero hreg.2 hf_reg.2, smul_zero, zero_add]
        have hfact :
            ∑ α : Fin 4, periodicKernel q * ((inner ℝ (q - c₀) (qBasis α)) • qBasis α) * f q =
              periodicKernel q * (∑ α : Fin 4, (inner ℝ (q - c₀) (qBasis α)) • qBasis α) * f q := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfact, qBasis_inner_sum]
        unfold shellTerm
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [hsum_L]
      symm
      rw [Finset.sum_eq_single c₀]
      · intro c hc hne
        exact shellTerm_eq_zero_of_ge (hr c hc).2 (le_of_lt (hother c hc hne))
      · intro hnot
        exact absurd hc₀ hnot
    · push Not at hcb
      have hU_mem : ∀ c ∈ S, {y : Fin 4 → ℝ | r2 c < ‖quatEquiv y - c‖} ∈ 𝓝 x := by
        intro c hc
        have hopen : IsOpen {y : Fin 4 → ℝ | r2 c < ‖quatEquiv y - c‖} :=
          isOpen_lt continuous_const ((quatEquivCLM.continuous.sub continuous_const).norm)
        exact hopen.mem_nhds (hcb c hc)
      have hev : cutoffField f S r1 r2 =ᶠ[𝓝 x] fun y => fueterField f (quatEquiv y) := by
        have hmem_all : ∀ᶠ y in 𝓝 x, ∀ c ∈ S, r2 c < ‖quatEquiv y - c‖ := by
          rw [Filter.eventually_all_finset]
          exact hU_mem
        filter_upwards [hmem_all] with y hy
        have htot1 : totalCutoff S r1 r2 (quatEquiv y) = 1 := by
          unfold totalCutoff
          apply Finset.prod_eq_one
          intro c hc
          exact radialCutoff_eq_one_of_ge (hr c hc).2 (le_of_lt (hy c hc))
        simp [cutoffField, htot1]
      refine ⟨(fueterFieldDeriv f q).comp quatEquivCLM.toContinuousLinearMap,
        hfd_V.congr_of_eventuallyEq hev, ?_⟩
      have hsum0 :
          ∑ α : Fin 4, ((fueterFieldDeriv f q).comp quatEquivCLM.toContinuousLinearMap)
            (Pi.single α 1) α = 0 := by
        have hqsingle : ∀ α : Fin 4,
            (quatEquivCLM : (Fin 4 → ℝ) →L[ℝ] ℍ) (Pi.single α (1 : ℝ)) = qBasis α :=
          quatEquiv_single
        simp_rw [ContinuousLinearMap.comp_apply, hqsingle]
        exact fueterFieldDeriv_div_zero hreg.2 hf_reg.2
      rw [hsum0]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      exact shellTerm_eq_zero_of_ge (hr c hc).2 (le_of_lt (hcb c hc))

/-- Master box divergence identity relating radial cutoff averages of `pairedFlux` to `boxBoundaryFlux`. -/
lemma box_flux_identity
    {P : Finset ℍ} {f : ℍ → ℍ}
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {N : ℕ} {M : ℝ} (hM : 0 < M)
    {r1 r2 : ℍ → ℝ}
    (hr : ∀ c ∈ boxSingularities P N, 0 < r1 c ∧ r1 c < r2 c)
    (hdisj : ∀ c₁ ∈ boxSingularities P N, ∀ c₂ ∈ boxSingularities P N, c₁ ≠ c₂ →
      Disjoint (Metric.closedBall c₁ (r2 c₁)) (Metric.closedBall c₂ (r2 c₂)))
    (hinside : ∀ c ∈ boxSingularities P N, Metric.closedBall c (r2 c) ⊆ openBoxQ N M) :
    (quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ) •
        ∑ c ∈ boxSingularities P N,
          ∫ r in Set.Ioo (r1 c) (r2 c), radialCutoffDeriv (r1 c) (r2 c) r • pairedFlux f c r =
      boxBoundaryFlux f N M := by
  set S := boxSingularities P N
  set a := boxMin N M
  set b := boxMax N M
  have hab : a ≤ b := boxMin_le_boxMax N hM
  have hall : ∀ x ∈ Set.Icc a b,
      HasFDerivAt (cutoffField f S r1 r2) (fderiv ℝ (cutoffField f S r1 r2) x) x ∧
      ∑ α : Fin 4, fderiv ℝ (cutoffField f S r1 r2) x (Pi.single α 1) α =
        ∑ c ∈ S, shellTerm f c (r1 c) (r2 c) (quatEquiv x) := by
    intro x hx
    rcases cutoffField_hasFDerivAt_and_div hf_fueter hr hdisj hx with ⟨L, hL, hdiv⟩
    rw [hL.fderiv]
    exact ⟨hL, hdiv⟩
  have hcont_cf : ContinuousOn (cutoffField f S r1 r2) (Set.Icc a b) := fun x hx =>
    (hall x hx).1.continuousAt.continuousWithinAt
  have hdiff_open : ∀ x ∈ (Set.univ.pi fun i => Set.Ioo (a i) (b i)) \ (∅ : Set (Fin 4 → ℝ)),
      HasFDerivAt (cutoffField f S r1 r2) (fderiv ℝ (cutoffField f S r1 r2) x) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a b :=
      ⟨fun i => le_of_lt (hx.1 i (Set.mem_univ i)).1, fun i => le_of_lt (hx.1 i (Set.mem_univ i)).2⟩
    exact (hall x hxIcc).1
  have hcont_shell : ∀ c ∈ S, Continuous (shellTerm f c (r1 c) (r2 c)) := by
    intro c hc
    refine continuous_shellTerm (hr c hc).1 (hr c hc).2 ?_ ?_
    · intro q hq
      have hq_box : q ∈ openBoxQ N M := hinside c hc hq.1
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc a b := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        by_cases hcc : q = c
        · have hge : r1 c ≤ ‖q - c‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hq.2
          rw [hcc, sub_self, norm_zero] at hge
          linarith [(hr c hc).1]
        · have hmem' : q ∈ Metric.closedBall q (r2 q) :=
            Metric.mem_closedBall_self (le_of_lt (lt_trans (hr q hc').1 (hr q hc').2))
          exact Set.disjoint_left.mp (hdisj c hc q hc' (Ne.symm hcc)) hq.1 hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (hf_fueter q (by simpa using hreg.1)).1.continuousAt.continuousWithinAt
    · intro q hq
      have hq_box : q ∈ openBoxQ N M := hinside c hc hq.1
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc a b := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        by_cases hcc : q = c
        · have hge : r1 c ≤ ‖q - c‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hq.2
          rw [hcc, sub_self, norm_zero] at hge
          linarith [(hr c hc).1]
        · have hmem' : q ∈ Metric.closedBall q (r2 q) :=
            Metric.mem_closedBall_self (le_of_lt (lt_trans (hr q hc').1 (hr q hc').2))
          exact Set.disjoint_left.mp (hdisj c hc q hc' (Ne.symm hcc)) hq.1 hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (differentiableAt_periodicKernel (by simpa using hreg.2)).continuousAt.continuousWithinAt
  have hint_shell_box : ∀ c ∈ S,
      IntegrableOn (fun x : Fin 4 → ℝ => shellTerm f c (r1 c) (r2 c) (quatEquiv x))
        (Set.Icc a b) volume := fun c hc =>
    ((hcont_shell c hc).comp quatEquivCLM.continuous).continuousOn.integrableOn_Icc
  have hint_div : IntegrableOn
      (fun x : Fin 4 → ℝ => ∑ α : Fin 4, fderiv ℝ (cutoffField f S r1 r2) x (Pi.single α 1) α)
      (Set.Icc a b) volume := by
    have hsum_int : IntegrableOn
        (fun x : Fin 4 → ℝ => ∑ c ∈ S, shellTerm f c (r1 c) (r2 c) (quatEquiv x))
        (Set.Icc a b) volume :=
      integrable_finsetSum S fun c hc => hint_shell_box c hc
    refine hsum_int.congr_fun (fun x hx => (hall x hx).2.symm) measurableSet_Icc
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    a b hab (cutoffField f S r1 r2) (fun x => fderiv ℝ (cutoffField f S r1 r2) x)
    ∅ Set.countable_empty hcont_cf hdiff_open hint_div
  -- Simplify RHS of divergence theorem to `boxBoundaryFlux f N M`
  have hbdry_eq : ∀ (i : Fin 4) (val : ℝ), (val = a i ∨ val = b i) →
      ∀ x : Fin 3 → ℝ,
        cutoffField f S r1 r2 (i.insertNth val x) i =
          fueterField f (quatEquiv (i.insertNth val x)) i := by
    intro i val hval x
    have hnot_open : quatEquiv (i.insertNth val x) ∉ openBoxQ N M := by
      rw [mem_openBoxQ_iff]
      intro hmem
      have hi := hmem i (Set.mem_univ i)
      simp only [Fin.insertNth_apply_same, Set.mem_Ioo] at hi
      rcases hval with rfl | rfl
      · exact lt_irrefl _ hi.1
      · exact lt_irrefl _ hi.2
    have htot1 : totalCutoff S r1 r2 (quatEquiv (i.insertNth val x)) = 1 := by
      unfold totalCutoff
      apply Finset.prod_eq_one
      intro c hc
      have hnot_cb : quatEquiv (i.insertNth val x) ∉ Metric.closedBall c (r2 c) := fun hmem =>
        hnot_open (hinside c hc hmem)
      have hgt : r2 c < ‖quatEquiv (i.insertNth val x) - c‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot_cb
      exact radialCutoff_eq_one_of_ge (hr c hc).2 (le_of_lt hgt)
    simp [cutoffField, htot1]
  have hrhs_eq :
      (∑ i : Fin 4,
        ((∫ x : Fin 3 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            cutoffField f S r1 r2 (i.insertNth (b i) x) i) -
          ∫ x : Fin 3 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            cutoffField f S r1 r2 (i.insertNth (a i) x) i)) =
      boxBoundaryFlux f N M := by
    unfold boxBoundaryFlux
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · refine setIntegral_congr_fun measurableSet_Icc fun x _ => hbdry_eq i (b i) (Or.inr rfl) x
    · refine setIntegral_congr_fun measurableSet_Icc fun x _ => hbdry_eq i (a i) (Or.inl rfl) x
  -- Simplify LHS of divergence theorem using `integral_quatEquiv_eq` and `integral_shellTerm_eq`
  have hlhs_eq :
      (∫ x : Fin 4 → ℝ in Set.Icc a b,
          ∑ α : Fin 4, fderiv ℝ (cutoffField f S r1 r2) x (Pi.single α 1) α) =
        (quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ) •
          ∑ c ∈ S,
            ∫ r in Set.Ioo (r1 c) (r2 c), radialCutoffDeriv (r1 c) (r2 c) r • pairedFlux f c r := by
    rw [setIntegral_congr_fun measurableSet_Icc fun x hx => (hall x hx).2]
    rw [integral_finsetSum S fun c hc => hint_shell_box c hc]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have hfull :
        ∫ x : Fin 4 → ℝ in Set.Icc a b, shellTerm f c (r1 c) (r2 c) (quatEquiv x) =
          ∫ x : Fin 4 → ℝ, shellTerm f c (r1 c) (r2 c) (quatEquiv x) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext x
      by_cases hx : x ∈ Set.Icc a b
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        have hnot_open : quatEquiv x ∉ openBoxQ N M := by
          rw [mem_openBoxQ_iff]
          intro hmem
          exact hx ⟨fun i => le_of_lt (hmem i (Set.mem_univ i)).1,
            fun i => le_of_lt (hmem i (Set.mem_univ i)).2⟩
        have hnot_cb : quatEquiv x ∉ Metric.closedBall c (r2 c) := fun hmem =>
          hnot_open (hinside c hc hmem)
        have hgt : r2 c < ‖quatEquiv x - c‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot_cb
        exact (shellTerm_eq_zero_of_ge (hr c hc).2 (le_of_lt hgt)).symm
    rw [hfull, integral_quatEquiv_eq _ (hcont_shell c hc)]
    have hf_ann : ContinuousOn f (Metric.closedBall c (r2 c) \ Metric.ball c (r1 c)) := by
      intro q hq
      have hq_box : q ∈ openBoxQ N M := hinside c hc hq.1
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc a b := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        by_cases hcc : q = c
        · have hge : r1 c ≤ ‖q - c‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hq.2
          rw [hcc, sub_self, norm_zero] at hge
          linarith [(hr c hc).1]
        · have hmem' : q ∈ Metric.closedBall q (r2 q) :=
            Metric.mem_closedBall_self (le_of_lt (lt_trans (hr q hc').1 (hr q hc').2))
          exact Set.disjoint_left.mp (hdisj c hc q hc' (Ne.symm hcc)) hq.1 hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (hf_fueter q (by simpa using hreg.1)).1.continuousAt.continuousWithinAt
    have hg_ann : ContinuousOn periodicKernel (Metric.closedBall c (r2 c) \ Metric.ball c (r1 c)) := by
      intro q hq
      have hq_box : q ∈ openBoxQ N M := hinside c hc hq.1
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc a b := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        by_cases hcc : q = c
        · have hge : r1 c ≤ ‖q - c‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hq.2
          rw [hcc, sub_self, norm_zero] at hge
          linarith [(hr c hc).1]
        · have hmem' : q ∈ Metric.closedBall q (r2 q) :=
            Metric.mem_closedBall_self (le_of_lt (lt_trans (hr q hc').1 (hr q hc').2))
          exact Set.disjoint_left.mp (hdisj c hc q hc' (Ne.symm hcc)) hq.1 hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (differentiableAt_periodicKernel (by simpa using hreg.2)).continuousAt.continuousWithinAt
    rw [integral_shellTerm_eq (hr c hc).1 (hr c hc).2 hf_ann hg_ann, smul_smul]
  rw [← hlhs_eq, hdiv_thm, hrhs_eq]

/-- Continuity of `r ↦ pairedFlux f c r` on `(0, δ)` when `f` and `periodicKernel` are
continuous on the punctured ball `closedBall c δ \ {c}`. -/
lemma continuousOn_pairedFlux {f : ℍ → ℍ} {c : ℍ} {δ : ℝ}
    (hf : ∀ q ∈ Metric.closedBall c δ, q ≠ c → ContinuousAt f q)
    (hg : ∀ q ∈ Metric.closedBall c δ, q ≠ c → ContinuousAt periodicKernel q) :
    ContinuousOn (pairedFlux f c) (Set.Ioo 0 δ) := by
  intro r₀ hr₀
  apply ContinuousAt.continuousWithinAt
  set ε : ℝ := min (r₀ / 2) ((δ - r₀) / 2)
  have hε : 0 < ε := by
    have h1 : 0 < r₀ / 2 := by linarith [hr₀.1]
    have h2 : 0 < (δ - r₀) / 2 := by linarith [hr₀.2]
    exact lt_min h1 h2
  have : CompactSpace (Metric.sphere (0 : ℍ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℍ) 1)
  set K : Set (ℝ × Metric.sphere (0 : ℍ) 1) := Set.Icc (r₀ - ε) (r₀ + ε) ×ˢ Set.univ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_univ
  set F : ℝ × Metric.sphere (0 : ℍ) 1 → ℍ :=
    fun p => periodicKernel (c + p.1 • (p.2 : ℍ)) * (p.2 : ℍ) * f (c + p.1 • (p.2 : ℍ))
  have hF_cont : ContinuousOn F K := by
    intro p hp
    have hr1 : 0 < p.1 := by
      have : r₀ - ε ≤ p.1 := hp.1.1
      have : ε ≤ r₀ / 2 := min_le_left _ _
      linarith [hr₀.1]
    have hr2 : p.1 ≤ δ := by
      have : p.1 ≤ r₀ + ε := hp.1.2
      have : ε ≤ (δ - r₀) / 2 := min_le_right _ _
      linarith [hr₀.2]
    have hq_mem : c + p.1 • (p.2 : ℍ) ∈ Metric.closedBall c δ := by
      simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr1.le, show ‖(p.2 : ℍ)‖ = 1 by simp, mul_one]
      exact hr2
    have hq_ne : c + p.1 • (p.2 : ℍ) ≠ c := by
      intro heq
      have h0 : p.1 • (p.2 : ℍ) = 0 := by simpa using heq
      have hnorm : ‖p.1 • (p.2 : ℍ)‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hr1.le, show ‖(p.2 : ℍ)‖ = 1 by simp, mul_one] at hnorm
      linarith
    have hmap : Continuous (fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => c + p'.1 • (p'.2 : ℍ)) :=
      continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    have hg_at : ContinuousAt
        (fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => periodicKernel (c + p'.1 • (p'.2 : ℍ))) p :=
      ContinuousAt.comp (f := fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => c + p'.1 • (p'.2 : ℍ))
        (hg _ hq_mem hq_ne) hmap.continuousAt
    have hf_at : ContinuousAt
        (fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => f (c + p'.1 • (p'.2 : ℍ))) p :=
      ContinuousAt.comp (f := fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => c + p'.1 • (p'.2 : ℍ))
        (hf _ hq_mem hq_ne) hmap.continuousAt
    have hu_at : ContinuousAt (fun p' : ℝ × Metric.sphere (0 : ℍ) 1 => (p'.2 : ℍ)) p :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    exact ((hg_at.mul hu_at).mul hf_at).continuousWithinAt
  have hF_uc := hK_comp.uniformContinuousOn_of_continuous hF_cont
  set σ := (volume : Measure ℍ).toSphere
  have hσ_pos : 0 < σ.real Set.univ := toSphere_univ_pos
  have hI_cont : ContinuousAt (fun r : ℝ => ∫ u : Metric.sphere (0 : ℍ) 1, F (r, u) ∂σ) r₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    rw [Metric.uniformContinuousOn_iff] at hF_uc
    rcases hF_uc (η / (2 * σ.real Set.univ)) (by positivity) with ⟨ρ, hρ, hρ_bound⟩
    have hδ' : 0 < min ρ ε := lt_min hρ hε
    filter_upwards [Metric.ball_mem_nhds r₀ hδ'] with r hr
    have hr_lt_ρ : dist r r₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hr) (min_le_left _ _)
    have hr_lt_ε : dist r r₀ < ε := lt_of_lt_of_le (Metric.mem_ball.mp hr) (min_le_right _ _)
    have hr_Icc : r ∈ Set.Icc (r₀ - ε) (r₀ + ε) := by
      rw [Real.dist_eq, abs_lt] at hr_lt_ε
      exact ⟨by linarith, by linarith⟩
    have hr0_Icc : r₀ ∈ Set.Icc (r₀ - ε) (r₀ + ε) := ⟨by linarith, by linarith⟩
    have hcont_r : Continuous (fun u : Metric.sphere (0 : ℍ) 1 => F (r, u)) := by
      rw [← continuousOn_univ]
      refine hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro u _
      exact ⟨hr_Icc, Set.mem_univ u⟩
    have hcont_r0 : Continuous (fun u : Metric.sphere (0 : ℍ) 1 => F (r₀, u)) := by
      rw [← continuousOn_univ]
      refine hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro u _
      exact ⟨hr0_Icc, Set.mem_univ u⟩
    have hint_r : Integrable (fun u : Metric.sphere (0 : ℍ) 1 => F (r, u)) σ :=
      hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_r0 : Integrable (fun u : Metric.sphere (0 : ℍ) 1 => F (r₀, u)) σ :=
      hcont_r0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub hint_r hint_r0]
    have hpt : ∀ u : Metric.sphere (0 : ℍ) 1,
        ‖F (r, u) - F (r₀, u)‖ ≤ η / (2 * σ.real Set.univ) := by
      intro u
      have hdist_prod : dist (r, u) (r₀, u) < ρ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hr_lt_ρ
      have hlt := hρ_bound (r, u) ⟨hr_Icc, Set.mem_univ u⟩ (r₀, u) ⟨hr0_Icc, Set.mem_univ u⟩ hdist_prod
      rw [dist_eq_norm] at hlt
      exact hlt.le
    calc
      ‖∫ u : Metric.sphere (0 : ℍ) 1, (F (r, u) - F (r₀, u)) ∂σ‖
          ≤ ∫ u : Metric.sphere (0 : ℍ) 1, ‖F (r, u) - F (r₀, u)‖ ∂σ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _u : Metric.sphere (0 : ℍ) 1, (η / (2 * σ.real Set.univ)) ∂σ :=
            integral_mono (hint_r.sub hint_r0).norm (integrable_const _) hpt
      _ = σ.real Set.univ * (η / (2 * σ.real Set.univ)) := by
            simp [integral_const]
      _ = η / 2 := by field_simp [hσ_pos.ne']
      _ < η := by linarith
  have hsc : ContinuousAt (fun r : ℝ => r ^ 3 / σ.real Set.univ) r₀ :=
    ((continuous_id.pow 3).div_const _).continuousAt
  exact hsc.smul hI_cont

/-- Averaging a continuous function against narrow `radialCutoffDeriv` shells recovers its value. -/
lemma tendsto_radialCutoff_average {g : ℝ → ℍ} {a b r₀ : ℝ}
    (ha : a < r₀) (hb : r₀ < b) (hg : ContinuousOn g (Set.Ioo a b)) :
    Tendsto
      (fun ε : ℝ => ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε),
        radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r)
      (𝓝[>] (0 : ℝ)) (𝓝 (g r₀)) := by
  have hg_at : ContinuousAt g r₀ := hg.continuousAt (Ioo_mem_nhds ha hb)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont := Metric.tendsto_nhds.mp hg_at.tendsto (η / 2) (by positivity)
  rcases Metric.mem_nhds_iff.mp hcont with ⟨δ₁, hδ₁, hδ₁_sub⟩
  set δ : ℝ := min δ₁ (min ((r₀ - a) / 2) ((b - r₀) / 2))
  have hδ : 0 < δ := by
    have h1 : 0 < (r₀ - a) / 2 := by linarith
    have h2 : 0 < (b - r₀) / 2 := by linarith
    exact lt_min hδ₁ (lt_min h1 h2)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hlt : r₀ - ε < r₀ + ε := by linarith [hε.1]
  have hε_lt1 : ε < δ₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lta : ε < (r₀ - a) / 2 :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_ltb : ε < (b - r₀) / 2 :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsub_Ioo : Set.Icc (r₀ - ε) (r₀ + ε) ⊆ Set.Ioo a b := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg_Icc : ContinuousOn g (Set.Icc (r₀ - ε) (r₀ + ε)) := hg.mono hsub_Ioo
  have hint1 : IntegrableOn (fun r => radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r)
      (Set.Ioo (r₀ - ε) (r₀ + ε)) volume :=
    ((continuous_radialCutoffDeriv _ _).continuousOn.smul hg_Icc).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun r => radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r₀)
      (Set.Ioo (r₀ - ε) (r₀ + ε)) volume :=
    ((continuous_radialCutoffDeriv _ _).continuousOn.smul continuousOn_const).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hint_cd : IntegrableOn (radialCutoffDeriv (r₀ - ε) (r₀ + ε))
      (Set.Ioo (r₀ - ε) (r₀ + ε)) volume :=
    (continuous_radialCutoffDeriv _ _).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hconst_eq : g r₀ = ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε),
      radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r₀ := by
    rw [integral_smul_const, integral_radialCutoffDeriv hlt, one_smul]
  rw [dist_eq_norm, hconst_eq, ← integral_sub hint1 hint2]
  have hpt : ∀ r ∈ Set.Ioo (r₀ - ε) (r₀ + ε),
      ‖radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r -
        radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r₀‖ ≤
      (η / 2) * radialCutoffDeriv (r₀ - ε) (r₀ + ε) r := by
    intro r hr
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (radialCutoffDeriv_nonneg hlt r)]
    have hdist : dist r r₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    have hlt' : ‖g r - g r₀‖ < η / 2 := by
      simpa [dist_eq_norm] using hδ₁_sub hdist
    have hnonneg : 0 ≤ radialCutoffDeriv (r₀ - ε) (r₀ + ε) r := radialCutoffDeriv_nonneg hlt r
    calc
      radialCutoffDeriv (r₀ - ε) (r₀ + ε) r * ‖g r - g r₀‖
          ≤ radialCutoffDeriv (r₀ - ε) (r₀ + ε) r * (η / 2) :=
            mul_le_mul_of_nonneg_left hlt'.le hnonneg
      _ = (η / 2) * radialCutoffDeriv (r₀ - ε) (r₀ + ε) r := mul_comm _ _
  calc
    ‖∫ r in Set.Ioo (r₀ - ε) (r₀ + ε),
        (radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r -
          radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r₀)‖
        ≤ ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε),
            ‖radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r -
              radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • g r₀‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε), (η / 2) * radialCutoffDeriv (r₀ - ε) (r₀ + ε) r := by
          refine setIntegral_mono_on (hint1.sub hint2).norm (hint_cd.const_mul (η / 2))
            measurableSet_Ioo hpt
    _ = (η / 2) * ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε), radialCutoffDeriv (r₀ - ε) (r₀ + ε) r :=
          integral_const_mul _ _
    _ = η / 2 := by rw [integral_radialCutoffDeriv hlt, mul_one]
    _ < η := by linarith

/-- For any finite set `S ⊂ openBoxQ N M`, there is a uniform positive radius `δ` whose closed balls
around `S` are pairwise disjoint and stay inside `openBoxQ N M`. -/
lemma exists_admissible_radius {S : Finset ℍ} {N : ℕ} {M : ℝ}
    (hS : ∀ c ∈ S, c ∈ openBoxQ N M) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ c ∈ S, Metric.closedBall c δ ⊆ openBoxQ N M) ∧
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → Disjoint (Metric.closedBall c₁ δ) (Metric.closedBall c₂ δ)) := by
  have hwall : ∀ c ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall c ρ ⊆ openBoxQ N M := by
    intro c hc
    rcases hS c hc with ⟨hc0, hc1, hc2, hc3⟩
    set d0 := ((N : ℝ) + 1 / 2) - |c.re|
    set d1 := M - |c.imI|
    set d2 := M - |c.imJ|
    set d3 := M - |c.imK|
    have hd0 : 0 < d0 := by dsimp only [d0]; linarith
    have hd1 : 0 < d1 := by dsimp only [d1]; linarith
    have hd2 : 0 < d2 := by dsimp only [d2]; linarith
    have hd3 : 0 < d3 := by dsimp only [d3]; linarith
    set ρ := min (min d0 d1) (min d2 d3) / 2
    have hρ : 0 < ρ := by positivity
    refine ⟨ρ, hρ, fun q hq => ?_⟩
    have hq_norm : ‖q - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
    have hre : |q.re - c.re| ≤ ρ := by
      have hsq : |q.re - c.re| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
        nlinarith [sq_nonneg (q.imI - c.imI), sq_nonneg (q.imJ - c.imJ), sq_nonneg (q.imK - c.imK)]
      have hle : |q.re - c.re| ≤ ‖q - c‖ := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      linarith
    have himI : |q.imI - c.imI| ≤ ρ := by
      have hsq : |q.imI - c.imI| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
        nlinarith [sq_nonneg (q.re - c.re), sq_nonneg (q.imJ - c.imJ), sq_nonneg (q.imK - c.imK)]
      have hle : |q.imI - c.imI| ≤ ‖q - c‖ := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      linarith
    have himJ : |q.imJ - c.imJ| ≤ ρ := by
      have hsq : |q.imJ - c.imJ| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
        nlinarith [sq_nonneg (q.re - c.re), sq_nonneg (q.imI - c.imI), sq_nonneg (q.imK - c.imK)]
      have hle : |q.imJ - c.imJ| ≤ ‖q - c‖ := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      linarith
    have himK : |q.imK - c.imK| ≤ ρ := by
      have hsq : |q.imK - c.imK| ^ 2 ≤ ‖q - c‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
        nlinarith [sq_nonneg (q.re - c.re), sq_nonneg (q.imI - c.imI), sq_nonneg (q.imJ - c.imJ)]
      have hle : |q.imK - c.imK| ≤ ‖q - c‖ := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      linarith
    have hρ0 : ρ < d0 := by
      have : min (min d0 d1) (min d2 d3) ≤ d0 := le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [ρ]; linarith
    have hρ1 : ρ < d1 := by
      have : min (min d0 d1) (min d2 d3) ≤ d1 := le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [ρ]; linarith
    have hρ2 : ρ < d2 := by
      have : min (min d0 d1) (min d2 d3) ≤ d2 := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [ρ]; linarith
    have hρ3 : ρ < d3 := by
      have : min (min d0 d1) (min d2 d3) ≤ d3 := le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [ρ]; linarith
    have habs0 : |q.re| ≤ |c.re| + |q.re - c.re| := by
      have := abs_add_le c.re (q.re - c.re); simpa [add_sub_cancel] using this
    have habs1 : |q.imI| ≤ |c.imI| + |q.imI - c.imI| := by
      have := abs_add_le c.imI (q.imI - c.imI); simpa [add_sub_cancel] using this
    have habs2 : |q.imJ| ≤ |c.imJ| + |q.imJ - c.imJ| := by
      have := abs_add_le c.imJ (q.imJ - c.imJ); simpa [add_sub_cancel] using this
    have habs3 : |q.imK| ≤ |c.imK| + |q.imK - c.imK| := by
      have := abs_add_le c.imK (q.imK - c.imK); simpa [add_sub_cancel] using this
    dsimp only [d0, d1, d2, d3] at hρ0 hρ1 hρ2 hρ3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  choose ρ hρ_pos hρ_sub using hwall
  set pairs : Finset (ℍ × ℍ) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  set wallSet : Finset ℝ := S.attach.image (fun c => ρ c.1 c.2)
  set distSet : Finset ℝ := pairs.image (fun p => ‖p.1 - p.2‖ / 3)
  set allR : Finset ℝ := insert 1 (wallSet ∪ distSet)
  have hall_ne : allR.Nonempty := Finset.insert_nonempty 1 _
  set δ : ℝ := allR.min' hall_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [allR, wallSet, distSet, pairs, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
      Finset.mem_product] at hr
    rcases hr with rfl | ⟨c, hc, rfl⟩ | ⟨p, ⟨⟨_, _⟩, hne⟩, rfl⟩
    · norm_num
    · exact hρ_pos c hc
    · have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro c hc
    have hle : δ ≤ ρ c hc := by
      apply Finset.min'_le
      simp only [allR, wallSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
    exact (Metric.closedBall_subset_closedBall hle).trans (hρ_sub c hc)
  · intro c₁ hc₁ c₂ hc₂ hne
    have hle : δ ≤ ‖c₁ - c₂‖ / 3 := by
      apply Finset.min'_le
      simp only [allR, distSet, pairs, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product]
      exact Or.inr (Or.inr ⟨(c₁, c₂), ⟨⟨hc₁, hc₂⟩, hne⟩, rfl⟩)
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have h1 : ‖q - c₁‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1
    have h2 : ‖q - c₂‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq2
    have htri : ‖c₁ - c₂‖ ≤ ‖q - c₁‖ + ‖q - c₂‖ := by
      have heq : c₁ - c₂ = -(q - c₁) + (q - c₂) := by abel
      rw [heq]
      calc
        ‖-(q - c₁) + (q - c₂)‖ ≤ ‖-(q - c₁)‖ + ‖q - c₂‖ := norm_add_le _ _
        _ = ‖q - c₁‖ + ‖q - c₂‖ := by rw [norm_neg]
    have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith

/-- Near every integer `m : ℤ` off `P`, `pairedFlux f (m : ℍ) r → f (m : ℍ)` as `r → 0⁺`. -/
lemma pairedFlux_tendsto_at_int {P : Finset ℍ} {f : ℍ → ℍ}
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {m : ℤ} (hm : (m : ℍ) ∉ P) :
    Tendsto (pairedFlux f (m : ℍ)) (𝓝[>] (0 : ℝ)) (𝓝 (f (m : ℍ))) := by
  have hf_cont : ContinuousAt f (m : ℍ) := (hf_fueter (m : ℍ) hm).1.continuousAt
  have hreg_cont : ContinuousAt (regularPart m) (m : ℍ) := continuousAt_regularPart m
  have hprod_cont : ContinuousAt (fun q : ℍ => ‖regularPart m q‖ * ‖f q‖) (m : ℍ) :=
    hreg_cont.norm.mul hf_cont.norm
  have hP_open : (P : Set ℍ)ᶜ ∈ 𝓝 (m : ℍ) :=
    P.finite_toSet.isClosed.isOpen_compl.mem_nhds hm
  rcases Metric.mem_nhds_iff.mp hP_open with ⟨δ₀, hδ₀, hδ₀_sub⟩
  set σ := (volume : Measure ℍ).toSphere
  have hσ_pos : 0 < σ.real Set.univ := toSphere_univ_pos
  rw [Metric.tendsto_nhds]
  intro η hη
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hf_cont.tendsto (η / 2) (by positivity)) with
    ⟨δ₁, hδ₁, hδ₁_sub⟩
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hprod_cont.tendsto 1 zero_lt_one) with
    ⟨δ₂, hδ₂, hδ₂_sub⟩
  set B : ℝ := ‖regularPart m (m : ℍ)‖ * ‖f (m : ℍ)‖ + 1
  have hB_pos : 0 < B := by positivity
  set δ₃ : ℝ := min 1 (η / (4 * B))
  have hδ₃ : 0 < δ₃ := lt_min zero_lt_one (by positivity)
  set δ : ℝ := min (min δ₀ δ₁) (min δ₂ (min (1 / 2) δ₃))
  have hδ : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_lt0 : r < δ₀ := lt_of_lt_of_le hr.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_lt1 : r < δ₁ := lt_of_lt_of_le hr.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr_lt2 : r < δ₂ := lt_of_lt_of_le hr.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_lt_half : r < 1 / 2 :=
    lt_of_lt_of_le hr.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hr_lt3 : r < δ₃ :=
    lt_of_lt_of_le hr.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hr_le1 : r ≤ 1 := le_of_lt (lt_of_lt_of_le hr_lt3 (min_le_left _ _))
  have hr_le_eta : r ≤ η / (4 * B) := le_of_lt (lt_of_lt_of_le hr_lt3 (min_le_right _ _))
  have hsplit_u : ∀ u : Metric.sphere (0 : ℍ) 1,
      r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) =
        f ((m : ℍ) + r • (u : ℍ)) +
          r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) := by
    intro u
    have hu_norm : ‖(u : ℍ)‖ = 1 := by simp
    have hkt : r ^ 3 • (kernelTerm ((m : ℍ) + r • (u : ℍ)) m * (u : ℍ)) = 1 := by
      unfold kernelTerm
      dsimp only
      have hst_smul : star (r • (u : ℍ)) = r • star (u : ℍ) := starCLM.map_smul r (u : ℍ)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one,
        hst_smul, smul_smul, smul_mul_assoc, star_q_mul_q, hu_norm]
      have h1 : (((1 : ℝ) ^ 2 : ℝ) : ℍ) = 1 := by norm_num
      rw [h1, smul_smul]
      have hcoeff : r ^ 3 * ((r ^ 4)⁻¹ * r) = 1 := by field_simp [hr_pos.ne']
      rw [hcoeff, one_smul]
    rw [periodicKernel_eq_add_regularPart m ((m : ℍ) + r • (u : ℍ)), add_mul, add_mul, smul_add,
      ← smul_mul_assoc, hkt, one_mul]
  have hcont_g : Continuous (fun u : Metric.sphere (0 : ℍ) 1 =>
      r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ)))) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hnorm_u : ‖((m : ℍ) + r • (u : ℍ)) - (m : ℍ)‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
        show ‖(u : ℍ)‖ = 1 by simp, mul_one]
    have hnotP : (m : ℍ) + r • (u : ℍ) ∉ P := by
      have hball : (m : ℍ) + r • (u : ℍ) ∈ Metric.ball (m : ℍ) δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hnorm_u]
        exact hr_lt0
      exact hδ₀_sub hball
    have hnotInt : ∀ k : ℤ, (m : ℍ) + r • (u : ℍ) ≠ (k : ℍ) := by
      intro k heq
      by_cases hkm : k = m
      · rw [hkm] at heq
        have hzero : r • (u : ℍ) = 0 := by
          have := congrArg (fun x : ℍ => x - (m : ℍ)) heq
          simpa using this
        have : ‖r • (u : ℍ)‖ = 0 := by rw [hzero, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, show ‖(u : ℍ)‖ = 1 by simp, mul_one] at this
        linarith
      · have hdist_int : 1 ≤ ‖(k : ℍ) - (m : ℍ)‖ := by
          have hsq : ‖(k : ℍ) - (m : ℍ)‖ ^ 2 = ((k - m).natAbs : ℝ) ^ 2 := by
            rw [qNorm_sq, int_natAbs_cast_eq_abs, Int.cast_sub, sq_abs]
            simp
          have hge1 : (1 : ℝ) ≤ ((k - m).natAbs : ℝ) := by
            have : 1 ≤ (k - m).natAbs := by omega
            exact_mod_cast this
          have hsq1 : (1 : ℝ) ^ 2 ≤ ‖(k : ℍ) - (m : ℍ)‖ ^ 2 := by nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq1
        have hsub : (k : ℍ) - (m : ℍ) = r • (u : ℍ) := by
          rw [← heq, add_sub_cancel_left]
        rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le, show ‖(u : ℍ)‖ = 1 by simp,
          mul_one] at hdist_int
        linarith
    have hmap : Continuous (fun v : Metric.sphere (0 : ℍ) 1 => (m : ℍ) + r • (v : ℍ)) :=
      continuous_const.add
        ((continuous_const : Continuous (fun _ : Metric.sphere (0 : ℍ) 1 => r)).smul
          continuous_subtype_val)
    have hg_at : ContinuousAt
        (fun v : Metric.sphere (0 : ℍ) 1 => periodicKernel ((m : ℍ) + r • (v : ℍ))) u :=
      ContinuousAt.comp (f := fun v : Metric.sphere (0 : ℍ) 1 => (m : ℍ) + r • (v : ℍ))
        (differentiableAt_periodicKernel hnotInt).continuousAt hmap.continuousAt
    have hf_at : ContinuousAt
        (fun v : Metric.sphere (0 : ℍ) 1 => f ((m : ℍ) + r • (v : ℍ))) u :=
      ContinuousAt.comp (f := fun v : Metric.sphere (0 : ℍ) 1 => (m : ℍ) + r • (v : ℍ))
        (hf_fueter _ hnotP).1.continuousAt hmap.continuousAt
    have hu_at : ContinuousAt (fun v : Metric.sphere (0 : ℍ) 1 => (v : ℍ)) u :=
      continuous_subtype_val.continuousAt
    exact (continuousAt_const : ContinuousAt (fun _ : Metric.sphere (0 : ℍ) 1 => r ^ 3) u).smul
      ((hg_at.mul hu_at).mul hf_at)
  have hint_g : Integrable (fun u : Metric.sphere (0 : ℍ) 1 =>
      r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ)))) σ :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hflux_eq : pairedFlux f (m : ℍ) r =
      (σ.real Set.univ)⁻¹ • ∫ u : Metric.sphere (0 : ℍ) 1,
        r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) ∂σ := by
    simp only [pairedFlux, σ]
    rw [integral_smul, smul_smul, div_eq_inv_mul]
  have hfm_eq : f (m : ℍ) = (σ.real Set.univ)⁻¹ • ∫ _u : Metric.sphere (0 : ℍ) 1, f (m : ℍ) ∂σ := by
    rw [integral_const, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
  rw [dist_eq_norm, hflux_eq, hfm_eq, ← smul_sub, ← integral_sub hint_g (integrable_const _),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
  have hpt : ∀ u : Metric.sphere (0 : ℍ) 1,
      ‖r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) -
        f (m : ℍ)‖ ≤ 3 * η / 4 := by
    intro u
    rw [hsplit_u u]
    have hrearr :
        f ((m : ℍ) + r • (u : ℍ)) +
          r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) -
          f (m : ℍ) =
        (f ((m : ℍ) + r • (u : ℍ)) - f (m : ℍ)) +
          r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))) := by
      abel
    rw [hrearr]
    have hnorm_u : ‖((m : ℍ) + r • (u : ℍ)) - (m : ℍ)‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
        show ‖(u : ℍ)‖ = 1 by simp, mul_one]
    have h1 : ‖f ((m : ℍ) + r • (u : ℍ)) - f (m : ℍ)‖ ≤ η / 2 := by
      have hmem : (m : ℍ) + r • (u : ℍ) ∈ Metric.ball (m : ℍ) δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hnorm_u]
        exact hr_lt1
      have hlt : dist (f ((m : ℍ) + r • (u : ℍ))) (f (m : ℍ)) < η / 2 := hδ₁_sub hmem
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have h2 : ‖regularPart m ((m : ℍ) + r • (u : ℍ))‖ * ‖f ((m : ℍ) + r • (u : ℍ))‖ ≤ B := by
      have hmem : (m : ℍ) + r • (u : ℍ) ∈ Metric.ball (m : ℍ) δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm, hnorm_u]
        exact hr_lt2
      have hlt : dist (‖regularPart m ((m : ℍ) + r • (u : ℍ))‖ * ‖f ((m : ℍ) + r • (u : ℍ))‖)
          (‖regularPart m (m : ℍ)‖ * ‖f (m : ℍ)‖) < 1 := hδ₂_sub hmem
      rw [Real.dist_eq, abs_lt] at hlt
      dsimp only [B]
      linarith
    have h3 : ‖r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) *
        f ((m : ℍ) + r • (u : ℍ)))‖ ≤ η / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr_pos.le 3)]
      have hmul : ‖regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))‖ ≤
          ‖regularPart m ((m : ℍ) + r • (u : ℍ))‖ * ‖f ((m : ℍ) + r • (u : ℍ))‖ := by
        calc
          ‖regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))‖
              ≤ ‖regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ)‖ * ‖f ((m : ℍ) + r • (u : ℍ))‖ :=
                norm_mul_le _ _
          _ ≤ (‖regularPart m ((m : ℍ) + r • (u : ℍ))‖ * ‖(u : ℍ)‖) *
                ‖f ((m : ℍ) + r • (u : ℍ))‖ := by gcongr; exact norm_mul_le _ _
          _ = ‖regularPart m ((m : ℍ) + r • (u : ℍ))‖ * ‖f ((m : ℍ) + r • (u : ℍ))‖ := by
                rw [show ‖(u : ℍ)‖ = 1 by simp, mul_one]
      have hr3 : r ^ 3 ≤ r := by
        have hsq : r ^ 2 ≤ 1 := by nlinarith
        nlinarith
      calc
        r ^ 3 * ‖regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ))‖
            ≤ r * B := by
              calc
                r ^ 3 * ‖regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) *
                    f ((m : ℍ) + r • (u : ℍ))‖
                    ≤ r ^ 3 * B := mul_le_mul_of_nonneg_left (le_trans hmul h2) (pow_nonneg hr_pos.le 3)
                _ ≤ r * B := mul_le_mul_of_nonneg_right hr3 hB_pos.le
        _ ≤ (η / (4 * B)) * B := mul_le_mul_of_nonneg_right hr_le_eta hB_pos.le
        _ = η / 4 := by field_simp [hB_pos.ne']
    calc
      ‖(f ((m : ℍ) + r • (u : ℍ)) - f (m : ℍ)) +
          r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) * f ((m : ℍ) + r • (u : ℍ)))‖
          ≤ ‖f ((m : ℍ) + r • (u : ℍ)) - f (m : ℍ)‖ +
            ‖r ^ 3 • (regularPart m ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) *
              f ((m : ℍ) + r • (u : ℍ)))‖ := norm_add_le _ _
      _ ≤ η / 2 + η / 4 := add_le_add h1 h3
      _ = 3 * η / 4 := by ring
  calc
    (σ.real Set.univ)⁻¹ *
        ‖∫ u : Metric.sphere (0 : ℍ) 1,
          (r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) *
            f ((m : ℍ) + r • (u : ℍ))) - f (m : ℍ)) ∂σ‖
        ≤ (σ.real Set.univ)⁻¹ *
            ∫ u : Metric.sphere (0 : ℍ) 1,
              ‖r ^ 3 • (periodicKernel ((m : ℍ) + r • (u : ℍ)) * (u : ℍ) *
                f ((m : ℍ) + r • (u : ℍ))) - f (m : ℍ)‖ ∂σ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hσ_pos.le)
    _ ≤ (σ.real Set.univ)⁻¹ * ∫ _u : Metric.sphere (0 : ℍ) 1, (3 * η / 4) ∂σ :=
          mul_le_mul_of_nonneg_left
            (integral_mono (hint_g.sub (integrable_const _)).norm (integrable_const _) hpt)
            (inv_nonneg.mpr hσ_pos.le)
    _ = 3 * η / 4 := by
          simp only [integral_const, smul_eq_mul]
          field_simp [hσ_pos.ne']
    _ < η := by linarith

/-- Every singularity inside `openBoxQ N M` has a locally constant `pairedFlux` near `r = 0⁺`,
giving the residue limit and the exact box-flux identity. -/
lemma box_singularity_flux_const
    {P : Finset ℍ} {f : ℍ → ℍ}
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {N : ℕ} {M : ℝ} (hM : 0 < M)
    (hP_box : ∀ a ∈ P, a ∈ openBoxQ N M) :
    ∃ (δ : ℝ) (res : ℍ → ℍ), 0 < δ ∧
      (∀ c ∈ boxSingularities P N, ∀ r ∈ Set.Ioo 0 δ, pairedFlux f c r = res c) ∧
      (quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ) •
        (∑ c ∈ boxSingularities P N, res c) = boxBoundaryFlux f N M := by
  set S := boxSingularities P N
  have hS_box : ∀ c ∈ S, c ∈ openBoxQ N M := by
    intro c hc
    simp only [S, boxSingularities, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hc
    rcases hc with hP | ⟨m, ⟨hm1, hm2⟩, rfl⟩
    · exact hP_box c hP
    · simp only [openBoxQ, Set.mem_ofPred_eq, Quaternion.re_intCast, Quaternion.imI_intCast,
        Quaternion.imJ_intCast, Quaternion.imK_intCast, abs_zero]
      have hre : |(m : ℝ)| < (N : ℝ) + 1 / 2 := by
        rw [abs_lt]
        have h1 : (-(N : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (m : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hm2
        push_cast at h1 h2
        constructor <;> linarith
      exact ⟨hre, hM, hM, hM⟩
  rcases exists_admissible_radius hS_box with ⟨δ, hδ_pos, hinside, hdisj⟩
  set C : ℝ := quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ
  have hC_pos : 0 < C := mul_pos quatHaarFactor_pos toSphere_univ_pos
  set r1_0 : ℍ → ℝ := fun _ => δ / 4
  set r2_0 : ℍ → ℝ := fun _ => δ / 2
  set res : ℍ → ℍ := fun c =>
    ∫ r in Set.Ioo (δ / 4) (δ / 2), radialCutoffDeriv (δ / 4) (δ / 2) r • pairedFlux f c r
  have hbase : C • ∑ c ∈ S, res c = boxBoundaryFlux f N M := by
    refine box_flux_identity hf_fueter hM
      (r1 := r1_0) (r2 := r2_0)
      (fun _ _ => ⟨by dsimp only [r1_0]; positivity, by dsimp only [r1_0, r2_0]; linarith⟩)
      (fun c₁ hc₁ c₂ hc₂ hne =>
        (hdisj c₁ hc₁ c₂ hc₂ hne).mono
          (Metric.closedBall_subset_closedBall (by dsimp only [r2_0]; linarith))
          (Metric.closedBall_subset_closedBall (by dsimp only [r2_0]; linarith)))
      (fun c hc =>
        (Metric.closedBall_subset_closedBall (by dsimp only [r2_0]; linarith)).trans (hinside c hc))
  refine ⟨δ, res, hδ_pos, ?_, hbase⟩
  intro c₀ hc₀ r₀ hr₀
  have havg_eq : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ ≤ δ →
      ∫ r in Set.Ioo s₁ s₂, radialCutoffDeriv s₁ s₂ r • pairedFlux f c₀ r = res c₀ := by
    intro s₁ s₂ hs1 hs12 hs2
    classical
    let r1' : ℍ → ℝ := fun c => if c = c₀ then s₁ else δ / 4
    let r2' : ℍ → ℝ := fun c => if c = c₀ then s₂ else δ / 2
    have hr' : ∀ c ∈ S, 0 < r1' c ∧ r1' c < r2' c := by
      intro c _
      by_cases h : c = c₀
      · simp [r1', r2', h, hs1, hs12]
      · simp [r1', r2', h]; constructor <;> linarith
    have hr2'_le : ∀ c ∈ S, r2' c ≤ δ := by
      intro c _
      by_cases h : c = c₀
      · simp [r2', h, hs2]
      · simp [r2', h]; linarith
    have hvar := box_flux_identity hf_fueter hM (r1 := r1') (r2 := r2') hr'
      (fun c₁ hc₁ c₂ hc₂ hne =>
        (hdisj c₁ hc₁ c₂ hc₂ hne).mono
          (Metric.closedBall_subset_closedBall (hr2'_le c₁ hc₁))
          (Metric.closedBall_subset_closedBall (hr2'_le c₂ hc₂)))
      (fun c hc => (Metric.closedBall_subset_closedBall (hr2'_le c hc)).trans (hinside c hc))
    have hsum_eq :
        ∑ c ∈ S, ∫ r in Set.Ioo (r1' c) (r2' c), radialCutoffDeriv (r1' c) (r2' c) r • pairedFlux f c r =
        ∑ c ∈ S, res c := by
      have hsm : C • ∑ c ∈ S,
          ∫ r in Set.Ioo (r1' c) (r2' c), radialCutoffDeriv (r1' c) (r2' c) r • pairedFlux f c r =
        C • ∑ c ∈ S, res c := hvar.trans hbase.symm
      exact smul_right_injective ℍ hC_pos.ne' hsm
    rw [← Finset.add_sum_erase S _ hc₀, ← Finset.add_sum_erase S res hc₀] at hsum_eq
    have herase_eq :
        ∑ c ∈ S.erase c₀,
          ∫ r in Set.Ioo (r1' c) (r2' c), radialCutoffDeriv (r1' c) (r2' c) r • pairedFlux f c r =
        ∑ c ∈ S.erase c₀, res c := by
      apply Finset.sum_congr rfl
      intro c hc
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      simp [r1', r2', hne, res]
    rw [herase_eq] at hsum_eq
    have hhead := add_right_cancel hsum_eq
    simpa [r1', r2'] using hhead
  have hcont_pf : ContinuousOn (pairedFlux f c₀) (Set.Ioo 0 δ) := by
    refine continuousOn_pairedFlux ?_ ?_
    · intro q hq hqne
      have hq_box : q ∈ openBoxQ N M := hinside c₀ hc₀ hq
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc (boxMin N M) (boxMax N M) := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        have hmem' : q ∈ Metric.closedBall q δ := Metric.mem_closedBall_self hδ_pos.le
        exact Set.disjoint_left.mp (hdisj c₀ hc₀ q hc' (Ne.symm hqne)) hq hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (hf_fueter q (by simpa using hreg.1)).1.continuousAt
    · intro q hq hqne
      have hq_box : q ∈ openBoxQ N M := hinside c₀ hc₀ hq
      have hq_Icc : quatEquiv.symm q ∈ Set.Icc (boxMin N M) (boxMax N M) := by
        have hopen := (mem_openBoxQ_iff N M (quatEquiv.symm q)).mp (by simpa using hq_box)
        exact ⟨fun i => le_of_lt (hopen i (Set.mem_univ i)).1,
          fun i => le_of_lt (hopen i (Set.mem_univ i)).2⟩
      have hq_notS : q ∉ S := by
        intro hc'
        have hmem' : q ∈ Metric.closedBall q δ := Metric.mem_closedBall_self hδ_pos.le
        exact Set.disjoint_left.mp (hdisj c₀ hc₀ q hc' (Ne.symm hqne)) hq hmem'
      have hreg := not_mem_boxSingularities_regular hq_Icc (by simpa using hq_notS)
      exact (differentiableAt_periodicKernel (by simpa using hreg.2)).continuousAt
  have ht1 := tendsto_radialCutoff_average hr₀.1 hr₀.2 hcont_pf
  set ε₀ : ℝ := min (r₀ / 2) ((δ - r₀) / 2)
  have hε₀ : 0 < ε₀ := lt_min (by linarith [hr₀.1]) (by linarith [hr₀.2])
  have ht2 : Tendsto
      (fun ε : ℝ => ∫ r in Set.Ioo (r₀ - ε) (r₀ + ε),
        radialCutoffDeriv (r₀ - ε) (r₀ + ε) r • pairedFlux f c₀ r)
      (𝓝[>] (0 : ℝ)) (𝓝 (res c₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hs1 : 0 < r₀ - ε := by
      have : ε < r₀ / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
      linarith [hr₀.1]
    have hs12 : r₀ - ε < r₀ + ε := by linarith [hε.1]
    have hs2 : r₀ + ε ≤ δ := by
      have : ε < (δ - r₀) / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      linarith [hr₀.2]
    exact (havg_eq (r₀ - ε) (r₀ + ε) hs1 hs12 hs2).symm
  exact tendsto_nhds_unique ht1 ht2

/-- Existence of paired residue limits at all poles `a ∈ P`. -/
lemma exists_pole_residues
    {P : Finset ℍ} {f : ℍ → ℍ}
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0) :
    ∃ residues : ℍ → ℍ, ∀ a ∈ P, Tendsto (pairedFlux f a) (𝓝[>] (0 : ℝ)) (𝓝 (residues a)) := by
  have hex_box : ∃ (N : ℕ) (M : ℝ), 0 < M ∧ ∀ a ∈ P, a ∈ openBoxQ N M := by
    set B : ℝ := (∑ a ∈ P, ‖a‖) + 1
    have hB_pos : 0 < B := by
      have hnonneg : 0 ≤ ∑ a ∈ P, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, B ≤ (N : ℝ) := exists_nat_ge B
    refine ⟨N, B, hB_pos, fun a ha => ?_⟩
    have ha_le : ‖a‖ < B := by
      have hsum : ‖a‖ ≤ ∑ b ∈ P, ‖b‖ :=
        Finset.single_le_sum (fun b _ => norm_nonneg b) ha
      linarith
    have hre : |a.re| ≤ ‖a‖ := by
      have hsq : |a.re| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himI : |a.imI| ≤ ‖a‖ := by
      have hsq : |a.imI| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himJ : |a.imJ| ≤ ‖a‖ := by
      have hsq : |a.imJ| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himK : |a.imK| ≤ ‖a‖ := by
      have hsq : |a.imK| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]
        nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases hex_box with ⟨N, M, hM, hP_box⟩
  rcases box_singularity_flux_const hf_fueter hM hP_box with ⟨δ, res, hδ, hconst, _⟩
  refine ⟨res, fun a ha => ?_⟩
  have haS : a ∈ boxSingularities P N := Finset.mem_union_left _ ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact (hconst a haS r hr).symm

/-- Exact finite-box residue sum formula: for any `N, M` whose open box contains `P`,
`C_norm • (∑_{m=-N}^N f(m) + ∑_{a ∈ P} residues a) = boxBoundaryFlux f N M`. -/
lemma box_sum_residues_eq
    {P : Finset ℍ} {f : ℍ → ℍ}
    (hP_int : ∀ m : ℤ, (m : ℍ) ∉ P)
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {residues : ℍ → ℍ}
    (hres : ∀ a ∈ P, Tendsto (pairedFlux f a) (𝓝[>] (0 : ℝ)) (𝓝 (residues a)))
    {N : ℕ} {M : ℝ} (hM : 0 < M)
    (hP_box : ∀ a ∈ P, a ∈ openBoxQ N M) :
    (quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ) •
        ((∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a) =
      boxBoundaryFlux f N M := by
  rcases box_singularity_flux_const hf_fueter hM hP_box with ⟨δ, res, hδ, hconst, hflux⟩
  have hres_P : ∀ a ∈ P, res a = residues a := by
    intro a ha
    have haS : a ∈ boxSingularities P N := Finset.mem_union_left _ ha
    have ht : Tendsto (pairedFlux f a) (𝓝[>] (0 : ℝ)) (𝓝 (res a)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      exact (hconst a haS r hr).symm
    exact tendsto_nhds_unique ht (hres a ha)
  have hres_Z : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), res (m : ℍ) = f (m : ℍ) := by
    intro m hm
    have hmS : (m : ℍ) ∈ boxSingularities P N :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    have ht : Tendsto (pairedFlux f (m : ℍ)) (𝓝[>] (0 : ℝ)) (𝓝 (res (m : ℍ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      exact (hconst (m : ℍ) hmS r hr).symm
    exact tendsto_nhds_unique ht (pairedFlux_tendsto_at_int hf_fueter (hP_int m))
  have hdisj_PZ : Disjoint P ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun m : ℤ => (m : ℍ))) := by
    rw [Finset.disjoint_right]
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, _, rfl⟩
    exact hP_int m
  have hsum_split :
      ∑ c ∈ boxSingularities P N, res c =
        (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a := by
    rw [boxSingularities, Finset.sum_union hdisj_PZ, add_comm]
    congr 1
    · rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun m hm => hres_Z m hm
      · intro m₁ _ m₂ _ h
        have hre := congrArg QuaternionAlgebra.re h
        simp only [Quaternion.re_intCast] at hre
        exact_mod_cast hre
    · exact Finset.sum_congr rfl fun a ha => hres_P a ha
  rw [← hsum_split]
  exact hflux


lemma norm_qBasis (i : Fin 4) : ‖qBasis i‖ = 1 := by
  have hsq : ‖qBasis i‖ ^ 2 = 1 := by
    fin_cases i <;> rw [qNorm_sq] <;> simp [qBasis]
  nlinarith [norm_nonneg (qBasis i)]

lemma norm_fueterField_le (f : ℍ → ℍ) (q : ℍ) (i : Fin 4) :
    ‖fueterField f q i‖ ≤ ‖periodicKernel q‖ * ‖f q‖ := by
  unfold fueterField
  calc
    ‖periodicKernel q * qBasis i * f q‖
        ≤ ‖periodicKernel q * qBasis i‖ * ‖f q‖ := norm_mul_le _ _
    _ ≤ (‖periodicKernel q‖ * ‖qBasis i‖) * ‖f q‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖periodicKernel q‖ * ‖f q‖ := by rw [norm_qBasis, mul_one]

lemma quatEquiv_re (c : Fin 4 → ℝ) : (quatEquiv c).re = c 0 := rfl
lemma quatEquiv_imI (c : Fin 4 → ℝ) : (quatEquiv c).imI = c 1 := rfl
lemma quatEquiv_imJ (c : Fin 4 → ℝ) : (quatEquiv c).imJ = c 2 := rfl
lemma quatEquiv_imK (c : Fin 4 → ℝ) : (quatEquiv c).imK = c 3 := rfl

/-- Volume of a 3D box `Set.Icc a b` in `Fin 3 → ℝ`. -/
lemma volume_Icc_fin3 (a b : Fin 3 → ℝ) :
    (volume : Measure (Fin 3 → ℝ)) (Set.Icc a b) =
      ∏ j : Fin 3, ENNReal.ofReal (b j - a j) := by
  rw [← Set.pi_univ_Icc, volume_pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  exact Real.volume_Icc

/-- Real volume of a 3D box `Set.Icc a b` in `Fin 3 → ℝ`. -/
lemma volume_real_Icc_fin3 {a b : Fin 3 → ℝ} (hab : a ≤ b) :
    (volume : Measure (Fin 3 → ℝ)).real (Set.Icc a b) =
      ∏ j : Fin 3, (b j - a j) := by
  rw [Measure.real, volume_Icc_fin3 a b, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j))

/-- Real volume of a 2D box `Set.Icc a b` in `Fin 2 → ℝ`. -/
lemma volume_real_Icc_fin2 {a b : Fin 2 → ℝ} (hab : a ≤ b) :
    (volume : Measure (Fin 2 → ℝ)).real (Set.Icc a b) =
      ∏ j : Fin 2, (b j - a j) := by
  rw [Measure.real, ← Set.pi_univ_Icc, volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j))

/-- Elementary 1D bound: `∫_{[-M, M]} 4 / (N^2 + t^2) dt ≤ 16 / N` for `N ≥ 1`, `M ≥ 0`. -/
lemma integral_Icc_four_div_sq_add_le {N : ℕ} (hN : 1 ≤ N) (M : ℝ) :
    ∫ t : ℝ in Set.Icc (-M) M, 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 16 / (N : ℝ) := by
  set L : ℝ := max M (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hML : M ≤ L := le_max_left _ _
  have hNL : (N : ℝ) ≤ L := le_max_right _ _
  have hcont : Continuous (fun t : ℝ => 4 / ((N : ℝ) ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)
  have hnonneg : ∀ t : ℝ, 0 ≤ 4 / ((N : ℝ) ^ 2 + t ^ 2) := fun t => by positivity
  have hmono : ∫ t : ℝ in Set.Icc (-M) M, 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤
      ∫ t : ℝ in Set.Icc (-L) L, 4 / ((N : ℝ) ^ 2 + t ^ 2) := by
    refine setIntegral_mono_set (hcont.continuousOn.integrableOn_Icc)
      (Eventually.of_forall hnonneg) (Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsplit : ∫ t : ℝ in Set.Icc (-L) L, 4 / ((N : ℝ) ^ 2 + t ^ 2) =
      (∫ t in (-L)..(-(N : ℝ)), 4 / ((N : ℝ) ^ 2 + t ^ 2)) +
      (∫ t in (-(N : ℝ))..(N : ℝ), 4 / ((N : ℝ) ^ 2 + t ^ 2)) +
      (∫ t in (N : ℝ)..L, 4 / ((N : ℝ) ^ 2 + t ^ 2)) := by
    have hIcc : ∫ t : ℝ in Set.Icc (-L) L, 4 / ((N : ℝ) ^ 2 + t ^ 2) =
        ∫ t : ℝ in Set.Ioc (-L) L, 4 / ((N : ℝ) ^ 2 + t ^ 2) :=
      MeasureTheory.integral_Icc_eq_integral_Ioc
    rw [hIcc, ← intervalIntegral.integral_of_le (μ := (volume : Measure ℝ)) (by linarith : -L ≤ L)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-L) (-(N : ℝ)))
      (hcont.intervalIntegrable (μ := volume) (-(N : ℝ)) (N : ℝ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-L) (N : ℝ))
      (hcont.intervalIntegrable (μ := volume) (N : ℝ) L)
    rw [← h2, ← h1]
  have hmid : ∫ t in (-(N : ℝ))..(N : ℝ), 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 8 / (N : ℝ) := by
    have hle : ∀ t ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 4 / (N : ℝ) ^ 2 := by
      intro t _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith [sq_nonneg t]
    calc
      ∫ t in (-(N : ℝ))..(N : ℝ), 4 / ((N : ℝ) ^ 2 + t ^ 2)
          ≤ ∫ _t in (-(N : ℝ))..(N : ℝ), (4 / (N : ℝ) ^ 2) :=
            intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
              intervalIntegrable_const hle
      _ = ((N : ℝ) - (-(N : ℝ))) * (4 / (N : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 8 / (N : ℝ) := by field_simp [hNpos.ne']; ring
  have hpos_tail : ∫ t in (N : ℝ)..L, 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 4 / (N : ℝ) := by
    have hcont_inv : ContinuousOn (fun t : ℝ => 4 / t ^ 2) (Set.Icc (N : ℝ) L) := by
      intro t ht
      refine (continuousAt_const.div ((continuous_id.pow 2).continuousAt) ?_).continuousWithinAt
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le hNpos ht.1
      exact pow_ne_zero 2 htpos.ne'
    have hint_inv : IntervalIntegrable (fun t : ℝ => 4 / t ^ 2) volume (N : ℝ) L :=
      hcont_inv.intervalIntegrable_of_Icc hNL
    have hle : ∀ t ∈ Set.Icc (N : ℝ) L, 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 4 / t ^ 2 := by
      intro t ht
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le hNpos ht.1
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith [sq_nonneg (N : ℝ)]
    have hderiv : ∀ t ∈ Set.uIcc (N : ℝ) L, HasDerivAt (fun x : ℝ => -(4 / x)) (4 / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hNL] at ht
      have htne : t ≠ 0 := (lt_of_lt_of_le hNpos ht.1).ne'
      have h1 := ((hasDerivAt_inv htne).const_mul 4).neg
      have hfn : (-fun y : ℝ => 4 * y⁻¹) = fun x : ℝ => -(4 / x) := by
        funext x; simp [div_eq_mul_inv]
      have hdv : -(4 * -(t ^ 2)⁻¹) = 4 / t ^ 2 := by ring
      rwa [hfn, hdv] at h1
    calc
      ∫ t in (N : ℝ)..L, 4 / ((N : ℝ) ^ 2 + t ^ 2)
          ≤ ∫ t in (N : ℝ)..L, 4 / t ^ 2 :=
            intervalIntegral.integral_mono_on hNL (hcont.intervalIntegrable _ _) hint_inv hle
      _ = -(4 / L) - -(4 / (N : ℝ)) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv
      _ ≤ 4 / (N : ℝ) := by
            have hLpos : 0 < L := lt_of_lt_of_le hNpos hNL
            have : 0 ≤ 4 / L := by positivity
            linarith
  have hneg_tail : ∫ t in (-L)..(-(N : ℝ)), 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 4 / (N : ℝ) := by
    have hcont_inv : ContinuousOn (fun t : ℝ => 4 / t ^ 2) (Set.Icc (-L) (-(N : ℝ))) := by
      intro t ht
      refine (continuousAt_const.div ((continuous_id.pow 2).continuousAt) ?_).continuousWithinAt
      have htneg : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
      exact pow_ne_zero 2 htneg.ne
    have hint_inv : IntervalIntegrable (fun t : ℝ => 4 / t ^ 2) volume (-L) (-(N : ℝ)) :=
      hcont_inv.intervalIntegrable_of_Icc (by linarith)
    have hle : ∀ t ∈ Set.Icc (-L) (-(N : ℝ)), 4 / ((N : ℝ) ^ 2 + t ^ 2) ≤ 4 / t ^ 2 := by
      intro t ht
      have htneg : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
      apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_neg htneg)
      linarith [sq_nonneg (N : ℝ)]
    have hderiv : ∀ t ∈ Set.uIcc (-L) (-(N : ℝ)),
        HasDerivAt (fun x : ℝ => -(4 / x)) (4 / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have htne : t ≠ 0 := (lt_of_le_of_lt ht.2 (by linarith)).ne
      have h1 := ((hasDerivAt_inv htne).const_mul 4).neg
      have hfn : (-fun y : ℝ => 4 * y⁻¹) = fun x : ℝ => -(4 / x) := by
        funext x; simp [div_eq_mul_inv]
      have hdv : -(4 * -(t ^ 2)⁻¹) = 4 / t ^ 2 := by ring
      rwa [hfn, hdv] at h1
    calc
      ∫ t in (-L)..(-(N : ℝ)), 4 / ((N : ℝ) ^ 2 + t ^ 2)
          ≤ ∫ t in (-L)..(-(N : ℝ)), 4 / t ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _) hint_inv hle
      _ = -(4 / (-(N : ℝ))) - -(4 / (-L)) :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv
      _ ≤ 4 / (N : ℝ) := by
            have hLpos : 0 < L := lt_of_lt_of_le hNpos hNL
            have heq : -(4 / (-(N : ℝ))) - -(4 / (-L)) = 4 / (N : ℝ) - 4 / L := by
              field_simp [hNpos.ne', hLpos.ne']
            rw [heq]
            have : 0 ≤ 4 / L := by positivity
            linarith
  have h16 : 4 / (N : ℝ) + 8 / (N : ℝ) + 4 / (N : ℝ) = 16 / (N : ℝ) := by ring
  linarith

/-- Elementary 3D cone integral bound for each coordinate `j : Fin 3`. -/
lemma integral_cone_fin3_le {N : ℕ} (hN : 1 ≤ N) (M : ℝ) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
      (if ∀ l : Fin 3, |x l| ≤ |x j| then
        ((1 + (x j) ^ 2) * ((N : ℝ) ^ 2 + (x j) ^ 2))⁻¹ else 0) ≤ 16 / (N : ℝ) := by
  set a : Fin 3 → ℝ := fun _ => -M
  set b : Fin 3 → ℝ := fun _ => M
  set g : (Fin 3 → ℝ) → ℝ := fun x =>
    if ∀ l : Fin 3, |x l| ≤ |x j| then
      ((1 + (x j) ^ 2) * ((N : ℝ) ^ 2 + (x j) ^ 2))⁻¹ else 0
  set e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  set S : Set (ℝ × (Fin 2 → ℝ)) :=
    Set.Icc (-M) M ×ˢ Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M)
  set F : ℝ × (Fin 2 → ℝ) → ℝ := fun p =>
    if ∀ l : Fin 2, |p.2 l| ≤ |p.1| then
      ((1 + p.1 ^ 2) * ((N : ℝ) ^ 2 + p.1 ^ 2))⁻¹ else 0
  have hcomp_eq : ∫ x : Fin 3 → ℝ in Set.Icc a b, g x = ∫ p : ℝ × (Fin 2 → ℝ), S.indicator F p := by
    rw [← integral_indicator measurableSet_Icc, ← hmp.integral_comp' (g := S.indicator F)]
    congr 1
    funext x
    have hmem_iff : x ∈ Set.Icc a b ↔ e x ∈ S := by
      simp only [Set.mem_Icc, S, Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_apply,
        a, b, Pi.le_def]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1 j, h2 j⟩, ⟨fun l => h1 (j.succAbove l), fun l => h2 (j.succAbove l)⟩⟩
      · rintro ⟨⟨h1j, h2j⟩, ⟨h1r, h2r⟩⟩
        constructor
        · intro l
          by_cases hlj : l = j
          · rw [hlj]; exact h1j
          · rcases Fin.exists_succAbove_eq hlj with ⟨k, rfl⟩
            exact h1r k
        · intro l
          by_cases hlj : l = j
          · rw [hlj]; exact h2j
          · rcases Fin.exists_succAbove_eq hlj with ⟨k, rfl⟩
            exact h2r k
    by_cases hx : x ∈ Set.Icc a b
    · have hxe : e x ∈ S := hmem_iff.mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxe]
      have hcond : (∀ l : Fin 3, |x l| ≤ |x j|) ↔ ∀ l : Fin 2, |x (j.succAbove l)| ≤ |x j| := by
        constructor
        · intro h l; exact h (j.succAbove l)
        · intro h l
          by_cases hlj : l = j
          · rw [hlj]
          · rcases Fin.exists_succAbove_eq hlj with ⟨k, rfl⟩
            exact h k
      simp only [g, F, e, MeasurableEquiv.piFinSuccAbove_apply, hcond]
      rfl
    · have hxe : e x ∉ S := fun h => hx (hmem_iff.mpr h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxe]
  rw [hcomp_eq]
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | ∀ l : Fin 2, |p.2 l| ≤ |p.1|} := by
      have heq : {p : ℝ × (Fin 2 → ℝ) | ∀ l : Fin 2, |p.2 l| ≤ |p.1|} =
          ⋂ l : Fin 2, {p : ℝ × (Fin 2 → ℝ) | |p.2 l| ≤ |p.1|} := by
        ext p; simp
      rw [heq]
      refine MeasurableSet.iInter fun l => ?_
      exact measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply l).comp measurable_snd))
        (continuous_abs.measurable.comp measurable_fst)
    have hval : Measurable (fun p : ℝ × (Fin 2 → ℝ) => ((1 + p.1 ^ 2) * ((N : ℝ) ^ 2 + p.1 ^ 2))⁻¹) :=
      ((measurable_const.add (measurable_fst.pow_const 2)).mul
        (measurable_const.add (measurable_fst.pow_const 2))).inv
    exact Measurable.ite hset hval measurable_const
  have hint_SF : Integrable (S.indicator F) (volume.prod volume) := by
    have hS_fin : (volume.prod volume : Measure (ℝ × (Fin 2 → ℝ))) S < ⊤ := by
      rw [Measure.prod_prod]
      have h1 : (volume : Measure ℝ) (Set.Icc (-M) M) < ⊤ := measure_Icc_lt_top
      have h2 : (volume : Measure (Fin 2 → ℝ)) (Set.Icc (fun _ => -M) (fun _ => M)) < ⊤ := by
        rw [← Set.pi_univ_Icc, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
      exact ENNReal.mul_lt_top h1 h2
    refine Integrable.mono'
      ((integrable_indicator_iff hS_meas).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hS_fin.ne)))
      (hF_meas.indicator hS_meas).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp, F]
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hden : 1 ≤ (1 + p.1 ^ 2) * ((N : ℝ) ^ 2 + p.1 ^ 2) := by
          nlinarith [sq_nonneg p.1]
        exact inv_le_one_of_one_le₀ hden
      · simp
    · simp [Set.indicator_of_notMem hp]
  change ∫ p : ℝ × (Fin 2 → ℝ), S.indicator F p ∂(volume.prod volume) ≤ 16 / (N : ℝ)
  rw [integral_prod _ hint_SF]
  have houter_eq :
      ∫ t : ℝ, ∫ y : Fin 2 → ℝ, S.indicator F (t, y) =
        ∫ t : ℝ in Set.Icc (-M) M,
          ∫ y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M), F (t, y) := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem ht, ← integral_indicator measurableSet_Icc]
      congr 1
      funext y
      by_cases hy : y ∈ Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M)
      · rw [Set.indicator_of_mem (show (t, y) ∈ S from ⟨ht, hy⟩), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show (t, y) ∉ S from fun h => hy h.2),
          Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ y : Fin 2 → ℝ, S.indicator F (t, y) = 0 := fun y =>
        Set.indicator_of_notMem (show (t, y) ∉ S from fun h => ht h.1) F
      simp_rw [hzero, integral_zero]
  rw [houter_eq]
  have hinner_le : ∀ t ∈ Set.Icc (-M) M,
      ∫ y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M), F (t, y) ≤
        4 / ((N : ℝ) ^ 2 + t ^ 2) := by
    intro t ht
    have ht_abs : |t| ≤ M := abs_le.mpr ht
    have hsub : Set.Icc (fun _ : Fin 2 => -|t|) (fun _ : Fin 2 => |t|) ⊆
        Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M) := by
      intro y hy
      exact ⟨fun l => by linarith [hy.1 l], fun l => by linarith [hy.2 l]⟩
    have hinner_eq :
        ∫ y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M), F (t, y) =
          ∫ _y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -|t|) (fun _ : Fin 2 => |t|),
            ((1 + t ^ 2) * ((N : ℝ) ^ 2 + t ^ 2))⁻¹ := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      congr 1
      funext y
      by_cases hy : y ∈ Set.Icc (fun _ : Fin 2 => -|t|) (fun _ : Fin 2 => |t|)
      · have hyM : y ∈ Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M) := hsub hy
        have hall : ∀ l : Fin 2, |y l| ≤ |t| := fun l => abs_le.mpr ⟨hy.1 l, hy.2 l⟩
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyM, F, hall]
      · simp only [Set.indicator_of_notMem hy]
        by_cases hyM : y ∈ Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M)
        · simp only [Set.indicator_of_mem hyM, F]
          have hnot : ¬ ∀ l : Fin 2, |y l| ≤ |t| := by
            intro hall
            exact hy ⟨fun l => (abs_le.mp (hall l)).1, fun l => (abs_le.mp (hall l)).2⟩
          simp [hnot]
        · simp [Set.indicator_of_notMem hyM]
    rw [hinner_eq, setIntegral_const, smul_eq_mul,
      volume_real_Icc_fin2 (fun _ => by linarith [abs_nonneg t])]
    rw [Fin.prod_univ_two]
    have h4 : (|t| - -|t|) * (|t| - -|t|) = 4 * t ^ 2 := by
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    rw [h4]
    have hden1 : 0 < 1 + t ^ 2 := by positivity
    have hden2 : 0 < (N : ℝ) ^ 2 + t ^ 2 := by positivity
    have hfrac : 4 * t ^ 2 * ((1 + t ^ 2) * ((N : ℝ) ^ 2 + t ^ 2))⁻¹ =
        (t ^ 2 / (1 + t ^ 2)) * (4 / ((N : ℝ) ^ 2 + t ^ 2)) := by
      field_simp [hden1.ne', hden2.ne']
    rw [hfrac]
    have hle1 : t ^ 2 / (1 + t ^ 2) ≤ 1 := by
      rw [div_le_one hden1]
      linarith
    have hnonneg4 : 0 ≤ 4 / ((N : ℝ) ^ 2 + t ^ 2) := by positivity
    calc
      (t ^ 2 / (1 + t ^ 2)) * (4 / ((N : ℝ) ^ 2 + t ^ 2))
          ≤ 1 * (4 / ((N : ℝ) ^ 2 + t ^ 2)) := mul_le_mul_of_nonneg_right hle1 hnonneg4
      _ = 4 / ((N : ℝ) ^ 2 + t ^ 2) := one_mul _
  have hint_inner : IntegrableOn
      (fun t : ℝ => ∫ y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M), F (t, y))
      (Set.Icc (-M) M) volume := by
    have h1 := hint_SF.integral_prod_left
    have h2 : IntegrableOn (fun t : ℝ => ∫ y : Fin 2 → ℝ, S.indicator F (t, y))
        (Set.Icc (-M) M) volume := h1.integrableOn
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    funext y
    by_cases hy : y ∈ Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M)
    · rw [Set.indicator_of_mem (show (t, y) ∈ S from ⟨ht, hy⟩), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (show (t, y) ∉ S from fun h => hy h.2),
        Set.indicator_of_notMem hy]
  have hcont4 : Continuous (fun t : ℝ => 4 / ((N : ℝ) ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)
  calc
    ∫ t : ℝ in Set.Icc (-M) M,
        ∫ y : Fin 2 → ℝ in Set.Icc (fun _ : Fin 2 => -M) (fun _ : Fin 2 => M), F (t, y)
        ≤ ∫ t : ℝ in Set.Icc (-M) M, 4 / ((N : ℝ) ^ 2 + t ^ 2) :=
          setIntegral_mono_on hint_inner hcont4.continuousOn.integrableOn_Icc measurableSet_Icc
            hinner_le
    _ ≤ 16 / (N : ℝ) := integral_Icc_four_div_sq_add_le hN M

/-- 3D end-face integral bound:
`∫_{[-M, M]^3} ((1 + ‖x‖^2)(N^2 + ‖x‖^2))⁻¹ dx ≤ 48 / N` for `N ≥ 1`, `M ≥ 0`. -/
lemma integral_endFace_kernel_le {N : ℕ} (hN : 1 ≤ N) (M : ℝ) :
    ∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
      ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
        ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹ ≤ 48 / (N : ℝ) := by
  set a : Fin 3 → ℝ := fun _ => -M
  set b : Fin 3 → ℝ := fun _ => M
  set h : (Fin 3 → ℝ) → ℝ := fun x =>
    ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
      ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹
  set g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x =>
    if ∀ l : Fin 3, |x l| ≤ |x j| then
      ((1 + (x j) ^ 2) * ((N : ℝ) ^ 2 + (x j) ^ 2))⁻¹ else 0
  have hle : ∀ x : Fin 3 → ℝ, h x ≤ ∑ j : Fin 3, g j x := by
    intro x
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun l : Fin 3 => |x l|)
      Finset.univ_nonempty
    have hmax : ∀ l : Fin 3, |x l| ≤ |x j₀| := fun l => hj₀ l (Finset.mem_univ l)
    have hsq_le : (x j₀) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      fin_cases j₀
      · change (x 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      · change (x 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      · change (x 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hterm_le : h x ≤ g j₀ x := by
      dsimp only [h, g]
      rw [if_pos hmax]
      apply inv_anti₀ (by positivity)
      have h1 : 1 + (x j₀) ^ 2 ≤ 1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by linarith
      have h2 : (N : ℝ) ^ 2 + (x j₀) ^ 2 ≤ (N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
        linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hnonneg : ∀ j : Fin 3, 0 ≤ g j x := by
      intro j; simp only [g]; split_ifs <;> positivity
    exact le_trans hterm_le (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j₀))
  have hh_cont : Continuous h := by
    have hsum : Continuous (fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) :=
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
    exact ((continuous_const.add hsum).mul (continuous_const.add hsum)).inv₀ (fun x => by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hnn : 0 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by positivity
      have h1 : 0 < 1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by linarith
      have h2 : 0 < (N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by positivity
      exact (mul_pos h1 h2).ne')
  have hg_int : ∀ j : Fin 3, IntegrableOn (g j) (Set.Icc a b) volume := by
    intro j
    have hmeas : Measurable (g j) := by
      have hset : MeasurableSet {x : Fin 3 → ℝ | ∀ l : Fin 3, |x l| ≤ |x j|} := by
        have heq : {x : Fin 3 → ℝ | ∀ l : Fin 3, |x l| ≤ |x j|} =
            ⋂ l : Fin 3, {x : Fin 3 → ℝ | |x l| ≤ |x j|} := by ext x; simp
        rw [heq]
        exact MeasurableSet.iInter fun l =>
          measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply l))
            (continuous_abs.measurable.comp (measurable_pi_apply j))
      have hval : Measurable (fun x : Fin 3 → ℝ => ((1 + (x j) ^ 2) * ((N : ℝ) ^ 2 + (x j) ^ 2))⁻¹) :=
        ((measurable_const.add ((measurable_pi_apply j).pow_const 2)).mul
          (measurable_const.add ((measurable_pi_apply j).pow_const 2))).inv
      exact Measurable.ite hset hval measurable_const
    have hfin : (volume : Measure (Fin 3 → ℝ)) (Set.Icc a b) < ⊤ := by
      rw [← Set.pi_univ_Icc, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne))
      hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    simp only [g]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hden : 1 ≤ (1 + (x j) ^ 2) * ((N : ℝ) ^ 2 + (x j) ^ 2) := by nlinarith [sq_nonneg (x j)]
      exact inv_le_one_of_one_le₀ hden
    · simp
  calc
    ∫ x : Fin 3 → ℝ in Set.Icc a b, h x
        ≤ ∫ x : Fin 3 → ℝ in Set.Icc a b, ∑ j : Fin 3, g j x :=
          setIntegral_mono_on hh_cont.continuousOn.integrableOn_Icc
            (integrable_finsetSum Finset.univ fun j _ => hg_int j) measurableSet_Icc
            fun x _ => hle x
    _ = ∑ j : Fin 3, ∫ x : Fin 3 → ℝ in Set.Icc a b, g j x :=
          integral_finsetSum Finset.univ fun j _ => hg_int j
    _ ≤ ∑ _j : Fin 3, (16 / (N : ℝ)) :=
          Finset.sum_le_sum fun j _ => integral_cone_fin3_le hN M j
    _ = 48 / (N : ℝ) := by simp; ring

/-- Uniform norm bound on `boxBoundaryFlux f N M` separating side-face (`O(N / M^2)`) and
end-face (`O(1 / N)`) contributions. -/
lemma norm_boxBoundaryFlux_le
    {P : Finset ℍ} {f : ℍ → ℍ} {C R₀ : ℝ}
    (hC : 0 < C)
    (hR0 : ∀ q : ℍ, R₀ ≤ ‖q‖ → q ∉ P ∧ ‖f q‖ ≤ C / ‖q‖ ^ 2)
    (hf_fueter : ∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0)
    {N : ℕ} {M : ℝ} (hN1 : 1 ≤ N) (hNR : R₀ ≤ (N : ℝ)) (hM1 : 1 ≤ M) (hMR : R₀ ≤ M) :
    ‖boxBoundaryFlux f N M‖ ≤ 240 * C * (2 * (N : ℝ) + 1) / M ^ 2 + 4800 * C / (N : ℝ) := by
  set a := boxMin N M
  set b := boxMax N M
  have hMpos : 0 < M := by linarith
  have hab : a ≤ b := boxMin_le_boxMax N hMpos
  have hface_side : ∀ (i : Fin 4), i ≠ 0 → ∀ (val : ℝ), (val = -M ∨ val = M) →
      ‖∫ x : Fin 3 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth val x)) i‖ ≤
        40 * C * (2 * (N : ℝ) + 1) / M ^ 2 := by
    intro i hi val hval
    have hab' : a ∘ i.succAbove ≤ b ∘ i.succAbove := fun j => hab (i.succAbove j)
    have hvol_lt : (volume : Measure (Fin 3 → ℝ)) (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) < ⊤ := by
      rw [← Set.pi_univ_Icc, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
    have hpt : ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ‖fueterField f (quatEquiv (i.insertNth val x)) i‖ ≤ 10 * C / M ^ 4 := by
      intro x _
      set q := quatEquiv (i.insertNth val x)
      have him_ge : M ^ 2 ≤ imNormSq q := by
        have hval_sq : val ^ 2 = M ^ 2 := by rcases hval with rfl | rfl <;> ring
        fin_cases i
        · exact absurd rfl hi
        · have h1 : q.imI = val := by
            dsimp only [q]; rw [quatEquiv_imI]
            exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 4) val x
          unfold imNormSq; rw [h1, hval_sq]; nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
        · have h2 : q.imJ = val := by
            dsimp only [q]; rw [quatEquiv_imJ]
            exact Fin.insertNth_apply_same (α := fun _ => ℝ) (2 : Fin 4) val x
          unfold imNormSq; rw [h2, hval_sq]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imK]
        · have h3 : q.imK = val := by
            dsimp only [q]; rw [quatEquiv_imK]
            exact Fin.insertNth_apply_same (α := fun _ => ℝ) (3 : Fin 4) val x
          unfold imNormSq; rw [h3, hval_sq]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ]
      have him1 : 1 ≤ imNormSq q := by nlinarith
      have hker : ‖periodicKernel q‖ ≤ 10 / M ^ 2 :=
        le_trans (norm_periodicKernel_le_of_imNormSq_ge_one him1)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) him_ge)
      have hq_sq : M ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [qNorm_sq]; unfold imNormSq at him_ge; nlinarith [sq_nonneg q.re]
      have hq_ge : M ≤ ‖q‖ := le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hq_sq
      have hf_le : ‖f q‖ ≤ C / M ^ 2 :=
        le_trans (hR0 q (le_trans hMR hq_ge)).2
          (div_le_div_of_nonneg_left hC.le (by positivity) hq_sq)
      calc
        ‖fueterField f q i‖ ≤ ‖periodicKernel q‖ * ‖f q‖ := norm_fueterField_le f q i
        _ ≤ (10 / M ^ 2) * (C / M ^ 2) :=
            mul_le_mul hker hf_le (norm_nonneg _) (by positivity)
        _ = 10 * C / M ^ 4 := by ring
    have hvol_eq : (volume : Measure (Fin 3 → ℝ)).real
        (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) = 4 * (2 * (N : ℝ) + 1) * M ^ 2 := by
      rw [volume_real_Icc_fin3 hab', Fin.prod_univ_three]
      fin_cases i
      · exact absurd rfl hi
      · simp [a, b, boxMin, boxMax, Fin.succAbove]; ring
      · simp [a, b, boxMin, boxMax, Fin.succAbove]; ring
      · simp [a, b, boxMin, boxMax, Fin.succAbove]; ring
    calc
      ‖∫ x : Fin 3 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth val x)) i‖
          ≤ (10 * C / M ^ 4) * (volume : Measure (Fin 3 → ℝ)).real
              (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
            norm_setIntegral_le_of_norm_le_const hvol_lt hpt
      _ = (10 * C / M ^ 4) * (4 * (2 * (N : ℝ) + 1) * M ^ 2) := by rw [hvol_eq]
      _ = 40 * C * (2 * (N : ℝ) + 1) / M ^ 2 := by field_simp [hMpos.ne']; ring
  have hface_end : ∀ (val : ℝ) (n : ℤ), val = (n : ℝ) + 1 / 2 → (N : ℝ) ≤ |val| →
      ‖∫ x : Fin 3 → ℝ in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          fueterField f (quatEquiv ((0 : Fin 4).insertNth val x)) 0‖ ≤
        2400 * C / (N : ℝ) := by
    intro val n hval_n hval_ge
    have hIcc_eq : Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove) =
        Set.Icc (fun _ : Fin 3 => -M) (fun _ : Fin 3 => M) := by
      congr 1 <;> (funext j; fin_cases j <;> rfl)
    rw [hIcc_eq]
    have hq_norm_ge : ∀ x : Fin 3 → ℝ,
        (N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ≤
          ‖quatEquiv ((0 : Fin 4).insertNth val x)‖ ^ 2 := by
      intro x
      rw [qNorm_sq]
      have hval_sq : (N : ℝ) ^ 2 ≤ val ^ 2 := by
        rw [← sq_abs val]
        exact pow_le_pow_left₀ (by positivity) hval_ge 2
      have hre : (quatEquiv ((0 : Fin 4).insertNth val x)).re = val := by
        rw [quatEquiv_re]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 4) val x
      have h1 : (quatEquiv ((0 : Fin 4).insertNth val x)).imI = x 0 := by
        rw [quatEquiv_imI]; rfl
      have h2 : (quatEquiv ((0 : Fin 4).insertNth val x)).imJ = x 1 := by
        rw [quatEquiv_imJ]; rfl
      have h3 : (quatEquiv ((0 : Fin 4).insertNth val x)).imK = x 2 := by
        rw [quatEquiv_imK]; rfl
      rw [hre, h1, h2, h3]
      linarith
    have hcont_end : Continuous (fun x : Fin 3 → ℝ =>
        fueterField f (quatEquiv ((0 : Fin 4).insertNth val x)) 0) := by
      rw [continuous_iff_continuousAt]
      intro x
      set q := quatEquiv ((0 : Fin 4).insertNth val x)
      have hq_re : q.re = (n : ℝ) + 1 / 2 := by
        have : q.re = val := by
          dsimp only [q]; rw [quatEquiv_re]
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 4) val x
        linarith
      have hq_notInt : ∀ m : ℤ, q ≠ (m : ℍ) := by
        intro m heq
        have hre := congrArg QuaternionAlgebra.re heq
        simp only [Quaternion.re_intCast] at hre
        have h2 : (2 * (m : ℤ) : ℝ) = (2 * n + 1 : ℤ) := by push_cast; linarith
        have h2' : 2 * m = 2 * n + 1 := by exact_mod_cast h2
        omega
      have hq_geN : (N : ℝ) ≤ ‖q‖ := by
        have hsq : (N : ℝ) ^ 2 ≤ ‖q‖ ^ 2 := by
          have := hq_norm_ge x
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      have hq_notP : q ∉ P := (hR0 q (le_trans hNR hq_geN)).1
      have hmap : Continuous (fun y : Fin 3 → ℝ => quatEquiv ((0 : Fin 4).insertNth val y)) := by
        have hlin : Continuous (fun y : Fin 3 → ℝ => (0 : Fin 4).insertNth (α := fun _ => ℝ) val y) := by
          rw [continuous_pi_iff]
          intro k
          fin_cases k
          · change Continuous (fun _ : Fin 3 → ℝ => val); exact continuous_const
          · change Continuous (fun y : Fin 3 → ℝ => y 0); exact continuous_apply (0 : Fin 3)
          · change Continuous (fun y : Fin 3 → ℝ => y 1); exact continuous_apply (1 : Fin 3)
          · change Continuous (fun y : Fin 3 → ℝ => y 2); exact continuous_apply (2 : Fin 3)
        exact quatEquivCLM.continuous.comp hlin
      have hg_at : ContinuousAt (fun y : Fin 3 → ℝ =>
          periodicKernel (quatEquiv ((0 : Fin 4).insertNth val y))) x :=
        ContinuousAt.comp (f := fun y : Fin 3 → ℝ => quatEquiv ((0 : Fin 4).insertNth val y))
          (differentiableAt_periodicKernel hq_notInt).continuousAt hmap.continuousAt
      have hf_at : ContinuousAt (fun y : Fin 3 → ℝ =>
          f (quatEquiv ((0 : Fin 4).insertNth val y))) x :=
        ContinuousAt.comp (f := fun y : Fin 3 → ℝ => quatEquiv ((0 : Fin 4).insertNth val y))
          (hf_fueter q hq_notP).1.continuousAt hmap.continuousAt
      exact (hg_at.mul continuousAt_const).mul hf_at
    have hpt : ∀ x ∈ Set.Icc (fun _ : Fin 3 => -M) (fun _ : Fin 3 => M),
        ‖fueterField f (quatEquiv ((0 : Fin 4).insertNth val x)) 0‖ ≤
          (50 * C) * ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
            ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹ := by
      intro x _
      set q := quatEquiv ((0 : Fin 4).insertNth val x)
      have hq_re : q.re = (n : ℝ) + 1 / 2 := by
        have : q.re = val := by
          dsimp only [q]; rw [quatEquiv_re]
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 4) val x
        linarith
      have him_eq : imNormSq q = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        unfold imNormSq
        have h1 : q.imI = x 0 := by dsimp only [q]; rw [quatEquiv_imI]; rfl
        have h2 : q.imJ = x 1 := by dsimp only [q]; rw [quatEquiv_imJ]; rfl
        have h3 : q.imK = x 2 := by dsimp only [q]; rw [quatEquiv_imK]; rfl
        rw [h1, h2, h3]
      have hker : ‖periodicKernel q‖ ≤ 50 / (1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) := by
        simpa [him_eq] using norm_periodicKernel_le_on_half_int hq_re
      have hq_sq := hq_norm_ge x
      have hq_geN : (N : ℝ) ≤ ‖q‖ := by
        have hsq : (N : ℝ) ^ 2 ≤ ‖q‖ ^ 2 := by
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hden_pos : 0 < (N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by positivity
      have hf_le : ‖f q‖ ≤ C / ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) :=
        le_trans (hR0 q (le_trans hNR hq_geN)).2
          (div_le_div_of_nonneg_left hC.le hden_pos hq_sq)
      calc
        ‖fueterField f q 0‖ ≤ ‖periodicKernel q‖ * ‖f q‖ := norm_fueterField_le f q 0
        _ ≤ (50 / (1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))) *
              (C / ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))) :=
            mul_le_mul hker hf_le (norm_nonneg _) (by positivity)
        _ = (50 * C) * ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
              ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹ := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hcont_maj : Continuous (fun x : Fin 3 → ℝ =>
        (50 * C) * ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
          ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹) := by
      have hsum : Continuous (fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) :=
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
      exact continuous_const.mul (((continuous_const.add hsum).mul (continuous_const.add hsum)).inv₀
        fun x => by
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hnn : 0 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by positivity
          have h1 : 0 < 1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by linarith
          have h2 : 0 < (N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by positivity
          exact (mul_pos h1 h2).ne')
    calc
      ‖∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
          fueterField f (quatEquiv ((0 : Fin 4).insertNth val x)) 0‖
          ≤ ∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
              ‖fueterField f (quatEquiv ((0 : Fin 4).insertNth val x)) 0‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
            (50 * C) * ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
              ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹ :=
            setIntegral_mono_on hcont_end.norm.continuousOn.integrableOn_Icc
              hcont_maj.continuousOn.integrableOn_Icc measurableSet_Icc hpt
      _ = (50 * C) * ∫ x : Fin 3 → ℝ in Set.Icc (fun _ => -M) (fun _ => M),
            ((1 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) *
              ((N : ℝ) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)))⁻¹ :=
            integral_const_mul _ _
      _ ≤ (50 * C) * (48 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (integral_endFace_kernel_le hN1 M) (by positivity)
      _ = 2400 * C / (N : ℝ) := by ring
  unfold boxBoundaryFlux
  rw [Fin.sum_univ_four]
  have h0 : ‖(∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
        fueterField f (quatEquiv ((0 : Fin 4).insertNth (b 0) x)) 0) -
      ∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
        fueterField f (quatEquiv ((0 : Fin 4).insertNth (a 0) x)) 0‖ ≤
      4800 * C / (N : ℝ) := by
    have hb0 := hface_end (b 0) (N : ℤ) (by simp [b, boxMax]) (by
      simp only [b, boxMax]
      rw [abs_of_nonneg (by positivity)]
      linarith)
    have ha0 := hface_end (a 0) (-(N : ℤ) - 1) (by simp [a, boxMin]; ring) (by
      simp only [a, boxMin]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith)
    calc
      ‖(∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          fueterField f (quatEquiv ((0 : Fin 4).insertNth (b 0) x)) 0) -
        ∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          fueterField f (quatEquiv ((0 : Fin 4).insertNth (a 0) x)) 0‖
          ≤ ‖∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
              fueterField f (quatEquiv ((0 : Fin 4).insertNth (b 0) x)) 0‖ +
            ‖∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
              fueterField f (quatEquiv ((0 : Fin 4).insertNth (a 0) x)) 0‖ := norm_sub_le _ _
      _ ≤ 2400 * C / (N : ℝ) + 2400 * C / (N : ℝ) := add_le_add hb0 ha0
      _ = 4800 * C / (N : ℝ) := by ring
  have hside_pair : ∀ (i : Fin 4), i ≠ 0 →
      ‖(∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth (b i) x)) i) -
        ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth (a i) x)) i‖ ≤
        80 * C * (2 * (N : ℝ) + 1) / M ^ 2 := by
    intro i hi
    have hbi : b i = M := by fin_cases i <;> first | exact absurd rfl hi | rfl
    have hai : a i = -M := by fin_cases i <;> first | exact absurd rfl hi | rfl
    have hb_le := hface_side i hi (b i) (Or.inr hbi)
    have ha_le := hface_side i hi (a i) (Or.inl hai)
    calc
      ‖(∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth (b i) x)) i) -
        ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          fueterField f (quatEquiv (i.insertNth (a i) x)) i‖
          ≤ ‖∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              fueterField f (quatEquiv (i.insertNth (b i) x)) i‖ +
            ‖∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              fueterField f (quatEquiv (i.insertNth (a i) x)) i‖ := norm_sub_le _ _
      _ ≤ 40 * C * (2 * (N : ℝ) + 1) / M ^ 2 + 40 * C * (2 * (N : ℝ) + 1) / M ^ 2 :=
            add_le_add hb_le ha_le
      _ = 80 * C * (2 * (N : ℝ) + 1) / M ^ 2 := by ring
  have h1 := hside_pair 1 (by decide)
  have h2 := hside_pair 2 (by decide)
  have h3 := hside_pair 3 (by decide)
  have htri : ∀ x0 x1 x2 x3 : ℍ, ‖x0 + x1 + x2 + x3‖ ≤ ‖x0‖ + ‖x1‖ + ‖x2‖ + ‖x3‖ := by
    intro x0 x1 x2 x3
    calc
      ‖x0 + x1 + x2 + x3‖ ≤ ‖x0 + x1 + x2‖ + ‖x3‖ := norm_add_le _ _
      _ ≤ (‖x0 + x1‖ + ‖x2‖) + ‖x3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖x0‖ + ‖x1‖) + ‖x2‖) + ‖x3‖ := by gcongr; exact norm_add_le _ _
      _ = ‖x0‖ + ‖x1‖ + ‖x2‖ + ‖x3‖ := by ring
  have htot := htri
    ((∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
        fueterField f (quatEquiv ((0 : Fin 4).insertNth (b 0) x)) 0) -
      ∫ x in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
        fueterField f (quatEquiv ((0 : Fin 4).insertNth (a 0) x)) 0)
    ((∫ x in Set.Icc (a ∘ (1 : Fin 4).succAbove) (b ∘ (1 : Fin 4).succAbove),
        fueterField f (quatEquiv ((1 : Fin 4).insertNth (b 1) x)) 1) -
      ∫ x in Set.Icc (a ∘ (1 : Fin 4).succAbove) (b ∘ (1 : Fin 4).succAbove),
        fueterField f (quatEquiv ((1 : Fin 4).insertNth (a 1) x)) 1)
    ((∫ x in Set.Icc (a ∘ (2 : Fin 4).succAbove) (b ∘ (2 : Fin 4).succAbove),
        fueterField f (quatEquiv ((2 : Fin 4).insertNth (b 2) x)) 2) -
      ∫ x in Set.Icc (a ∘ (2 : Fin 4).succAbove) (b ∘ (2 : Fin 4).succAbove),
        fueterField f (quatEquiv ((2 : Fin 4).insertNth (a 2) x)) 2)
    ((∫ x in Set.Icc (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove),
        fueterField f (quatEquiv ((3 : Fin 4).insertNth (b 3) x)) 3) -
      ∫ x in Set.Icc (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove),
        fueterField f (quatEquiv ((3 : Fin 4).insertNth (a 3) x)) 3)
  dsimp only [a, b] at htot h0 h1 h2 h3
  have h240 :
      80 * C * (2 * (N : ℝ) + 1) / M ^ 2 + 80 * C * (2 * (N : ℝ) + 1) / M ^ 2 +
        80 * C * (2 * (N : ℝ) + 1) / M ^ 2 =
      240 * C * (2 * (N : ℝ) + 1) / M ^ 2 := by ring
  linarith

/-- Full proof of the Fueter residue summation formula (`OMA.S_mo_421499.main`). -/
theorem main_proof :
    ∀ (P : Finset ℍ) (f : ℍ → ℍ),
      (∀ m : ℤ, (m : ℍ) ∉ P) →
      (∀ q : ℍ, q ∉ P → DifferentiableAt ℝ f q ∧ fueter f q = 0) →
      (∃ (C R : ℝ) (k : ℕ), 0 < C ∧ 0 < R ∧ 1 < k ∧
        ∀ q : ℍ, q ∉ P → R ≤ ‖q‖ → ‖f q‖ ≤ C / ‖q‖ ^ k) →
      ∃ residues : ℍ → ℍ,
        (∀ a ∈ P, Tendsto (pairedFlux f a) (𝓝[>] (0 : ℝ)) (𝓝 (residues a))) ∧
        HasSum (fun m : ℤ => f (m : ℍ)) (-∑ a ∈ P, residues a) := by
  intro P f hP_int hf_fueter hdecay_ex
  rcases hdecay_ex with ⟨C, R, k, hC, hR, hk, hdecay⟩
  rcases exists_pole_residues hf_fueter with ⟨residues, hres⟩
  refine ⟨residues, hres, ?_⟩
  set B_P : ℝ := (∑ a ∈ P, ‖a‖) + 1
  set R₀ : ℝ := max (max R 1) B_P
  have hBP_pos : 0 < B_P := by
    have : 0 ≤ ∑ a ∈ P, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [B_P]; linarith
  have hR0_ge1 : 1 ≤ R₀ := le_trans (le_max_right R 1) (le_max_left _ _)
  have hR0_geR : R ≤ R₀ := le_trans (le_max_left R 1) (le_max_left _ _)
  have hR0_geBP : B_P ≤ R₀ := le_max_right _ _
  have hR0 : ∀ q : ℍ, R₀ ≤ ‖q‖ → q ∉ P ∧ ‖f q‖ ≤ C / ‖q‖ ^ 2 := by
    intro q hq
    have hnotP : q ∉ P := by
      intro hmem
      have hle : ‖q‖ ≤ ∑ a ∈ P, ‖a‖ := Finset.single_le_sum (fun a _ => norm_nonneg a) hmem
      dsimp only [B_P] at hR0_geBP
      linarith
    have hqR : R ≤ ‖q‖ := le_trans hR0_geR hq
    have hq1 : 1 ≤ ‖q‖ := le_trans hR0_ge1 hq
    have hpow : ‖q‖ ^ 2 ≤ ‖q‖ ^ k := pow_le_pow_right₀ hq1 (by omega : 2 ≤ k)
    have hf_le : ‖f q‖ ≤ C / ‖q‖ ^ 2 :=
      le_trans (hdecay q hnotP hqR)
        (div_le_div_of_nonneg_left hC.le (by positivity) hpow)
    exact ⟨hnotP, hf_le⟩
  have hP_box_of : ∀ (N : ℕ) (M : ℝ), R₀ ≤ (N : ℝ) → R₀ ≤ M → ∀ a ∈ P, a ∈ openBoxQ N M := by
    intro N M hN hM a ha
    have ha_lt : ‖a‖ < B_P := by
      have hsum : ‖a‖ ≤ ∑ b ∈ P, ‖b‖ := Finset.single_le_sum (fun b _ => norm_nonneg b) ha
      dsimp only [B_P]; linarith
    have hre : |a.re| ≤ ‖a‖ := by
      have hsq : |a.re| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]; nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himI : |a.imI| ≤ ‖a‖ := by
      have hsq : |a.imI| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]; nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himJ : |a.imJ| ≤ ‖a‖ := by
      have hsq : |a.imJ| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]; nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have himK : |a.imK| ≤ ‖a‖ := by
      have hsq : |a.imK| ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [qNorm_sq, sq_abs]; nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ]
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  set C_norm : ℝ := quatHaarFactor * (volume : Measure ℍ).toSphere.real Set.univ
  have hCnorm_pos : 0 < C_norm := mul_pos quatHaarFactor_pos toSphere_univ_pos
  -- Step 1: For every large `N`, sending `M → ∞` gives `O(1/N)` error bound.
  have hN_bound : ∀ N : ℕ, 1 ≤ N → R₀ ≤ (N : ℝ) →
      ‖(∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) - (-∑ a ∈ P, residues a)‖ ≤
        (4800 * C / C_norm) / (N : ℝ) := by
    intro N hN1 hNR
    have hC_bound : C_norm * ‖(∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a‖ ≤
        4800 * C / (N : ℝ) := by
      by_contra hgt
      push Not at hgt
      set ε : ℝ := C_norm * ‖(∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a‖ -
        4800 * C / (N : ℝ)
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set A : ℝ := 240 * C * (2 * (N : ℝ) + 1)
      have hA_pos : 0 < A := by positivity
      set M : ℝ := max (max R₀ 1) (A / ε + 1)
      have hMR : R₀ ≤ M := le_trans (le_max_left R₀ 1) (le_max_left _ _)
      have hM1 : 1 ≤ M := le_trans (le_max_right R₀ 1) (le_max_left _ _)
      have hM_gt : A / ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hM_pos : 0 < M := by linarith
      have hbox := box_sum_residues_eq hP_int hf_fueter hres hM_pos (hP_box_of N M hNR hMR)
      have hflux_le := norm_boxBoundaryFlux_le hC hR0 hf_fueter hN1 hNR hM1 hMR
      have hnorm_eq :
          C_norm * ‖(∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a‖ =
            ‖boxBoundaryFlux f N M‖ := by
        rw [← hbox, norm_smul, Real.norm_of_nonneg hCnorm_pos.le]
      have hAM2 : A / M ^ 2 < ε := by
        have hM2_ge : M ≤ M ^ 2 := by nlinarith
        have h1 : A / M ^ 2 ≤ A / M := div_le_div_of_nonneg_left hA_pos.le hM_pos hM2_ge
        have h2 : A / M < ε := by
          rw [div_lt_iff₀ hM_pos]
          have := (div_lt_iff₀ hε).mp hM_gt
          linarith
        linarith
      dsimp only [A, ε] at hAM2
      linarith
    rw [sub_neg_eq_add]
    have hdiv : ‖(∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ)) + ∑ a ∈ P, residues a‖ ≤
        (4800 * C / (N : ℝ)) / C_norm := (le_div_iff₀' hCnorm_pos).mpr hC_bound
    have hrearr : (4800 * C / (N : ℝ)) / C_norm = (4800 * C / C_norm) / (N : ℝ) := by ring
    rwa [hrearr] at hdiv
  -- Step 2: Symmetric partial sums converge to `-∑ a ∈ P, residues a`.
  have htend_sym :
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ))
        atTop (𝓝 (-∑ a ∈ P, residues a)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, max (max R₀ 1) ((4800 * C / C_norm) / η + 1) ≤ (N₀ : ℝ) :=
      exists_nat_ge _
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hN_cast : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNR : R₀ ≤ (N : ℝ) := le_trans (le_trans (le_max_left R₀ 1) (le_max_left _ _)) (le_trans hN₀ hN_cast)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_right R₀ 1) (le_max_left _ _)) (le_trans hN₀ hN_cast)
    have hN1 : 1 ≤ N := by exact_mod_cast hN1_r
    have hN_gt : (4800 * C / C_norm) / η < (N : ℝ) :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_trans hN₀ hN_cast))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hle := hN_bound N hN1 hNR
    rw [dist_eq_norm]
    have hlt : (4800 * C / C_norm) / (N : ℝ) < η := by
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hη).mp hN_gt
      linarith
    linarith
  -- Step 3: `f` is unconditionally summable over `ℤ` by `1 / |m|^2` decay.
  have hsumm : Summable (fun m : ℤ => f (m : ℍ)) := by
    obtain ⟨K, hK⟩ : ∃ K : ℕ, R₀ ≤ (K : ℝ) := exists_nat_ge R₀
    have htail : Summable (fun m : ℤ => C * (((|m| : ℝ) ^ 2)⁻¹)) :=
      (summable_int_inv_pow (p := 2) (by norm_num)).mul_left C
    have hdom : Summable (fun m : ℤ =>
        if m.natAbs ≤ K then ‖f (m : ℍ)‖ else C * (((|m| : ℝ) ^ 2)⁻¹)) := by
      refine htail.congr_cofinite ?_
      have hfin : {m : ℤ | m.natAbs ≤ K}.Finite :=
        (Set.finite_Icc (-(K : ℤ)) (K : ℤ)).subset fun m hm => by
          simp only [Set.mem_ofPred_eq] at hm
          simp only [Set.mem_Icc]
          omega
      filter_upwards [hfin.compl_mem_cofinite] with m hm
      have hgt : ¬ m.natAbs ≤ K := hm
      simp [hgt]
    refine Summable.of_norm_bounded hdom fun m => ?_
    by_cases hm : m.natAbs ≤ K
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hm_norm : ‖(m : ℍ)‖ = (m.natAbs : ℝ) := by
        have hsq : ‖(m : ℍ)‖ ^ 2 = (m.natAbs : ℝ) ^ 2 := by
          rw [qNorm_sq]; simp
        nlinarith [norm_nonneg (m : ℍ), Nat.cast_nonneg (α := ℝ) m.natAbs]
      have hm_ge : R₀ ≤ ‖(m : ℍ)‖ := by
        rw [hm_norm]
        have hlt : (K : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast (by omega : K < m.natAbs)
        linarith
      have hle := (hR0 (m : ℍ) hm_ge).2
      rw [hm_norm, int_natAbs_cast_eq_abs, div_eq_mul_inv] at hle
      simpa using hle
  -- Step 4: Match the unconditional sum `tsum` with the symmetric partial-sum limit.
  have hIcc_atTop : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    set N₀ : ℕ := ∑ m ∈ s, m.natAbs
    refine ⟨N₀, fun N hN m hm => ?_⟩
    simp only [Finset.mem_Icc]
    have hle : m.natAbs ≤ N₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    omega
  have htend_tsum :
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m : ℍ))
        atTop (𝓝 (∑' m : ℤ, f (m : ℍ))) :=
    hsumm.hasSum.comp hIcc_atTop
  have hsum_eq : (∑' m : ℤ, f (m : ℍ)) = -∑ a ∈ P, residues a :=
    tendsto_nhds_unique htend_tsum htend_sym
  rw [← hsum_eq]
  exact hsumm.hasSum

end

end MO421499Proof

theorem OMA.solution : type_of% @OMA.S_mo_421499.main := MO421499Proof.main_proof
