import OMAStatements.S_mo_470615
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_470615
open ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder InnerProductSpace OMA.S_mo_470615

namespace OMA.TraceExcision

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance operatorStarOrder : StarOrderedRing (H →L[ℂ] H) :=
  CStarAlgebra.spectralOrderedRing _

private theorem mem_bicommutant (M : VonNeumannAlgebra H) {x : H →L[ℂ] H}
    (h : ∀ y ∈ M.commutant, y * x = x * y) : x ∈ M := by
  rwa [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]

private theorem commutant_commutes {M : VonNeumannAlgebra H} {x y : H →L[ℂ] H}
    (hx : x ∈ M) (hy : y ∈ M.commutant) : Commute x y :=
  VonNeumannAlgebra.mem_commutant_iff.mp hy x hx

private theorem cfc_real_mem {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ M)
    (f : ℝ → ℝ) : cfc f x ∈ M :=
  mem_bicommutant M fun _ hy => ((commutant_commutes hx hy).cfc_real f).symm.eq

private abbrev closedRange (x : H →L[ℂ] H) : Submodule ℂ H := x.range.topologicalClosure

private noncomputable def support (x : H →L[ℂ] H) : H →L[ℂ] H :=
  (closedRange x).starProjection

private theorem support_proj (x : H →L[ℂ] H) : IsStarProjection (support x) :=
  isStarProjection_starProjection

private theorem support_fix (x : H →L[ℂ] H) : support x * x = x := by
  ext ξ
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩)

omit [CompleteSpace H] in
private theorem map_closed_submodule {K : Submodule ℂ H} (y : H →L[ℂ] H)
    (hy : ∀ ξ ∈ K, y ξ ∈ K) :
    ∀ ξ ∈ K.topologicalClosure, y ξ ∈ K.topologicalClosure := by
  simp_rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact fun _ hξ => map_mem_closure y.continuous hξ hy

private theorem support_mem {M : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : x ∈ M) : support x ∈ M := by
  refine (VonNeumannAlgebra.IsStarProjection.mem_iff (support_proj x) M).mpr fun y hy => ?_
  rw [support, Submodule.range_starProjection]
  apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (y : H →ₗ[ℂ] H)).mpr
  refine map_closed_submodule y ?_
  rintro _ ⟨ξ, rfl⟩
  exact ⟨y ξ, by
    change x (y ξ) = y (x ξ)
    simpa only [mul_apply_eq_comp] using
      congrArg (fun t : H →L[ℂ] H => t ξ) (commutant_commutes hx hy).eq⟩

private theorem mul_support_eq_zero {x y : H →L[ℂ] H}
    (h : y * x = 0) : y * support x = 0 := by
  have hker : closedRange x ≤ y.ker := by
    apply Submodule.topologicalClosure_minimal _ _ y.isClosed_ker
    rintro _ ⟨ξ, rfl⟩
    simpa only [LinearMap.mem_ker, coe_coe, mul_apply_eq_comp, zero_apply] using
      congrArg (fun t : H →L[ℂ] H => t ξ) h
  ext ξ
  exact hker ((closedRange x).starProjection_apply_mem ξ)

private theorem fix_support {p x : H →L[ℂ] H}
    (h : p * x = x) : p * support x = support x := by
  have hz : (1 - p) * x = 0 := by rw [sub_mul, one_mul, h, sub_self]
  have := mul_support_eq_zero hz
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this

private theorem support_ne_zero {x : H →L[ℂ] H} (hx : x ≠ 0) : support x ≠ 0 := by
  intro h
  exact hx (by simpa [h] using (support_fix x).symm)

private theorem proj_mul_reverse {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = p) : q * p = p := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h

private theorem proj_mul_flip {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = q) : q * p = q := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star h

private theorem support_eq_of_fix {p x : H →L[ℂ] H} (hp : IsStarProjection p)
    (h₁ : p * x = x) (h₂ : support x * p = p) : support x = p :=
  (fix_support h₁).symm.trans (by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, (support_proj x).isSelfAdjoint.star_eq]
      using congrArg star h₂)

private theorem norm_apply_eq_of_star_mul_eq {x y : H →L[ℂ] H}
    (h : star x * x = star y * y) (ξ : H) : ‖x ξ‖ = ‖y ξ‖ := by
  have h' : ∀ T : H →L[ℂ] H, ⟪T ξ, T ξ⟫_ℂ = ⟪ξ, (star T * T) ξ⟫_ℂ := fun T => by
    rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
  have heq : ⟪x ξ, x ξ⟫_ℂ = ⟪y ξ, y ξ⟫_ℂ := by rw [h', h', h]
  simp only [inner_self_eq_norm_sq_to_K] at heq
  have hsq : ‖x ξ‖ ^ 2 = ‖y ξ‖ ^ 2 := by exact_mod_cast heq
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Extend the isometry sending `|x| ξ` to `x ξ` and let it vanish off the initial space. -/
private theorem polar_support {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ v ∈ M, star v * v = support (CFC.sqrt (star x * x)) ∧ v * star v = support x := by
  let s := CFC.sqrt (star x * x)
  have hs₀ : 0 ≤ s := CFC.sqrt_nonneg _
  have hsM : s ∈ M := by
    rw [show s = _ from CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
    exact cfc_real_mem (mul_mem (star_mem hx) hx) Real.sqrt
  have hss : star s * s = star x * x := by
    rw [(IsSelfAdjoint.of_nonneg hs₀).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)
  have hn := norm_apply_eq_of_star_mul_eq hss.symm
  let K := closedRange s
  let e : H →ₗ[ℂ] K := (s : H →ₗ[ℂ] H).codRestrict K fun ξ =>
    Submodule.le_topologicalClosure _ ⟨ξ, rfl⟩
  have he : ∀ ξ, (e ξ : H) = s ξ := fun _ => rfl
  have hd : DenseRange e := by
    intro z
    apply closure_subtype.mpr
    have hr : ((↑) : K → H) '' Set.range e = (s.range : Set H) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, ← Submodule.topologicalClosure_coe]
    exact z.property
  have hn' : ∀ ξ, ‖x ξ‖ ≤ 1 * ‖e ξ‖ := fun ξ => by
    change ‖x ξ‖ ≤ 1 * ‖s ξ‖
    rw [one_mul, hn]
  let w : K →L[ℂ] H := (x : H →ₗ[ℂ] H).extendOfNorm e
  have hw : ∀ ξ, w (e ξ) = x ξ := fun ξ =>
    LinearMap.extendOfNorm_eq hd ⟨1, hn'⟩ ξ
  have hwN : ∀ z, ‖w z‖ = ‖z‖ := by
    refine isClosed_property (p := fun z : K => ‖w z‖ = ‖z‖) hd
      (isClosed_eq w.continuous.norm continuous_norm) ?_
    intro ξ
    rw [hw, hn]
    rfl
  let v : H →L[ℂ] H := w.comp K.orthogonalProjectionOnto
  have hvS : ∀ ξ, v (s ξ) = x ξ := fun ξ => by
    change w (K.orthogonalProjectionOnto (s ξ)) = _
    rw [← he ξ, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hw]
  have hvs : v * s = x := ContinuousLinearMap.ext hvS
  have hwAdj : w.adjoint.comp w = 1 := w.norm_map_iff_adjoint_comp_self.mp hwN
  have hvInit : star v * v = support s := by
    change star (w.comp K.orthogonalProjectionOnto) * _ = _
    rw [star_eq_adjoint, adjoint_comp, mul_def, comp_assoc, ← comp_assoc w.adjoint,
      hwAdj, one_def, id_comp, K.adjoint_orthogonalProjectionOnto]
    rfl
  have hvRange : support x * v = v := by
    ext ξ
    change support x (w (K.orthogonalProjectionOnto ξ)) = w (K.orthogonalProjectionOnto ξ)
    generalize K.orthogonalProjectionOnto ξ = z
    refine hd.induction_on (p := fun z : K => support x (w z) = w z) z
      (isClosed_eq ((support x).continuous.comp w.continuous) w.continuous) ?_
    intro η
    rw [hw]
    exact congrArg (fun z : H →L[ℂ] H => z η) (support_fix x)
  have hvFinal : v * star v = support x := by
    have hvfix : v * star v * x = x := by
      calc
        v * star v * x = v * ((star v * v) * s) := by rw [← hvs]; simp only [mul_assoc]
        _ = x := by rw [hvInit, support_fix, hvs]
    have he : IsStarProjection (v * star v) := by
      refine ⟨?_, (IsSelfAdjoint.mul_star_self v)⟩
      have h : v * support s = v := by
        ext ξ
        change w (K.orthogonalProjectionOnto (K.starProjection ξ)) =
          w (K.orthogonalProjectionOnto ξ)
        rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      change (v * star v) * (v * star v) = _
      calc
        (v * star v) * (v * star v) = v * (star v * v) * star v := by simp only [mul_assoc]
        _ = _ := by rw [hvInit, h]
    exact (support_eq_of_fix he hvfix (by rw [← mul_assoc, hvRange])).symm
  refine ⟨v, mem_bicommutant M ?_, hvInit, hvFinal⟩
  intro y hy
  have hsy := (commutant_commutes hsM hy).eq
  have hxy := (commutant_commutes hx hy).eq
  have hc := (commutant_commutes (support_mem hsM) hy).eq
  have hvP : v * support s = v := by
    ext ξ
    change w (K.orthogonalProjectionOnto (K.starProjection ξ)) =
      w (K.orthogonalProjectionOnto ξ)
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have heq : ∀ z : K, y (v z) = v (y z) := by
    have hco : Continuous (fun z : K => (z : H)) := continuous_subtype_val
    refine isClosed_property (p := fun z : K => y (v z) = v (y z)) hd
      (isClosed_eq (y.continuous.comp (v.continuous.comp hco))
        (v.continuous.comp (y.continuous.comp hco))) ?_
    intro ξ
    rw [he, hvS, ← mul_apply_eq_comp y s, ← hsy, mul_apply_eq_comp, hvS,
      ← mul_apply_eq_comp y x, ← hxy, mul_apply_eq_comp]
  ext ξ
  have h := heq (K.orthogonalProjectionOnto ξ)
  change y (v (support s ξ)) = v (y (support s ξ)) at h
  change (y * (v * support s)) ξ = (v * (y * support s)) ξ at h
  rwa [hvP, ← hc, ← mul_assoc v, hvP] at h


private theorem real_smul_mem {M : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : x ∈ M) (t : ℝ) : t • x ∈ M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact M.toStarSubalgebra.smul_mem hx (t : ℂ)

private theorem pos_part_mem {M : VonNeumannAlgebra H} {x : H →L[ℂ] H} (hx : x ∈ M) :
    x⁺ ∈ M := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc continuous_posPart.continuousOn (posPart_zero : (0 : ℝ)⁺ = 0)]
  exact cfc_real_mem hx _

private theorem compress_le {p a b : H →L[ℂ] H} (hp : IsStarProjection p) (h : a ≤ b) :
    p * a * p ≤ p * b * p := by
  simpa only [hp.isSelfAdjoint.star_eq] using star_left_conjugate_le_conjugate h p

private theorem compress_one_smul {p : H →L[ℂ] H} (hp : IsStarProjection p) (t : ℝ) :
    p * (t • (1 : H →L[ℂ] H)) * p = t • p := by
  simp [hp.isIdempotentElem.eq]

private theorem compress_upper {p a : H →L[ℂ] H} (hp : IsStarProjection p)
    (ha : IsSelfAdjoint a) : p * a * p ≤ ‖a‖ • p := by
  have h := compress_le hp ha.le_algebraMap_norm_self
  rwa [Algebra.algebraMap_eq_smul_one, compress_one_smul hp] at h

private theorem pos_part_mul_eq_zero {x y : H →L[ℂ] H} (hx : IsSelfAdjoint x)
    (hxy : x * y = 0) : x⁺ * y = 0 := by
  have h : x⁺ * y = x⁻ * y := by
    rw [← CFC.posPart_sub_negPart x hx, sub_mul, sub_eq_zero] at hxy
    exact hxy
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  calc
    star (x⁺ * y) * (x⁺ * y) = star y * (x⁺ * x⁻) * y := by
      rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg x)).star_eq]
      conv_lhs => rw [h]
      simp only [mul_assoc]
    _ = 0 := by rw [CFC.posPart_mul_negPart, mul_zero, zero_mul]

private theorem pos_cut_nonneg {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) :
    0 ≤ support x⁺ * x * support x⁺ := by
  let p := support x⁺
  have hzero : x⁻ * p = 0 := mul_support_eq_zero (CFC.negPart_mul_posPart x)
  rw [show support x⁺ = p from rfl, ← CFC.posPart_sub_negPart x hx, mul_sub,
    sub_mul, mul_assoc p x⁻, hzero, mul_zero, sub_zero]
  have hp : star p = p := (support_proj x⁺).isSelfAdjoint.star_eq
  simpa only [hp] using star_left_conjugate_nonneg (CFC.posPart_nonneg x) p

private theorem compress_twice {r p x : H →L[ℂ] H} (hr : IsStarProjection r)
    (hp : IsStarProjection p) (hrp : r * p = r) :
    r * (p * x * p) * r = r * x * r := by
  have hpr := proj_mul_reverse hr hp hrp
  calc
    r * (p * x * p) * r = (r * p) * x * (p * r) := by simp only [mul_assoc]
    _ = _ := by rw [hrp, hpr]

private theorem compress_error {r p a : H →L[ℂ] H} (hr : IsStarProjection r)
    (hp : IsStarProjection p) (hrp : r * p = r) (t : ℝ) :
    ‖r * a * r - t • r‖ ≤ ‖p * a * p - t • p‖ := by
  calc
    ‖r * a * r - t • r‖ = ‖r * (p * a * p - t • p) * r‖ := by
      rw [mul_sub, sub_mul, compress_twice hr hp hrp, mul_smul_comm, smul_mul_assoc,
        hrp, hr.isIdempotentElem.eq]
    _ ≤ ‖p * a * p - t • p‖ := by
      apply (norm_mul_le _ _).trans
      have h := (norm_mul_le r (p * a * p - t • p)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hr.norm_le r))
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hr.norm_le r))

set_option maxHeartbeats 650000 in
/-- A self-adjoint operator is nearly scalar on a nonzero subprojection of any corner. -/
private theorem exists_scalar_cut {M : VonNeumannAlgebra H} {p a : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hp₀ : p ≠ 0)
    (haM : a ∈ M) (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q * p = q ∧
      ∃ t : ℝ, ‖q * a * q - t • q‖ < ε := by
  let b := p * a * p + ‖a‖ • p
  have hbM : b ∈ M := add_mem (mul_mem (mul_mem hpM haM) hpM) (real_smul_mem hpM _)
  have hb₁ : b * p = b := by
    simp [b, add_mul, mul_assoc, hp.isIdempotentElem.eq]
  have hb₀ : 0 ≤ b := by
    have h := compress_upper hp ha.neg
    rw [mul_neg, neg_mul, norm_neg] at h
    simpa only [b, add_comm] using (neg_le_iff_add_nonneg.mp h)
  by_cases hb : b = 0
  · refine ⟨p, hpM, hp, hp₀, hp.isIdempotentElem.eq, -‖a‖, ?_⟩
    rw [neg_smul, sub_neg_eq_add]
    change ‖b‖ < ε
    rwa [hb, norm_zero]
  let t := max 0 (‖b‖ - ε / 2)
  have ht₀ : 0 ≤ t := le_max_left _ _
  have ht : t < ‖b‖ :=
    max_lt (norm_pos_iff.mpr hb) (by linarith only [hε])
  let d := b - t • p
  have hdM : d ∈ M := sub_mem hbM (real_smul_mem hpM _)
  have hdp : d * (1 - p) = 0 := by
    simp [d, mul_sub, sub_mul, hb₁, hp.isIdempotentElem.eq]
  have hdsa : IsSelfAdjoint d := (IsSelfAdjoint.of_nonneg hb₀).sub
    ((IsSelfAdjoint.all t).smul hp.isSelfAdjoint)
  have hdpos : d⁺ ≠ 0 := by
    intro hz
    have hle : b ≤ t • p := sub_nonpos.mp ((CFC.posPart_eq_zero_iff d hdsa).mp hz)
    have hle' := CStarAlgebra.norm_le_iff_le_algebraMap b ht₀ hb₀
    rw [Algebra.algebraMap_eq_smul_one] at hle'
    exact (not_le_of_gt ht) (hle'.mpr (hle.trans (smul_le_smul_of_nonneg_left hp.le_one ht₀)))
  let q := support d⁺
  have hqM : q ∈ M := support_mem (pos_part_mem hdM)
  have hqP : IsStarProjection q := support_proj _
  have hqp : q * p = q := by
    have h := pos_part_mul_eq_zero hdsa hdp
    rw [mul_sub, mul_one, sub_eq_zero] at h
    have h' : p * d⁺ = d⁺ := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq,
        (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg d)).star_eq] using congrArg star h.symm
    exact proj_mul_flip hp hqP (fix_support h')
  have hpq := proj_mul_reverse hqP hp hqp
  refine ⟨q, hqM, hqP, support_ne_zero hdpos, hqp, t - ‖a‖, ?_⟩
  have hnorm : ‖q * d * q‖ ≤ ‖b‖ - t := by
    have hc : q * d * q = q * b * q - t • q := by
      simp [d, mul_sub, sub_mul, hqp, hqP.isIdempotentElem.eq]
    have hle : q * d * q ≤ (‖b‖ - t) • q := by
      rw [hc, sub_smul]
      exact sub_le_sub_right (compress_upper hqP (IsSelfAdjoint.of_nonneg hb₀)) _
    apply (CStarAlgebra.norm_le_norm_of_nonneg_of_le (pos_cut_nonneg hdsa) hle).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.le)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht.le) (hqP.norm_le q)
  have hrw : q * d * q = q * a * q - (t - ‖a‖) • q := by
    simp only [d, b, mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      hqp, hqP.isIdempotentElem.eq, compress_twice hqP hp hqp, sub_smul]
    abel
  rw [hrw] at hnorm
  exact hnorm.trans_lt (by have := le_max_right 0 (‖b‖ - ε / 2); change ‖b‖ - ε / 2 ≤ t at this; linarith only [this, hε])

private theorem exists_tuple_cut {M : VonNeumannAlgebra H} {ι : Type*} (A : ι → H →L[ℂ] H)
    (hAM : ∀ i, A i ∈ M) (hAs : ∀ i, IsSelfAdjoint (A i)) {ε : ℝ} (hε : 0 < ε)
    (S : Finset ι) {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p) (hp₀ : p ≠ 0) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q * p = q ∧
      ∃ c : ι → ℝ, ∀ i ∈ S, ‖q * A i * q - c i • q‖ < ε := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨p, hpM, hp, hp₀, hp.isIdempotentElem.eq, 0, by simp⟩
  | insert j S hj ih =>
      obtain ⟨q, hqM, hq, hq₀, hqp, c, hc⟩ := ih
      obtain ⟨r, hrM, hr, hr₀, hrq, t, ht⟩ :=
        exists_scalar_cut hqM hq hq₀ (hAM j) (hAs j) hε
      refine ⟨r, hrM, hr, hr₀, ?_, Function.update c j t, ?_⟩
      · calc
          r * p = (r * q) * p := by rw [hrq]
          _ = r := by rw [mul_assoc, hqp, hrq]
      · intro i hi
        by_cases hij : i = j
        · subst i
          simpa using ht
        · rw [Function.update_of_ne hij]
          exact (compress_error hr hq hrq (c i)).trans_lt
            (hc i (Finset.mem_insert.mp hi |>.resolve_left hij))


private theorem initial_support_fix {x p : H →L[ℂ] H} (hp : IsStarProjection p)
    (h : x * p = x) : p * support (CFC.sqrt (star x * x)) =
        support (CFC.sqrt (star x * x)) := by
  let s := CFC.sqrt (star x * x)
  have hs : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hss : star x * x = star s * s := by
    rw [hs.star_eq, CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)]
  have hsP : s * (1 - p) = 0 := by
    ext ξ
    have hx : x * (1 - p) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    have h' := norm_apply_eq_of_star_mul_eq hss ((1 - p) ξ)
    rw [← mul_apply_eq_comp x, hx, zero_apply, norm_zero, eq_comm, norm_eq_zero] at h'
    exact h'
  rw [mul_sub, mul_one, sub_eq_zero] at hsP
  apply fix_support
  simpa only [star_mul, hs.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hsP.symm

private structure TraceData (M : VonNeumannAlgebra H) (ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ) : Prop where
  one : ρ 1 = 1
  nonneg : ∀ x ∈ M, 0 ≤ x → 0 ≤ ρ x
  proj_pos : ∀ p ∈ M, IsStarProjection p → p ≠ 0 → 0 < ρ p
  cyclic : ∀ x ∈ M, ∀ y ∈ M, ρ (x * y) = ρ (y * x)

private theorem TraceData.mono {M : VonNeumannAlgebra H} {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ}
    (hρ : TraceData M ρ) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) (h : x ≤ y) :
    ρ x ≤ ρ y := by
  have := hρ.nonneg (y - x) (sub_mem hy hx) (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this

private theorem trace_support_le {M : VonNeumannAlgebra H} {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ}
    (hρ : TraceData M ρ) {x p : H →L[ℂ] H} (hx : x ∈ M) (hpM : p ∈ M)
    (hp : IsStarProjection p) (h : x * p = x) : ρ (support x) ≤ ρ p := by
  obtain ⟨v, hv, hvI, hvF⟩ := polar_support hx
  rw [← hvF, hρ.cyclic v hv (star v) (star_mem hv)]
  apply hρ.mono (mul_mem (star_mem hv) hv) hpM
  rw [hvI]
  exact (support_proj _).le_of_mul_eq_right hp (initial_support_fix hp h)

private theorem exists_small_proj {M : VonNeumannAlgebra H} {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ}
    (hρ : TraceData M ρ) (hM : HasNoMinimalProjections M) {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (hp₀ : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ M, IsStarProjection r ∧ r ≠ 0 ∧ r * p = r ∧ ρ r < δ := by
  have hpos := hρ.proj_pos p hpM hp hp₀
  have hx : ∀ n : ℕ, ∃ r ∈ M, IsStarProjection r ∧ r ≠ 0 ∧ r * p = r ∧
      ρ r ≤ ρ p * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨p, hpM, hp, hp₀, hp.isIdempotentElem.eq, by simp⟩
    | succ n ih =>
        obtain ⟨r, hrM, hr, hr₀, hrp, htr⟩ := ih
        obtain ⟨s, hsM, hs, hs₀, hsr, hsle⟩ := hM r hrM hr hr₀
        have hsple : s * p = s := calc
          s * p = (s * r) * p := by rw [hsle]
          _ = s := by rw [mul_assoc, hrp, hsle]
        have hsum : ρ (r - s) = ρ r - ρ s := map_sub _ _ _
        by_cases hhalf : ρ s ≤ ρ r / 2
        · exact ⟨s, hsM, hs, hs₀, hsple, by rw [pow_succ]; linarith only [hhalf, htr]⟩
        · refine ⟨r - s, sub_mem hrM hsM, hs.sub_of_mul_eq_left hr hsle, ?_, ?_, ?_⟩
          · exact sub_ne_zero.mpr hsr.symm
          · rw [sub_mul, hrp, hsple]
          · rw [pow_succ]; linarith only [hhalf, htr, hsum]
  have hd : 0 < δ / ρ p := div_pos hδ hpos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hrM, hr, hr₀, hrp, htr⟩ := hx n
  refine ⟨r, hrM, hr, hr₀, hrp, htr.trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hpos).mp hn

private theorem avoid_range {M : VonNeumannAlgebra H} {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ}
    (hρ : TraceData M ρ) {q r : H →L[ℂ] H} (hqM : q ∈ M) (hrM : r ∈ M)
    (hq : IsStarProjection q) (hr : IsStarProjection r) (S : Finset (H →L[ℂ] H))
    (hSM : ∀ a ∈ S, a ∈ M) :
    ∃ s ∈ M, IsStarProjection s ∧ s * q = s ∧
      ρ q - (S.card : ℝ) * ρ r ≤ ρ s ∧ ∀ a ∈ S, s * a * r = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨q, hqM, hq, hq.isIdempotentElem.eq, by simp, by simp⟩
  | insert a S ha ih =>
      obtain ⟨u, huM, hu, huq, htu, hzero⟩ := ih fun b hb => hSM b (Finset.mem_insert_of_mem hb)
      let x := u * a * r
      have hxM : x ∈ M := mul_mem (mul_mem huM (hSM a (Finset.mem_insert_self _ _))) hrM
      have hxu : u * x = x := by simp [x, ← mul_assoc, hu.isIdempotentElem.eq]
      have hxr : x * r = x := by simp [x, mul_assoc, hr.isIdempotentElem.eq]
      let v := support x
      have hvM : v ∈ M := support_mem hxM
      have hv : IsStarProjection v := support_proj x
      have huv : u * v = v := fix_support hxu
      have hvu := proj_mul_flip hu hv huv
      let s := u - v
      have hsu : s * u = s := by rw [sub_mul, hu.isIdempotentElem.eq, hvu]
      have hsq : s * q = s := calc
        s * q = (s * u) * q := by rw [hsu]
        _ = s := by rw [mul_assoc, huq, hsu]
      refine ⟨s, sub_mem huM hvM, hv.sub_of_mul_eq_left hu hvu, hsq, ?_, ?_⟩
      · have ht := trace_support_le hρ hxM hrM hr hxr
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
          show ρ s = ρ u - ρ v from map_sub _ _ _]
        linarith only [htu, ht]
      · intro b hb
        have hcomp : s * b * r = s * (u * b * r) := by
          calc
            s * b * r = (s * u) * b * r := by rw [hsu]
            _ = _ := by simp only [mul_assoc]
        rw [hcomp]
        rcases Finset.mem_insert.mp hb with rfl | hb
        · change (u - v) * x = 0
          rw [sub_mul, hxu, support_fix, sub_self]
        · rw [hzero b hb, mul_zero]

/-- The central support of a nonzero projection in a factor is the identity. -/
private theorem corner_ne_zero {M : VonNeumannAlgebra H} (hM : HasScalarCenter M)
    {p q : H →L[ℂ] H} (hp₀ : p ≠ 0) (hqM : q ∈ M) (hq₀ : q ≠ 0) :
    ∃ x ∈ M, p * x * q ≠ 0 := by
  by_contra hn
  have hz : ∀ x ∈ M, p * x * q = 0 := by simpa only [not_exists, not_and, not_not] using hn
  let S : Set H := {v | ∃ x ∈ M, ∃ ξ, v = x (q ξ)}
  let K₀ := Submodule.span ℂ S
  let K := K₀.topologicalClosure
  let c := K.starProjection
  have h_invariant (y : H →L[ℂ] H) (hy : ∀ z ∈ S, y z ∈ S) :
      ∀ z ∈ K, y z ∈ K := by
    refine map_closed_submodule y ?_
    have h : K₀ ≤ K₀.comap y.toLinearMap := Submodule.span_le.mpr fun z hz =>
      Submodule.subset_span (hy z hz)
    exact fun z hz => h hz
  have h₁ : ∀ y ∈ M, ∀ z ∈ K, y z ∈ K := fun y hy =>
    h_invariant y (by rintro _ ⟨x, hx, ξ, rfl⟩; exact ⟨y * x, mul_mem hy hx, ξ, rfl⟩)
  have h₂ : ∀ y ∈ M.commutant, ∀ z ∈ K, y z ∈ K := fun y hy =>
    h_invariant y (by
      rintro _ ⟨x, hx, ξ, rfl⟩
      refine ⟨x, hx, y ξ, ?_⟩
      rw [← mul_apply_eq_comp y x, ← (commutant_commutes hx hy).eq, mul_apply_eq_comp,
        ← mul_apply_eq_comp y q, ← (commutant_commutes hqM hy).eq, mul_apply_eq_comp])
  have hc : IsStarProjection c := isStarProjection_starProjection
  have hrange : c.range = K := Submodule.range_starProjection _
  have hcM : c ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff hc M).mpr
    rw [hrange]
    exact fun y hy => (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (y : H →ₗ[ℂ] H)).mpr (h₂ y hy)
  obtain ⟨t, ht⟩ := hM c hcM fun y hy =>
    commutant_commutes hy ((VonNeumannAlgebra.IsStarProjection.mem_iff hc M.commutant).mpr
      (by rw [hrange, M.commutant_commutant]
          exact fun y hy => (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (y : H →ₗ[ℂ] H)).mpr (h₁ y hy))) |>.symm
  have hqK (ξ : H) : q ξ ∈ K := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨1, one_mem M, ξ, by simp⟩)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, q ξ ≠ 0 := by
    by_contra h
    push Not at h
    exact hq₀ (ContinuousLinearMap.ext fun ξ => by simp [h ξ])
  have ht1 : t = 1 := by
    have h : c (q ξ) = q ξ := Submodule.starProjection_eq_self_iff.mpr (hqK ξ)
    rw [ht, smul_apply, one_apply_eq_self] at h
    have : (t - 1) • q ξ = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hξ)
  have hc1 : c = 1 := by rw [ht, ht1, one_smul]
  have hker : K ≤ p.ker := by
    apply Submodule.topologicalClosure_minimal _ _ p.isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, ξ, rfl⟩
    change p (x (q ξ)) = 0
    rw [← mul_apply_eq_comp x q, ← mul_apply_eq_comp p, ← mul_assoc, hz x hx, zero_apply]
  apply hp₀
  ext ξ
  have hmem := K.starProjection_apply_mem ξ
  change c ξ ∈ K at hmem
  rw [hc1, one_apply_eq_self] at hmem
  exact hker hmem

private theorem partial_init_fix {v r : H →L[ℂ] H} (hr : IsStarProjection r)
    (h : star v * v = r) : v * r = v := by
  have hz : v * (1 - r) = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hr.one_sub.isSelfAdjoint.star_eq]
    calc
      (1 - r) * star v * (v * (1 - r)) = (1 - r) * (star v * v) * (1 - r) := by simp only [mul_assoc]
      _ = 0 := by rw [h, sub_mul, one_mul, hr.isIdempotentElem.eq, sub_self, zero_mul]
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hz

private theorem partial_norm_le {v r : H →L[ℂ] H} (hr : IsStarProjection r)
    (h : star v * v = r) : ‖v‖ ≤ 1 := by
  have h' := CStarRing.norm_star_mul_self (x := v)
  rw [h] at h'
  nlinarith [hr.norm_le r, norm_nonneg v]


private theorem norm_conjugate_le {x v : H →L[ℂ] H} (hv : ‖v‖ ≤ 1) :
    ‖star v * x * v‖ ≤ ‖x‖ := by
  have h := (norm_mul_le (star v) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (by simpa only [norm_star] using hv))
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv))

private theorem mix_expansion {r v x : H →L[ℂ] H} (hr : IsStarProjection r)
    (h₁ : r * x * v = 0) (h₂ : star v * x * r = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let w := Real.sqrt a • r + Real.sqrt b • v
    star w * x * w = a • (r * x * r) + b • (star v * x * v) := by
  dsimp only
  simp only [star_add, star_smul, star_trivial, hr.isSelfAdjoint.star_eq,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h₁, h₂, smul_zero,
    add_zero, zero_add, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

private def scalarVectors {ι : Type*} (M : VonNeumannAlgebra H)
    (A : ι → H →L[ℂ] H) (ε : ℝ) : Set (ι → ℝ) :=
  {c | ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧ ∀ i, ‖p * A i * p - c i • p‖ < ε}

set_option maxHeartbeats 650000 in
private theorem convex_scalarVectors {M : VonNeumannAlgebra H} {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ}
    (hρ : TraceData M ρ) (hfactor : HasScalarCenter M) (hdiff : HasNoMinimalProjections M)
    {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) (hAM : ∀ i, A i ∈ M)
    (hAs : ∀ i, IsSelfAdjoint (A i)) (ε : ℝ) : Convex ℝ (scalarVectors M A ε) := by
  classical
  intro c hc d hd a b ha hb hab
  obtain ⟨p, hpM, hp, hp₀, hcp⟩ := hc
  obtain ⟨q, hqM, hq, hq₀, hdq⟩ := hd
  let S := insert 1 (Finset.univ.image A)
  have hSM : ∀ x ∈ S, x ∈ M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_mem M
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hAM i
  have hqpos := hρ.proj_pos q hqM hq hq₀
  have hk : 0 < (S.card : ℝ) + 1 := by positivity
  obtain ⟨p', hp'M, hp', hp'₀, hp'p, hpt⟩ :=
    exists_small_proj hρ hdiff hpM hp hp₀ (div_pos hqpos hk)
  obtain ⟨q', hq'M, hq', hq'q, hqt, hcross⟩ := avoid_range hρ hqM hp'M hq hp' S hSM
  have hq'₀ : q' ≠ 0 := by
    intro h
    have ht := (lt_div_iff₀ hk).mp hpt
    have hpos := hρ.proj_pos p' hp'M hp' hp'₀
    rw [h, map_zero] at hqt
    linarith only [ht, hpos, hqt]
  obtain ⟨y, hyM, hy₀⟩ := corner_ne_zero hfactor hq'₀ hp'M hp'₀
  let x := q' * y * p'
  have hxM : x ∈ M := mul_mem (mul_mem hq'M hyM) hp'M
  have hx₀ : x ≠ 0 := hy₀
  obtain ⟨v, hvM, hvI, hvF⟩ := polar_support hxM
  let r := star v * v
  let s := v * star v
  have hr : IsStarProjection r := by
    change IsStarProjection (star v * v)
    rw [hvI]
    exact support_proj _
  have hs : IsStarProjection s := by
    change IsStarProjection (v * star v)
    rw [hvF]
    exact support_proj _
  have hrM : r ∈ M := mul_mem (star_mem hvM) hvM
  have hr₀ : r ≠ 0 := by
    intro h
    have : v = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h
    exact support_ne_zero hx₀ (by simp [← hvF, this])
  have hrp' : r * p' = r := by
    rw [show r = support (CFC.sqrt (star x * x)) from hvI]
    apply proj_mul_flip hp' (support_proj _)
    apply initial_support_fix hp'
    simp [x, mul_assoc, hp'.isIdempotentElem.eq]
  have hsq' : s * q' = s := by
    rw [show s = support x from hvF]
    apply proj_mul_flip hq' (support_proj _)
    apply fix_support
    simp [x, ← mul_assoc, hq'.isIdempotentElem.eq]
  have hrp : r * p = r := by calc
    r * p = (r * p') * p := by rw [hrp']
    _ = r := by rw [mul_assoc, hp'p, hrp']
  have hsq : s * q = s := by calc
    s * q = (s * q') * q := by rw [hsq']
    _ = s := by rw [mul_assoc, hq'q, hsq']
  have hvR : v * r = v := partial_init_fix hr rfl
  have hsV : s * v = v := by
    change v * star v * v = v
    rw [mul_assoc, show star v * v = r from rfl, hvR]
  have hVs : star v * s = star v := by
    simpa only [star_mul, star_star, hs.isSelfAdjoint.star_eq] using congrArg star hsV
  have hsxr : ∀ z ∈ S, s * z * r = 0 := by
    intro z hz
    have hpr := proj_mul_reverse hr hp' hrp'
    calc
      s * z * r = (s * q') * z * (p' * r) := by rw [hsq', hpr]
      _ = s * (q' * z * p') * r := by simp only [mul_assoc]
      _ = 0 := by rw [hcross z hz, mul_zero, zero_mul]
  have hmix (z : H →L[ℂ] H) (hz : z ∈ S) (hz' : IsSelfAdjoint z) :
      r * z * v = 0 ∧ star v * z * r = 0 := by
    have h := hsxr z hz
    have h' : r * z * s = 0 := by
      simpa only [star_mul, star_zero, hr.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq,
        hz'.star_eq, mul_assoc] using congrArg star h
    constructor
    · calc
        r * z * v = (r * z * s) * v := by rw [mul_assoc (r * z), hsV]
        _ = 0 := by rw [h', zero_mul]
    · calc
        star v * z * r = (star v * s) * z * r := by rw [hVs]
        _ = star v * (s * z * r) := by simp only [mul_assoc]
        _ = 0 := by rw [h, mul_zero]
  let w := Real.sqrt a • r + Real.sqrt b • v
  have hwM : w ∈ M := add_mem (real_smul_mem hrM _) (real_smul_mem hvM _)
  have hwI : star w * w = r := by
    obtain ⟨h₁, h₂⟩ := hmix 1 (Finset.mem_insert_self _ _) (IsSelfAdjoint.one _)
    have hm := mix_expansion hr h₁ h₂ ha hb
    change star w * 1 * w = _ at hm
    simp only [mul_one, hr.isIdempotentElem.eq] at hm
    rw [show star v * v = r from rfl, ← add_smul, hab, one_smul] at hm
    exact hm
  have hwR : w * r = w := partial_init_fix hr hwI
  let e := w * star w
  have hew : e * w = w := by rw [show e = w * star w from rfl, mul_assoc, hwI, hwR]
  have he : IsStarProjection e := by
    refine ⟨?_, IsSelfAdjoint.mul_star_self w⟩
    change e * (w * star w) = e
    rw [← mul_assoc, hew]
  have he₀ : e ≠ 0 := by
    intro h
    have hw₀ : w = 0 := by simpa [h] using hew.symm
    exact hr₀ (by simp [← hwI, hw₀])
  refine ⟨e, mul_mem hwM (star_mem hwM), he, he₀, ?_⟩
  intro i
  have hvn := partial_norm_le hr (show star v * v = r from rfl)
  have hwn := partial_norm_le hr hwI
  have hvErr : ‖star v * A i * v - d i • r‖ < ε := by
    have hh : star v * A i * v - d i • r = star v * (s * A i * s - d i • s) * v := by
      have h₁ : star v * (s * A i * s) * v = star v * A i * v := by
        calc
          star v * (s * A i * s) * v = (star v * s) * A i * (s * v) := by
            simp only [mul_assoc]
          _ = _ := by rw [hVs, hsV]
      have h₂ : star v * (d i • s) * v = d i • r := by
        rw [mul_smul_comm, smul_mul_assoc, hVs]
      rw [mul_sub, sub_mul, h₁, h₂]
    rw [hh]
    exact (norm_conjugate_le hvn).trans_lt ((compress_error hs hq hsq (d i)).trans_lt (hdq i))
  have hrErr := (compress_error hr hp hrp (c i)).trans_lt (hcp i)
  have hiS : A i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨hz₁, hz₂⟩ := hmix (A i) hiS (hAs i)
  have hex := mix_expansion hr hz₁ hz₂ ha hb
  change star w * A i * w = _ at hex
  let t := a * c i + b * d i
  change ‖e * A i * e - t • e‖ < ε
  have hcmb : star w * A i * w - t • r =
      a • (r * A i * r - c i • r) + b • (star v * A i * v - d i • r) := by
    rw [hex, show t = a * c i + b * d i from rfl, add_smul, ← smul_smul, ← smul_smul,
      smul_sub, smul_sub]
    abel
  have hbound : ‖star w * A i * w - t • r‖ < ε := by
    rw [hcmb]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
    have hwa := mul_le_mul_of_nonneg_left hrErr.le ha
    have hwb := mul_le_mul_of_nonneg_left hvErr.le hb
    rcases eq_or_lt_of_le ha with ha₀ | ha'
    · have hb' : 0 < b := by linarith only [ha₀, hab]
      linarith only [hwa, mul_lt_mul_of_pos_left hvErr hb', congrArg (· * ε) hab]
    · linarith only [hwb, mul_lt_mul_of_pos_left hrErr ha', congrArg (· * ε) hab]
  have hconj : e * A i * e - t • e =
      w * (star w * A i * w - t • r) * star w := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hwR]
    congr 1
  rw [hconj]
  have hn : ‖w * (star w * A i * w - t • r) * star w‖ ≤ ‖star w * A i * w - t • r‖ := by
    simpa only [star_star] using
      (norm_conjugate_le (x := star w * A i * w - t • r) (v := star w)
        (by simpa only [norm_star] using hwn))
  exact hn.trans_lt hbound


set_option maxHeartbeats 650000 in
private theorem trace_mem_scalar_closure {M : VonNeumannAlgebra H}
    {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ} (hρ : TraceData M ρ)
    {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H)
    (hAM : ∀ i, A i ∈ M) (hAs : ∀ i, IsSelfAdjoint (A i)) {ε : ℝ} (hε : 0 < ε)
    (hconv : Convex ℝ (scalarVectors M A ε)) :
    (fun i => ρ (A i)) ∈ closure (scalarVectors M A ε) := by
  classical
  by_contra hout
  obtain ⟨ℓ, t, ht, htz⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hout
  let k (i : ι) := ℓ (Pi.single i 1)
  have hℓ (f : ι → ℝ) : ℓ f = ∑ i, k i * f i := by
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : Pi.single i (f i) = f i • Pi.single i (1 : ℝ) := by
      ext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    rw [h, map_smul, smul_eq_mul, mul_comm]
  let B := ∑ i, k i • A i
  have hBM : B ∈ M := M.toStarSubalgebra.toSubalgebra.sum_mem fun i _ => real_smul_mem (hAM i) _
  have hBs : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_smul, star_trivial, (hAs i).star_eq]
  have hB : ρ B = ℓ (fun i => ρ (A i)) := by
    simp [B, hℓ, mul_comm]
  let t' := (t + ρ B) / 2
  have ht' : t < t' := by dsimp [t']; linarith only [htz, hB]
  have hBt' : t' < ρ B := by dsimp [t']; linarith only [htz, hB]
  let D := ∑ i, |k i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => abs_nonneg _
  let δ := min ε ((t' - t) / (2 * (D + 1)))
  have hδ : 0 < δ := lt_min hε (div_pos (sub_pos.mpr ht') (by positivity))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδD : D * δ < t' - t := by
    have hδ' : δ ≤ (t' - t) / (2 * (D + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp hδ'
    nlinarith
  let b := B - t' • (1 : H →L[ℂ] H)
  have hbM : b ∈ M := sub_mem hBM (real_smul_mem (one_mem M) _)
  have hbs : IsSelfAdjoint b := hBs.sub ((IsSelfAdjoint.all t').smul (IsSelfAdjoint.one _))
  have hb : 0 < ρ b := by
    change 0 < ρ (B - t' • 1)
    rw [map_sub, map_smul, hρ.one, smul_eq_mul, mul_one]
    exact sub_pos.mpr hBt'
  have hbpos : b⁺ ≠ 0 := by
    intro hz
    have hle := (CFC.posPart_eq_zero_iff b hbs).mp hz
    have := hρ.mono hbM (zero_mem M) hle
    rw [map_zero] at this
    exact (not_le_of_gt hb) this
  let p := support b⁺
  have hpM : p ∈ M := support_mem (pos_part_mem hbM)
  have hp : IsStarProjection p := support_proj _
  have hp₀ : p ≠ 0 := support_ne_zero hbpos
  obtain ⟨q, hqM, hq, hq₀, hqp, c, hc⟩ :=
    exists_tuple_cut A hAM hAs hδ Finset.univ hpM hp hp₀
  have hc' (i : ι) : ‖q * A i * q - c i • q‖ < δ := hc i (Finset.mem_univ _)
  have hct : ℓ c < t := ht c (subset_closure
    ⟨q, hqM, hq, hq₀, fun i => (hc' i).trans_le hδε⟩)
  have hqpos := hρ.proj_pos q hqM hq hq₀
  have hqb : 0 ≤ q * b * q := by
    have h := compress_le hq (pos_cut_nonneg hbs)
    rwa [mul_zero, zero_mul, compress_twice hq hp hqp] at h
  have hBbelow : t' • q ≤ q * B * q := by
    change 0 ≤ q * (B - t' • 1) * q at hqb
    rw [mul_sub, sub_mul, compress_one_smul hq, sub_nonneg] at hqb
    exact hqb
  have hBl := hρ.mono (real_smul_mem hqM t') (mul_mem (mul_mem hqM hBM) hqM) hBbelow
  rw [map_smul, smul_eq_mul] at hBl
  let E := q * B * q - ℓ c • q
  have hE : E = ∑ i, k i • (q * A i * q - c i • q) := by
    simp only [E, B, hℓ c, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Finset.sum_smul, ← Finset.sum_sub_distrib, smul_sub, smul_smul]
  have hEnorm : ‖E‖ ≤ D * δ := by
    rw [hE, show D * δ = ∑ i, |k i| * δ from Finset.sum_mul _ _ _]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hc' i).le (abs_nonneg _)
  have hEs : IsSelfAdjoint E := (hBs.conjugate_self hq.isSelfAdjoint).sub
    ((IsSelfAdjoint.all (ℓ c)).smul hq.isSelfAdjoint)
  have hEq : q * E * q = E := by
    have h₁ := compress_twice (x := B) hq hq hq.isIdempotentElem.eq
    have h₂ : q * (ℓ c • q) * q = ℓ c • q := by simp [hq.isIdempotentElem.eq]
    simp only [E, mul_sub, sub_mul, h₁, h₂]
  have hEu := compress_upper hq hEs
  rw [hEq] at hEu
  have hEbound := hρ.mono
    (sub_mem (mul_mem (mul_mem hqM hBM) hqM) (real_smul_mem hqM (ℓ c)))
    (real_smul_mem hqM ‖E‖) hEu
  change ρ E ≤ ρ (‖E‖ • q) at hEbound
  rw [show ρ E = ρ (q * B * q) - ℓ c * ρ q by simp [E], map_smul, smul_eq_mul] at hEbound
  have htle : t' ≤ ℓ c + ‖E‖ := by
    apply (mul_le_mul_iff_of_pos_right hqpos).mp
    rw [add_mul]
    linarith only [hBl, hEbound]
  linarith only [htle, hct, hEnorm, hδD]

private theorem excise_selfadjoint {M : VonNeumannAlgebra H}
    {ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ} (hρ : TraceData M ρ)
    (hfactor : HasScalarCenter M) (hdiff : HasNoMinimalProjections M)
    {ι : Type*} [Fintype ι] (A : ι → H →L[ℂ] H) (hAM : ∀ i, A i ∈ M)
    (hAs : ∀ i, IsSelfAdjoint (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ ∀ i, ‖q * A i * q - ρ (A i) • q‖ < ε := by
  have hcl := trace_mem_scalar_closure hρ A hAM hAs (half_pos hε)
    (convex_scalarVectors hρ hfactor hdiff A hAM hAs (ε / 2))
  obtain ⟨c, hc, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  obtain ⟨q, hqM, hq, hq₀, hqc⟩ := hc
  refine ⟨q, hqM, hq, hq₀, fun i => ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  have hi : ‖c i - ρ (A i)‖ < ε / 2 :=
    (norm_le_pi_norm (c - fun j => ρ (A j)) i).trans_lt hdist
  calc
    ‖q * A i * q - ρ (A i) • q‖ =
        ‖(q * A i * q - c i • q) + (c i - ρ (A i)) • q‖ := by rw [sub_smul]; congr 1; abel
    _ ≤ ‖q * A i * q - c i • q‖ + ‖(c i - ρ (A i)) • q‖ := norm_add_le _ _
    _ < ε := by
      rw [norm_smul]
      have h := mul_le_of_le_one_right (norm_nonneg (c i - ρ (A i))) (hq.norm_le q)
      linarith only [hqc i, h, hi]

theorem solve
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →L[ℂ] ℂ)
    (hfactor : HasScalarCenter M) (hdiff : HasNoMinimalProjections M)
    (hτ : IsFaithfulNormalTracialState M τ)
    (F : Finset M.toStarSubalgebra) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : M.toStarSubalgebra, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ a ∈ F, ‖p * a * p - τ a • p‖ < ε := by
  classical
  obtain ⟨σ, hσ⟩ := StrongDual.exists_extension M.toStarSubalgebra.toSubmodule τ
  have hστ (x : M.toStarSubalgebra) : σ (x : H →L[ℂ] H) = τ x := hσ x
  let ρ : (H →L[ℂ] H) →ₗ[ℝ] ℝ := Complex.reLm.comp (σ.toLinearMap.restrictScalars ℝ)
  have hρapply (x : H →L[ℂ] H) : ρ x = (σ x).re := rfl
  have hσ1 : σ 1 = 1 := (hστ 1).trans hτ.normalized
  have hσpos (x : H →L[ℂ] H) (hx : x ∈ M) (hx' : 0 ≤ x) : 0 ≤ σ x := by
    have h := hστ ⟨x, hx⟩
    exact h.symm ▸ hτ.positive ⟨x, hx⟩ hx'
  have hρ : TraceData M ρ := by
    refine ⟨by rw [hρapply, hσ1, Complex.one_re], ?_, ?_, ?_⟩
    · intro x hx hx₀
      exact (Complex.nonneg_iff.mp (hσpos x hx hx₀)).1
    · intro p hpM hp hp₀
      have h := Complex.nonneg_iff.mp (hσpos p hpM hp.nonneg)
      refine lt_of_le_of_ne h.1 ?_
      intro hz
      have hσ₀ : σ p = 0 := Complex.ext hz.symm h.2.symm
      have hτ₀ : τ ⟨p, hpM⟩ = 0 := (hστ ⟨p, hpM⟩).symm.trans hσ₀
      exact hp₀ (congrArg Subtype.val (hτ.faithful ⟨p, hpM⟩ hp.nonneg hτ₀))
    · intro x hx y hy
      rw [hρapply, hρapply, show σ (x * y) = τ (⟨x, hx⟩ * ⟨y, hy⟩) from hστ (⟨x, hx⟩ * ⟨y, hy⟩),
        show σ (y * x) = τ (⟨y, hy⟩ * ⟨x, hx⟩) from hστ (⟨y, hy⟩ * ⟨x, hx⟩),
        hτ.tracial]
  have hσreal (x : H →L[ℂ] H) (hx : x ∈ M) (hs : IsSelfAdjoint x) :
      σ x = (ρ x : ℂ) := by
    have h := hs.neg_algebraMap_norm_le_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    have hpos := hσpos (x + ‖x‖ • 1) (add_mem hx (real_smul_mem (one_mem M) _))
      (neg_le_iff_add_nonneg.mp h)
    have hi := (Complex.nonneg_iff.mp hpos).2
    rw [map_add, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hσ1,
      smul_eq_mul, mul_one, Complex.add_im] at hi
    change 0 = (σ x).im + ((‖x‖ : ℝ) : ℂ).im at hi
    simp only [Complex.ofReal_im, add_zero] at hi
    exact Complex.ext rfl (by simpa using hi.symm)
  let A (i : Bool × {a // a ∈ F}) : H →L[ℂ] H :=
    if i.1 then (realPart (i.2.val : H →L[ℂ] H) : H →L[ℂ] H)
    else (imaginaryPart (i.2.val : H →L[ℂ] H) : H →L[ℂ] H)
  have hAM (i) : A i ∈ M := by
    have hi : (i.2.val : H →L[ℂ] H) ∈ M := i.2.val.property
    dsimp only [A]
    split
    · rw [realPart_apply_coe]
      exact real_smul_mem (add_mem hi (star_mem hi)) _
    · rw [imaginaryPart_apply_coe]
      exact M.toStarSubalgebra.smul_mem (real_smul_mem (sub_mem hi (star_mem hi)) _) (-Complex.I)
  have hAs (i) : IsSelfAdjoint (A i) := by
    dsimp only [A]
    split
    · exact (realPart _).property
    · exact (imaginaryPart _).property
  obtain ⟨p, hpM, hp, hp₀, hpc⟩ :=
    excise_selfadjoint hρ hfactor hdiff A hAM hAs (half_pos hε)
  refine ⟨⟨p, hpM⟩, ?_, ?_, ?_⟩
  · exact ⟨by apply Subtype.ext; exact hp.isIdempotentElem.eq,
      by apply Subtype.ext; exact hp.isSelfAdjoint.star_eq⟩
  · intro hpz
    exact hp₀ (congrArg Subtype.val hpz)
  · intro a ha
    let x : H →L[ℂ] H := a
    let u := A (true, ⟨a, ha⟩)
    let v := A (false, ⟨a, ha⟩)
    have huv : u + Complex.I • v = x := realPart_add_I_smul_imaginaryPart x
    have hu := hpc (true, ⟨a, ha⟩)
    have hv := hpc (false, ⟨a, ha⟩)
    change ‖p * x * p - τ a • p‖ < ε
    have hτa := hστ a
    change σ x = τ a at hτa
    rw [← hτa, ← huv, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      add_smul, smul_assoc, hσreal u (hAM (true, ⟨a, ha⟩)) (hAs (true, ⟨a, ha⟩)),
      hσreal v (hAM (false, ⟨a, ha⟩)) (hAs (false, ⟨a, ha⟩))]
    rw [show (ρ u : ℂ) • p = ρ u • p from rfl, show (ρ v : ℂ) • p = ρ v • p from rfl]
    have heq : p * u * p + Complex.I • (p * v * p) -
        (ρ u • p + Complex.I • (ρ v • p)) =
          (p * u * p - ρ u • p) + Complex.I • (p * v * p - ρ v • p) := by
      rw [smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    change ‖p * u * p - ρ u • p‖ < ε / 2 at hu
    change ‖p * v * p - ρ v • p‖ < ε / 2 at hv
    linarith only [hu, hv]

end OMA.TraceExcision

theorem OMA.solution : type_of% @OMA.S_mo_470615.main := by
  intro H _ _ _ M τ hfactor hdiff hτ F ε hε
  exact OMA.TraceExcision.solve M τ hfactor hdiff hτ F ε hε
