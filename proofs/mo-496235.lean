import OMAStatements.S_mo_496235
import Mathlib

open OMA.S_mo_496235

theorem OMA.solution : type_of% @OMA.S_mo_496235.main := by
  classical
  intro E V _ _ _ _ _ ι _ b A μ e d H C h q r s J σ n o p
  let B := fun v : E => ∑ i, (μ i)⁻¹ • (inner ℝ (b i) v • b i)
  have a (v : E) : ∑ i, inner ℝ (b i) v • b i = v := by
    simpa only [b.repr_apply_apply] using b.sum_repr v
  have t (v : E) : A v = ∑ i, (inner ℝ (b i) v * μ i) • b i := by
    conv_lhs => rw [← a v]
    simp [map_sum, d, smul_smul]
  have c (v : E) (i : ι) : inner ℝ (b i) (A v) = inner ℝ (b i) v * μ i := by
    rw [t, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite]
  have f (v : E) : A (B v) = v := by
    unfold B
    simp only [map_sum, map_smul, d, smul_smul]
    apply Eq.trans _ (a v)
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    field_simp [e i]
  have g (v : E) : B (A v) = v := by
    unfold B
    simp only [c, smul_smul]
    apply Eq.trans _ (a v)
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    field_simp [e i]
  refine ⟨fun v => ⟨f v, g v⟩, ?_⟩
  have i := (q.comp h r.hasFDerivAt).congr_of_eventuallyEq s.symm
  have j := i.fderiv
  have k (v : E) : fderiv ℝ C h v = B v := by
    have m := congrArg (fun L : E →L[ℝ] E => L v) j
    simp at m
    exact (g _).symm.trans (congrArg B m.symm)
  refine ⟨k, fun v => ?_⟩
  have l := (n.hasFDerivAt.smul o.hasFDerivAt).comp h r.hasFDerivAt
  change (J (C h))⁻¹ • fderiv ℝ ((J • σ) ∘ C) h v = fderiv ℝ σ (C h) (B v) + (fderiv ℝ J (C h) (B v) / J (C h)) • σ (C h)
  rw [l.fderiv]
  simp [k, smul_add, smul_smul, ne_of_gt p, div_eq_inv_mul]
