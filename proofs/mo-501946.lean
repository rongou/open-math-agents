import OMAStatements.S_mo_501946

-- Problem: Is there a 'determinant' of a two-variable function when treated as a linear map?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_501946.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo501946

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

lemma integrable_cm (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable (fun x => f x) μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- If `u j = ∑ k, P k j • b k`, the `m × m` determinant equals a `d × d` determinant
that only involves `b` and the functions `w k = ∑ i, P k i * v i`. -/
lemma key (μ : Measure X) [IsFiniteMeasure μ] {m d : ℕ} (u v : Fin m → C(X, ℝ))
    (b : Fin d → C(X, ℝ)) (P : Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ j, u j = ∑ k, P k j • b k) :
    OMA.S_mo_501946.kernelDet μ u v =
      (1 + Matrix.of fun k l => ∫ x, (∑ i, P k i * v i x) * b l x ∂μ :
        Matrix (Fin d) (Fin d) ℝ).det := by
  have hint : ∀ f g : C(X, ℝ), Integrable (fun x => f x * g x) μ :=
    fun f g => integrable_cm μ (f * g)
  have h1 : (Matrix.of fun i j => ∫ x, v i x * u j x ∂μ : Matrix (Fin m) (Fin m) ℝ)
      = (Matrix.of fun i k => ∫ x, v i x * b k x ∂μ : Matrix (Fin m) (Fin d) ℝ) * P := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have e : ∀ x, v i x * u j x = ∑ k, (v i x * b k x) * P k j := by
      intro x
      rw [hu j]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [integral_finsetSum _ (fun k _ => (hint (v i) (b k)).mul_const (P k j))]
    exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _
  have h2 : (Matrix.of fun k l => ∫ x, (∑ i, P k i * v i x) * b l x ∂μ :
        Matrix (Fin d) (Fin d) ℝ)
      = P * (Matrix.of fun i k => ∫ x, v i x * b k x ∂μ : Matrix (Fin m) (Fin d) ℝ) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have e : ∀ x, (∑ i, P k i * v i x) * b l x = ∑ i, P k i * (v i x * b l x) := by
      intro x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_finsetSum _ (fun i _ => (hint (v i) (b l)).const_mul (P k i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  unfold OMA.S_mo_501946.kernelDet
  rw [h1, h2, Matrix.det_one_add_mul_comm]

end Mo501946

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  classical
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u')
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  have hu : ∀ j, u j ∈ S := fun j => Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hu' : ∀ j, u' j ∈ S := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  let B := Module.finBasis ℝ S
  let b : Fin (Module.finrank ℝ S) → C(X, ℝ) := fun k => (B k : C(X, ℝ))
  let P : Matrix (Fin (Module.finrank ℝ S)) (Fin m) ℝ :=
    Matrix.of fun k j => B.repr ⟨u j, hu j⟩ k
  let P' : Matrix (Fin (Module.finrank ℝ S)) (Fin n) ℝ :=
    Matrix.of fun k j => B.repr ⟨u' j, hu' j⟩ k
  have e1 : ∀ j, u j = ∑ k, P k j • b k := by
    intro j
    have := congrArg Subtype.val (B.sum_repr ⟨u j, hu j⟩)
    refine this.symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, P, b, Matrix.of_apply]
  have e1' : ∀ j, u' j = ∑ k, P' k j • b k := by
    intro j
    have := congrArg Subtype.val (B.sum_repr ⟨u' j, hu' j⟩)
    refine this.symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, P', b, Matrix.of_apply]
  rw [Mo501946.key μ u v b P e1, Mo501946.key μ u' v' b P' e1']
  have hw : ∀ k x, ∑ i, P k i * v i x = ∑ i, P' k i * v' i x := by
    intro k x
    have hS : ∑ i, v i x • (⟨u i, hu i⟩ : S) = ∑ i, v' i x • (⟨u' i, hu' i⟩ : S) := by
      apply Subtype.ext
      ext y
      have := h x y
      simpa [mul_comm] using this
    have h3 : B.repr (∑ i, v i x • (⟨u i, hu i⟩ : S)) k
        = B.repr (∑ i, v' i x • (⟨u' i, hu' i⟩ : S)) k := by rw [hS]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h3
    simp only [P, P', Matrix.of_apply]
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [hw]
