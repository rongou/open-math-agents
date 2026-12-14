import OMAStatements.S_mo_224498
import Mathlib

namespace OMA.P_mo_224498

open OMA.S_mo_224498 Set

/-- Baire category: a Polish real topological vector space that is a countable
union of closed subspaces equals one of them. -/
lemma baire_sub {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [PolishSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (F : ℕ → Submodule ℝ E)
    (hc : ∀ n, IsClosed (F n : Set E)) (hU : ⋃ n, (F n : Set E) = univ) :
    ∃ n, ∀ y : E, y ∈ F n := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable E
  haveI : Nonempty E := ⟨0⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  refine ⟨n, fun y => ?_⟩
  have hxF : x ∈ F n := interior_subset hx
  have hcont : Continuous fun c : ℝ => x + c • y := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont) 0 (by simpa using hx)
  have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have h1 : x + (ε / 2) • y ∈ F n := interior_subset (hball hmem)
  have h2 : (ε / 2) • y ∈ F n := by
    have := (F n).sub_mem h1 hxF
    simpa using this
  have h3 := (F n).smul_mem (ε / 2)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3

/-- The subspace of `finSeq` of sequences vanishing from index `n` on. -/
def FF (n : ℕ) : Submodule ℝ finSeq where
  carrier := {x | ∀ i, n ≤ i → (x : ℕ → ℝ) i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]

lemma FF_closed (n : ℕ) : @IsClosed finSeq coordTopology (FF n : Set finSeq) := by
  have h : (FF n : Set finSeq) = ⋂ i, ⋂ (_ : n ≤ i), {x : finSeq | (x : ℕ → ℝ) i = 0} := by
    ext x
    simp [FF]
  rw [h]
  change @IsClosed finSeq instTopologicalSpaceSubtype _
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma FF_union : ⋃ n, (FF n : Set finSeq) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 x.2

/-- The unit sequence at index `n`, as an element of `finSeq`. -/
def ee (n : ℕ) : finSeq :=
  ⟨Pi.single n 1, n + 1, fun i hi => by
    have : i ≠ n := by omega
    simp [this]⟩

lemma finSeq_meas : MeasurableSet (finSeq : Set (ℕ → ℝ)) := by
  have h : (finSeq : Set (ℕ → ℝ)) = ⋃ n : ℕ, ⋂ i, ⋂ (_ : n ≤ i), {x : ℕ → ℝ | x i = 0} := by
    ext x
    simp [finSeq]
  rw [h]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

end OMA.P_mo_224498

open OMA.S_mo_224498 OMA.P_mo_224498 in
theorem OMA.solution : type_of% @OMA.S_mo_224498.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change @IsTopologicalAddGroup finSeq instTopologicalSpaceSubtype _
    infer_instance
  · change @ContinuousSMul ℝ finSeq _ _ instTopologicalSpaceSubtype
    infer_instance
  · change @LocallyConvexSpace ℝ finSeq _ _ _ _ instTopologicalSpaceSubtype
    infer_instance
  · change @T2Space finSeq instTopologicalSpaceSubtype
    infer_instance
  · obtain ⟨t', ht', hp, hc, -⟩ := finSeq_meas.isClopenable
    refine ⟨TopologicalSpace.induced (Subtype.val : finSeq → (ℕ → ℝ)) t', induced_mono ht', ?_⟩
    exact @IsClosed.polishSpace (ℕ → ℝ) t' hp _ hc
  · rintro ⟨s, hs, hp, hg, hsm⟩
    obtain ⟨n, hn⟩ := @baire_sub finSeq _ _ s hp hg.toContinuousAdd hsm FF
      (fun n => (FF_closed n).mono hs) FF_union
    have h := hn (ee n) n le_rfl
    simp [ee] at h
