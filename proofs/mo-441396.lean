import OMAStatements.S_mo_441396

/-!
# Proof that A-null and A-meagre imply Freiling's Axiom of Symmetry

Every countable subset `S ⊆ ℝ` has Lebesgue measure zero (`Set.Countable.measure_zero`) and
is meagre: each singleton `{x}` is closed with empty interior (since `ℝ` has no isolated
points), so `{x}ᶜ` is open and dense (hence in `residual ℝ`), and countable intersections of
sets in `residual ℝ` remain in `residual ℝ`. Both implications `A-null → AX` and
`A-meagre → AX` follow immediately.
-/

namespace OMA.S_mo_441396_Proof

private lemma isMeagre_singleton_real (x : ℝ) : IsMeagre ({x} : Set ℝ) := by
  rw [IsMeagre]
  apply residual_of_dense_open isClosed_singleton.isOpen_compl
  rw [dense_iff_closure_eq, closure_compl]
  have hint : interior ({x} : Set ℝ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hyx : y ∈ ({x} : Set ℝ) := interior_subset hy
    rw [Set.mem_singleton_iff] at hyx
    subst hyx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hball⟩ := hy
    have hmem : y + ε / 2 ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hε), half_lt_self hε]
    have heq : y + ε / 2 = y := hball hmem
    linarith
  rw [hint, Set.compl_empty]

private lemma isMeagre_countable_real (S : Set ℝ) (hS : S.Countable) : IsMeagre S := by
  rw [IsMeagre]
  have hEq : Sᶜ = ⋂₀ ((fun x : ℝ => ({x} : Set ℝ)ᶜ) '' S) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_singleton_iff]
    exact ⟨fun hy x hx hyx => hy (hyx ▸ hx), fun h hy => h y hy rfl⟩
  rw [hEq]
  refine (countable_sInter_mem (hS.image _)).mpr ?_
  rintro _ ⟨x, _, rfl⟩
  exact isMeagre_singleton_real x

end OMA.S_mo_441396_Proof

theorem OMA.solution : type_of% @OMA.S_mo_441396.main := by
  have hboth : ∀ S : Set ℝ, S.Countable → MeasureTheory.volume S = 0 ∧ IsMeagre S := fun S hS =>
    ⟨hS.measure_zero MeasureTheory.volume, OMA.S_mo_441396_Proof.isMeagre_countable_real S hS⟩
  refine ⟨hboth, ?_, ?_⟩
  · intro hnull f hf
    exact hnull f fun x => (hboth (f x) (hf x)).1
  · intro hmeagre f hf
    exact hmeagre f fun x => (hboth (f x) (hf x)).2
