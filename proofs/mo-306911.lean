import OMAStatements.S_mo_306911

open OMA.S_mo_306911

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  classical
  intro X inst
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    apply Ultrafilter.ext
    intro s
    have hs := congrFun huv s
    by_cases hu : s ∈ u <;> by_cases hv : s ∈ v <;>
      simp [probability, hu, hv] at hs ⊢
  · intro u
    have huniv : (Set.univ : Set X) ∈ u :=
      (Filter.univ_mem : (Set.univ : Set X) ∈ (u : Filter X))
    refine ⟨by simp [probability], by simp [probability, huniv], ?_⟩
    intro s t hst
    by_cases hs : s ∈ u
    · have ht : t ∉ u := by
        intro ht
        have hm : s ∩ t ∈ (u : Filter X) := Filter.inter_mem hs ht
        simpa [Set.disjoint_iff_inter_eq_empty.mp hst] using hm
      simp [probability, Ultrafilter.union_mem_iff, hs, ht]
    · by_cases ht : t ∈ u <;>
        simp [probability, Ultrafilter.union_mem_iff, hs, ht]
  · constructor
    · intro hinj
      apply discreteTopology_iff_singleton_mem_nhds.mpr
      intro x
      apply Filter.mem_iff_ultrafilter.mpr
      intro u hu
      have hp : ((pure x : Ultrafilter X) : Filter X) ≤ nhds x := by
        simpa only [Ultrafilter.coe_pure] using pure_le_nhds x
      have heq : u = (pure x : Ultrafilter X) :=
        hinj (preStoneCechCompat continuous_stoneCechUnit hu hp)
      simp [heq]
    · intro hdiscrete
      letI : DiscreteTopology X := hdiscrete
      have hp : Continuous (pure : X → Ultrafilter X) :=
        continuous_of_discreteTopology
      have hcomp :
          stoneCechExtend hp ∘ Ultrafilter.extend (stoneCechUnit : X → StoneCech X) =
            (id : Ultrafilter X → Ultrafilter X) := by
        refine Continuous.ext_on denseRange_pure
          ((continuous_stoneCechExtend hp).comp
            (continuous_ultrafilter_extend (stoneCechUnit : X → StoneCech X)))
          continuous_id ?_
        rintro _ ⟨x, rfl⟩
        simp only [Function.comp_apply, ultrafilter_extend_pure,
          stoneCechExtend_stoneCechUnit, id_eq]
      have hleft : Function.LeftInverse (stoneCechExtend hp)
          (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) :=
        fun u => congrFun hcomp u
      exact hleft.injective
