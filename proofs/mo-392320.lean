import OMAStatements.S_mo_392320

open Polynomial

namespace OMA

theorem cubic_not_irreducible_iff_exists_root {K : Type} [Field K] {p : K[X]}
    (hp : p.natDegree = 3) : ¬ Irreducible p ↔ ∃ x, p.IsRoot x := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  simp only [Multiset.eq_zero_iff_forall_notMem, not_forall, not_not, mem_roots hp0]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hirrg
  let : Fact (Irreducible g) := ⟨hirrg⟩
  have hm : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rwa [Polynomial.natDegree_map]
  refine (cubic_not_irreducible_iff_exists_root hm).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    by_cases hirrf : Irreducible f
    · let : Fact (Irreducible f) := ⟨hirrf⟩
      have hx' : f.eval₂ (algebraMap ℚ (AdjoinRoot g)) x = 0 := by
        simpa only [IsRoot, eval_map] using hx
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) x hx'
      let := (AdjoinRoot.powerBasis hirrf.ne_zero).finite
      let := (AdjoinRoot.powerBasis hirrg.ne_zero).finite
      have hdim : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        rw [(AdjoinRoot.powerBasis hirrf.ne_zero).finrank,
          (AdjoinRoot.powerBasis hirrg.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
          AdjoinRoot.powerBasis_dim, hf, hg]
      have hsurj : Function.Surjective φ.toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp φ.injective
      exact Or.inr ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩⟩
    · exact Or.inl hirrf
  · rintro (h | h)
    · obtain ⟨x, hx⟩ := (cubic_not_irreducible_iff_exists_root hf).mp h
      refine ⟨algebraMap ℚ (AdjoinRoot g) x, ?_⟩
      rw [IsRoot, eval_map_apply, hx.eq_zero, map_zero]
    · obtain ⟨e⟩ := h
      refine ⟨e (AdjoinRoot.root f), ?_⟩
      rw [IsRoot, eval_map, ← aeval_def]
      exact AdjoinRoot.aeval_algHom_eq_zero f e.toAlgHom
