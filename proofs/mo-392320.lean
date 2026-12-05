import OMAStatements.S_mo_392320
import Mathlib

open Polynomial in
theorem OMA.irr_of_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) (f : K[X])
    (h : Irreducible (f.map φ)) : Irreducible f := by
  refine ⟨fun hu => h.not_isUnit (hu.map (mapRingHom φ)), fun a b hab => ?_⟩
  have h2 : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  rcases h.isUnit_or_isUnit h2 with hu | hu
  · left
    rw [isUnit_iff_degree_eq_zero] at hu ⊢
    rwa [degree_map] at hu
  · right
    rw [isUnit_iff_degree_eq_zero] at hu ⊢
    rwa [degree_map] at hu

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hg0 : g ≠ 0 := hgi.ne_zero
  have hdeg : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [natDegree_map]
    exact hf
  constructor
  · intro hred
    by_cases hfi : Irreducible f
    swap
    · exact Or.inl hfi
    right
    have hroots : (f.map (algebraMap ℚ (AdjoinRoot g))).roots ≠ 0 := by
      intro h0
      exact hred ((irreducible_iff_roots_eq_zero_of_degree_le_three
        (le_trans (by norm_num : 2 ≤ 3) hdeg.ge) hdeg.le).2 h0)
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots
    have hα' : f.eval₂ (Algebra.ofId ℚ (AdjoinRoot g)) α = 0 := by
      have h1 := (mem_roots'.1 hα).2
      rw [IsRoot.def, eval_map] at h1
      exact h1
    have : Fact (Irreducible f) := ⟨hfi⟩
    let ψ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
      AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) α hα'
    have hinj : Function.Injective ψ := ψ.toRingHom.injective
    have : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
    have : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
    have hfr : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
      rw [(AdjoinRoot.powerBasis hf0).finrank, (AdjoinRoot.powerBasis hg0).finrank]
      simp [AdjoinRoot.powerBasis, hf, hg]
    have hsurj : Function.Surjective ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr (f := ψ.toLinearMap)).1 hinj
    exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩
  · rintro (hfi | ⟨⟨e⟩⟩) hirr
    · exact hfi (OMA.irr_of_map _ f hirr)
    · have hroot : IsRoot (f.map (algebraMap ℚ (AdjoinRoot g))) (e (AdjoinRoot.root f)) := by
        rw [IsRoot.def, eval_map, ← aeval_def, aeval_algHom_apply, AdjoinRoot.aeval_eq,
          AdjoinRoot.mk_self, map_zero]
      have h1 := degree_eq_one_of_irreducible_of_root hirr hroot
      have h2 : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 1 :=
        natDegree_eq_of_degree_eq_some h1
      have h3 : (3 : ℕ) = 1 := hdeg.symm.trans h2
      omega
