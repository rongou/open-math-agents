import OMAStatements.S_mo_386183

open OMA.S_mo_386183
open LinearMap Submodule

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  classical
  intro R _ _ p hp E _ _ hinj ι hi hess
  have quot (q : Ideal R) [q.IsPrime] (f : (R ⧸ q) →ₗ[R] E)
      (hf : Function.Injective f) (x : R ⧸ q) (hx : f x ≠ 0) (r : R) :
      r • f x = 0 ↔ r ∈ q := by
    have hx' : x ≠ 0 := by
      intro h
      exact hx (by simp [h])
    rw [← map_smul, map_eq_zero_iff f hf, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, mul_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact or_iff_left hx'
  have hass : associatedPrimes R E = {p} := by
    ext q
    rw [Set.mem_singleton_iff, AssociatedPrimes.mem_iff,
      isAssociatedPrime_iff_exists_injective_linearMap]
    constructor
    · rintro ⟨hq, f, hf⟩
      have hr : LinearMap.range f ≠ ⊥ := by
        intro he
        have hz : f 1 ∈ LinearMap.range f := ⟨1, rfl⟩
        rw [he, Submodule.mem_bot] at hz
        exact one_ne_zero ((map_eq_zero_iff f hf).mp hz)
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hr)
      obtain ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩ := hy
      ext r
      rw [← quot q f hf x hy0 r, ← quot p ι hi z (hz ▸ hy0) r, hz]
    · rintro rfl
      exact ⟨hp, ι, hi⟩
  refine ⟨hass, ?_, ?_⟩
  · intro s hs
    have hreg : IsSMulRegular E s := by
      have he := biUnion_associatedPrimes_eq_compl_regular R E
      rw [hass] at he
      by_contra hn
      apply hs
      have hm : s ∈ ({r : R | IsSMulRegular E r}ᶜ : Set R) := hn
      rw [← he] at hm
      simpa using hm
    have hsmul : Function.Injective (LinearMap.lsmul R E s) := hreg
    obtain ⟨g, hg⟩ := hinj.out (LinearMap.lsmul R E s) hsmul LinearMap.id
    refine ⟨hreg, fun x ↦ ⟨g x, ?_⟩⟩
    simpa only [LinearMap.lsmul_apply, map_smul, LinearMap.id_apply] using hg x
  · intro e
    let C := Submodule.span R ({e} : Set E)
    haveI : Module.Finite R C := Module.Finite.of_fg (Submodule.fg_span_singleton e)
    have hrad : p ≤ (Module.annihilator R C).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      apply le_sInf
      intro q hq
      have hq' := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R C hq
      have hq'' := associatedPrimes.subset_of_injective C.subtype_injective hq'
      rw [hass, Set.mem_singleton_iff] at hq''
      exact hq''.ge
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian p)
    refine ⟨n, fun a ha ↦ ?_⟩
    have hzero : a • (⟨e, Submodule.mem_span_singleton_self e⟩ : C) = 0 :=
      (Module.mem_annihilator.mp (hn ha)) _
    exact congrArg Subtype.val hzero
