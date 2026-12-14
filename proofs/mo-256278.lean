import OMAStatements.S_mo_256278

namespace OMA_mo_256278_Proof

private lemma mem_span_tmul_finset {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (x : TensorProduct A B M) :
    ∃ t : Finset M,
      x ∈ Submodule.span B ((fun m => TensorProduct.tmul A (1 : B) m) '' (t : Set M)) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | tmul b m =>
    refine ⟨{m}, ?_⟩
    have hmem : TensorProduct.tmul A (1 : B) m ∈
        Submodule.span B ((fun m => TensorProduct.tmul A (1 : B) m) '' (({m} : Finset M) : Set M)) :=
      Submodule.subset_span ⟨m, by simp, rfl⟩
    have hsmul : b • TensorProduct.tmul A (1 : B) m = TensorProduct.tmul A b m := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hsmul]
    exact Submodule.smul_mem _ b hmem
  | add x y ihx ihy =>
    obtain ⟨tx, htx⟩ := ihx
    obtain ⟨ty, hty⟩ := ihy
    refine ⟨tx ∪ ty, Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) htx
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hty

end OMA_mo_256278_Proof

theorem OMA.solution : type_of% @OMA.S_mo_256278.main := by
  intro A B M _ _ _ _ _ _ hfin
  classical
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose t ht using fun x : TensorProduct A B M =>
    OMA_mo_256278_Proof.mem_span_tmul_finset (A := A) (B := B) x
  let T : Finset M := s.biUnion t
  let N : Submodule A M := Submodule.span A (T : Set M)
  have hzero : LinearMap.baseChange B N.mkQ = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span B (s : Set (TensorProduct A B M)) := by
      rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hy' : y ∈ Submodule.span B ((fun m => TensorProduct.tmul A (1 : B) m) '' (T : Set M)) :=
        Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem t hy))) (ht y)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨m, hm, rfl⟩
        simp only [LinearMap.baseChange_tmul, LinearMap.zero_apply]
        have hmN : m ∈ N := Submodule.subset_span hm
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hmN, TensorProduct.tmul_zero]
      · simp
      · intro u v _ _ hu hv
        simp only [LinearMap.zero_apply] at hu hv ⊢
        rw [map_add, hu, hv, add_zero]
      · intro b u _ hu
        simp only [LinearMap.zero_apply] at hu ⊢
        rw [map_smul, hu, smul_zero]
    · simp
    · intro u v _ _ hu hv
      simp only [LinearMap.zero_apply] at hu hv ⊢
      rw [map_add, hu, hv, add_zero]
    · intro b u _ hu
      simp only [LinearMap.zero_apply] at hu ⊢
      rw [map_smul, hu, smul_zero]
  have hsub : Subsingleton (TensorProduct A B (M ⧸ N)) := by
    constructor
    intro u v
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective B N.mkQ_surjective u
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective B N.mkQ_surjective v
    change LinearMap.baseChange B N.mkQ x = LinearMap.baseChange B N.mkQ y
    rw [hzero]
    rfl
  have hinj0 : Function.Injective (0 : (M ⧸ N) →ₗ[A] (M ⧸ N)) :=
    (Module.FaithfullyFlat.lTensor_injective_iff_injective A B (0 : (M ⧸ N) →ₗ[A] (M ⧸ N))).mp
      (Function.injective_of_subsingleton _)
  have htop : N = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have : N.mkQ m = 0 := hinj0 (by simp)
    exact (Submodule.Quotient.mk_eq_zero N).mp this
  exact ⟨⟨T, htop⟩⟩
