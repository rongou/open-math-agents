import OMAStatements.S_mo_499696
import Mathlib

lemma OMA.S_mo_499696.clopen_aux (S : Set unitInterval) (ho : IsOpen S) (hc : IsCompact S) :
    S = ∅ ∨ S = Set.univ :=
  isClopen_iff.mp ⟨hc.isClosed, ho⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  have hcon : OMA.S_mo_499696.Constructible ({0} : Set unitInterval) := by
    intro x
    refine ⟨{if x = 0 then 1 else 0}ᶜ, isOpen_compl_singleton, ?_, ?_⟩
    · by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    · set W : Set unitInterval := {if x = 0 then 1 else 0}ᶜ with hWdef
      have hW : IsOpen W := isOpen_compl_singleton
      have hK : ∀ K : Set W, IsOpen K → IsCompact K → K = ∅ := by
        intro K hKo hKc
        rcases OMA.S_mo_499696.clopen_aux (Subtype.val '' K) (hW.isOpenMap_subtype_val K hKo)
          (hKc.image continuous_subtype_val) with h1 | h1
        · exact Set.image_eq_empty.mp h1
        · exfalso
          have hm : (if x = 0 then 1 else 0 : unitInterval) ∈ Subtype.val '' K := by
            rw [h1]; trivial
          obtain ⟨y, -, hy⟩ := hm
          have := y.2
          rw [hy, hWdef] at this
          exact this rfl
      refine ⟨1, fun _ => Set.univ, fun _ => Subtype.val ⁻¹' ({0}ᶜ), fun _ => ⟨isOpen_univ, ?_⟩,
        fun _ => ⟨?_, ?_⟩, ?_⟩
      · intro K _ hKc
        simpa using hKc
      · exact isOpen_compl_singleton.preimage continuous_subtype_val
      · intro K hKo hKc
        rw [hK K hKo hKc, Set.inter_empty]
        exact isCompact_empty
      · ext y
        simp
  obtain ⟨n, U, V, hU, hV, heq⟩ := (h unitInterval inferInstance {0}).1 hcon
  have hUc : ∀ i, U i = ∅ ∨ U i = Set.univ := fun i =>
    OMA.S_mo_499696.clopen_aux _ (hU i).1 (by
      simpa using (hU i).2 Set.univ isOpen_univ isCompact_univ)
  have hVc : ∀ i, V i = ∅ ∨ V i = Set.univ := fun i =>
    OMA.S_mo_499696.clopen_aux _ (hV i).1 (by
      simpa using (hV i).2 Set.univ isOpen_univ isCompact_univ)
  have h0 : (0 : unitInterval) ∈ ⋃ i, U i ∩ (Set.univ \ V i) := by
    rw [← heq]; rfl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
  have hUi : U i = Set.univ := by
    rcases hUc i with h2 | h2
    · rw [h2] at hi; exact absurd hi.1 (Set.notMem_empty _)
    · exact h2
  have hVi : V i = ∅ := by
    rcases hVc i with h2 | h2
    · exact h2
    · rw [h2] at hi; exact absurd hi.2.2 (fun h3 => h3 trivial)
  have h1 : (1 : unitInterval) ∈ ⋃ i, U i ∩ (Set.univ \ V i) :=
    Set.mem_iUnion.mpr ⟨i, by rw [hUi, hVi]; simp⟩
  rw [← heq] at h1
  have h1' : ((1 : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) := congrArg Subtype.val h1
  norm_num at h1'
