import OMAStatements.S_mo_499696
import Mathlib

open OMA.S_mo_499696

lemma OMA.retro_triv (W : Set ENNReal) (hW : IsOpen W) (hr : RetroCompact W) :
    W = ∅ ∨ W = Set.univ := by
  have hc : IsCompact W := by simpa using hr Set.univ isOpen_univ isCompact_univ
  exact isClopen_iff.mp ⟨hc.isClosed, hW⟩

lemma OMA.retro_all (W : Set (Set.Iio (⊤ : ENNReal))) : RetroCompact W := by
  intro V hV hVc
  have : PreconnectedSpace (Set.Iio (⊤ : ENNReal)) :=
    Subtype.preconnectedSpace isPreconnected_Iio
  rcases isClopen_iff.mp ⟨hVc.isClosed, hV⟩ with h | h
  · simp [h]
  · exfalso
    rw [h] at hVc
    have h2 : IsCompact (Set.Iio (⊤ : ENNReal)) := isCompact_iff_isCompact_univ.mpr hVc
    have h3 := h2.isClosed.closure_eq
    rw [closure_Iio' ⟨0, ENNReal.zero_lt_top⟩] at h3
    have h4 : (⊤ : ENNReal) ∈ Set.Iio (⊤ : ENNReal) := by rw [← h3]; simp
    exact lt_irrefl _ (Set.mem_Iio.mp h4)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro h
  have key := h ENNReal (inferInstance : CompactSpace ENNReal) {0}
  have hC : Constructible ({0} : Set ENNReal) := by
    intro x
    by_cases hx : x = ⊤
    · refine ⟨Set.Ioi 0, isOpen_Ioi, by simp [hx], 0, Fin.elim0, Fin.elim0,
        fun i => i.elim0, fun i => i.elim0, ?_⟩
      ext y
      have hy : (y : ENNReal) ≠ 0 := (Set.mem_Ioi.mp y.2).ne'
      simp [hy]
    · refine ⟨Set.Iio ⊤, isOpen_Iio, lt_top_iff_ne_top.mpr hx, 1, fun _ => Set.univ,
        fun _ => Subtype.val ⁻¹' Set.Ioi 0, fun _ => ⟨isOpen_univ, OMA.retro_all _⟩,
        fun _ => ⟨isOpen_Ioi.preimage continuous_subtype_val, OMA.retro_all _⟩, ?_⟩
      ext y
      simp [pos_iff_ne_zero]
  obtain ⟨n, U, V, hU, hV, hE⟩ := key.mp hC
  have h0 : (0 : ENNReal) ∈ ⋃ i, U i ∩ (Set.univ \ V i) := by rw [← hE]; rfl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
  have hUi : U i = Set.univ := by
    rcases OMA.retro_triv _ (hU i).1 (hU i).2 with h | h
    · rw [h] at hi; exact absurd hi.1 (Set.notMem_empty _)
    · exact h
  have hVi : V i = ∅ := by
    rcases OMA.retro_triv _ (hV i).1 (hV i).2 with h | h
    · exact h
    · rw [h] at hi; exact absurd (Set.mem_univ _) hi.2.2
  have h1 : (1 : ENNReal) ∈ ({0} : Set ENNReal) := by
    rw [hE]; exact Set.mem_iUnion.mpr ⟨i, by simp [hUi, hVi]⟩
  simp at h1
