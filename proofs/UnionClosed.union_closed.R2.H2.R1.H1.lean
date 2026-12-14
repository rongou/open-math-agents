import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1
open Finset

-- Credit: @Oceanswave
/-! Direct proof of `UnionClosed.union_closed.R2.H2.R1.H1`: in a finite union- and
intersection-closed family of subsets of `Fin m` with a nonempty member, a nonempty member `S`
of minimum cardinality is disjoint from every member avoiding a chosen `i ∈ S`, so `X ↦ X ∪ S`
injects members avoiding `i` into those containing `i`. -/

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R2_H2_R1.H1 := by
  intro m A _ hU hex _ hI
  obtain ⟨X₀, hX₀A, hX₀ne⟩ := hex
  obtain ⟨S, hSF, hSmin⟩ := exists_min_image (A.filter (· ≠ ∅)) card
    ⟨X₀, mem_filter.mpr ⟨hX₀A, hX₀ne⟩⟩
  rcases mem_filter.mp hSF with ⟨hSin, hSne⟩
  obtain ⟨i, hiS⟩ := nonempty_iff_ne_empty.mpr hSne
  refine ⟨i, ?_⟩
  have hdisj : ∀ X ∈ A, ¬ i ∈ X → Disjoint X S := fun X hXA hiX => by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have hlt : (X ∩ S).card < S.card := card_lt_card
      ((ssubset_iff_of_subset inter_subset_right).mpr
        ⟨i, hiS, fun h => hiX (mem_inter.mp h).1⟩)
    have hle := hSmin (X ∩ S) (mem_filter.mpr ⟨hI X hXA S hSin, hne⟩)
    omega
  have hinj : (A.filter (fun X => ¬ i ∈ X)).card ≤ (A.filter (fun X => i ∈ X)).card :=
    card_le_card_of_injOn (fun X => X ∪ S)
      (fun X hX => mem_coe.mpr (mem_filter.mpr
        ⟨hU X (mem_filter.mp (mem_coe.mp hX)).1 S hSin, mem_union_right X hiS⟩))
      (fun X₁ hX₁ X₂ hX₂ heq => by
        dsimp only at heq
        rcases mem_filter.mp (mem_coe.mp hX₁) with ⟨hX₁A, hi₁⟩
        rcases mem_filter.mp (mem_coe.mp hX₂) with ⟨hX₂A, hi₂⟩
        rw [← union_sdiff_cancel_right (hdisj X₁ hX₁A hi₁), heq,
          union_sdiff_cancel_right (hdisj X₂ hX₂A hi₂)])
  have hsum := card_filter_add_card_filter_not (s := A) (fun X => i ∈ X)
  have hnat : A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by omega
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => i ∈ X)).card : ℚ) := by exact_mod_cast hnat
  linarith
