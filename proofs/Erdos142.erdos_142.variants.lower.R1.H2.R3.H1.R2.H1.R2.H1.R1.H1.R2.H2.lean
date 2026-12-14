import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2.H2 := by
  intro p _q _ g hfree s
  let E := Finset.univ.filter (fun x : ZMod p => g x = s)
  have hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E := by
    rintro ⟨a, d, hd, hap⟩
    apply hfree
    refine ⟨a, d, hd, ?_⟩
    intro i hi
    have h0 : g a = s := by
      have := (Finset.mem_filter.mp (hap 0 (by omega))).2
      simpa using this
    have hi' : g (a + (i : ZMod p) * d) = s := (Finset.mem_filter.mp (hap i hi)).2
    rw [hi', h0]
  have hrow : ∀ x : ZMod p, ((Finset.range 4).filter (fun i : ℕ => x + (i : ZMod p) ∈ E)).card ≤ 3 := by
    intro x
    have hex : ∃ i ∈ Finset.range 4, x + (i : ZMod p) ∉ E := by
      by_contra hall
      push_neg at hall
      apply hEfree
      refine ⟨x, 1, one_ne_zero, ?_⟩
      intro i hi
      simpa using hall i (Finset.mem_range.mpr hi)
    obtain ⟨i0, hi0r, hi0n⟩ := hex
    have hss : (Finset.range 4).filter (fun i : ℕ => x + (i : ZMod p) ∈ E) ⊂ Finset.range 4 := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨i0, hi0r, by simp [hi0n]⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_range] at hlt
    omega
  have hcol : ∀ i ∈ Finset.range 4,
      (Finset.univ.filter (fun x : ZMod p => x + (i : ZMod p) ∈ E)).card = E.card := by
    intro i _
    refine Finset.card_bij (fun x _ => x + (i : ZMod p)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ h; exact add_right_cancel h
    · intro y hy
      refine ⟨y - (i : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y _⟩
      simpa [sub_add_cancel] using hy
  have hdouble :
      ∑ i ∈ Finset.range 4, (Finset.univ.filter (fun x : ZMod p => x + (i : ZMod p) ∈ E)).card =
        ∑ x : ZMod p, ((Finset.range 4).filter (fun i : ℕ => x + (i : ZMod p) ∈ E)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∑ i ∈ Finset.range 4, (Finset.univ.filter (fun x : ZMod p => x + (i : ZMod p) ∈ E)).card =
      4 * E.card := by
    rw [Finset.sum_congr rfl hcol]
    simp
  have hrhs : ∑ x : ZMod p, ((Finset.range 4).filter (fun i : ℕ => x + (i : ZMod p) ∈ E)).card ≤ 3 * p := by
    calc
      ∑ x : ZMod p, ((Finset.range 4).filter (fun i : ℕ => x + (i : ZMod p) ∈ E)).card
          ≤ ∑ _x : ZMod p, 3 := Finset.sum_le_sum fun x _ => hrow x
      _ = p * 3 := by simp [ZMod.card]
      _ = 3 * p := mul_comm _ _
  change 4 * E.card ≤ 3 * p
  rw [← hlhs, hdouble]
  exact hrhs
