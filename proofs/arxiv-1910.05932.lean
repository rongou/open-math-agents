import OMAStatements.S_arxiv_1910_05932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  classical
  by_cases h : ∃ g : Γ, g ∉ U ∧ g + g ∈ U
  · exact Or.inr (Or.inl h)
  by_cases k : ∃ g : Γ, g + g ∉ U ∧ g ∈ U
  · exact Or.inr (Or.inr (Or.inl k))
  have dbl (x : Γ) (hx : x ∈ U) : x + x ∈ U := by
    by_contra hn
    exact k ⟨x, hn, hx⟩
  have half (x : Γ) (hx : x+x ∈ U) : x ∈ U := by
    by_contra hn
    exact h ⟨x, hn, hx⟩
  by_cases neg : ∃ n : Γ, n < 0 ∧ n ∈ U
  · obtain ⟨n, hn, hu⟩ := neg
    refine Or.inl ⟨n, hn, fun x hx => ?_⟩
    rcases le_total x n with hxn | hnx
    · exact hU (by simpa [add_comm] using add_le_add_left hxn x) (dbl x hx)
    · exact hU (by simpa [add_comm] using add_le_add_right hnx n) (dbl n hu)
  by_cases pos : ∃ p : Γ, 0 < p ∧ p ∉ U
  · obtain ⟨p, hp, hu⟩ := pos
    refine Or.inl ⟨-p, neg_lt_zero.mpr hp, fun x hx => half _ (hU ?_ hx)⟩
    have hl : p+p < x := lt_of_not_ge (fun he => hu (half p (hU he hx)))
    abel_nf at *
    grind
  right; right; right
  by_cases z : (0 : Γ) ∈ U
  · right
    ext x
    exact ⟨fun hx => le_of_not_gt (fun hn => neg ⟨x, hn, hx⟩), fun hx => hU hx z⟩
  · left
    ext x
    exact ⟨fun hx => lt_of_not_ge (fun hn => z (hU hn hx)), fun hx => by
      by_contra hn
      exact pos ⟨x, hx, hn⟩⟩
