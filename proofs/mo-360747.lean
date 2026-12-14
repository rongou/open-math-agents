import OMAStatements.S_mo_360747

open OMA.S_mo_360747

namespace OMA.P_mo_360747

lemma yval (x z : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ bit x) (h2 : t ≤ bit z)
    (h3 : bit x + bit z - 1 ≤ t) : t = bit x * bit z := by
  cases x <;> cases z <;> simp only [bit] at * <;> norm_num at * <;> linarith

lemma ycons (x z : Bool) : 0 ≤ bit x * bit z ∧ bit x * bit z ≤ bit x ∧
    bit x * bit z ≤ bit z ∧ bit x + bit z - 1 ≤ bit x * bit z := by
  cases x <;> cases z <;> norm_num [bit]

lemma sumle (x z : Bool) (h : ¬(x = true ∧ z = true)) : bit x + bit z ≤ 1 := by
  cases x <;> cases z <;> simp_all [bit]

lemma wsum {α : Type*} (E : Finset α) (b : α → Bool) (w : α → ℝ) :
    ∑ e ∈ E.filter (fun e => b e = true), w e = ∑ e ∈ E, w e * bit (b e) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases b e <;> simp [bit]

lemma psum {α : Type*} [DecidableEq α] (E : Finset α) (b : α → Bool) (g : α → α → ℝ) :
    ∑ e ∈ E.filter (fun e => b e = true), ∑ f ∈ (E.filter (fun e => b e = true)).erase e, g e f
      = ∑ e ∈ E, ∑ f ∈ E.erase e, g e f * (bit (b e) * bit (b f)) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.filter_erase, Finset.sum_filter]
  by_cases h : b e = true
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro f _
    cases b f <;> simp [bit, h]
  · rw [if_neg h]
    simp [bit, h]

end OMA.P_mo_360747

theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v
  dsimp only
  rw [OMA.P_mo_360747.wsum, OMA.P_mo_360747.psum]
  constructor
  · rintro ⟨hm, hv⟩
    refine ⟨?_, fun e f => bit (b e) * bit (b f), ?_, ?_⟩
    · intro e he f hf hne hs
      apply OMA.P_mo_360747.sumle
      rintro ⟨h1, h2⟩
      have := hm e (Finset.mem_filter.2 ⟨he, h1⟩) f (Finset.mem_filter.2 ⟨hf, h2⟩) hne
      rcases hs with hs | hs
      · exact this.1 hs
      · exact this.2 hs
    · intro e _ f _
      exact OMA.P_mo_360747.ycons _ _
    · rw [hv]
  · rintro ⟨hm, y, hy, hv⟩
    refine ⟨?_, ?_⟩
    · intro e he f hf hne
      rw [Finset.mem_filter] at he hf
      have key : ¬(e.1 = f.1 ∨ e.2 = f.2) := by
        intro hs
        have := hm e he.1 f hf.1 hne hs
        rw [he.2, hf.2] at this
        norm_num [bit] at this
      exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
    · rw [hv]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨h0, h1, h2, h3⟩ := hy e he f hf
      rw [OMA.P_mo_360747.yval _ _ _ h0 h1 h2 h3]
