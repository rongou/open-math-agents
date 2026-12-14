import OMAStatements.S_arxiv_2609_23078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  let 𝒜 : Set (Set B) := {A | OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ}
  -- an extremal set containing `lowest` is everything
  have hlow : ∀ A, OMA.S_arxiv_2609_23078.Extremal string head A → lowest ∈ A → A = Set.univ := by
    intro A hA hl
    apply Set.eq_univ_of_forall
    intro x
    induction reachable x with
    | refl => exact hl
    | @tail u v _ hstep ih =>
      obtain ⟨i, b, hu, hne, hv⟩ := hstep
      rcases hA i b with h | h | h
      · have : u ∈ string i b ∩ A := ⟨hu, ih⟩
        rw [h] at this
        exact this.elim
      · have : v ∈ string i b ∩ A := by rw [h]; exact hv
        exact this.2
      · have : u ∈ string i b ∩ A := ⟨hu, ih⟩
        rw [h] at this
        exact absurd this hne
  let U : Set B := ⋃₀ 𝒜
  have hUext : OMA.S_arxiv_2609_23078.Extremal string head U := by
    intro i b
    by_cases hfull : ∃ A ∈ 𝒜, string i b ∩ A = string i b
    · right; left
      obtain ⟨A, hA, h⟩ := hfull
      apply Set.Subset.antisymm Set.inter_subset_left
      intro x hx
      have : x ∈ string i b ∩ A := by rw [h]; exact hx
      exact ⟨hx, Set.mem_sUnion_of_mem this.2 hA⟩
    · push Not at hfull
      by_cases hhd : ∃ A ∈ 𝒜, string i b ∩ A = {head i b}
      · right; right
        obtain ⟨A, hA, h⟩ := hhd
        apply Set.Subset.antisymm
        · rintro x ⟨hxS, A', hA', hxA'⟩
          rcases hA'.1 i b with h' | h' | h'
          · have : x ∈ string i b ∩ A' := ⟨hxS, hxA'⟩
            rw [h'] at this
            exact this.elim
          · exact absurd h' (hfull A' hA')
          · have : x ∈ string i b ∩ A' := ⟨hxS, hxA'⟩
            rw [h'] at this
            exact this
        · intro x hx
          have : x ∈ string i b ∩ A := by rw [h]; exact hx
          exact ⟨this.1, Set.mem_sUnion_of_mem this.2 hA⟩
      · push Not at hhd
        left
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨hxS, A', hA', hxA'⟩
        rcases hA'.1 i b with h' | h' | h'
        · have : x ∈ string i b ∩ A' := ⟨hxS, hxA'⟩
          rw [h'] at this
          exact this
        · exact hfull A' hA' h'
        · exact hhd A' hA' h'
  have hUne : U ≠ Set.univ := by
    intro h
    have : lowest ∈ U := by rw [h]; trivial
    obtain ⟨A, hA, hlA⟩ := this
    exact hA.2 (hlow A hA.1 hlA)
  have hG : IsGreatest 𝒜 U := ⟨⟨hUext, hUne⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
  exact ⟨U, hG, fun A hA => hA.unique hG⟩
