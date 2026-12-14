import OMAStatements.S_arxiv_2611_19371

open OMA.S_arxiv_2611_19371

namespace Arx261119371Proof

variable {n : ℕ} (w : Equiv.Perm (Fin n))

lemma mem_rothe (i j : Fin n) : toLex (i, j) ∈ rothe w ↔ j < w i ∧ i < w.symm j := Iff.rfl

lemma mem_inv (i k : Fin n) : toLex (i, k) ∈ inversions w ↔ i < k ∧ w k < w i := Iff.rfl

lemma rothe_iff (i j : Fin n) : toLex (i, j) ∈ rothe w ↔ toLex (i, w.symm j) ∈ inversions w := by
  rw [mem_rothe, mem_inv, Equiv.apply_symm_apply]
  exact and_comm

lemma lex_le (a b c d : Fin n) : toLex (a, b) ≤ toLex (c, d) ↔ a < c ∨ (a = c ∧ b ≤ d) :=
  Prod.Lex.toLex_le_toLex

end Arx261119371Proof

open Arx261119371Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨hmem, hub⟩
    refine ⟨(rothe_iff w q p).mp hmem, ?_⟩
    intro x hik
    obtain ⟨⟨i, k⟩, rfl⟩ : ∃ y : Fin n × Fin n, toLex y = x := ⟨ofLex x, rfl⟩
    change toLex (i, k) ≤ toLex (q, w.symm p)
    have hr : toLex (i, w k) ∈ rothe w := by
      rw [rothe_iff, Equiv.symm_apply_apply]; exact hik
    have hle := hub hr
    rw [lex_le] at hle ⊢
    rcases hle with h | ⟨rfl, h⟩
    · exact Or.inl h
    · right
      refine ⟨rfl, ?_⟩
      by_contra hgt
      push Not at hgt
      have hq0 := ((rothe_iff w i p).mp hmem)
      rw [mem_inv] at hq0 hik
      have hwlt : w k < w (w.symm p) := by
        rw [Equiv.apply_symm_apply]
        rcases lt_or_eq_of_le h with h' | h'
        · exact h'
        · exfalso
          have : k = w.symm p := by rw [← h', Equiv.symm_apply_apply]
          exact absurd this (ne_of_gt hgt)
      have hr2 : toLex (w.symm p, w k) ∈ rothe w := by
        rw [rothe_iff, Equiv.symm_apply_apply, mem_inv]
        exact ⟨hgt, hwlt⟩
      have := hub hr2
      rw [lex_le] at this
      rcases this with h3 | ⟨h3, _⟩
      · exact absurd (lt_trans h3 hq0.1) (lt_irrefl _)
      · exact absurd h3 (ne_of_gt hq0.1)
  · rintro ⟨hmem, hub⟩
    refine ⟨(rothe_iff w q p).mpr hmem, ?_⟩
    intro x hij
    obtain ⟨⟨i, j⟩, rfl⟩ : ∃ y : Fin n × Fin n, toLex y = x := ⟨ofLex x, rfl⟩
    change toLex (i, j) ≤ toLex (q, p)
    have hle := hub ((rothe_iff w i j).mp hij)
    rw [lex_le] at hle ⊢
    rcases hle with h | ⟨rfl, h⟩
    · exact Or.inl h
    · right
      refine ⟨rfl, ?_⟩
      have hq0 := hmem
      rw [mem_inv] at hq0
      have hij' := (rothe_iff w i j).mp hij
      rw [mem_inv] at hij'
      rcases lt_or_eq_of_le h with h' | h'
      · by_contra hgt
        push Not at hgt
        have hgt' : w (w.symm p) < w (w.symm j) := by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hgt
        have hinv : toLex (w.symm j, w.symm p) ∈ inversions w := by
          rw [mem_inv]; exact ⟨h', hgt'⟩
        have := hub hinv
        rw [lex_le] at this
        rcases this with h3 | ⟨h3, _⟩
        · exact absurd (lt_trans h3 hij'.1) (lt_irrefl _)
        · exact absurd h3 (ne_of_gt hij'.1)
      · have : j = p := by
          have := congrArg w h'
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact le_of_eq this
