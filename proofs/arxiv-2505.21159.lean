import OMAStatements.S_arxiv_2505_21159
import Mathlib

open OMA.S_arxiv_2505_21159

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21159.main := by
  intro N l s hs
  constructor
  · constructor
    · rintro ⟨h1, h2⟩ k1 k2 hk
      have a1 := h1 hk
      have a2 := h2 hk
      simp only [supp, spar]
      rw [abs_lt]
      constructor <;> linarith
    · intro H
      have key : ∀ k1 k2 : Fin l, k1 < k2 → (s k1).1 < (s k2).1 ∧ (s k1).2 < (s k2).2 := by
        intro k1 k2 hk
        have := H k1 k2 hk
        simp only [supp, spar] at this
        rw [abs_lt] at this
        obtain ⟨c1, c2⟩ := this
        constructor <;> linarith
      exact ⟨fun a b hab => (key a b hab).1, fun a b hab => (key a b hab).2⟩
  · intro hL hl hcov k hk
    have hk' : k < l := Nat.lt_of_succ_lt hk
    have hp := hs ⟨k, hk'⟩
    have hq := hs ⟨k+1, hk⟩
    have h0 := hs ⟨0, hl⟩
    have hlast := hs ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩
    have A : (s ⟨k+1, hk⟩).1 ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 :=
      hL.1.monotone (Fin.mk_le_mk.2 (by omega))
    have B : (s ⟨0, hl⟩).2 ≤ (s ⟨k, hk'⟩).2 :=
      hL.2.monotone (Fin.mk_le_mk.2 (by omega))
    have C : (s ⟨k+1, hk⟩).2 ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 :=
      hL.2.monotone (Fin.mk_le_mk.2 (by omega))
    have D : (s ⟨0, hl⟩).1 ≤ (s ⟨k, hk'⟩).1 :=
      hL.1.monotone (Fin.mk_le_mk.2 (by omega))
    have E1 : (s ⟨k, hk'⟩).1 < (s ⟨k+1, hk⟩).1 := hL.1 (Fin.mk_lt_mk.2 (by omega))
    have E2 : (s ⟨k, hk'⟩).2 < (s ⟨k+1, hk⟩).2 := hL.2 (Fin.mk_lt_mk.2 (by omega))
    obtain ⟨⟨⟨x, hx1, hx2⟩, _, _⟩, ⟨t, ht, hpt⟩, _⟩ := hcov
    have hx1' : (s ⟨0, hl⟩).1 ≤ x ∧ x ≤ (s ⟨0, hl⟩).2 := hx1
    have hx2' : (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).1 ≤ x ∧ x ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 := hx2
    have m1 : (s ⟨0, hl⟩).1 ∈ pts t := by
      rw [hpt]; exact Or.inl ⟨le_rfl, h0.2.2.1⟩
    have m2 : (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 ∈ pts t := by
      rw [hpt]; exact Or.inr ⟨hlast.2.2.1, le_rfl⟩
    have m1' : t.1 ≤ (s ⟨0, hl⟩).1 ∧ (s ⟨0, hl⟩).1 ≤ t.2 := m1
    have m2' : t.1 ≤ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 ∧ (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩).2 ≤ t.2 := m2
    have ht4 := ht.2.2.2
    push_cast at ht4
    have hqp : (s ⟨k+1, hk⟩).1 ≤ (s ⟨k, hk'⟩).2 := by linarith [hx1'.2, hx2'.1]
    have hp1 := hp.2.2.1
    have hq1 := hq.2.2.1
    refine ⟨⟨?_, ?_, ?_⟩, ⟨((s ⟨k, hk'⟩).1, (s ⟨k+1, hk⟩).2), ?_, ?_⟩, ?_⟩
    · exact ⟨(s ⟨k+1, hk⟩).1, ⟨by linarith, hqp⟩, ⟨le_rfl, hq1⟩⟩
    · intro h
      have hm : (s ⟨k+1, hk⟩).2 ∈ pts (s ⟨k, hk'⟩) ∪ pts (s ⟨k+1, hk⟩) := Or.inr ⟨hq1, le_rfl⟩
      rw [← h] at hm
      have : (s ⟨k+1, hk⟩).2 ≤ (s ⟨k, hk'⟩).2 := hm.2
      linarith
    · intro h
      have hm : (s ⟨k, hk'⟩).1 ∈ pts (s ⟨k, hk'⟩) ∪ pts (s ⟨k+1, hk⟩) := Or.inl ⟨le_rfl, hp1⟩
      rw [← h] at hm
      have : (s ⟨k+1, hk⟩).1 ≤ (s ⟨k, hk'⟩).1 := hm.1
      linarith
    · refine ⟨hp.1, hq.2.1, ?_, ?_⟩
      · show (s ⟨k, hk'⟩).1 ≤ (s ⟨k+1, hk⟩).2
        linarith
      · show (s ⟨k+1, hk⟩).2 - (s ⟨k, hk'⟩).1 ≤ ((N + 1 : ℕ) : ℚ)
        push_cast
        linarith
    · ext y
      simp only [pts, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y ≤ (s ⟨k, hk'⟩).2
        · exact Or.inl ⟨h1, hy⟩
        · right
          exact ⟨by linarith, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · constructor <;> linarith
        · constructor <;> linarith
    · simp only [spar]
      linarith
