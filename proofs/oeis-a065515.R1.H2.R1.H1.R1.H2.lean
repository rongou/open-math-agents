-- oeis-a065515.R1.H2.R1.H1.R1.H2: every perfect power in [1, n] is a square or a nonsquare perfect power, and the squares in [1, n] are
-- the images k*k of 1..sqrt n, so A069623 n <= sqrt n + #nonsquare perfect powers (union bound).
import OMAReductions.R_oeis_a065515_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a065515

theorem OMA.solution : OMA.R_oeis_a065515_R1_H2_R1_H1_R1.H2 := by
  intro n
  set NS := {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m ∧ ¬ IsSquare m}
  set Sq := {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsSquare m}
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m} ⊆ Sq ∪ NS := by
    rintro m ⟨h1, h2, h3⟩
    by_cases hs : IsSquare m
    · exact Or.inl ⟨h1, h2, hs⟩
    · exact Or.inr ⟨h1, h2, h3, hs⟩
  have hfin : (Sq ∪ NS).Finite := by
    apply (Set.finite_Icc 1 n).subset
    rintro m (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hSq : Sq.ncard ≤ Nat.sqrt n := by
    have hs : Sq ⊆ ↑((Finset.Icc 1 (Nat.sqrt n)).image (fun k => k * k)) := by
      rintro m ⟨h1, h2, ⟨r, rfl⟩⟩
      simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
      refine ⟨r, ⟨?_, Nat.le_sqrt.mpr h2⟩, rfl⟩
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at h1
      · exact h
    calc Sq.ncard ≤ (↑((Finset.Icc 1 (Nat.sqrt n)).image (fun k => k * k)) : Set ℕ).ncard :=
          Set.ncard_le_ncard hs (Finset.finite_toSet _)
      _ = ((Finset.Icc 1 (Nat.sqrt n)).image (fun k => k * k)).card := Set.ncard_coe_finset _
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_image_le
      _ = Nat.sqrt n := by simp
  unfold A069623
  calc Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m} ≤ (Sq ∪ NS).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ Sq.ncard + NS.ncard := Set.ncard_union_le _ _
    _ ≤ Nat.sqrt n + NS.ncard := by omega
