import OMAStatements.S_oeis_a279612

namespace OMA.R_oeis_a279612_R1

open OMA.S_oeis_a279612

def H1 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → 0 < a n

def H2 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → a n = 1 →
  n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)

def H3 : Prop := ∀ n : ℕ, a (16 * n) = a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a279612.main := by
  intro positive unique scale n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h16 : 16 ∣ n
    · obtain ⟨m, rfl⟩ := h16
      obtain ⟨pos, one⟩ := ih m (by omega) (by omega)
      rw [scale m]
      refine ⟨pos, fun h => ?_⟩
      obtain ⟨k, q, hq, rfl⟩ := one h
      exact ⟨k + 1, q, hq, by ring⟩
    · exact ⟨positive n h16, fun h => ⟨0, n, unique n h16 h, by simp⟩⟩

end OMA.R_oeis_a279612_R1
