import OMAReductions.R_oeis_a288424_R1

/-! A large upward displacement or a small value that is still missing forces
a large partial sum of A288384.
Credit: @ssseeesss83 -/

namespace OMA.R_oeis_a288424_R1_H2_R1

open OMA.S_oeis_a288424

def H1 : Prop := ∀ n : ℕ, (lead n : ℤ) - n ≤ a n ∧
  ∀ m : ℕ, (∀ i ≤ n, lead i ≠ m) → (n : ℤ) + 1 - m ≤ a n

def H2 : Prop := ∀ C : ℕ, ∃ n : ℕ, n + C < lead n ∨
  ∃ m : ℕ, m + C ≤ n ∧ ∀ i ≤ n, lead i ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a288424_R1.H2 := by
  intro hb hd M
  obtain ⟨n, hj | ⟨m, hcut, hm⟩⟩ := hd M.toNat
  · refine ⟨n, ?_⟩
    have h := (hb n).1
    omega
  · refine ⟨n, ?_⟩
    have h := (hb n).2 m hm
    omega

end OMA.R_oeis_a288424_R1_H2_R1
