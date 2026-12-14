-- oeis-a214123.R1: k = 1 gives n + (n-1) = 2n-1, so a(n) = 1 whenever 2n-1 is prime; twin primes p, p+2 give a(n) = a(n+1) = 1 at n = (p+1)/2.
import OMAReductions.R_oeis_a214123_R1
import Mathlib

open OMA.S_oeis_a214123

namespace OMA.P_a214123

theorem a_eq_one (n : ℕ) (hp : (2 * n - 1).Prime) : a n = 1 := by
  have h1 : n + 1 * (n - 1) = 2 * n - 1 := by
    rcases n with _ | n
    · norm_num at hp
    · omega
  unfold a
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨by norm_num, by rw [h1]; exact hp⟩
  · apply le_csInf
    · exact ⟨1, by norm_num, by rw [h1]; exact hp⟩
    · intro k hk; exact hk.1

theorem odd_half (p : ℕ) (hp : p.Prime) (h2 : 2 < p) : 2 * ((p + 1) / 2) - 1 = p := by
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · rcases h with ⟨m, rfl⟩; omega

end OMA.P_a214123

theorem OMA.solution : OMA.R_oeis_a214123_R1.H3 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨p, ⟨hp, hp2⟩, hpN⟩ := h.exists_gt (2 * N + 3)
  have e1 := OMA.P_a214123.odd_half p hp (by omega)
  have hn : (p + 1) / 2 ∈ {n : ℕ | 2 ≤ n ∧ a n = 1 ∧ a (n + 1) = 1} := by
    refine ⟨by omega, OMA.P_a214123.a_eq_one _ (by rw [e1]; exact hp),
      OMA.P_a214123.a_eq_one _ ?_⟩
    rw [show 2 * ((p + 1) / 2 + 1) - 1 = p + 2 by omega]; exact hp2
  have := hN hn
  omega
