import OMAReductions.R_mse_4553718_R1_H1_R1

-- Step mse-4553718.R1.H1.R1.H2: the order is a colour return time

open OMA.S_mse_4553718
open OMA.R_mse_4553718_R1_H1_R1

theorem OMA.solution : OMA.R_mse_4553718_R1_H1_R1.H2 := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * n - 1 := ⟨_, rfl⟩
  rw [← hm]
  have : NeZero m := ⟨by omega⟩
  have hodd : Nat.Coprime 2 m := by
    rw [Nat.coprime_two_left]
    exact ⟨n - 1, by omega⟩
  intro i hi
  have hk : (2 : ZMod m) ^ orderOf (2 : ZMod m) = 1 := pow_orderOf_eq_one _
  have hk' : 2 ^ orderOf (2 : ZMod m) % m = 1 % m := by
    have h2 : ((2 ^ orderOf (2 : ZMod m) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      push_cast
      exact hk
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  have hiter : (outShuffle n)^[orderOf (2 : ZMod m)] i = i := by
    rcases Nat.lt_or_ge i m with h | h
    · rw [Shuffle.iterate_eq n m hn hm i h, Nat.mul_mod, hk', ← Nat.mul_mod, one_mul,
        Nat.mod_eq_of_lt h]
    · have hi' : i = m := by omega
      rw [hi']
      exact Function.iterate_fixed (Shuffle.shuffle_last n m hn hm) _
  rw [hiter]
