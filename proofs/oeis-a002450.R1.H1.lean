import OMAReductions.R_oeis_a002450_R1

/-! Step oeis-a002450.R1.H1. Let `t` be the first time the trajectory hits a power of two. Then
`t ≥ 1`, and the element `x` just before is not a power of two. It cannot be even (`x = 2^(e+1)`),
so it is odd with `3x + 1 = 2^e`. Since `x ≠ 1`, `e ≥ 4`, and `e` is even because
`2^e ≡ 1 (mod 3)`. So `x = (4^k - 1)/3` with `k ≥ 2`. -/

open OMA.S_oeis_a002450

theorem OMA.solution : OMA.R_oeis_a002450_R1.H1 := by
  intro n s _ j hs
  classical
  have b : ∃ t, ∃ e : ℕ, collatz^[t] n = 2 ^ e := ⟨s, hs⟩
  have a := Nat.find_spec b
  have o : Nat.find b ≤ s := Nat.find_min' b hs
  have d : Nat.find b ≠ 0 := by
    intro h0
    rw [h0] at a
    obtain ⟨e, q⟩ := a
    exact j ⟨e, by simpa using q⟩
  obtain ⟨m, k⟩ : ∃ m, Nat.find b = m + 1 := ⟨Nat.find b - 1, by omega⟩
  have c : ¬ ∃ e : ℕ, collatz^[m] n = 2 ^ e := Nat.find_min b (by omega)
  rw [k] at a o
  obtain ⟨e, q⟩ := a
  rw [Function.iterate_succ_apply'] at q
  set x := collatz^[m] n with hx
  unfold collatz at q
  split_ifs at q with p
  · exfalso
    exact c ⟨e + 1, by rw [pow_succ]; omega⟩
  · -- `x` is odd and `3x + 1 = 2^e`
    have f : x ≠ 1 := fun h => c ⟨0, by rw [h]; rfl⟩
    have g : 4 ≤ e := by
      by_contra i
      push Not at i
      interval_cases e <;> omega
    rcases Nat.even_or_odd e with ⟨k, l⟩ | ⟨k, l⟩
    · refine ⟨m, k, by omega, by omega, ?_⟩
      have : 4 ^ k = 2 ^ e := by rw [l, ← two_mul, pow_mul]; norm_num
      omega
    · exfalso
      have m : 2 ^ e % 3 = 2 := by
        rw [l, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega

