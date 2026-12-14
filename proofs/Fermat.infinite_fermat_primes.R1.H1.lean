import OMAReductions.R_Fermat_infinite_fermat_primes_R1

/-!
Step `Fermat.infinite_fermat_primes.R1.H1`: a Pepin witness forces the Fermat number to be prime.

Let `p = F_n = 2 ^ (2 ^ n) + 1` and suppose `a ^ ((p - 1) / 2) = -1 (mod p)`. Then
`a ^ (p - 1) = 1`, and `a ^ ((p - 1) / 2) ≠ 1` because `p ≥ 3`. Since `p - 1 = 2 ^ (2 ^ n)` has
the single prime factor `2`, Mathlib's `lucas_primality` applies: `a` has order `p - 1` in
`(ZMod p)^*`, so the unit group of `ZMod p` has at least `p - 1` elements, which forces `p` to be
prime.

Credit: @op200
-/

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_primes_R1.H1 := by
  intro n h
  obtain ⟨a, ha⟩ := h
  set p := Nat.fermatNumber n with hp
  have hpdef : p = 2 ^ (2 ^ n) + 1 := rfl
  have hpge : 3 ≤ p := by
    have h0 : Nat.fermatNumber 0 ≤ Nat.fermatNumber n :=
      Nat.fermatNumber_strictMono.monotone (Nat.zero_le n)
    simpa [← hp] using h0
  have hk1 : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) n)
  have hp1 : p - 1 = 2 ^ (2 ^ n) := by
    rw [hpdef]
    simp
  have h2 : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1]
    rw [pow_add, pow_one, mul_comm]
  have hk_eq : (p - 1) / 2 = 2 ^ (2 ^ n - 1) := by
    have h : p - 1 = 2 * 2 ^ (2 ^ n - 1) := by rw [hp1, h2]
    omega
  have hpz : ((p : ZMod p)) = 0 := ZMod.natCast_self p
  have hA : (a : ZMod p) ^ (2 ^ (2 ^ n - 1)) = ((p : ZMod p) - 1) := by
    have h' := (ZMod.natCast_eq_natCast_iff (a ^ (2 ^ (2 ^ n - 1))) (p - 1) p).mpr ha
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p)] at h'
    exact h'
  have hne : ((p : ZMod p) - 1) ≠ 1 := by
    intro hcontra
    have h2z : (2 : ZMod p) = 0 := by
      have h3 : ((p : ZMod p) - 1) + 1 = 1 + 1 := by rw [hcontra]
      rw [sub_add_cancel, hpz] at h3
      have h4 : (2 : ZMod p) = 1 + 1 := by norm_num
      rw [h4, h3]
    have hpdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdvd
    omega
  have hA1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have h2k : p - 1 = 2 ^ (2 ^ n - 1) + 2 ^ (2 ^ n - 1) := by
      rw [hp1, h2]
      ring
    rw [h2k, pow_add, hA, hpz]
    ring
  have hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
    intro q hq hqd
    have hq2 : q = 2 := by
      rw [hp1] at hqd
      have hq_dvd : q ∣ 2 := hq.dvd_of_dvd_pow hqd
      have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq_dvd
      have hqge : 2 ≤ q := hq.two_le
      omega
    subst hq2
    rw [hk_eq, hA]
    exact hne
  exact lucas_primality p (a : ZMod p) hA1 hd
