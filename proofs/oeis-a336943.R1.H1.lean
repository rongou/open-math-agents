import OMAReductions.R_oeis_a336943_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

theorem OMA.solution : OMA.R_oeis_a336943_R1.H1 := by
  intro n p hp hdvd
  have hodd : Odd (44745755 ^ 4 + 2 ^ (4 * n + 2)) := by
    have h1 : Odd (44745755 ^ 4) := by decide
    have h2 : Even (2 ^ (4 * n + 2)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    exact h1.add_even h2
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨m, hm⟩ := hodd
    omega
  have : Fact p.Prime := ⟨hp⟩
  let a : ℕ := 44745755 ^ 2
  let b : ℕ := 2 ^ (2 * n + 1)
  have hsum : a ^ 2 + b ^ 2 = 44745755 ^ 4 + 2 ^ (4 * n + 2) := by
    dsimp only [a, b]
    rw [← pow_mul, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]
  rw [← hsum] at hdvd
  have hz : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hdvd
    push_cast at h0
    exact h0
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
    have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow h2dvd
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hp_dvd2).resolve_left hp.ne_one)
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hb0)]
    linear_combination -hz
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega
