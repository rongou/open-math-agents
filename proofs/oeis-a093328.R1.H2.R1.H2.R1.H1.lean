import OMAReductions.R_oeis_a093328_R1_H2_R1_H2_R1
import Mathlib

/-! Modulo the prime `q = 2p + 1 ≡ 23 (mod 24)`, `k^p ∈ {0, 1, -1}`, which would make `-6`, `-1`
or `-2` a square; none is. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H2_R1.H1 := by
  intro n k p hp hp5 _ _ h12 hq hk
  set q := 2 * p + 1 with hqdef
  haveI := Fact.mk hq
  have hq4 : q % 4 = 3 := by omega
  have hq3 : (q : ℤ) % 3 = 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hcast : (k : ZMod q) ^ p = 2 * (n : ZMod q) ^ 2 + 3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) hk
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by decide) h'
    omega
  have hn2 : ¬ IsSquare (-2 : ZMod q) := by
    intro h
    rcases (ZMod.exists_sq_eq_neg_two_iff hq2).1 h with h | h <;> omega
  by_cases hk0 : (k : ZMod q) = 0
  · rw [hk0, zero_pow (by omega)] at hcast
    have hsq : IsSquare ((-6 : ℤ) : ZMod q) :=
      ⟨2 * (n : ZMod q), by linear_combination 2 * hcast⟩
    have e1 : legendreSym q (-2) = -1 := (legendreSym.eq_neg_one_iff q).2 (by simpa using hn2)
    have e2 : legendreSym 3 (q : ℤ) = -1 := by
      rw [legendreSym.mod, show (q : ℤ) % ((3 : ℕ) : ℤ) = 2 from by push_cast; exact hq3]
      exact (legendreSym.eq_neg_one_iff 3).2 (by decide)
    have e3 := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (by decide) hq4
    have hL : legendreSym q (-6) = -1 := by
      have hm : legendreSym q (-6) = legendreSym q (-2) * legendreSym q ((3 : ℕ) : ℤ) := by
        rw [← legendreSym.mul]; norm_num
      rw [hm, e1, e3, e2]; norm_num
    exact ((legendreSym.eq_neg_one_iff q).1 hL) hsq
  · have hpow : ((k : ZMod q) ^ p) * ((k : ZMod q) ^ p) = 1 := by
      rw [← pow_add, show p + p = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hk0
    rcases mul_self_eq_one_iff.1 hpow with h | h
    · rw [h] at hcast
      have hz : (2 : ZMod q) * ((n : ZMod q) ^ 2 + 1) = 0 := by linear_combination -hcast
      have hsq : IsSquare (-1 : ZMod q) := ⟨(n : ZMod q), by
        linear_combination -((mul_eq_zero.1 hz).resolve_left h2ne)⟩
      exact (ZMod.exists_sq_eq_neg_one_iff).1 hsq hq4
    · rw [h] at hcast
      have hz : (2 : ZMod q) * ((n : ZMod q) ^ 2 + 2) = 0 := by linear_combination -hcast
      exact hn2 ⟨(n : ZMod q), by
        linear_combination -((mul_eq_zero.1 hz).resolve_left h2ne)⟩

