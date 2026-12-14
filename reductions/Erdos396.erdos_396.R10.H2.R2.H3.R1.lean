import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

/-! A progression criterion for simultaneous carries along a falling factorial. -/

namespace OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1

-- Fixing sufficiently many trailing digits handles every small prime at once.
def H1 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, ∀ n : ℕ, k < n →
    (2 * k + 2).factorial ^ t ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ 2 * k + 2 →
      (n.descFactorial (k + 1)).factorization p ≤
        ((Finset.Icc 1 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

-- On this progression seek upper-digit carries for each large prime of each shift.
def H2 : Prop :=
  ∀ k t : ℕ, ∃ n : ℕ, (2 * k + 2) ^ 2 ≤ n ∧
    (2 * k + 2).factorial ^ t ∣ n + 1 ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 2 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

-- A prime larger than the interval length can occur in at most one term.
def H3 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → k < p →
    (n.descFactorial (k + 1)).factorization p ≠ 0 →
      ∃ i ≤ k, p ∣ n - i ∧
        (n.descFactorial (k + 1)).factorization p = (n - i).factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R10_H2_R2.H3 := by
  intro small large unique k
  obtain ⟨t, ht⟩ := small k
  obtain ⟨n, hn, hprog, hlarge⟩ := large k t
  have hkn : k < n := by nlinarith
  refine ⟨n, hkn, ?_, ?_⟩
  · intro i hi p hp hd
    by_cases hs : p ≤ 2 * k + 2
    · have := Nat.pow_le_pow_left hs 2
      omega
    have hc := hlarge i hi p hp (by omega) hd
    have hv := (hp.factorization_pos_of_dvd (by omega : n - i ≠ 0) hd)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hv.trans_le hc)
    obtain ⟨hj, hcarry⟩ := Finset.mem_filter.mp hj
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hpow := Nat.pow_le_pow_right hp.pos hj2
    have hmod := Nat.mod_le n (p ^ j)
    omega
  · intro p hp _
    by_cases hs : p ≤ 2 * k + 2
    · exact ht n hkn hprog p hp hs
    by_cases hz : (n.descFactorial (k + 1)).factorization p = 0
    · exact hz.trans_le (Nat.zero_le _)
    obtain ⟨i, hi, hd, he⟩ := unique k n p hkn hp (by omega) hz
    rw [he]
    apply (hlarge i hi p hp (by omega) hd).trans
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hij, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hu⟩, hc⟩

end OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1
