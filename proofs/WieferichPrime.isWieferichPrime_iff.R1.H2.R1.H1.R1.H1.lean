import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1

-- Credit: @alan008
-- The estimate works for any d ≥ 2, regardless of parity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a246914.R1.H2.R2.lean#L229-L236 (via LTS Wiki)
private theorem wieferich_geom_lt {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1),q^j) < 2*q^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ _ (a+1),pow_succ q a]
    have h := Nat.mul_le_mul_left (q^a) hq
    omega

theorem OMA.solution : OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1.H1 := by
  intro d hd _
  obtain ⟨q, hq, e, hde⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  rw [Nat.mul_comm] at hde
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, zero_mul] at hde
    omega
  have hed : e < d := by
    rw [hde]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt he
  have hb : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e from he)
  refine ⟨e, q, he, hed, hq, hde, ?_, ?_⟩
  · rw [hde, pow_mul, Nat.mul_comm (2 ^ e - 1)]
    simp_rw [pow_mul (2 : ℕ) e]
    exact (geom_sum_mul_of_one_le (by omega : 1 ≤ 2 ^ e) q).symm
  · have h := wieferich_geom_lt hb (q - 1)
    rw [Nat.sub_add_cancel hq.pos] at h
    rw [pow_succ, Nat.mul_comm _ 2]
    simp_rw [pow_mul (2 : ℕ) e]
    exact h
