-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1
/-! Reduce the fraction by its gcd and use explicit sums at the two endpoints. -/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1.H1 := by
  intro h p q hq
  by_cases hlow : p ≤ q
  · refine ⟨4, Or.inl ?_⟩
    have hs : ∑ n ∈ Finset.range 5, φ n * 2 ^ (4 - n) = 18 := by decide
    rw [show 4 + 1 = 5 by decide, hs]
    omega
  by_cases hhigh : 3 * q ≤ 2 * p
  · refine ⟨5, Or.inr ?_⟩
    have hs : ∑ n ∈ Finset.range 6, φ n * 2 ^ (5 - n) = 40 := by decide
    rw [show 5 + 1 = 6 by decide, hs]
    omega
  let d := p.gcd q
  let u := p / d
  let v := q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right p hq
  have hp : d * u = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hv : d * v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have huv : v < u := by
    apply lt_of_mul_lt_mul_left (a := d) _ (Nat.zero_le d)
    omega
  have hratio : 2 * u < 3 * v := by
    apply lt_of_mul_lt_mul_left (a := d) _ (Nat.zero_le d)
    calc
      d * (2 * u) = 2 * p := by rw [mul_left_comm, hp]
      _ < 3 * q := by omega
      _ = d * (3 * v) := by rw [mul_left_comm d, hv]
  obtain ⟨M, hM | hM⟩ := h u v (by omega) (Nat.coprime_div_gcd_div_gcd hd) huv hratio
  · exact ⟨M, Or.inl (by simpa only [← mul_assoc, hp, hv] using Nat.mul_le_mul_left d hM)⟩
  · exact ⟨M, Or.inr (by simpa only [Nat.mul_add, ← mul_assoc, hp, hv] using
      Nat.mul_lt_mul_of_pos_left hM hd)⟩
