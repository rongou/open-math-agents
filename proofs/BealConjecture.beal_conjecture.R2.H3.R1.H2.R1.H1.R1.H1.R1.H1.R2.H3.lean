import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

open Int in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro x y z hxy heq hs hz h3
  have hm : (x + y) * (x ^ 2 - x * y + y ^ 2) = z ^ 5 := by linear_combination heq
  obtain ⟨a, b, hab⟩ := hxy; obtain ⟨c, d, hcd⟩ := prime_three.coprime_iff_not_dvd.2 h3
  have hc : IsCoprime (x + y) (x ^ 2 - x * y + y ^ 2) :=
    ⟨d + c * (3 * (a ^ 2 * x + b ^ 2 * y) - (a - b) ^ 2 * (x + y)), c * (a - b) ^ 2,
      by linear_combination hcd + 3 * c * (a * x + b * y + 1) * hab⟩
  have o : Odd 5 := by decide
  obtain ⟨u, hu⟩ := eq_pow_of_mul_eq_pow_odd_left hc o hm
  obtain ⟨v, hv⟩ := eq_pow_of_mul_eq_pow_odd_right hc o hm
  have huz : u * v = z := o.strictMono_pow.injective (by rw [mul_pow, ← hu, ← hv, hm])
  have hu0 : 0 < u := o.strictMono_pow.lt_iff_lt.1 (by simpa [← hu] using hs)
  have hv0 : 0 < v := pos_of_mul_pos_right (huz.symm ▸ hz) hu0.le
  lift u to ℕ using hu0.le; lift v to ℕ using hv0.le
  exact ⟨u, v, x - y, by omega, by omega, hu,
    by linear_combination -4 * hv + ((u : ℤ) ^ 5 + x + y) * hu, huz.symm⟩
