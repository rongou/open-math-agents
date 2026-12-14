import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H1.R1
-- Credit: @EN1AK

/-!
The conditional proof of CrowdMath, with exponent three-halves in the abc
estimate. For a powerful `c = 2^n + 1`, the square of its radical is at most
`c`. Squaring the abc bound and cancelling gives `c ≤ 64 * C²`, contradicting
`n < 2^n < c` for all sufficiently large `n`.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1

open Finset Filter Nat

/-- The square of the radical divides each positive powerful number. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c.Powerful → (∏ p ∈ c.primeFactors, p) ^ 2 ∣ c

/-- The fixed-exponent abc estimate for `(1, 2^n, 2^n + 1)`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let c := 2 ^ n + 1
    c ^ 2 ≤ C * (2 * ∏ p ∈ c.primeFactors, p) ^ 3

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1.H1 := by
  intro radicalSquare abc
  obtain ⟨C, hABC⟩ := abc
  refine ⟨0, ?_⟩
  filter_upwards [eventually_gt_atTop (64 * C ^ 2)] with n hn
  intro _ _ _ _ _ _ hpower
  exfalso
  let c := 2 ^ n + 1
  let r := ∏ p ∈ c.primeFactors, p
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : r ^ 2 ≤ c := Nat.le_of_dvd hc (radicalSquare c hc hpower)
  have hABCn : c ^ 2 ≤ C * (2 * r) ^ 3 := hABC n
  have hbound : c * c ^ 3 ≤ (64 * C ^ 2) * c ^ 3 := by
    calc
      c * c ^ 3 = (c ^ 2) ^ 2 := by ring
      _ ≤ (C * (2 * r) ^ 3) ^ 2 := Nat.pow_le_pow_left hABCn 2
      _ = (64 * C ^ 2) * (r ^ 2) ^ 3 := by ring
      _ ≤ (64 * C ^ 2) * c ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)
  have hcancel : c ≤ 64 * C ^ 2 :=
    Nat.le_of_mul_le_mul_right hbound (Nat.pow_pos hc)
  have hnc : n < c := by
    have hnp : n < 2 ^ n := Nat.lt_two_pow_self
    dsimp [c]
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_of_lt hnp
  exact (not_lt_of_ge hn.le) (hnc.trans_le hcancel)

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1
