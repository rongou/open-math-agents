import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1

open Erdos142

-- Split a doubled interval into two translates of the original interval.
def H1 : Prop :=
  ∀ k N : ℕ, r k (2 * N) ≤ 2 * r k N

-- The extremal estimate is needed only at doubly exponential interval lengths.
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

-- Group indices from 2^m through 2^(m+1)-1 and bound by the left density.
def H3 : Prop :=
  ∀ d : ℕ → ℝ, (∀ j, 0 ≤ d j) → Antitone d →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) * d (2 ^ m)) →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * d j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3.H1 := by
  intro hDouble hSparse hGroup k hk hp
  let d (j : ℕ) : ℝ := (r k (2 ^ (j + 1)) : ℝ) / 2 ^ j
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro j
    have h := hDouble k (2 ^ (j + 1))
    have h' : (r k (2 ^ (j + 1 + 1)) : ℝ) ≤ 2 * (r k (2 ^ (j + 1)) : ℝ) := by
      exact_mod_cast (by simpa only [pow_succ, Nat.mul_comm] using h :
        r k (2 ^ (j + 1 + 1)) ≤ 2 * r k (2 ^ (j + 1)))
    dsimp only [d]
    rw [show (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ]]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  simpa only [d, mul_div_assoc] using
    hGroup d (fun j ↦ by dsimp [d]; positivity) hd (hSparse k hk hp)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1
