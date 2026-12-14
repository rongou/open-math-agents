import OMAReductions.R_Erdos9_erdos_9_R1_H2_R1

/-!
Reduction of `Erdos9.erdos_9.R1.H2.R1.H1`: separates the elementary square-root divisor
bound for composite numbers below `2 * 4^t` (`H1`) from the positive-density composite-residual
statement (`H2`).
-/

namespace OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1

/-- Classical elementary divisor bound: every composite integer `2 ≤ r < 2 * 4^t` has a
divisor `d` with `2 ≤ d ≤ 2 * 2^t`. -/
def H1 : Prop :=
  ∀ t r : ℕ, 2 ≤ r → r < 2 * 4 ^ t → ¬ r.Prime →
    ∃ d : Fin (2 * 2 ^ t + 1), 2 ≤ (d : ℕ) ∧ (d : ℕ) ∣ r

/-- Positive-density witness of odd integers below `2 * 4^t` whose residuals after subtracting
two powers of two are never prime. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ T : ℕ, ∃ t ≥ T,
    4 ^ t ≤ c * ((Finset.range (4 ^ t)).filter fun m =>
      ∀ k l : Fin (2 * t + 1), k ≤ l → 2 ^ (k : ℕ) + 2 ^ (l : ℕ) + 1 < 2 * m + 1 →
        ¬ (2 * m + 1 - 2 ^ (k : ℕ) - 2 ^ (l : ℕ)).Prime).card

theorem main : H1 → H2 → OMA.R_Erdos9_erdos_9_R1_H2_R1.H1 := by
  rintro hdiv ⟨c, hc, hcomp⟩
  refine ⟨c, hc, fun T => ?_⟩
  obtain ⟨t, ht, hcard⟩ := hcomp T
  refine ⟨t, ht, hcard.trans (Nat.mul_le_mul_left c (Finset.card_le_card ?_))⟩
  intro m hm
  obtain ⟨hm_range, hnp⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hm_range, fun k l hkl hlt => ?_⟩
  have hm_lt : m < 4 ^ t := Finset.mem_range.mp hm_range
  have hr_ge : 2 ≤ 2 * m + 1 - 2 ^ (k : ℕ) - 2 ^ (l : ℕ) := by omega
  have hr_lt : 2 * m + 1 - 2 ^ (k : ℕ) - 2 ^ (l : ℕ) < 2 * 4 ^ t :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  exact hdiv t _ hr_ge hr_lt (hnp k l hkl hlt)

end OMA.R_Erdos9_erdos_9_R1_H2_R1_H1_R1
