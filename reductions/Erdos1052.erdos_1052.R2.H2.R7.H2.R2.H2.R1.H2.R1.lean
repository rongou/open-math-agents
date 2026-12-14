import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ m : ℕ, ∀ u d : ℕ, d ∣ 19^k * 181^h →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181) →
    (8 * (16^u)^2 + 4 * 16^u + 1) * (∏ p ∈ T, ordCompl[2] (p+1)) =
      d * ∏ p ∈ T, p →
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ 5/4 → T.card ≤ m

-- For bounded length, every sequence of gain products has a subsequence
-- approaching its limit from above: each ordered denominator stabilizes
-- or tends to infinity. The lower order terms force approach from below.
def H2 : Prop :=
  ∀ D m : ℕ, ∃ B : ℕ, ∀ n d s : ℕ, d ≤ D → ∀ T : Finset ℕ,
    T.card ≤ m → (∀ p ∈ T, 0 < p) →
    ((8 * ((2:ℚ)^n)^2 + 4 * 2^n + 1) * ∏ p ∈ T, (1 + 1 / (p : ℚ))) =
      d * 2^s → n ≤ B

def H3 : Prop :=
  ∀ (A d : ℕ) (T : Finset ℕ), (∀ p ∈ T, 0 < p) →
    A * (∏ p ∈ T, ordCompl[2] (p+1)) = d * ∏ p ∈ T, p →
    ∃ s : ℕ, (A : ℚ) * (∏ p ∈ T, (1 + 1 / (p : ℚ))) = d * 2^s

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H2 := by
  intro size gap restore k h hk hh
  obtain ⟨m, hm⟩ := size k h hk hh
  obtain ⟨B, hB⟩ := gap (19^k * 181^h) m
  refine ⟨B, ?_⟩
  intro u d hd T hp he hg
  have hpos : ∀ p ∈ T, 0 < p := fun p h => (hp p h).1.pos
  obtain ⟨s, hs⟩ := restore _ d T hpos he
  push_cast at hs
  have hpow : (2 : ℚ)^(4*u) = 16^u := by rw [pow_mul]; norm_num
  have hn := hB (4*u) d s (Nat.le_of_dvd (by positivity) hd) T
    (hm u d hd T hp he hg) hpos (by simpa only [hpow] using hs)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1
