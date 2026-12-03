import OMAReductions.R_oeis_a179479_R1

/-!
# A179479: consecutive prime triplets with reduced gap denominator two

The lower prime triplet consists of p, p+2 and p+6. Beyond 3 it cannot
contain any further prime in its two gaps. Its reduced gap ratio is therefore
1/2. The infinitude of this prime triplet remains an open conjecture.
The complementary denominator-one step is a published consequence of
Banks, Freiberg and Turnage-Butterbaugh, Corollary 2 (2015),
https://arxiv.org/abs/1311.7003.

Source: https://oeis.org/A179479
Credit: @YouXiangyu
-/

namespace OMA.R_oeis_a179479_R1_H1_R1

open OMA.S_oeis_a179479

/-- The lower prime-triplet conjecture. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

/-- In a lower prime triplet beyond 3, the first and last elements are
exactly the neighbors of the middle prime, using the sequence's indexing. -/
def H2 : Prop :=
  ∀ p : ℕ, 3 < p → p.Prime → (p + 2).Prime → (p + 6).Prime →
    prevP (p + 2) = p ∧ nextP (p + 2) = p + 6

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1.H1 := by
  intro htrip hneighbor N
  obtain ⟨p, hpN, hp, hp2, hp6⟩ := htrip (N + 3)
  obtain ⟨hprev, hnext⟩ := hneighbor p (by omega) hp hp2 hp6
  refine ⟨p+2, by omega, hp2, by omega, ?_⟩
  rw [hprev, hnext]
  push_cast
  have ha : (p : ℚ) + 2 - p = 2 := by ring
  have hb : (p : ℚ) + 6 - (p + 2) = 4 := by ring
  rw [ha, hb]
  change ((2 : ℚ) / 4).den = 2
  rw [show (2 : ℚ) / 4 = ((1 : ℤ) : ℚ) / (2 : ℤ) by norm_num]
  exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 1) (by decide : (0 : ℤ) < 2) (by decide))

end OMA.R_oeis_a179479_R1_H1_R1
