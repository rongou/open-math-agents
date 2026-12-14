import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2

-- Source: reductions/OeisA38552.largestEven_lt_largestOdd_negFundDisc.R2.lean
/-! Compare the two nonfundamental residue classes with larger odd discriminants. -/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1

open NumberField OeisA38552 Polynomial

private theorem classNum_of_poly (d : ℤ) (f : ℚ[X]) (he : X ^ 2 - C (d : ℚ) = f)
    (hi : Irreducible f) :
    classNumberOfDiscriminant d = (letI := Fact.mk hi; classNumber (AdjoinRoot f)) := by
  subst f
  unfold classNumberOfDiscriminant
  split
  · rfl
  · contradiction

private theorem hasClassNumber_of_odd_fund {k n : ℕ} (ho : Odd k)
    (hd : IsFundamentalDiscr (-k : ℤ)) (hc : classNumberOfDiscriminant (-k : ℤ) = n) :
    Squarefree k ∧ HasClassNumber k n := by
  have hodd := Nat.odd_iff.mp ho
  have hs : Squarefree k := by
    rcases isFundamentalDiscr_iff.mp hd with ⟨z, hz, _⟩ | ⟨_, _, hz⟩
    · omega
    · simpa using Int.squarefree_natAbs.mpr hz
  have hpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : Irreducible (X ^ 2 + C (k : ℚ)) := by
    simpa using (X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (a := -(k : ℚ)) (fun a => by nlinarith [sq_nonneg a]))
  refine ⟨hs, hh, ?_⟩
  have pol : X ^ 2 - C (((-(k : ℤ)) : ℤ) : ℚ) = X ^ 2 + C (k : ℚ) := by
    push_cast
    rw [map_neg, sub_neg_eq_add]
  exact (classNum_of_poly _ _ pol hh).symm.trans hc

private theorem no_odd_competitor {n r k : ℕ}
    (hr : IsA038552 n r) (larger : r < k) (odd : Odd k)
    (fund : IsFundamentalDiscr (-(k : ℤ))) (same : classNumberOfDiscriminant (-(k : ℤ)) = n) :
    False := by
  have hk := hasClassNumber_of_odd_fund odd fund same
  exact (not_le_of_gt larger) (hr.2 hk larger.le)

private theorem four_not_dvd {r : ℕ} (hs : Squarefree r) : r % 4 ≠ 0 := by
  intro h
  have hd : 2 * 2 ∣ r := Nat.dvd_of_mod_eq_zero h
  have hunit : IsUnit (2 : ℕ) := hs 2 hd
  exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp hunit)

/-- An even maximal radicand has a larger odd fundamental competitor. -/
def H1 : Prop :=
  ∀ n r : ℕ, Even n → IsA038552 n r → r % 4 = 2 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

/-- A maximal radicand congruent to one has a larger odd fundamental competitor. -/
def H2 : Prop :=
  ∀ n r : ℕ, Even n → IsA038552 n r → r % 4 = 1 →
    ∃ k : ℕ, r < k ∧ Odd k ∧ IsFundamentalDiscr (-(k : ℤ)) ∧
      classNumberOfDiscriminant (-(k : ℤ)) = n

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2.H1 := by
  intro evenCase oneCase n r hn hr
  by_cases two : r % 4 = 2
  · obtain ⟨k, larger, odd, fund, same⟩ := evenCase n r hn hr two
    exact (no_odd_competitor hr larger odd fund same).elim
  by_cases one : r % 4 = 1
  · obtain ⟨k, larger, odd, fund, same⟩ := oneCase n r hn hr one
    exact (no_odd_competitor hr larger odd fund same).elim
  have hn0 := four_not_dvd hr.1.1
  omega

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H1_R1
