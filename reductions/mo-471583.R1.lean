import OMAStatements.S_mo_471583

namespace OMA.R_mo_471583_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_471583 (IsABCTriple ProductBound radical)

/-- Balanced triples: at any fixed positive proportion `α`, a product estimate
on this class gives a uniform bound for `c` on the same class, at the same `ε`. -/
def H1 : Prop :=
  ∀ α ε : ℝ, 0 < α → 0 < ε →
    (∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, IsABCTriple a b c →
      α * (c : ℝ) ≤ (a : ℝ) → α * (c : ℝ) ≤ (b : ℝ) →
      ((a * b * c : ℕ) : ℝ) < K * (radical (a * b * c) : ℝ) ^ (3 * (1 + ε))) →
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, IsABCTriple a b c →
      α * (c : ℝ) ≤ (a : ℝ) → α * (c : ℝ) ≤ (b : ℝ) →
      (c : ℝ) < C * (radical (a * b * c) : ℝ) ^ (1 + ε)

/-- Open remainder: under the global product conjecture, obtain a uniform
bound for `c` when the first summand is strictly smaller than `c / 3`. -/
def H2 : Prop :=
  ProductBound → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, IsABCTriple a b c → 3 * a < c →
      (c : ℝ) < C * (radical (a * b * c) : ℝ) ^ (1 + ε)

/-- The balanced-case constant is the cube root of `K / α²`, since
`α² c³ ≤ abc`. No estimate about prime factors is needed here. -/
lemma balanced_case : H1 := by
  intro α ε hα _ hprod
  obtain ⟨K, hK, hKbound⟩ := hprod
  have hαsq : 0 < α ^ (2 : ℕ) := pow_pos hα _
  let q := K / α ^ (2 : ℕ)
  have hq : 0 < q := div_pos hK hαsq
  let D := q ^ (1 / 3 : ℝ)
  have hD : 0 < D := Real.rpow_pos_of_pos hq _
  have hDcube : D ^ (3 : ℕ) = q := by
    calc
      D ^ (3 : ℕ) = q ^ ((1 / 3 : ℝ) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast hq.le _ _).symm
      _ = q := by norm_num
  refine ⟨D, hD, ?_⟩
  intro a b c habc ha hb
  let r := (radical (a * b * c) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
  have hlow : α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) ≤ ((a * b * c : ℕ) : ℝ) := by
    simp only [Nat.cast_mul]
    calc
      α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) = (α * c) * (α * c) * c := by ring
      _ ≤ (a : ℝ) * (b : ℝ) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul ha hb (mul_nonneg hα.le hc) (Nat.cast_nonneg _)) hc
  have hexp : r ^ (3 * (1 + ε)) = (r ^ (1 + ε)) ^ (3 : ℕ) := by
    rw [mul_comm (3 : ℝ) (1 + ε)]
    simpa using Real.rpow_mul_natCast hr (1 + ε) 3
  have hu : ((a * b * c : ℕ) : ℝ) < K * r ^ (3 * (1 + ε)) := hKbound a b c habc ha hb
  change (c : ℝ) < D * r ^ (1 + ε)
  apply lt_of_pow_lt_pow_left₀ 3 (mul_nonneg hD.le (Real.rpow_nonneg hr _))
  apply (mul_lt_mul_iff_right₀ hαsq).mp
  calc
    α ^ (2 : ℕ) * (c : ℝ) ^ (3 : ℕ) < K * r ^ (3 * (1 + ε)) := hlow.trans_lt hu
    _ = α ^ (2 : ℕ) * (D * r ^ (1 + ε)) ^ (3 : ℕ) := by
      rw [hexp, mul_pow, hDcube, ← mul_assoc]
      congr 1
      exact (mul_div_cancel₀ K hαsq.ne').symm

/-- At `α = 1/3`, every triple outside the balanced class is in the open
remainder, possibly after swapping the summands. Take the larger constant. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_471583.main := by
  intro hbal hrem hprod ε hε
  obtain ⟨K, hK, hKb⟩ := hprod ε hε
  obtain ⟨B, hB, hBb⟩ := hbal (1 / 3) ε (by norm_num) hε
    ⟨K, hK, fun a b c habc _ _ => hKb a b c habc⟩
  obtain ⟨U, _, hUb⟩ := hrem hprod ε hε
  refine ⟨max B U, hB.trans_le (le_max_left _ _), ?_⟩
  intro a b c habc
  have hr : 0 ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases ha : 3 * a < c
  · exact (hUb a b c habc ha).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
  by_cases hb : 3 * b < c
  · obtain ⟨ha0, hb0, hc0, hadd, hab, hac, hbc⟩ := habc
    have hswap : IsABCTriple b a c := ⟨hb0, ha0, hc0, (add_comm b a).trans hadd,
      hab.symm, hbc, hac⟩
    have hu := hUb b a c hswap hb
    rw [mul_comm b a] at hu
    exact hu.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
  · have ha' : (c : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (le_of_not_gt ha)
    have hb' : (c : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast (le_of_not_gt hb)
    have h := hBb a b c habc (by linarith only [ha']) (by linarith only [hb'])
    exact h.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

end OMA.R_mo_471583_R1
