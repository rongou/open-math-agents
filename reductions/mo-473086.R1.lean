import OMAStatements.S_mo_473086

/-!
Credit: @bigdegenenergy

For doubling at most two, the distinct squares already force the linear bound
`n ≤ 2 * A.card`. The only unproved branch is doubling strictly greater than two.
Taking the maximum of the two eventual cutoffs makes the bound uniform in `A`.
-/

namespace OMA.R_mo_473086_R1

open scoped Pointwise

/-- The small-doubling case, which includes finite arithmetic progressions. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℤ,
    (A + A).card ≤ 2 * A.card →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = (k : ℤ) ^ 2) →
    (n : ℝ) ^ (1 - ε) < A.card

/-- The open remainder: the same estimate is needed only at larger doubling. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℤ,
    2 * A.card < (A + A).card →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = (k : ℤ) ^ 2) →
    (n : ℝ) ^ (1 - ε) < A.card

private theorem card_sumset_ge {n : ℕ} {A : Finset ℤ}
    (cover : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = (k : ℤ) ^ 2) :
    n ≤ (A + A).card := by
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) ^ 2) := by
    intro i j hij
    change (i : ℤ) ^ 2 = (j : ℤ) ^ 2 at hij
    have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have heq : (i : ℤ) = j := by nlinarith
    exact_mod_cast heq
  have hsub : (Finset.Icc 1 n).image (fun k : ℕ => (k : ℤ) ^ 2) ⊆ A + A := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_add.mpr (cover k hk₁ hk₂)
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_image_of_injective _ hinj, Nat.card_Icc] using hcard

/-- The elementary branch: beyond `2 ^ (1 / ε)`, the linear bound suffices. -/
theorem small_doubling : H1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨N, ?_⟩
  intro n hn A hd cover
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcut : (2 : ℝ) ^ ε⁻¹ < (n : ℝ) := hN.trans_le hnR
  have hnpos : 0 < (n : ℝ) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans hcut
  have hpow : (2 : ℝ) < (n : ℝ) ^ ε := by
    have hh := Real.rpow_lt_rpow (by positivity : 0 ≤ (2 : ℝ) ^ ε⁻¹) hcut hε
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hε.ne',
      Real.rpow_one] at hh
  have hlin : (n : ℝ) ≤ 2 * (A.card : ℝ) := by
    exact_mod_cast (card_sumset_ge cover).trans hd
  have hprod : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = (n : ℝ) := by
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
  have hlt := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hnpos (1 - ε))
  rw [hprod] at hlt
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_473086.main := by
  intro hsmall hlarge ε hε
  obtain ⟨Ns, hs⟩ := hsmall ε hε
  obtain ⟨Nl, hl⟩ := hlarge ε hε
  refine ⟨max Ns Nl, ?_⟩
  intro n hn A cover
  by_cases hd : (A + A).card ≤ 2 * A.card
  · exact hs n ((le_max_left Ns Nl).trans hn) A hd cover
  · exact hl n ((le_max_right Ns Nl).trans hn) A (lt_of_not_ge hd) cover

end OMA.R_mo_473086_R1
