import OMAReductions.R_Erdos288_erdos_288_R2
import Mathlib

-- Reduction Erdos288.erdos_288.R2.H2.R1 of step Erdos288.erdos_288.R2.H2
-- Short-block lemmas adapted from reductions/Erdos288.erdos_288.R4.lean (sum_range_inv_le, H_eq_sum_range, singleton_top_bounded; Credit: @MBimrose). Singleton classification: cf. D. Canter, dcanter64/erdos-288 (MIT).
--
-- ## Why this is an exact split and not a weakening
--
-- The target bounds `b` for every tuple with `d - c < b - a`.  Split by the shape of the
-- second block:
--
--   * `c = d`  (a single term `1/c`): the second block's sum is `1/c`, so the pair
--     `(a,b,c)` alone carries the equation.  The short-first-block case `b < 2*a` of this
--     branch is proved outright below (`B = 9`), and what remains is `H1`.
--   * `c < d`: `H2`.
--
-- Each hypothesis is an instance of the target (`d := c` respectively `c < d`), so the target
-- implies both, and `main` shows both together with the proved short-block case give the
-- target.  Hence the pair is equivalent to the target: nothing is dropped and nothing is
-- strengthened.  `H1` is the `|I_2| = 1` case of Erdos 288 in the long-first-block regime
-- (the case erdosproblems.com/288 records as still open); `H2` is the two-block residual.

namespace OMA.R_Erdos288_erdos_288_R2_H2_R1

open Finset

/-! ## The short-first-block singleton estimate (`b < 2*a`, `c = d`), `B = 9` -/

/-- Termwise convexity estimate.  For `i ≤ a` and `a ≥ 1`,
`1/(a+i) ≤ 1/a - i/(2a²)` (after clearing denominators: `i·(a-i) ≥ 0`). -/
lemma inv_add_le (a i : ℕ) (ha : 1 ≤ a) (hi : i ≤ a) :
    (((a + i : ℕ)) : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ - (i : ℚ) / (2 * (a : ℚ) ^ 2) := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hpos : (0 : ℚ) < (((a + i : ℕ)) : ℚ) := by
    exact_mod_cast (by omega : 0 < a + i)
  have hiq : (i : ℚ) ≤ (a : ℚ) := by exact_mod_cast hi
  rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ hpos]
  have hkey : (1 / (a : ℚ) - (i : ℚ) / (2 * (a : ℚ) ^ 2)) * (((a + i : ℕ)) : ℚ)
      = 1 + (i : ℚ) * ((a : ℚ) - (i : ℚ)) / (2 * (a : ℚ) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [hkey]
  have hnonneg : (0 : ℚ) ≤ (i : ℚ) * ((a : ℚ) - (i : ℚ)) / (2 * (a : ℚ) ^ 2) := by
    apply div_nonneg
    · nlinarith
    · positivity
  linarith

/-- Summed convexity estimate: for `m ≤ a + 1` and `a ≥ 1`,
`∑_{i<m} 1/(a+i) ≤ m/a - m(m-1)/(4a²)`. -/
lemma sum_range_inv_le (a m : ℕ) (ha : 1 ≤ a) (hm : m ≤ a + 1) :
    ∑ i ∈ Finset.range m, (((a + i : ℕ)) : ℚ)⁻¹
      ≤ (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk1 : k ≤ a + 1 := by omega
    have hterm := inv_add_le a k ha (by omega : k ≤ a)
    have hid : ((((k + 1 : ℕ)) : ℚ)) / (a : ℚ)
          - ((((k + 1 : ℕ)) : ℚ)) * (((((k + 1 : ℕ)) : ℚ)) - 1) / (4 * (a : ℚ) ^ 2)
        = ((k : ℚ) / (a : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / (4 * (a : ℚ) ^ 2))
          + ((a : ℚ)⁻¹ - (k : ℚ) / (2 * (a : ℚ) ^ 2)) := by
      push_cast
      field_simp
      ring
    rw [Finset.sum_range_succ, hid]
    linarith [ih hk1, hterm]

/-- `∑_{x ∈ [a,b]} 1/x = ∑_{i < b+1-a} 1/(a+i)`. -/
lemma Icc_inv_eq_range_sum (a b : ℕ) :
    (∑ x ∈ Finset.Icc a b, (((x : ℕ)) : ℚ)⁻¹)
      = ∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹ := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]

/-- If `a ≥ 6`, `m ≤ a` and `a < c` then `m/a - m(m-1)/(4a²) + 1/c < 1`
(equivalently `(2a-m)² > m + 4a`, which holds since `a ≥ 6` and `m ≤ a`). -/
lemma bound_plus_inv_lt_one (a m c : ℕ) (ha : 6 ≤ a) (hm : m ≤ a) (hc : a < c) :
    (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
      + ((c : ℕ) : ℚ)⁻¹ < 1 := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hmq : (m : ℚ) ≤ (a : ℚ) := by exact_mod_cast hm
  have hcq : (a : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hcinv : ((c : ℕ) : ℚ)⁻¹ < (a : ℚ)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt haq hcq
  have hcore : (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
      + (a : ℚ)⁻¹ < 1 := by
    have hden : (0 : ℚ) < 4 * (a : ℚ) ^ 2 := by positivity
    have hcomb : (m : ℚ) / (a : ℚ) - (m : ℚ) * ((m : ℚ) - 1) / (4 * (a : ℚ) ^ 2)
        + (a : ℚ)⁻¹
        = (4 * (a : ℚ) * (m : ℚ) - (m : ℚ) * ((m : ℚ) - 1) + 4 * (a : ℚ))
          / (4 * (a : ℚ) ^ 2) := by
      rw [inv_eq_one_div]
      field_simp
    rw [hcomb, div_lt_one hden]
    have h0a : (0 : ℚ) ≤ (a : ℚ) := le_of_lt haq
    have h2am : (a : ℚ) ≤ 2 * (a : ℚ) - (m : ℚ) := by linarith
    have hsq : (a : ℚ) ^ 2 ≤ (2 * (a : ℚ) - (m : ℚ)) ^ 2 := by
      have h := mul_self_le_mul_self h0a h2am
      simpa [pow_two] using h
    have ha6' : (6 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hm5 : (m : ℚ) + 4 * (a : ℚ) ≤ 5 * (a : ℚ) := by linarith
    have hquad : (0 : ℚ) < (a : ℚ) ^ 2 - (m : ℚ) - 4 * (a : ℚ) := by nlinarith
    nlinarith [hsq, hquad]
  linarith

/-- **The short-block singleton case.**  If `1 ≤ a`, `a ≤ b < 2a`, `b < c` and
`∑_{[a,b]} 1/x + 1/c = n` for a natural `n`, then `b ≤ 9`. -/
theorem singleton_small_le_nine : ∀ a b c n : ℕ, 1 ≤ a → a ≤ b → b < 2 * a → b < c →
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) → b ≤ 9 := by
  intro a b c n ha hab hb2a hbc hsum
  by_contra hcon
  have hb10 : 10 ≤ b := by omega
  have ha6 : 6 ≤ a := by omega
  have hm_le : b + 1 - a ≤ a := by omega
  rw [Icc_inv_eq_range_sum a b] at hsum
  have hbnd := sum_range_inv_le a (b + 1 - a) ha (by omega)
  have hupper := bound_plus_inv_lt_one a (b + 1 - a) c ha6 hm_le (by omega)
  have hlt1 : (∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ < 1 := by
    linarith
  have hcpos : (0 : ℚ) < ((c : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < c)
  have hcInv : (0 : ℚ) < ((c : ℕ) : ℚ)⁻¹ := inv_pos.mpr hcpos
  have hsum_pos : (0 : ℚ) < ∑ i ∈ Finset.range (b + 1 - a), (((a + i : ℕ)) : ℚ)⁻¹ := by
    apply Finset.sum_pos
    · intro i _
      have : (0 : ℚ) < (((a + i : ℕ)) : ℚ) := by
        exact_mod_cast (by omega : 0 < a + i)
      positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hpos0 : (0 : ℚ) < ((n : ℕ) : ℚ) := by linarith
  have hnlt : ((n : ℕ) : ℚ) < 1 := by linarith
  have h1 : n < 1 := by exact_mod_cast hnlt
  have h2 : 0 < n := by exact_mod_cast hpos0
  omega

/-! ## The residual, in the target's own currency -/

/-- **Residual 1** (the open `|I_2| = 1` case, long first block): a single term `1/c` on top of
a first block with `2*a ≤ b` can be an integer only for bounded `b`. -/
def H1 : Prop := ∃ B : ℕ, ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →
  (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) → b ≤ B

/-- **Residual 2** (both blocks non-degenerate): the two-block case with `d - c < b - a`. -/
def H2 : Prop := ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → c < d →
  d - c < b - a → (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹)
      + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = ((n : ℕ) : ℚ) → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R2.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨B1 + B2 + 9, ?_⟩
  intro a b c d n ha hab hbc hcd hlt hsum
  rcases eq_or_lt_of_le hcd with hce | hclt
  · -- the second block is the single term `1/c`
    subst hce
    have hcc : (∑ x ∈ Finset.Icc c c, ((x : ℕ) : ℚ)⁻¹) = ((c : ℕ) : ℚ)⁻¹ := by simp
    have hsumS : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹
        = ((n : ℕ) : ℚ) := by
      rw [← hcc]
      exact hsum
    have hab_lt : a < b := by
      rw [Nat.sub_self] at hlt
      omega
    rcases lt_or_ge b (2 * a) with hsmall | hbig
    · have hb9 := singleton_small_le_nine a b c n ha hab hsmall hbc hsumS
      omega
    · have := h1 a b c n ha hab_lt hbig hbc hsumS
      omega
  · have := h2 a b c d n ha hab hbc hclt hlt hsum
    omega

end OMA.R_Erdos288_erdos_288_R2_H2_R1
