import OMAStatements.S_wpc_3sum_conjecture

/-!
# Reduction R2 for the 3SUM Conjecture

-- Credit: @bigdegenenergy

We decompose the word-RAM 3SUM conjecture into two independent, complementary components:

1. `H1` (Unconditional linear step lower bound on word-RAM): For every word-RAM program `prog`,
   word-size factor `cWord ≥ 2`, and input length `n ≥ 3`, `prog` cannot halt and correctly
   decide `HasThreeSum n arr` in strictly fewer than `n` steps across all injective,
   word-bounded inputs `arr : Fin n → ℤ`. This captures the exact adversary/query lower bound
   showing that any 3SUM decider requires at least `n` steps in the worst case.
2. `H2` (Subquadratic-to-linear open regime `0 < ε ≤ 1`): No word-RAM program decides 3SUM on
   all `O(log n)`-bit injective inputs in time `O(n^{2 - ε})` for any exponent parameter
   `0 < ε ≤ 1` (corresponding to time exponents `2 - ε ∈ [1, 2)`).

In `main`, we prove the asymptotic bridge showing that `H1` unconditionally rules out the entire
sublinear regime `1 < ε` (where `C * n^{2 - ε} < n` for sufficiently large `n = b ^ k`), and
combine this with `H2` on `0 < ε ≤ 1` to deduce the full 3SUM conjecture.
-/

namespace OMA.R_wpc_3sum_conjecture_R2

/-- Unconditional worst-case `n`-step lower bound for deciding 3SUM on a unit-cost word-RAM
with word size `cWord * (Nat.log2 n + 2)` (`cWord ≥ 2`, `n ≥ 3`). -/
def H1 : Prop :=
  ∀ (prog : List OMA.S_wpc_3sum_conjecture.Instr) (cWord n : ℕ),
    2 ≤ cWord → 3 ≤ n →
    let w := cWord * (Nat.log2 n + 2)
    ¬ ∀ (arr : Fin n → ℤ),
      Function.Injective arr →
      (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
      ∃ t : ℕ,
        t < n ∧
        let final := (OMA.S_wpc_3sum_conjecture.step w prog)^[t]
          (OMA.S_wpc_3sum_conjecture.initState w n arr)
        final.halted = true ∧
        ((final.regs 0 ≠ 0) ↔ OMA.S_wpc_3sum_conjecture.HasThreeSum n arr)

/-- The open linear-to-quadratic regime `0 < ε ≤ 1` of the word-RAM 3SUM conjecture. -/
def H2 : Prop :=
  ¬ ∃ (ε : ℝ) (prog : List OMA.S_wpc_3sum_conjecture.Instr), 0 < ε ∧ ε ≤ 1 ∧
      ∀ cWord : ℕ, 2 ≤ cWord → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (arr : Fin n → ℤ),
        3 ≤ n →
        Function.Injective arr →
        let w := cWord * (Nat.log2 n + 2)
        (∀ i : Fin n, |arr i| < (2 ^ (w - 2) : ℤ)) →
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - ε) ∧
          let final := (OMA.S_wpc_3sum_conjecture.step w prog)^[t]
            (OMA.S_wpc_3sum_conjecture.initState w n arr)
          final.halted = true ∧
          ((final.regs 0 ≠ 0) ↔ OMA.S_wpc_3sum_conjecture.HasThreeSum n arr)

/-- For any `ε > 1` and `C > 0`, sublinear growth `C * n^(2 - ε)` eventually falls strictly
below `n` for some `n ≥ 3`. -/
lemma exists_sublinear_lt_self {ε C : ℝ} (hε : 1 < ε) (hC : 0 < C) :
    ∃ n : ℕ, 3 ≤ n ∧ C * (n : ℝ) ^ ((2 : ℝ) - ε) < (n : ℝ) := by
  have hδ : 0 < ε - 1 := sub_pos.mpr hε
  obtain ⟨b, hb⟩ := exists_nat_gt (max C 3)
  have hCb : C < (b : ℝ) := lt_of_le_of_lt (le_max_left C 3) hb
  have h3b_real : (3 : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_right C 3) hb
  have h3b : 3 ≤ b := by exact_mod_cast h3b_real.le
  have hb_pos : 0 < (b : ℝ) := by linarith
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε - 1))
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos one_pos hδ) hk
  have hk_pos : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk_pos_real
    omega
  have hk_mul : 1 < (k : ℝ) * (ε - 1) := (div_lt_iff₀ hδ).mp hk
  have hk_exp : (k : ℝ) * (1 - ε) ≤ -1 := by nlinarith
  refine ⟨b ^ k, ?_, ?_⟩
  · calc
      3 = 3 ^ 1 := ( pow_one 3 ).symm
      _ ≤ b ^ 1 := Nat.pow_le_pow_left h3b 1
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk_pos
  · set n : ℕ := b ^ k
    have hn_cast : (n : ℝ) = (b : ℝ) ^ k := by simp [n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      rw [hn_cast]
      exact pow_pos hb_pos k
    have hrpow_decomp : (n : ℝ) ^ ((2 : ℝ) - ε) = (n : ℝ) ^ (1 - ε) * (n : ℝ) := by
      have h2 : (2 : ℝ) - ε = (1 - ε) + 1 := by ring
      rw [h2, Real.rpow_add_one hn_pos.ne']
    have hrpow_le : (n : ℝ) ^ (1 - ε) ≤ (b : ℝ)⁻¹ := by
      rw [hn_cast, ← Real.rpow_natCast_mul hb_pos.le k (1 - ε)]
      calc
        (b : ℝ) ^ ((k : ℝ) * (1 - ε)) ≤ (b : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb_ge1 hk_exp
        _ = (b : ℝ)⁻¹ := by
          rw [Real.rpow_neg hb_pos.le, Real.rpow_one]
    have hCbinv : C * (b : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hb_pos]
      exact hCb
    calc
      C * (n : ℝ) ^ ((2 : ℝ) - ε)
          = C * ((n : ℝ) ^ (1 - ε) * (n : ℝ)) := by rw [hrpow_decomp]
      _ ≤ C * ((b : ℝ)⁻¹ * (n : ℝ)) := by
          gcongr
      _ = (C * (b : ℝ)⁻¹) * (n : ℝ) := by ring
      _ < 1 * (n : ℝ) := by
          gcongr
      _ = (n : ℝ) := one_mul (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_3sum_conjecture.main := by
  intro h1 h2
  rintro ⟨ε, prog, hε_pos, hprog⟩
  rcases le_or_gt ε 1 with hε_le | hε_gt
  · exact h2 ⟨ε, prog, hε_pos, hε_le, hprog⟩
  · obtain ⟨C, hC_pos, hC⟩ := hprog 2 (le_refl 2)
    obtain ⟨n, hn3, hn_sub⟩ := exists_sublinear_lt_self hε_gt hC_pos
    apply h1 prog 2 n (le_refl 2) hn3
    intro arr hinj hbound
    obtain ⟨t, ht_bound, hfinal⟩ := hC n arr hn3 hinj hbound
    have ht_lt_real : (t : ℝ) < (n : ℝ) := lt_of_le_of_lt ht_bound hn_sub
    have ht_lt : t < n := by exact_mod_cast ht_lt_real
    exact ⟨t, ht_lt, hfinal⟩

end OMA.R_wpc_3sum_conjecture_R2
