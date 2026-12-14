import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

/-!
Reduction `Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2` of the 3-digit vs odd-digit
Goormaghtigh equation `repunit x 3 = repunit y n` (`3 ≤ n`, `Odd n`).

Unconditionally proves:
1. `repunit x 3 = x^2 + x + 1`, eliminating `n = 3` (strict monotonicity forces `x = y`),
   hence `5 ≤ n`.
2. Strict base ordering `y < x` (from `5 ≤ n` and `y^2 + y + 1 < repunit y n = x^2 + x + 1`).
3. Divisibility `y ∣ x * (x + 1)` (from `x^2 + x = repunit y n - 1 = y * repunit y (n - 1)`).
4. Explicit verification of the two Goormaghtigh solutions `(y, n) = (2, 5)` (`31`) and
   `(y, n) = (2, 13)` (`8191`).

Splits into:
- `H1`: Ramanujan-Nagell case `y = 2` (`x^2 + x + 1 = 2^n - 1`, `5 ≤ n` odd, `n ≠ 5`, `n ≠ 13`).
- `H2`: General odd-exponent case `3 ≤ y < x`, `5 ≤ n` odd, `y ∣ x * (x + 1)`.
-/

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2 of step Goormaghtigh.goormaghtigh_conjecture.R1.H1
-- Credit: @danwahl

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2

private lemma repunit_three (x : ℕ) : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  ring

private lemma repunit_succ (y k : ℕ) :
    Goormaghtigh.repunit y (k + 1) = 1 + y * Goormaghtigh.repunit y k := by
  simp only [Goormaghtigh.repunit, Finset.sum_range_succ', pow_zero, pow_succ',
    ← Finset.mul_sum, add_comm]

private lemma repunit_strictMono_len {y m n : ℕ} (hy : 1 ≤ y) (hmn : m < n) :
    Goormaghtigh.repunit y m < Goormaghtigh.repunit y n := by
  have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono (le_of_lt hmn)
  have hsplit := Finset.sum_sdiff (f := fun i => y ^ i) hsub
  have hm_mem : m ∈ Finset.range n \ Finset.range m := by simp [hmn]
  have hpos : 0 < ∑ i ∈ Finset.range n \ Finset.range m, y ^ i :=
    lt_of_lt_of_le (pow_pos (by omega) m)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm_mem)
  simp only [Goormaghtigh.repunit]
  omega

private lemma repunit_two (n : ℕ) : Goormaghtigh.repunit 2 n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [Goormaghtigh.repunit]
  | succ n ih =>
    rw [Goormaghtigh.repunit, Finset.sum_range_succ]
    change Goormaghtigh.repunit 2 n + 2 ^ n = 2 ^ (n + 1) - 1
    rw [ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Ramanujan-Nagell case `y = 2`: `x^2 + x + 1 = 2^n - 1` with `5 ≤ n` odd, `n ≠ 5`, `n ≠ 13`. -/
def H1 : Prop :=
  ∀ x n : ℕ, 3 ≤ x → 5 ≤ n → Odd n → n ≠ 5 → n ≠ 13 →
    x ^ 2 + x + 1 = 2 ^ n - 1 → False

/-- General odd-exponent case: `3 ≤ y < x`, `5 ≤ n` odd, `y ∣ x * (x + 1)`, and
`x^2 + x + 1 = repunit y n`. -/
def H2 : Prop :=
  ∀ x y n : ℕ, 3 ≤ y → y < x → 5 ≤ n → Odd n → y ∣ x * (x + 1) →
    x ^ 2 + x + 1 = Goormaghtigh.repunit y n →
    x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H1 := by
  intro h1 h2 x y n hx hy hxy hn hodd heq
  have hn5 : 5 ≤ n := by
    by_contra hlt
    have hn3 : n = 3 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    subst hn3
    rw [repunit_three, repunit_three] at heq
    have : x = y := by nlinarith
    exact hxy this
  have hlt_rep : Goormaghtigh.repunit y 3 < Goormaghtigh.repunit y n :=
    repunit_strictMono_len (by omega) (by omega)
  rw [repunit_three] at heq hlt_rep ⊢
  have hyx : y < x := by nlinarith
  have hdvd : y ∣ x * (x + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [repunit_succ] at heq
    refine ⟨Goormaghtigh.repunit y m, ?_⟩
    nlinarith
  by_cases hy2 : y = 2
  · subst hy2
    rw [repunit_two] at heq
    by_cases hn5' : n = 5
    · subst hn5'; left; omega
    · by_cases hn13' : n = 13
      · subst hn13'; right; omega
      · exact False.elim (h1 x n (by omega) hn5 hodd hn5' hn13' heq)
  · exact h2 x y n (by omega) hyx hn5 hodd hdvd heq

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2
