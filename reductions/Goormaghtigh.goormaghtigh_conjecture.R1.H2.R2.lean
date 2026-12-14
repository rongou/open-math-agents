import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

/-!
Reduction `Goormaghtigh.goormaghtigh_conjecture.R1.H2.R2` of the 3-digit vs even-digit
Goormaghtigh equation `repunit x 3 = repunit y n` (`3 ≤ n`, `Even n`).

Unconditionally proves:
1. `4 ≤ n` and `Even y`: `repunit x 3 = x^2 + x + 1` is always odd, whereas `repunit y n` is
   even whenever `Odd y` and `Even n`.
2. Complete elimination of `y = 2` for ALL even `n ≥ 4`: writing `n = 2k` (`k ≥ 2`),
   `x^2 + x + 1 = 2^(2k) - 1` yields `(2^(k+1) - (2x + 1)) * (2^(k+1) + (2x + 1)) = 7`,
   impossible since `2^(k+1) + (2x + 1) ≥ 13 > 7`. Hence `4 ≤ y`.
3. Strict base ordering `y < x` and divisibility `y ∣ x * (x + 1)`.

Splits the remaining even-base, even-exponent frontier (`4 ≤ y < x`, `Even y`, `4 ≤ n`, `Even n`)
into:
- `H1`: Quartic/elliptic case `n = 4` (`x^2 + x = y^3 + y^2 + y`).
- `H2`: Higher even exponents `6 ≤ n` (`Even n`).
-/

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H2.R2 of step Goormaghtigh.goormaghtigh_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2

private lemma repunit_three (x : ℕ) : Goormaghtigh.repunit x 3 = x ^ 2 + x + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  ring

private lemma repunit_four (y : ℕ) : Goormaghtigh.repunit y 4 = y ^ 3 + y ^ 2 + y + 1 := by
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

private lemma repunit_mod_two_of_odd {y n : ℕ} (hy : Odd y) :
    Goormaghtigh.repunit y n % 2 = n % 2 := by
  simp only [Goormaghtigh.repunit]
  rw [Finset.sum_nat_mod]
  have hcongr : ∑ i ∈ Finset.range n, y ^ i % 2 = ∑ _i ∈ Finset.range n, 1 := by
    apply Finset.sum_congr rfl
    intro i _
    have hpow : Odd (y ^ i) := hy.pow
    rcases hpow with ⟨t, ht⟩
    omega
  rw [hcongr]
  simp

private lemma elim_base_two_even {x n : ℕ} (hx : 2 ≤ x) (hn : 4 ≤ n) (heven : Even n)
    (heq : x ^ 2 + x + 1 = Goormaghtigh.repunit 2 n) : False := by
  rw [repunit_two] at heq
  rcases heven with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hpow : 2 ^ (k + k) = (2 ^ k) ^ 2 := by ring
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hsq : (2 * x + 1) ^ 2 + 7 = (2 * 2 ^ k) ^ 2 := by
    have h1 : 1 ≤ 2 ^ (k + k) := Nat.one_le_pow _ _ (by norm_num)
    have heq' : x ^ 2 + x + 2 = (2 ^ k) ^ 2 := by omega
    nlinarith
  have hlt : 2 * x + 1 < 2 * 2 ^ k := by nlinarith
  have hdiff : (2 * 2 ^ k - (2 * x + 1)) * (2 * 2 ^ k + (2 * x + 1)) = 7 := by
    have h1 : (2 * 2 ^ k - (2 * x + 1)) + (2 * x + 1) = 2 * 2 ^ k := by omega
    nlinarith
  have hge1 : 1 ≤ 2 * 2 ^ k - (2 * x + 1) := by omega
  have hge13 : 13 ≤ 2 * 2 ^ k + (2 * x + 1) := by omega
  nlinarith

/-- Quartic/elliptic case `n = 4`: `x^2 + x = y^3 + y^2 + y` with `4 ≤ y < x` and `Even y`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 4 ≤ y → Even y → y < x → x ^ 2 + x = y ^ 3 + y ^ 2 + y →
    x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

/-- Higher even-exponent case `6 ≤ n` (`Even n`), `4 ≤ y < x`, `Even y`, `y ∣ x * (x + 1)`. -/
def H2 : Prop :=
  ∀ x y n : ℕ, 4 ≤ y → Even y → y < x → 6 ≤ n → Even n → y ∣ x * (x + 1) →
    x ^ 2 + x + 1 = Goormaghtigh.repunit y n →
    x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H2 := by
  intro h1 h2 x y n hx hy _hxy hn heven heq
  have hn4 : 4 ≤ n := by
    rcases heven with ⟨k, rfl⟩
    omega
  rw [repunit_three] at heq ⊢
  have hy_even : Even y := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    have hmod := repunit_mod_two_of_odd (n := n) hnot
    have heven_n : n % 2 = 0 := Nat.even_iff.mp heven
    have hodd_l : (x ^ 2 + x + 1) % 2 = 1 := by
      have : x ^ 2 + x = x * (x + 1) := by ring
      have hev : Even (x * (x + 1)) := Nat.even_mul_succ_self x
      rcases hev with ⟨t, ht⟩
      omega
    omega
  have hy4 : 4 ≤ y := by
    by_contra hlt
    have hy2 : y = 2 := by
      rcases hy_even with ⟨k, rfl⟩
      omega
    subst hy2
    exact elim_base_two_even hx hn4 heven heq
  have hlt_rep : Goormaghtigh.repunit y 3 < Goormaghtigh.repunit y n :=
    repunit_strictMono_len (by omega) (by omega)
  rw [repunit_three] at hlt_rep
  have hyx : y < x := by nlinarith
  have hdvd : y ∣ x * (x + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [repunit_succ] at heq
    refine ⟨Goormaghtigh.repunit y m, ?_⟩
    nlinarith
  by_cases hn4' : n = 4
  · subst hn4'
    rw [repunit_four] at heq
    exact h1 x y hy4 hy_even hyx (by omega)
  · have hn6 : 6 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    exact h2 x y n hy4 hy_even hyx hn6 heven hdvd heq

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2
