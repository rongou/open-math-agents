import OMAStatements.S_oeis_a072105

-- Credit: @thesky1231
/-!
For a positive even time 2k, a term divisible by four undergoes two successive
even updates. Sample the running sum at those times. The first step bounds
the distance between samples. The second asks for the asymptotic of the
running sum just there. Positivity and the bounded gap recover every index.
-/

namespace OMA.R_oeis_a072105_R2

open OMA.S_oeis_a072105 Filter Finset

/-- At least one of every eight consecutive positive even times is a sample. -/
def H1 : Prop := ∀ x : ℤ, ∀ k : ℕ, 1 ≤ k →
  ∃ j ≤ 7, cSeq x (2 * (k + j)) % 4 = 0

/-- The centered cumulative sum is sublinear at the sampled even times. -/
def H2 : Prop :=
  ∃ C : ℝ, 4 < C ∧ C < 5 ∧ ∀ x : ℕ, (x = 3 ∨ x = 5 ∨ x > 6) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ t ≥ M, Even t → cSeq (x : ℤ) t % 4 = 0 →
      |(∑ i ∈ Icc 1 t, (cSeq (x : ℤ) i : ℝ) / (i : ℝ)) - C * t| ≤ ε * t

private theorem orbit_lower (x : ℕ) (hx : 3 ≤ x) (n : ℕ) :
    3 ≤ cSeq (x : ℤ) (n + 1) ∧ (n : ℤ) + 2 ≤ cSeq (x : ℤ) (n + 1) := by
  induction n with
  | zero => simp [cSeq]; omega
  | succ n ih =>
    change 3 ≤ (if Even (cSeq (x : ℤ) (n + 1)) then _ else _) ∧ _
    simp only [cSeq, Nat.cast_add, Nat.cast_one, Int.even_iff]
    split_ifs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072105.main := by
  intro hits hasMean
  obtain ⟨C, lo, hi, sampled⟩ := hasMean
  refine ⟨C, lo, hi, ?_⟩
  intro x hx
  let S (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (cSeq (x : ℤ) i : ℝ) / (i : ℝ)
  have monoS : Monotone S := by
    intro a b hab
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab)
    intro i hi _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
      have := (mem_Icc.mp hi).1
      omega)
    have pos := (orbit_lower x (by omega) j).1
    exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ cSeq (x : ℤ) (j + 1) by omega))
      (by positivity)
  have nearby (n : ℕ) : ∃ t, n ≤ t ∧ t ≤ n + 16 ∧ Even t ∧ cSeq (x : ℤ) t % 4 = 0 := by
    obtain ⟨j, hj, hr⟩ := hits (x : ℤ) (n / 2 + 1) (by omega)
    exact ⟨2 * (n / 2 + 1 + j), by omega, by omega, ⟨n / 2 + 1 + j, by omega⟩, hr⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨M, atSample⟩ := sampled x hx (ε / 4) (by positivity)
  obtain ⟨K, hk⟩ := exists_nat_gt (320 / ε)
  refine ⟨max (M + 16) (K + 16), ?_⟩
  intro n hn
  have nM : M + 16 ≤ n := (le_max_left _ _).trans hn
  have nK : K + 16 ≤ n := (le_max_right _ _).trans hn
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have margin : 320 < (n : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast (show K ≤ n by omega)))
  obtain ⟨l, ll, lu, le, lc⟩ := nearby (n - 16)
  obtain ⟨r, rl, ru, re, rc⟩ := nearby n
  have leftBound := (abs_le.mp (atSample l (by omega) le lc)).1
  have rightBound := (abs_le.mp (atSample r (by omega) re rc)).2
  change -(ε / 4 * l) ≤ S l - C * l at leftBound
  change S r - C * r ≤ ε / 4 * r at rightBound
  have sl := monoS (show l ≤ n by omega)
  have sr := monoS rl
  have leftTime : (n : ℝ) - 16 ≤ l := by
    have : n ≤ l + 16 := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
  have rightTime : (r : ℝ) ≤ n + 16 := by exact_mod_cast ru
  have ln : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
  have rn : (r : ℝ) ≤ 2 * n := by exact_mod_cast (show r ≤ 2 * n by omega)
  have c0 : 0 ≤ C := by linarith
  have e0 : 0 ≤ ε := he.le
  rw [Real.dist_eq, abs_lt]
  change -ε < 1 / (n : ℝ) * S n - C ∧ 1 / (n : ℝ) * S n - C < ε
  rw [one_div_mul_eq_div]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ npos).mpr
    nlinarith [mul_le_mul_of_nonneg_left leftTime c0, mul_le_mul_of_nonneg_left ln e0]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ npos).mpr
    nlinarith [mul_le_mul_of_nonneg_left rightTime c0, mul_le_mul_of_nonneg_left rn e0]

end OMA.R_oeis_a072105_R2
