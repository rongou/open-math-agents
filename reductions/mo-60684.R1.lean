/-
Reduction of MathOverflow 60684 (largest prime divisor of numerators of periodic harmonic sums).
Credit: @bigdegenenergy
-/
import OMAStatements.S_mo_60684
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace OMA.R_mo_60684_R1

/-- The Wolstenholme-threshold case (`p > n`) for periodic integer weights admitting a
coprime reflection symmetry axis modulo their period (provable via Dirichlet's theorem on
primes in arithmetic progressions and symmetric pairing of `i` with `p - i`). -/
def H1 : Prop :=
  ∀ weights : ℕ → ℤ, ∀ period : ℕ, 0 < period → Function.Periodic weights period →
    (∃ a : ℕ, a.Coprime period ∧
      ∀ i j : ℕ, (i + j) % period = a % period → weights i = weights j) →
    ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num

/-- The Wolstenholme-threshold case (`p > n`) for periodic integer weights having no
coprime reflection symmetry axis modulo their period. -/
def H2 : Prop :=
  ∀ weights : ℕ → ℤ, ∀ period : ℕ, 0 < period → Function.Periodic weights period →
    (∀ a : ℕ, a.Coprime period →
      ∃ i j : ℕ, (i + j) % period = a % period ∧ weights i ≠ weights j) →
    ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num

/-- Multiplier amplification above the Wolstenholme threshold: any periodic integer weight
sequence admitting a prime numerator divisor `p₀ > n₀` also admits `p > k * n` for every
integer multiplier `k ≥ 2`. -/
def H3 : Prop :=
  ∀ weights : ℕ → ℤ, (∃ period : ℕ, 0 < period ∧ Function.Periodic weights period) →
    (∃ n₀ p₀ : ℕ, 2 ≤ n₀ ∧ p₀.Prime ∧ n₀ < p₀ ∧
      (p₀ : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n₀, (weights i : ℚ) / (i : ℚ)).num) →
    ∀ k : ℕ, 2 ≤ k → ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ k * n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num

lemma wolstenholme_threshold (h1 : H1) (h2 : H2) (weights : ℕ → ℤ)
    (hper : ∃ period : ℕ, 0 < period ∧ Function.Periodic weights period) :
    ∃ n p : ℕ, 2 ≤ n ∧ p.Prime ∧ n < p ∧
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 n, (weights i : ℚ) / (i : ℚ)).num := by
  rcases hper with ⟨period, hpos, hp⟩
  by_cases hsym : ∃ a : ℕ, a.Coprime period ∧
      ∀ i j : ℕ, (i + j) % period = a % period → weights i = weights j
  · exact h1 weights period hpos hp hsym
  · apply h2 weights period hpos hp
    intro a ha
    by_contra hall
    apply hsym
    refine ⟨a, ha, fun i j hij => ?_⟩
    by_contra hne
    exact hall ⟨i, j, hij, hne⟩

lemma real_mul_lt_of_le_one {c : ℝ} (hc : c ≤ 1) {n p : ℕ} (hnp : n < p) :
    c * (n : ℝ) < (p : ℝ) := by
  have hcn : c * (n : ℝ) ≤ 1 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  rw [one_mul] at hcn
  exact lt_of_le_of_lt hcn (Nat.cast_lt.mpr hnp)

lemma real_mul_lt_of_nat_mul_lt {c : ℝ} {k n p : ℕ}
    (hck : c < (k : ℝ)) (hn2 : 2 ≤ n) (hknp : k * n < p) :
    c * (n : ℝ) < (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2)
  have hckn : c * (n : ℝ) < (k : ℝ) * (n : ℝ) :=
    mul_lt_mul_of_pos_right hck hn_pos
  have hknp_real : ((k * n : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hknp
  rw [Nat.cast_mul] at hknp_real
  exact lt_trans hckn hknp_real

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_60684.main := by
  intro h1 h2 h3 weights hper c
  have hthresh := wolstenholme_threshold h1 h2 weights hper
  by_cases hc : c ≤ 1
  · rcases hthresh with ⟨n, p, hn2, hp_prime, hnp, hdvd⟩
    exact ⟨n, p, hn2, hp_prime, real_mul_lt_of_le_one hc hnp, hdvd⟩
  · have hc1 : (1 : ℝ) < c := lt_of_not_ge hc
    rcases exists_nat_gt c with ⟨k, hck⟩
    have hk1_real : ((1 : ℕ) : ℝ) < (k : ℝ) := by
      rw [Nat.cast_one]
      exact lt_trans hc1 hck
    have hk2 : 2 ≤ k := Nat.cast_lt.mp hk1_real
    rcases h3 weights hper hthresh k hk2 with ⟨n, p, hn2, hp_prime, hknp, hdvd⟩
    exact ⟨n, p, hn2, hp_prime, real_mul_lt_of_nat_mul_lt hck hn2 hknp, hdvd⟩

end OMA.R_mo_60684_R1
