import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1

-- Reduction Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R1.H2.R1 of step Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R1.H2
-- Credit: @Killerbee437
-- Source: W. R. Alford, A. Granville and C. Pomerance, There are infinitely many Carmichael
-- numbers, Ann. of Math. 139 (1994), 703-722, Theorem 2.1. No new result is claimed.

/-!
# Primes `d k + 1` with `k` coprime to `L`: the analytic input and the sieve, separated

The parent step asks for many primes `d k + 1` with `1 ≤ k ≤ X` and `k` coprime to `L`,
summed over the divisors `d ∈ D`. It combines two ingredients of different depth.

* `H1` (deep, AGP Theorem 2.1 in per-modulus form): apart from the multiples of a bounded set
  of exceptional moduli, every `d ≤ X ^ (1 / 3)` has at least
  `c * (d / φ(d)) * X / log (X + 2)` values `k ∈ [1, X]` with `d k + 1` prime. AGP prove
  `π(d x; d, 1) ≥ π(d x) / (2 φ(d))`, which gives this bound.
* `H2` (sieve; Brun–Titchmarsh and a two-dimensional Selberg upper-bound sieve): if the primes
  of `L` have a small reciprocal sum, then few `k ∈ [1, X]` share a factor with `L` and make
  `d k + 1` prime, measured on the same scale `(d / φ(d)) * X / log (X + 2)`.

`main` subtracts the bound of `H2` (with `η = c / 2`) from the bound of `H1` for each `d`,
uses `φ(d) ≤ d`, and sums over `D`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R1

open Finset

/-- AGP Theorem 2.1, per-modulus form: a lower bound for the primes `d k + 1`, `k ≤ X`,
for every `d ≤ X ^ (1 / 3)` that is not a multiple of a bounded set of exceptional moduli. -/
def H1 : Prop :=
  ∃ (c : ℝ) (X₀ K : ℕ), 0 < c ∧
    ∃ E : ℕ → Finset ℕ, (∀ X, (E X).card ≤ K ∧ ∀ b ∈ E X, 1 < b) ∧
      ∀ (X d : ℕ), X₀ ≤ X → 0 < d → d ^ 3 ≤ X → (∀ b ∈ E X, ¬ b ∣ d) →
        c * ((d : ℝ) / (d.totient : ℝ)) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun k => (d * k + 1).Prime)).card : ℝ)

/-- Sieve bound: the `k ≤ X` sharing a prime factor with `L` and making `d k + 1` prime are
a small proportion `η` of the expected count, once the primes of `L` have reciprocal sum
at most `ε`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (ε : ℝ) (X₀ : ℕ), 0 < ε ∧
    ∀ (X L d : ℕ), X₀ ≤ X → 1 ≤ L → 0 < d → d ^ 3 ≤ X →
      (∑ q ∈ L.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ε →
        (((Finset.Icc 1 X).filter (fun k => ¬ Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) ≤
          η * ((d : ℝ) / (d.totient : ℝ)) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)

/-- The primes `d k + 1` split into those with `k` coprime to `L` and the others. -/
lemma card_split (X L d : ℕ) :
    ((Finset.Icc 1 X).filter (fun k => (d * k + 1).Prime)).card =
      ((Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card +
        ((Finset.Icc 1 X).filter (fun k => ¬ Nat.Coprime k L ∧ (d * k + 1).Prime)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 X).filter
      (fun k => (d * k + 1).Prime)) (fun k => Nat.Coprime k L),
    Finset.filter_filter, Finset.filter_filter]
  congr 2 <;> ext k <;> simp [and_comm]

/-- `φ(d) ≤ d`, so the factor `d / φ(d)` is at least one. -/
lemma one_le_ratio {d : ℕ} (hd : 0 < d) : 1 ≤ (d : ℝ) / (d.totient : ℝ) := by
  have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [le_div_iff₀ ht, one_mul]
  exact_mod_cast Nat.totient_le d

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1.H2 := by
  rintro ⟨c, X₁, K, hc, E, hE, h1⟩ h2
  obtain ⟨ε, X₂, hε, hsieve⟩ := h2 (c / 2) (by positivity)
  refine ⟨c / 2, ε, max (max X₁ X₂) 2, K, by positivity, hε, le_max_right _ _, E, hE, ?_⟩
  intro X L D hX hL hsum hD
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hlog : 0 < Real.log ((X + 2 : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
  have hXlog : 0 ≤ (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hlog.le
  have key : ∀ d ∈ D, c / 2 * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) := by
    intro d hd
    obtain ⟨hd0, -, -, hd3, hdE⟩ := hD d hd
    have lower := h1 X d hX₁ hd0 hd3 hdE
    have upper := hsieve X L d hX₂ hL hd0 hd3 hsum
    have split : (((Finset.Icc 1 X).filter (fun k => (d * k + 1).Prime)).card : ℝ) =
        (((Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) +
          (((Finset.Icc 1 X).filter (fun k => ¬ Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) := by
      exact_mod_cast card_split X L d
    have ratio := one_le_ratio hd0
    have scaled : c / 2 * (X / Real.log ((X + 2 : ℕ) : ℝ)) ≤
        c / 2 * ((d : ℝ) / (d.totient : ℝ)) * (X / Real.log ((X + 2 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left ratio (by positivity : (0 : ℝ) ≤ c / 2)
      nlinarith
    have e1 : c / 2 * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) =
        c / 2 * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) := by ring
    have e2 : c * ((d : ℝ) / (d.totient : ℝ)) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) =
        2 * (c / 2 * ((d : ℝ) / (d.totient : ℝ)) * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ))) := by
      ring
    have e3 : c / 2 * ((d : ℝ) / (d.totient : ℝ)) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) =
        c / 2 * ((d : ℝ) / (d.totient : ℝ)) * ((X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)) := by ring
    rw [e2] at lower
    rw [e3] at upper
    rw [e1]
    linarith
  calc c / 2 * (D.card : ℝ) * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ)
      = ∑ _d ∈ D, c / 2 * (X : ℝ) / Real.log ((X + 2 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ d ∈ D,
          (((Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) :=
        Finset.sum_le_sum key

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R1
