import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2
import Mathlib

-- Credit: @mattdax

/-
# Bounding the excess on a restricted set of prime pairs

Mark a prime t in p+2 = mt and use the weight log t. The complementary
multiplier m is prime or semiprime, with all factors above the seventh
root. Let B(m) be the log-weighted count of t and mt−2 both prime,
scaled by log x. The baseline x/m pays for small B. The sum on the
rows with m B(m) ≥ 5.282 x is negligible by an upper sieve.

H1, H2 and H3 separate the multiplier mass, factorization argument and
upper sieve. H4 is open. It only asks for the total positive excess above
x/m on the intermediate rows, without a bound on any individual pair
of linear forms.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1
open Finset Filter ArithmeticFunction
open scoped Classical

/-- A reciprocal sum over ordinary primes and semiprimes. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2)
    (∑ m ∈ M, 1/(m:ℝ)) ≤ 2.77

/-- Pay for a composite shift by marking all possible prime factors. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
    let E := P.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2)
    let B := fun m : ℕ =>
      (∑ t ∈ (Ioc (x/m) (2*x/m)).filter Nat.Prime with (m*t-2).Prime, Real.log t)*Real.log x
    E.card*Real.log x^2 ≤ ∑ m ∈ M, B m

/-- Negligible contribution from the largest counts. -/
def H3 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2)
    let B := fun m : ℕ =>
      (∑ t ∈ (Ioc (x/m) (2*x/m)).filter Nat.Prime with (m*t-2).Prime, Real.log t)*Real.log x
    (∑ m ∈ M with 5.282*x ≤ B m*(m:ℝ), B m) ≤ 0.001*x

/-- The remaining estimate involves only an intermediate band. -/
def H4 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2)
    let B := fun m : ℕ =>
      (∑ t ∈ (Ioc (x/m) (2*x/m)).filter Nat.Prime with (m*t-2).Prime, Real.log t)*Real.log x
    (∑ m ∈ M with x < B m*(m:ℝ) ∧ B m*(m:ℝ) < 5.282*x, (B m - (x:ℝ)/m)) ≤ 1.019*x

lemma split_bound {M : Finset ℕ} (B : ℕ → ℝ) (x : ℕ) (hp : ∀ m ∈ M, 0 < m) :
    (∑ m ∈ M, B m) ≤
      (∑ m ∈ M, 1/(m:ℝ))*x + (∑ m ∈ M with 5.282*x ≤ B m*(m:ℝ), B m) +
      (∑ m ∈ M with x < B m*(m:ℝ) ∧ B m*(m:ℝ) < 5.282*x, (B m - (x:ℝ)/m)) := by
  rw [sum_mul,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (hp m hm)
  rw [one_div,inv_mul_eq_div]
  rcases le_or_gt (5.282*x:ℝ) (B m*m) with h|h
  · rw [if_pos h,if_neg (fun h' => h.not_gt h'.2),add_zero]
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg h.not_ge,add_zero]
  by_cases hh : x < B m*(m:ℝ)
  · rw [if_pos ⟨hh,h⟩]
    exact le_of_eq (by ring)
  rw [if_neg (fun h' => hh h'.1),add_zero]
  exact (le_div_iff₀ hm').mpr (le_of_not_gt hh)

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H4 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  unfold OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H4
  filter_upwards [h1,h2,h3,h4] with x ha hb hc hd
  let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
  let M := (Ioc 1 (2*x)).filter (fun m =>
    z < m.minFac ∧ m*z ≤ 2*x ∧ cardFactors m ≤ 2)
  let B := fun m : ℕ =>
    (∑ t ∈ (Ioc (x/m) (2*x/m)).filter Nat.Prime with (m*t-2).Prime, Real.log t)*Real.log x
  have hm : ∀ m ∈ M, 0 < m := fun m h =>
    lt_trans (by decide : (0:ℕ) < 1) (mem_Ioc.mp (mem_filter.mp h).1).1
  refine hb.trans ((split_bound B x hm).trans ?_)
  apply le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) x)) hc) hd)
  exact le_of_eq (by ring)

end OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R1
