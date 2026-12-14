import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# A signed test on two smooth numbers with at least three factors apiece

For x < n ≤ 2x let D be the change in the linear Möbius cutoff between
s log x and t log x. Both levels lie just below half the logarithm.
H1 compares the original integer sum with a correlation of these
increments. H2 gives cancellation when one entry is a semiprime.
H3 removes two-factor terms on both sides, using a sieve on the short
interval of possible smaller factors. A large prime divisor of a
composite forces the increment to vanish.

H4 is the remaining open inequality. Its sum excludes all primes and
semiprimes. It includes repeated factors, counted with multiplicity.
No distributional assumption on shifted primes is implicit in the test.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

/-- Comparison with the original integer sum, at every fixed pair of levels. -/
def H1 : Prop :=
  ∀ s t : ℝ, 1/4 < s → s < t → t < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
    let D := fun m : ℕ => C m t - C m s
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let F := fun m : ℕ => ∑ d ∈ m.divisors with d ≤ N^2, μ d
    (∑ n ∈ E, D n * D (n+2)) ≤ (t-s)^2 * (((∑ n ∈ E, F n * F (n+2) : ℤ):ℝ) * L^2) + ε*x

/-- The full increment paired with its two-factor part in either direction. -/
def H2 : Prop :=
  ∀ s t : ℝ, 1/4 < s → s < t → t < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
    let D := fun m : ℕ => C m t - C m s
    let S := fun m : ℕ => if m.primeFactorsList.length = 2 then D m else 0
    |∑ n ∈ O, S n * D (n+2)| ≤ ε*x ∧ |∑ n ∈ O, S (n+2) * D n| ≤ ε*x

/-- Sieve loss in deleting the two-factor cases. The constant is uniform in s and t. -/
def H3 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ, 1/4 < s → s < t → t < 1/2 → ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
    let D := fun m : ℕ => C m t - C m s
    let S := fun m : ℕ => if m.primeFactorsList.length = 2 then D m else 0
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let A := fun m : ℕ => 3 ≤ m.primeFactorsList.length ∧
      ∀ q ∈ m.primeFactors, Real.log q ≤ (1-s)*L + 2
    let G := O.filter fun n => A n ∧ A (n+2)
    (∑ n ∈ G, D n * D (n+2)) ≤ (∑ n ∈ E, D n * D (n+2)) +
      K*(1/2-s)*(t-s)^2*x - (∑ n ∈ O, S (n+2) * D n) - (∑ n ∈ O, S n * D (n+2))

/-- The open lower bound. Each fixed window in the levels has its own size threshold. -/
def H4 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ∃ s t : ℝ,
    1/4 < s ∧ s < t ∧ t < 1/2 ∧ 1/2-s < ρ ∧ ∀ᶠ N : ℕ in atTop,
      let x := N^5
      let L := Real.log x
      let O := (Ioc x (2*x)).filter Odd
      let C := fun (m : ℕ) (r : ℝ) => ∑ d ∈ m.divisors, (μ d:ℝ)*max (r*L-Real.log d) 0
      let D := fun m : ℕ => C m t - C m s
      let A := fun m : ℕ => 3 ≤ m.primeFactorsList.length ∧
        ∀ q ∈ m.primeFactors, Real.log q ≤ (1-s)*L + 2
      let G := O.filter fun n => A n ∧ A (n+2)
      η*(t-s)^2*x ≤ ∑ n ∈ G, D n * D (n+2)

lemma merge_bounds {A a b c d v x K ρ η : ℝ}
    (ha : 0 < A) (hx : 0 < x) (hk : K*ρ ≤ η/4)
    (h1 : a ≤ A*v + η*A/12*x)
    (h2 : |b| ≤ η*A/12*x ∧ |c| ≤ η*A/12*x)
    (h3 : d ≤ a + K*ρ*A*x - c - b) (h4 : η*A*x ≤ d) :
    η/2*x ≤ v := by
  have hb := (abs_le.mp h2.1).1
  have hc := (abs_le.mp h2.2).1
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha.le) hx.le
  exact le_of_mul_le_mul_left (by linarith only [h1,hb,hc,he,h3,h4]) ha

lemma log_size {x : ℕ} (hx : 2 ≤ x) : Real.log x ≤ 2*(Nat.log 2 x:ℝ) := by
  have h := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
    (Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_succ] at h
  have hl : (1:ℝ) ≤ Nat.log 2 x := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hx
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith

lemma integer_gain {x C : ℕ} {η : ℝ} {v : ℤ} (hx : 2 ≤ x) (he : 0 < η)
    (hc : 8/η ≤ C) (hv : η/2*x ≤ (v:ℝ)*(Real.log x)^2) :
    (x:ℤ) ≤ C*(Nat.log 2 x:ℤ)^2*v := by
  have h0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hv0 : 0 ≤ (v:ℝ) := by
    by_contra! hn
    have h1 := mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (Real.log x))
    exact (show 0 < η/2*x by positivity).not_ge (hv.trans h1)
  have h1 := pow_le_pow_left₀ (Real.log_natCast_nonneg x) (log_size hx) 2
  have h2 : 8 ≤ (C:ℝ)*η := (div_le_iff₀ he).mp hc
  have hg := mul_le_mul_of_nonneg_right h2 h0.le
  have h3 := mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left h1 hv0)) (Nat.cast_nonneg C)
  have h4 : (x:ℝ) ≤ (C:ℝ)*(Nat.log 2 x:ℝ)^2*v := by linarith only [h3,hg]
  exact_mod_cast h4

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.H4 := by
  rintro h1 h2 ⟨K,hK,h3⟩ ⟨η,he,h4⟩
  obtain ⟨s,t,hs,hst,ht,hr,hz⟩ := h4 (η/4/K) (by positivity)
  have hk : K*(1/2-s) ≤ η/4 := by linarith [(lt_div_iff₀ hK).mp hr]
  obtain ⟨C,hC⟩ := exists_nat_gt (8/η)
  have h0 : 0 < (C:ℝ) := (show 0 < 8/η by positivity).trans hC
  have ha : 0 < (t-s)^2 := pow_pos (sub_pos.mpr hst) _
  have hp : 0 < η*(t-s)^2/12 := by positivity
  have h5 := tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)
  refine ⟨C,by exact_mod_cast h0,?_⟩
  filter_upwards [h1 s t hs hst ht _ hp,h5.eventually (h2 s t hs hst ht _ hp),
    h5.eventually (h3 s t hs hst ht),hz,h5.eventually (eventually_ge_atTop 2)]
    with N h1' h2' h3' h4' hx
  have hv := merge_bounds ha (show (0:ℝ) < (N^5:ℕ) by
    exact_mod_cast (show 0 < N^5 by omega)) hk h1' h2' h3' h4'
  have hf : (N^5:ℕ) ≥ 2 := hx
  have hE : ((Ioc (N^5) (2*N^5)).filter Odd).filter
      (fun n : ℕ => n.minFac < n ∧ (n+2).minFac < n+2) =
      ((Ioc (N^5) (2*N^5)).filter Odd).filter
      (fun n : ℕ => ¬ n.Prime ∧ ¬ (n+2).Prime) := by
    refine filter_congr fun n hn => ?_
    have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1
    rw [OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.isComposite (by omega : 2 ≤ n),
      OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.isComposite (by omega : 2 ≤ n+2)]
  dsimp only
  rw [hE]
  exact integer_gain hf he hC.le hv

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R1
