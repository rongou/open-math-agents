import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Edge universality for Wigner matrix: from top-K eigenvalues to k-point correlation functions

Source: https://mathoverflow.net/questions/486425
Credit: @yhay81

The question asks how weak convergence of the joint distribution of the top `K` largest
rescaled eigenvalues of a Wigner matrix implies weak convergence of the `k`-point
correlation functions (tested against functions supported on `[-M, ∞)^k`).

As explained in the discussion, the link rests on two steps, both of which we formalize:
1. **Exact top-`K` truncation on the tail event `{λ_{K+1} < -M}`:** For any nonincreasing
   eigenvalue sequence `λ : Fin N → ℝ` (`Antitone λ`) and any `k`-point test function
   `f : (Fin k → ℝ) → ℝ` vanishing whenever any coordinate is `< -M`, if `λ K < -M`
   (0-indexed `(K+1)`-st largest eigenvalue), then the full `k`-point correlation sum
   over all injective `k`-tuples in `Fin N` equals the truncated sum restricted to the
   top `K` eigenvalues (`(τ r).val < K`).
2. **Uniform tail tightness implies `k`-point convergence:** Given a sequence of full
   `k`-point expectations `E_full n` and top-`K` truncated expectations `E_trunc K n`,
   if for every `K`, `E_trunc K n → L_trunc K` as `n → ∞`, `L_trunc K → L` as `K → ∞`,
   and the truncation error `|E_full n - E_trunc K n|` vanishes uniformly in `n` as
   `K → ∞`, then `E_full n → L` as `n → ∞`.
-/

namespace OMA.S_mo_486425

open Filter

/-- Full `k`-point correlation sum of a test function `f` over an eigenvalue configuration
`lam : Fin N → ℝ`. -/
noncomputable def kPointSum {N k : ℕ} (lam : Fin N → ℝ) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ τ ∈ (Finset.univ : Finset (Fin k → Fin N)).filter Function.Injective,
    f (fun r => lam (τ r))

/-- Top-`K` truncated `k`-point correlation sum restricted to indices `< K`. -/
noncomputable def topKPointSum {N k : ℕ} (K : ℕ) (lam : Fin N → ℝ) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ τ ∈ (Finset.univ : Finset (Fin k → Fin N)).filter
      (fun τ => Function.Injective τ ∧ ∀ r : Fin k, (τ r).val < K),
    f (fun r => lam (τ r))

theorem main :
    (∀ (N K k : ℕ) (hKN : K < N) (M : ℝ) (lam : Fin N → ℝ) (f : (Fin k → ℝ) → ℝ),
      Antitone lam →
      (∀ x : Fin k → ℝ, (∃ r : Fin k, x r < -M) → f x = 0) →
      lam ⟨K, hKN⟩ < -M →
      kPointSum lam f = topKPointSum K lam f) ∧
    (∀ (E_full : ℕ → ℝ) (E_trunc : ℕ → ℕ → ℝ) (L_trunc : ℕ → ℝ) (L : ℝ),
      (∀ K : ℕ, Tendsto (fun n => E_trunc K n) atTop (nhds (L_trunc K))) →
      Tendsto L_trunc atTop (nhds L) →
      (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n : ℕ, |E_full n - E_trunc K n| ≤ ε) →
      Tendsto E_full atTop (nhds L)) := by
  sorry

end OMA.S_mo_486425
