import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Problem `mo-374867`: Are these two versions of Sobolev embedding related?

Source: https://mathoverflow.net/questions/374867

Griffiths and Harris (Section 0.6) state the periodic Fourier Sobolev lemma on the `n`-torus
`T = (ℝ / 2πℤ)^n`: if `u(x) = ∑_{k ∈ ℤ^n} u_k e^{i ⟨k, x⟩}` belongs to `H_{s + ⌊n/2⌋ + 1}(T)`
(i.e. `∑_{k ∈ ℤ^n} (1 + |k|²)^{s + ⌊n/2⌋ + 1} |u_k|² < ∞`), then the Fourier series converges
uniformly to a `C^s` periodic function `φ` on `T` whose `k`-th Fourier coefficient is `u_k`.

The question asks how this relates to the Euclidean Sobolev embedding `W^{m,2}(ℝ^n) ⊂ C^r(ℝ^n)`
(for `n < 2m` and `r = m - n/2`) and whether the Euclidean embedding can be used to prove the
periodic Fourier Sobolev lemma.

The answer is YES, established in three parts:
1. Unconditional proof of the Griffiths–Harris periodic Sobolev lemma `H_{s + ⌊n/2⌋ + 1}(T) ⊂ C^s(T)`
   with uniform convergence and exact recovery of Fourier coefficients.
2. Norm equivalence between the Fourier `H_s` norm and the `W^{s,2}(T)` Sobolev norm on
   trigonometric polynomials on `T`.
3. Direct derivation of the periodic `H_{s + ⌊n/2⌋ + 1}(T) ↪ C^s(T)` a priori embedding estimate
   from the Euclidean Sobolev embedding `W^{m,2}(ℝ^n) ↪ C^s(ℝ^n)` via smooth cutoff localization.
-/

open MeasureTheory Filter Set Topology

namespace OMA.S_mo_374867

/-- The fundamental cube `[0, 2π]^n ⊂ ℝ^n` representing the `n`-torus `(ℝ / 2πℤ)^n`. -/
def torusBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) (2 * Real.pi))

/-- The `k`-th Fourier mode `x ↦ exp(i ⟨k, x⟩)` on `ℝ^n`. -/
noncomputable def fourierMode (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin n, (k j : ℂ) * (x j : ℂ))

/-- Formal Fourier series `x ↦ ∑'_{k ∈ ℤ^n} u_k e^{i ⟨k, x⟩}`. -/
noncomputable def fourierSeries (n : ℕ) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑' k : Fin n → ℤ, u k * fourierMode n k x

/-- Finite trigonometric polynomial `x ↦ ∑_{k ∈ S} u_k e^{i ⟨k, x⟩}`. -/
noncomputable def trigPoly (n : ℕ) (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ)
    (x : Fin n → ℝ) : ℂ :=
  ∑ k ∈ S, u k * fourierMode n k x

/-- `2πℤ^n`-periodicity on `ℝ^n`. -/
def IsPeriodic2Pi (n : ℕ) (φ : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin n → ℝ) (m : Fin n → ℤ),
    φ (fun j => x j + 2 * Real.pi * (m j : ℝ)) = φ x

/-- The Fourier Sobolev `H_s` weight `(1 + |k|²)^s`. -/
def hsWeight (n s : ℕ) (k : Fin n → ℤ) : ℝ :=
  (1 + ∑ j : Fin n, (k j : ℝ) ^ 2) ^ s

/-- Membership in the periodic Fourier Sobolev space `H_s(T^n)`. -/
def InHs (n s : ℕ) (u : (Fin n → ℤ) → ℂ) : Prop :=
  Summable (fun k : Fin n → ℤ => hsWeight n s k * ‖u k‖ ^ 2)

/-- The squared `H_s(T^n)` norm `∑_{k ∈ S} (1 + |k|²)^s ‖u_k‖²` of a finite Fourier polynomial. -/
noncomputable def hsNormSqFin (n s : ℕ) (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) : ℝ :=
  ∑ k ∈ S, hsWeight n s k * ‖u k‖ ^ 2

/-- The squared `W^{s,2}(T^n)` Sobolev norm of a function on `[0, 2π]^n`. -/
noncomputable def torusSobolevNormSq (n s : ℕ) (φ : (Fin n → ℝ) → ℂ) : ℝ :=
  ∑ m ∈ Finset.range (s + 1),
    (1 / (2 * Real.pi) ^ n) * ∫ x in torusBox n, ‖iteratedFDeriv ℝ m φ x‖ ^ 2

/-- The squared Euclidean `W^{m,2}(ℝ^n)` Sobolev norm of a function on `ℝ^n`. -/
noncomputable def euclideanSobolevNormSq (n m : ℕ) (f : (Fin n → ℝ) → ℂ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∫ x : Fin n → ℝ, ‖iteratedFDeriv ℝ j f x‖ ^ 2

/-- Main theorem answering `mo-374867`:
1. (Griffiths–Harris periodic Sobolev lemma) Every `u ∈ H_{s + ⌊n/2⌋ + 1}(T^n)` defines a
   uniformly convergent Fourier series representing a `2πℤ^n`-periodic `C^s` function on `ℝ^n`
   whose `k`-th Fourier coefficient is `u k`.
2. (Norm equivalence `H_s(T^n) ≃ W^{s,2}(T^n)`) For all `n ≥ 1` and `s : ℕ`, the `H_s` norm and
   the `W^{s,2}(T^n)` norm are equivalent on trigonometric polynomials.
3. (Derivation from Euclidean Sobolev embedding) For `n ≥ 1`, `s : ℕ`, and `m = s + ⌊n/2⌋ + 1`,
   the Euclidean Sobolev embedding `W^{m,2}(ℝ^n) ↪ C^s(ℝ^n)` on smooth compactly supported
   functions directly implies the periodic embedding estimate
   `∑_{j ≤ s} ‖D^j P(x)‖ ≤ C_per √(‖P‖_{H_m}^2)` for all trigonometric polynomials `P`. -/
theorem main :
    (∀ (n s : ℕ), 0 < n → ∀ (u : (Fin n → ℤ) → ℂ), InHs n (s + n / 2 + 1) u →
      ContDiff ℝ s (fourierSeries n u) ∧
      IsPeriodic2Pi n (fourierSeries n u) ∧
      TendstoUniformly (fun S : Finset (Fin n → ℤ) => trigPoly n S u)
        (fourierSeries n u) atTop ∧
      (∀ k : Fin n → ℤ,
        (1 / (2 * Real.pi) ^ n : ℂ) *
          ∫ x in torusBox n, fourierSeries n u x * fourierMode n (-k) x = u k)) ∧
    (∀ (n s : ℕ), 0 < n →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
          c * hsNormSqFin n s S u ≤ torusSobolevNormSq n s (trigPoly n S u) ∧
          torusSobolevNormSq n s (trigPoly n S u) ≤ C * hsNormSqFin n s S u) ∧
    (∀ (n s : ℕ), 0 < n →
      (∃ C_sob : ℝ, 0 < C_sob ∧
        ∀ f : (Fin n → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
          ∀ x : Fin n → ℝ,
            ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j f x‖ ≤
              C_sob * Real.sqrt (euclideanSobolevNormSq n (s + n / 2 + 1) f)) →
      ∃ C_per : ℝ, 0 < C_per ∧
        ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
          ∑ j ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ j (trigPoly n S u) x‖ ≤
            C_per * Real.sqrt (hsNormSqFin n (s + n / 2 + 1) S u)) := by
  sorry

end OMA.S_mo_374867
