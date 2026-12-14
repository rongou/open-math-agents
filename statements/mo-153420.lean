import Mathlib

/-!
# Point spectrum and all admissible initial data
https://mathoverflow.net/questions/153420

For the special-function connection see NIST DLMF 31.12.1. Substituting
f(x) = x^j w(-x^2), j = 0 or 1, gives the confluent Heun parameters
gamma = j + 1/2, delta = -a/2, epsilon = 0, alpha = b/4, q = (j*a-z)/4.
The real-axis construction below also handles b = 0 without a singular
change of variables at the origin.

Each mass uses only finitely many quadratures. The bound is independent
of the cells, while the required truncation order can depend on them.
The two tests determine which coordinate axes span the eigenspace.
-/
noncomputable section
namespace OMA.S_mo_153420
open MeasureTheory Set
abbrev V := ℂ × ℂ

def matrix (a : ℂ) (b : ℝ) (z : ℂ) (x : ℝ) : V →L[ℝ] V :=
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  Q.prod ((((b : ℂ) * x^2 - z) / (1 + (x : ℂ)^2)) • P +
    ((a * x) / (1 + (x : ℂ)^2)) • Q)

def term (A : ℝ → V →L[ℝ] V) (v : V) : ℕ → ℝ → V
  | 0 => fun _ => v
  | n+1 => fun x => ∫ t in (0 : ℝ)..x, A t (term A v n t)

def wave (A : ℝ → V →L[ℝ] V) (v : V) (x : ℝ) : V :=
  ∑' n, term A v n x

def mass (A : ℝ → V →L[ℝ] V) (p : ℝ) (v : V) (k : ℤ) (m : ℕ) : ℝ :=
  ∫ x in Ico (k : ℝ) (k + 1 : ℝ), ‖(∑ n ∈ Finset.range m, term A v n x).1‖ ^ p

def test (A : ℝ → V →L[ℝ] V) (p : ℝ) (v : V) : Prop :=
  ∃ B : ℝ, ∀ s : Finset ℤ, ∀ᶠ m in Filter.atTop, ∑ k ∈ s, mass A p v k m ≤ B

def solves (a : ℂ) (b : ℝ) (z : ℂ) (f : ℝ → ℂ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
  ∀ x : ℝ, -(1 + (x : ℂ)^2) * deriv (deriv f) x +
    a * x * deriv f x + b * (x : ℂ)^2 * f x - z * f x = 0

theorem main : ∀ (a : ℂ) (b p : ℝ) (z : ℂ), a.re = -2 → 0 ≤ b → 1 < p →
    ((∃ f : ℝ → ℂ, f ≠ 0 ∧ MemLp f (ENNReal.ofReal p) volume ∧ solves a b z f) ↔
      test (matrix a b z) p (1,0) ∨ test (matrix a b z) p (0,1)) ∧
    (∀ v : V, ∃! f : ℝ → ℂ, solves a b z f ∧ (f 0, deriv f 0) = v) ∧
    (∀ f : ℝ → ℂ, solves a b z f →
      (MemLp f (ENNReal.ofReal p) volume ↔
        (f 0 ≠ 0 → test (matrix a b z) p (1,0)) ∧
        (deriv f 0 ≠ 0 → test (matrix a b z) p (0,1)))) := by
  sorry
end OMA.S_mo_153420
