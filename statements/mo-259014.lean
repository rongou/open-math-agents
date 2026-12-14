import Mathlib

/-!
# Gagliardo–Nirenberg inequality with a BMO term

Source: https://mathoverflow.net/questions/259014
Asked by Gio67.
Credit: @evnsnclr

For each domain dimension N ≥ 2, target dimension M and real exponent 1 < p < ∞,
a constant uniform in u bounds the squared L^{2p} norm of the gradient by
the product of the BMO seminorm of u and the L^p norm of its weak Hessian.
The hypotheses on u are membership in BMO and an L^p weak Hessian.

The opening display omits the square. The next sentence identifies the estimate
with Strzelecki's result for W^{2,p}. Theorem 1.1, equation (1.4), in that paper
has the square and the same product on the right.
https://www.mimuw.edu.pl/~pawelst/papers/Strzelecki-to-appear-BullLMS.pdf#page=2

The first paragraph writes the second derivative with an N × M array.
We read M as a positive target dimension, with the gradient indexed by N × M
and the Hessian by two spatial indices and one target index. All array norms
are Euclidean norms on the entries. The constant may depend on N, M and p,
following the opening estimate for every u at fixed dimensions and exponent.
We use Lebesgue measure on the indicated ℝ^N. The comparison with W^{2,p}
and the later use of homogeneous Sobolev approximation give the distributional
derivative convention. BMO requires local integrability and uses the supremum
of the mean oscillations over axis-parallel cubes, in keeping with the cubes
and averages in the question and equation (1.7) of the cited paper.

Not stated here: the simultaneous approximation proposed in the closing
paragraph, which is a suggested route to the inequality.

The homogeneous estimate follows from Dao, Theorem 1.3, with orders 1 and 2,
exponents 2p and p, and the BMO embedding of Remark 1.1. The scalar bound
applies to each target component, with equivalence of finite-dimensional norms.
https://doi.org/10.1515/ans-2022-0080

Controls. For N = 2, M = 1 and p = 2, numerical radial integration for
u(x) = exp(-|x|²) gave ∫|∇u|⁴ ≈ 1.5707963 and ∫|∇²u|² ≈ 12.5663711,
compared with π/2 and 4π. Midpoint quadrature on (-1.5, 1.5)² gave mean
oscillation ≈ 0.2155970. At amplitudes 1, 1/2 and 1/8, the squared gradient
norm divided by this cube's mean oscillation times the Hessian norm stayed
near 1.63988. Using the unsquared gradient norm gave ratios near 1.465,
2.930 and 11.719. For constant maps all three seminorms vanish.
-/

namespace OMA.S_mo_259014

open MeasureTheory
open scoped Distributions ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Gradient (n m : ℕ) := EuclideanSpace ℝ (Fin n × Fin m)

abbrev Hessian (n m : ℕ) := EuclideanSpace ℝ (Fin n × Fin n × Fin m)

abbrev Test (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (Space n)), ℝ)

def cube {n : ℕ} (a : Space n) (r : ℝ) : Set (Space n) :=
  {x | ∀ i, |x i - a i| < r}

noncomputable def meanOscillation {n m : ℕ}
    (u : Space n → Space m) (a : Space n) (r : ℝ) : ℝ :=
  let μ := volume.restrict (cube a r)
  let mean := average μ u
  average μ (fun x => ‖u x - mean‖)

noncomputable def bmoSeminorm {n m : ℕ} (u : Space n → Space m) : ℝ≥0∞ :=
  ⨆ (a : Space n) (r : {r : ℝ // 0 < r}), ENNReal.ofReal (meanOscillation u a r)

noncomputable def testPartial {n : ℕ} (i : Fin n) (φ : Test n) : Test n :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

def IsWeakGradient {n m : ℕ} (u : Space n → Space m) (g : Space n → Gradient n m) : Prop :=
  ∀ (i : Fin n) (k : Fin m) (φ : Test n),
    (∫ x, g x (i, k) * φ x) = -(∫ x, u x k * testPartial i φ x)

def IsWeakHessian {n m : ℕ} (u : Space n → Space m) (h : Space n → Hessian n m) : Prop :=
  ∀ (i j : Fin n) (k : Fin m) (φ : Test n),
    (∫ x, h x (i, j, k) * φ x) = ∫ x, u x k * testPartial j (testPartial i φ) x

theorem main :
    ∀ (n m : ℕ), 2 ≤ n → 0 < m → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space n → Space m) (h : Space n → Hessian n m),
        LocallyIntegrable u volume →
        bmoSeminorm u < ⊤ →
        MemLp h (ENNReal.ofReal p) volume →
        IsWeakHessian u h →
        ∃ g : Space n → Gradient n m,
          MemLp g (ENNReal.ofReal (2 * p)) volume ∧
          IsWeakGradient u g ∧
          (eLpNorm g (ENNReal.ofReal (2 * p)) volume).toReal ^ 2 ≤
            C * (bmoSeminorm u).toReal * (eLpNorm h (ENNReal.ofReal p) volume).toReal := by
  sorry

end OMA.S_mo_259014
