import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

namespace OMA.S_mo_157538

/--
The Colding–Minicozzi Gaussian functional $F_{x_0, t_0}$ evaluated on a flat hyperplane
$\mathbb{R}^n \times \{0\} \subset \mathbb{R}^{n+1}$ at basepoint $x_0 = (y_0, d)$ and
scale $t_0 > 0$:
$$F_{(y_0, d), t_0}(\mathbb{R}^n \times \{0\}) = \frac{1}{(4\pi t_0)^{n/2}}
  \int_{\mathbb{R}^n} \exp\!\left(-\frac{\|x - y_0\|^2 + d^2}{4 t_0}\right)\,dx.$$
-/
noncomputable def planeGaussianFunctional (n : ℕ) (y₀ : Fin n → ℝ) (d t₀ : ℝ) : ℝ :=
  (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2) *
    ∫ x : Fin n → ℝ, Real.exp (-((∑ i : Fin n, (x i - y₀ i) ^ 2) + d ^ 2) / (4 * t₀))

/--
The Colding–Minicozzi entropy of a flat $n$-plane $\mathbb{R}^n \subset \mathbb{R}^{n+1}$,
defined as the supremum of `planeGaussianFunctional` over all basepoints $(y_0, d)$ and
all scales $t_0 > 0$.
-/
noncomputable def planeEntropy (n : ℕ) : ℝ :=
  ⨆ p : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀},
    planeGaussianFunctional n p.1 p.2.1 p.2.2.1

/--
The Colding–Minicozzi Gaussian functional of an $n$-dimensional Radon/Hausdorff measure $\mu$
on $\mathbb{R}^{n+1}$ at basepoint $x_0 \in \mathbb{R}^{n+1}$ and scale $t_0 > 0$:
$$F_{x_0, t_0}(\mu) = \frac{1}{(4\pi t_0)^{n/2}}
  \int_{\mathbb{R}^{n+1}} \exp\!\left(-\frac{\|x - x_0\|^2}{4 t_0}\right)\,d\mu(x).$$
-/
noncomputable def gaussianFunctional (n : ℕ)
    (μ : MeasureTheory.Measure (Fin (n + 1) → ℝ))
    (x₀ : Fin (n + 1) → ℝ) (t₀ : ℝ) : ℝ :=
  (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2) *
    ∫ x : Fin (n + 1) → ℝ,
      Real.exp (-(∑ i : Fin (n + 1), (x i - x₀ i) ^ 2) / (4 * t₀)) ∂μ

/--
The $n$-dimensional parabolic dilation of a measure $\mu$ on $\mathbb{R}^{n+1}$ by a factor
$s > 0$, modeling the Hausdorff measure $\mathcal{H}^n \llcorner (s \Sigma)$ of a dilated
hypersurface $s \Sigma$:
$$\mu_s = s^n \cdot (x \mapsto s x)_* \mu.$$
-/
noncomputable def dilateMeasure (n : ℕ) (s : ℝ)
    (μ : MeasureTheory.Measure (Fin (n + 1) → ℝ)) :
    MeasureTheory.Measure (Fin (n + 1) → ℝ) :=
  ENNReal.ofReal (s ^ n) • MeasureTheory.Measure.map (fun (x : Fin (n + 1) → ℝ) i => s * x i) μ

/--
In MathOverflow question 157538 ("Brakke's theorem for gap in entropy between self-shrinkers"),
the asker asks why Colding–Ilmanen–Minicozzi–White deduce from Brakke's / White's
$\varepsilon$-regularity theorem that $\mathbb{R}^n$ minimizes the Colding–Minicozzi entropy
among self-shrinkers with a strict gap to the next lowest value.

We formalize the three quantitative pillars of this argument:
1. Exact Gaussian functional and entropy of a flat hyperplane:
   $F_{(y_0, d), t_0}(\mathbb{R}^n \times \{0\}) = e^{-d^2/(4 t_0)}$ and $\lambda(\mathbb{R}^n) = 1$.
2. Parabolic scaling invariance of the Gaussian functional under $n$-dimensional dilation:
   $F_{s x_0, s^2 t_0}(s \Sigma) = F_{x_0, t_0}(\Sigma)$ for all $s > 0$, showing entropy is
   invariant along any self-shrinking flow $\Sigma_t = \sqrt{-t}\,\Sigma_{-1}$ ($t < 0$).
3. Global flatness from local $\varepsilon$-regularity on a self-shrinker:
   if a self-shrinker with second fundamental form norm $A(x) \ge 0$ satisfies a uniform local
   bound $(-t)^{-1/2} A(x) \le C$ on $B_R(0) \times (-\delta, 0)$ (as provided by Brakke/White
   $\varepsilon$-regularity when $\lambda(\Sigma) < 1 + \varepsilon$), then $A(x) = 0$ for
   every $x \in \mathbb{R}^{n+1}$, so $\Sigma$ is a flat hyperplane.

Credit: @yhay81
-/
theorem main :
    (∀ (n : ℕ) (y₀ : Fin n → ℝ) (d t₀ : ℝ), 0 < t₀ →
      planeGaussianFunctional n y₀ d t₀ = Real.exp (-d ^ 2 / (4 * t₀))) ∧
    (∀ n : ℕ, planeEntropy n = 1) ∧
    (∀ (n : ℕ) (μ : MeasureTheory.Measure (Fin (n + 1) → ℝ))
      (s : ℝ) (x₀ : Fin (n + 1) → ℝ) (t₀ : ℝ), 0 < s → 0 < t₀ →
      gaussianFunctional n (dilateMeasure n s μ) (fun i => s * x₀ i) (s ^ 2 * t₀) =
        gaussianFunctional n μ x₀ t₀) ∧
    (∀ (n : ℕ) (A : (Fin (n + 1) → ℝ) → ℝ),
      (∀ x, 0 ≤ A x) →
      (∃ (R δ C : ℝ), 0 < R ∧ 0 < δ ∧ 0 ≤ C ∧
        ∀ (t : ℝ), -δ < t → t < 0 →
          ∀ x : Fin (n + 1) → ℝ,
            (∑ i : Fin (n + 1), (Real.sqrt (-t) * x i) ^ 2) < R ^ 2 →
            (Real.sqrt (-t))⁻¹ * A x ≤ C) →
      ∀ x, A x = 0) := by
  sorry

end OMA.S_mo_157538
