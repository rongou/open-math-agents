import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global-to-Local Decoupling via Sparsification and Polynomial Weight Replacement

In Bourgain-Demeter's proof of the $\ell^2$ decoupling conjecture, deducing the local weighted
decoupling constant $K^{(1)}_{p,n}(\delta)$ from the global decoupling constant
$K^{(2)}_{p,n}(\delta)$ via sparsification into $N$ separated subcollections and smooth
frequency cutoffs $K_\theta$ produces convolved weights
$\widetilde{w}(y) = \int |K_\theta(x - y)| w(x)\,dx$. We formalize the three core analytic
ingredients over `EuclideanSpace ℝ (Fin n)` with Lebesgue measure:

1. **Peetre Weight Domination & Convolved-Weight Replacement**: For a polynomial decay weight
   $w(x) = (1 + \|x - c\| / R)^{-E}$ ($R > 0$, $E \ge 0$),
   $w(x) \le (1 + \|x - y\| / R)^E w(y)$ and hence
   $\int \|K(x - y)\| w(x)\,dx \le (\int \|K(z)\| (1 + \|z\| / R)^E\,dz) w(y)$.
2. **Weighted Convolution $L^p(w)$ Inequality**: For $p \ge 1$ and measurable $f, K$,
   $\int \|\int f(y) K(x - y)\,dy\|^p w(x)\,dx
     \le \|K\|_{L^1}^{p-1} (\int \|K(z)\| (1 + \|z\| / R)^E\,dz) \int \|f(y)\|^p w(y)\,dy$.
3. **Global-to-Local Decoupling**: Combining sparsification across $N$ disjoint cap
   subcollections with the weighted convolution bound eliminates the cutoffs $K_\theta$ and
   recovers the local decoupling estimate with the original polynomial weight $w$ and factor
   $N^{1/2} M_1^{1 - 1/p} M_2^{1/p} K_2$.
-/

open MeasureTheory

namespace OMA.S_mo_242530

theorem main :
    (∀ {n : ℕ} {R E : ℝ} (_hR : 0 < R) (_hE : 0 ≤ E)
      (c : EuclideanSpace ℝ (Fin n)) (K : EuclideanSpace ℝ (Fin n) → ℂ),
      let w (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
        ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
      (∀ x y : EuclideanSpace ℝ (Fin n),
        w x ≤ ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) * w y) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        ∫⁻ x, ‖K (x - y)‖ₑ * w x ≤
          (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) * w y)) ∧
    (∀ {n : ℕ} {p R E : ℝ} (_hp : 1 ≤ p) (_hR : 0 < R) (_hE : 0 ≤ E)
      (c : EuclideanSpace ℝ (Fin n)) (f K : EuclideanSpace ℝ (Fin n) → ℂ)
      (_hf : Measurable f) (_hK : Measurable K),
      let w (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
        ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
      ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * w x ≤
        (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
          (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
          ∫⁻ y, ‖f y‖ₑ ^ p * w y) ∧
    (∀ {n N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {p R E : ℝ} (_hp : 1 ≤ p) (_hR : 0 < R) (_hE : 0 ≤ E)
      (c : EuclideanSpace ℝ (Fin n))
      (P : Fin N → Finset ι)
      (_hcover : ∀ θ : ι, ∃ j : Fin N, θ ∈ P j)
      (_hdisj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
      (f K : ι → EuclideanSpace ℝ (Fin n) → ℂ)
      (_hf : ∀ θ, Measurable (f θ)) (_hK : ∀ θ, Measurable (K θ))
      (K₂ M₁ M₂ : ENNReal)
      (_hM₁ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ ≤ M₁)
      (_hM₂ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E) ≤ M₂),
      let w (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
        ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
      let LpW (g : EuclideanSpace ℝ (Fin n) → ℂ) : ENNReal :=
        (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / p)
      let fTilde (θ : ι) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
        ∫ y, f θ y * K θ (x - y)
      (∀ x, ∑ θ : ι, f θ x = ∑ j : Fin N, ∑ θ ∈ P j, fTilde θ x) →
      (∀ j : Fin N,
        LpW (fun x => ∑ θ ∈ P j, fTilde θ x) ≤
          K₂ * (∑ θ ∈ P j, LpW (fTilde θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) →
      LpW (fun x => ∑ θ : ι, f θ x) ≤
        (N : ENNReal) ^ ((1 : ℝ) / 2) * M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂ *
          (∑ θ : ι, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
  sorry

end OMA.S_mo_242530
