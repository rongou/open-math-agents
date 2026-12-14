import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MO-54265: Existence, uniqueness, and smoothness of a solution to a first order PDE on Riemannian M

Given an $n$-dimensional Riemannian submanifold $\mathcal{A} \subset \mathcal{M}$ with smooth
boundary $\partial\mathcal{A}$ and boundary data $W \in C^\infty(\mathcal{A})$, consider the
geometric-optics transport PDE for the distance function $d_{\mathcal{A}}$:
$$
Z(x)\,\Delta d_{\mathcal{A}}(x) + 2\,\nabla d_{\mathcal{A}}(x) \cdot \nabla Z(x) = 0,
\qquad Z|_{\partial\mathcal{A}} = W.
$$

In Fermi normal coordinates $(p, t) \in \partial\mathcal{A} \times [0, \delta)$ inside the
cut-locus-free tubular neighborhood of $\partial\mathcal{A}$, where $d_{\mathcal{A}} = t$,
$\nabla d_{\mathcal{A}} = \partial_t$, and $\Delta d_{\mathcal{A}} = H(p, t) = \partial_t \ln J$,
the PDE reduces along each unit-speed normal geodesic to $Z H + 2 \partial_t Z = 0$.

We formalize and prove:
1. Local existence, uniqueness on $[0, T]$, and higher regularity of the explicit Fermi-coordinate
   solution $Z(t) = w \exp(-\tfrac{1}{2}\int_0^t H(s)\,ds)$.
2. Equivalence with the volume-distortion Jacobian $Z(t) = w / \sqrt{J(t)}$ and flux conservation
   $J(t) Z(t)^2 = w^2$.
3. Exact $n$-dimensional verification for the exterior of a ball $\overline{B_R(0)} \subset \mathbb{R}^n$
   ($n \ge 2$): componentwise first and second partial derivatives of $d_{\mathcal{A}}(x) = \|x\| - R$
   yielding $\Delta d_{\mathcal{A}}(x) = (n-1)/\|x\|$, and full verification of the PDE
   $Z \Delta d_{\mathcal{A}} + 2 \nabla d_{\mathcal{A}} \cdot \nabla Z = 0$ for
   $Z(x) = w(x)\sqrt{(R/\|x\|)^{n-1}}$.
4. Failure of global continuity at the cut locus in both mechanisms:
   (a) focal-point blow-up $|Z(t)| \to \infty$ as $t \to R^-$ along inward normal geodesics of a
       sphere in $\mathbb{R}^n$ ($n \ge 2$, $w \neq 0$);
   (b) non-focal cut-locus jump discontinuity at $x = L$ for a symmetric slab $[0, 2L]$ when
       $W(0) \neq W(2L)$.
-/

namespace OMA.S_mo_54265

/-- Explicit transport solution along a normal geodesic with mean-curvature profile `H`
and boundary value `w` at `t = 0`. -/
noncomputable def transportSol (H : ℝ → ℝ) (w t : ℝ) : ℝ :=
  w * Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, H s)

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, x i ^ 2)

/-- Distance to the closed ball `B_R(0) ⊂ ℝ^n` in the exterior region `‖x‖ ≥ R`. -/
noncomputable def exteriorBallDist {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  euclidNorm x - R

/-- Explicit solution of the transport PDE on `ℝ^n \ B_R(0)` for radially invariant
boundary data `w`. -/
noncomputable def exteriorBallSol {n : ℕ} (R : ℝ) (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  w x * Real.sqrt ((R / euclidNorm x) ^ (n - 1))

/-- Laplacian of the inward distance function `t ↦ R - ‖x‖` from `∂B_R(0) ⊂ ℝ^n` along an
inward normal geodesic of arc length `t ∈ [0, R)`. -/
noncomputable def inwardSphereMeanCurv (n : ℕ) (R t : ℝ) : ℝ :=
  -((n - 1 : ℝ) / (R - t))

/-- Distance function to the boundary `{0, 2L}` of the slab `[0, 2L]`, whose cut locus is `x = L`. -/
noncomputable def slabDist (L x : ℝ) : ℝ :=
  min x (2 * L - x)

theorem main :
    (∀ (H : ℝ → ℝ) (w : ℝ), Continuous H →
      transportSol H w 0 = w ∧
      (∀ t : ℝ, HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t) ∧
      (∀ (T : ℝ) (z z' : ℝ → ℝ), 0 ≤ T → z 0 = w →
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z (z' t) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) T, z t * H t + 2 * z' t = 0) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, z t = transportSol H w t) ∧
      (∀ (t H' : ℝ), HasDerivAt H H' t →
        HasDerivAt (fun s => -(1 / 2 : ℝ) * H s * transportSol H w s)
          ((1 / 4 : ℝ) * (H t ^ 2 - 2 * H') * transportSol H w t) t)) ∧
    (∀ (H J : ℝ → ℝ) (w T : ℝ), 0 ≤ T → Continuous H →
      J 0 = 1 → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < J t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt J (H t * J t) t) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        transportSol H w t = w / Real.sqrt (J t) ∧
        J t * transportSol H w t ^ 2 = w ^ 2) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (R : ℝ), 0 < R →
      ∀ (x : Fin n → ℝ), 0 < euclidNorm x →
      ∀ (w : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ),
        (∀ i : Fin n, HasDerivAt (fun s => w (Function.update x i s)) (g i) (x i)) →
        (∑ i : Fin n, x i * g i) = 0 →
        (euclidNorm x = R → exteriorBallSol R w x = w x) ∧
        (∀ i : Fin n,
          HasDerivAt (fun s => exteriorBallDist R (Function.update x i s))
            (x i / euclidNorm x) (x i)) ∧
        (∀ i : Fin n,
          HasDerivAt (fun s => Function.update x i s i / euclidNorm (Function.update x i s))
            ((euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) (x i)) ∧
        (∑ i : Fin n, (euclidNorm x ^ 2 - x i ^ 2) / euclidNorm x ^ 3) =
          (n - 1 : ℝ) / euclidNorm x ∧
        (let Zgrad : Fin n → ℝ := fun i =>
            g i * Real.sqrt ((R / euclidNorm x) ^ (n - 1)) -
              ((n - 1 : ℝ) / 2) * exteriorBallSol R w x * (x i / euclidNorm x ^ 2);
          (∀ i : Fin n,
            HasDerivAt (fun s => exteriorBallSol R w (Function.update x i s))
              (Zgrad i) (x i)) ∧
          exteriorBallSol R w x * ((n - 1 : ℝ) / euclidNorm x) +
            2 * ∑ i : Fin n, (x i / euclidNorm x) * Zgrad i = 0)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (R w : ℝ), 0 < R →
      (∀ t : ℝ, 0 ≤ t → t < R →
        transportSol (inwardSphereMeanCurv n R) w t =
          w / Real.sqrt ((1 - t / R) ^ (n - 1))) ∧
      (w ≠ 0 → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → R - δ < t → t < R →
          M < |transportSol (inwardSphereMeanCurv n R) w t|)) ∧
    (∀ (L w₀ w₁ : ℝ), 0 < L → w₀ ≠ w₁ →
      (∀ x : ℝ, 0 < x → x < L → HasDerivAt (slabDist L) 1 x) ∧
      (∀ x : ℝ, L < x → x < 2 * L → HasDerivAt (slabDist L) (-1) x) ∧
      (∀ Z : ℝ → ℝ, Z 0 = w₀ → Z (2 * L) = w₁ →
        (∀ x : ℝ, 0 ≤ x → x < L → HasDerivAt Z 0 x) →
        (∀ x : ℝ, L < x → x ≤ 2 * L → HasDerivAt Z 0 x) →
        (∀ x : ℝ, 0 ≤ x → x < L → Z x = w₀) ∧
        (∀ x : ℝ, L < x → x ≤ 2 * L → Z x = w₁) ∧
        ¬ ContinuousAt Z L)) := by
  sorry

end OMA.S_mo_54265
