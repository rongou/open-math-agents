import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# MathOverflow 293254: Geodesic Distance on the Berger Metric of the Squashed Three-Sphere

For the Berger metric on $S^3$ in Euler coordinates $(\tau, \theta, \phi)$,
$$4\,ds^2 = \lambda^2 (d\tau + \cos\theta\, d\phi)^2 + d\theta^2 + \sin^2\theta\, d\phi^2 \qquad (\lambda > 0),$$
we formalize the exact distance formulas, metric bounds, and squashed vs. stretched geodesic
dichotomy along the Hopf fiber:

1. **Exact Round $S^3$ ($\lambda = 1$) Isometric Embedding, Pullback Metric & Distance**:
   The Euler-coordinate map $\Phi : \mathbb{R}^3 \to \mathbb{R}^4$ lands on the unit 3-sphere
   $\|\Phi(\tau, \theta, \phi)\|^2 = 1$, its pullback metric along any differentiable curve
   satisfies $4\|\dot\Phi\|^2 = (\dot\tau + \cos\theta\,\dot\phi)^2 + \dot\theta^2 + \sin^2\theta\,\dot\phi^2$,
   and the exact round geodesic distance between $(\tau_1, \theta_1, \phi_1)$ and
   $(\tau_2, \theta_2, \phi_2)$ is
   $$d_1 = \arccos\!\Bigl(\cos\tfrac{\theta_1}{2}\cos\tfrac{\theta_2}{2}\cos\tfrac{(\tau_2-\tau_1)+(\phi_2-\phi_1)}{2}
     + \sin\tfrac{\theta_1}{2}\sin\tfrac{\theta_2}{2}\cos\tfrac{(\tau_2-\tau_1)-(\phi_2-\phi_1)}{2}\Bigr).$$
2. **Sharp Bi-Lipschitz Comparison & Hopf-Submersion Lower Bound ($\lambda > 0$)**:
   The Berger metric $g_\lambda$ satisfies
   $\min(1, \lambda)^2 g_1 \le g_\lambda \le \max(1, \lambda)^2 g_1$ and the Riemannian
   submersion bound $\frac{1}{4}(\dot\theta^2 + \sin^2\theta\,\dot\phi^2) \le g_\lambda$,
   with equality iff the tangent vector is horizontal ($\dot\tau + \cos\theta\,\dot\phi = 0$).
3. **Exact Hopf-Fiber Geodesic Length & Cut-Locus Dichotomy ($0 < \lambda < 1$ vs. $\lambda > 1$)**:
   - In the squashed regime ($0 < \lambda < 1$), every tilted unit-speed geodesic connecting
     the identity to Hopf-fiber angle $\tau \in [0, 2\pi]$ has length
     $L = \sqrt{\pi^2 + \frac{\lambda^2}{4(1-\lambda^2)}(2\pi-\tau)^2} \ge \pi > \frac{\lambda\tau}{2}$,
     so the vertical Hopf-fiber geodesic of length $\frac{\lambda\tau}{2}$ is strictly shorter.
   - In the stretched regime ($\lambda > 1$), a tilted unit-speed geodesic reaching $\tau \in [0, 2\pi]$
     exists iff $\tau \ge \frac{2\pi}{\lambda^2}$, with exact length
     $L_{\mathrm{tilt}}(\tau) = \sqrt{\pi^2 - \frac{\lambda^2}{4(\lambda^2-1)}(2\pi-\tau)^2}$
     satisfying $\left(\frac{\lambda\tau}{2}\right)^2 - L_{\mathrm{tilt}}(\tau)^2 =
     \frac{(\lambda^2\tau - 2\pi)^2}{4(\lambda^2-1)}$, which is strictly shorter than the
     vertical geodesic for all $\tau \in (\frac{2\pi}{\lambda^2}, 2\pi]$.
-/

namespace OMA.S_mo_293254

open Real

/-- Euler-coordinate isometric embedding of the unit 3-sphere into `ℝ⁴`. -/
noncomputable def eulerMap (τ θ φ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (cos (θ / 2) * cos ((τ + φ) / 2),
   cos (θ / 2) * sin ((τ + φ) / 2),
   sin (θ / 2) * cos ((τ - φ) / 2),
   sin (θ / 2) * sin ((τ - φ) / 2))

/-- Berger metric quadratic form `ds²` on a tangent vector `(dτ, dθ, dφ)` at polar angle `θ`. -/
noncomputable def bergerQuad (lam θ dτ dθ dφ : ℝ) : ℝ :=
  (lam ^ 2 * (dτ + cos θ * dφ) ^ 2 + dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4

theorem main :
    -- Part 1: Round S³ (λ = 1) embedding, pullback metric, and closed-form Euler distance
    ((∀ τ θ φ : ℝ,
        let p := eulerMap τ θ φ
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1) ∧
     (∀ (τ θ φ : ℝ → ℝ) (t dτ dθ dφ : ℝ),
        HasDerivAt τ dτ t → HasDerivAt θ dθ t → HasDerivAt φ dφ t →
        ∃ dx₁ dx₂ dx₃ dx₄ : ℝ,
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).1) dx₁ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.1) dx₂ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.1) dx₃ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.2) dx₄ t ∧
          dx₁ ^ 2 + dx₂ ^ 2 + dx₃ ^ 2 + dx₄ ^ 2 = bergerQuad 1 (θ t) dτ dθ dφ) ∧
     (∀ τ₁ θ₁ φ₁ τ₂ θ₂ φ₂ : ℝ,
        let p := eulerMap τ₁ θ₁ φ₁
        let q := eulerMap τ₂ θ₂ φ₂
        let ip := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2
        ip = cos (θ₁ / 2) * cos (θ₂ / 2) * cos (((τ₂ - τ₁) + (φ₂ - φ₁)) / 2) +
             sin (θ₁ / 2) * sin (θ₂ / 2) * cos (((τ₂ - τ₁) - (φ₂ - φ₁)) / 2) ∧
        -1 ≤ ip ∧ ip ≤ 1 ∧ cos (arccos ip) = ip)) ∧
    -- Part 2: Sharp bi-Lipschitz comparison and Hopf-submersion lower bound
    (∀ lam θ dτ dθ dφ : ℝ, 0 < lam →
      min 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ≤ bergerQuad lam θ dτ dθ dφ ∧
      bergerQuad lam θ dτ dθ dφ ≤ max 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ∧
      (dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 ≤ bergerQuad lam θ dτ dθ dφ ∧
      ((dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 = bergerQuad lam θ dτ dθ dφ ↔
        dτ + cos θ * dφ = 0)) ∧
    -- Part 3: Exact Hopf-fiber geodesic length & cut-locus dichotomy
    ((∀ lam τ h c L : ℝ, 0 < lam → lam < 1 → 0 ≤ τ → τ ≤ 2 * π →
        0 < L → h ^ 2 + lam ^ 2 * c ^ 2 = 4 →
        (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 →
        2 * π + (1 - lam ^ 2) * c * L = τ →
        L = √(π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2) ∧
        lam * τ / 2 < L) ∧
     (∀ lam τ : ℝ, 1 < lam → τ ≤ 2 * π →
        ((∃ h c L : ℝ, 0 < L ∧ h ^ 2 + lam ^ 2 * c ^ 2 = 4 ∧
          (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 ∧
          2 * π + (1 - lam ^ 2) * c * L = τ) ↔
        2 * π / lam ^ 2 ≤ τ)) ∧
     (∀ lam τ h c L : ℝ, 1 < lam → 2 * π / lam ^ 2 ≤ τ →
        0 < L → h ^ 2 + lam ^ 2 * c ^ 2 = 4 →
        (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 →
        2 * π + (1 - lam ^ 2) * c * L = τ →
        L = √(π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) ∧
        (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) ∧
        L ≤ lam * τ / 2 ∧
        (2 * π / lam ^ 2 < τ → L < lam * τ / 2))) := by
  sorry

end OMA.S_mo_293254
