import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euler--Lagrange Equation and Robin Boundary Condition for the $L^q$-Normalized Rayleigh Quotient

For a domain $\Omega$ with boundary $\partial\Omega$, Robin parameter $\alpha \in \mathbb{R}$,
and exponent $q > 0$, consider the nonlinear Robin Rayleigh quotient
$$R(u) = \frac{E(u)}{N(u)^{2/q}}, \qquad
  E(u) = \int_\Omega |\nabla u|^2\,dy + \alpha \oint_{\partial\Omega} u^2\,dS, \qquad
  N(u) = \int_\Omega u^q\,dy.$$

We formalize the complete variational derivation answering `mo-200038`:
1. **Exact First Variation (`HasDerivAt`)**: Differentiating $s \mapsto E(s) / N(s)^{2/q}$ at
   $s = 0$ gives the exact quotient-and-power derivative formula, proving that
   $\left.\frac{d}{ds}\right|_{s=0} R(s) = 0$ holds if and only if
   $E'(0) = \frac{2}{q} \lambda N(0)^{(2-q)/q} N'(0)$ where $\lambda = E(0) / N(0)^{2/q}$.
2. **Weak-to-Strong Euler--Lagrange PDE and Robin Boundary Condition**: Under Green's first
   identity and standard interior/boundary fundamental-lemma du Bois-Reymond pairings,
   stationarity of $R(u + s\varphi)$ for all test functions $\varphi$ is equivalent to the
   coupled system
   $$\Delta u + \lambda \left(\int_\Omega u^q\,dy\right)^{\frac{2-q}{q}} u^{q-1} = 0 \quad\text{in }\Omega,
     \qquad \partial_\nu u + \alpha u = 0 \quad\text{on }\partial\Omega,$$
   which reduces to $\Delta u + \lambda u^{q-1} = 0$ whenever $\|u\|_{L^q} = 1$ or $q = 2$,
   and to the Neumann condition $\partial_\nu u = 0$ when $\alpha = 0$.
3. **Exact $0$-Homogeneity and Normalization Necessity**: $R(c u) = R(u)$ for every $c > 0$,
   the scaled PDE is invariant under $u \mapsto c u$, and omitting the factor $N(u)^{(2-q)/q}$
   when $q \ne 2$ and $\lambda \ne 0$ forces the unit normalization $N(u) = 1$.
4. **Explicit 1D Robin Eigenfunction Realization**: On $[0, 1]$ with $q = 2$ and $\omega > 0$
   satisfying $\omega \sin\omega = \alpha \cos\omega$, $u(x) = \cos(\omega x)$ satisfies
   $u'' + \omega^2 u = 0$, $-u'(0) = 0$, $u'(1) + \alpha u(1) = 0$, and the exact energy
   identity $\int_0^1 (u')^2 + \alpha u(1)^2 = \omega^2 \int_0^1 u^2$.
-/

namespace OMA.S_mo_200038

/-- The $L^q$-normalized Rayleigh quotient $s \mapsto E(s) / N(s)^{2/q}$. -/
noncomputable def rayleighQuotient (q : ℝ) (E N : ℝ → ℝ) (s : ℝ) : ℝ :=
  E s / (N s) ^ (2 / q)

/-- Variational data for the Robin $L^q$-Rayleigh quotient at a candidate minimizer $u$,
recording the interior and boundary bilinear pairings, Green's first identity, and the
interior/boundary fundamental lemma of the calculus of variations. -/
structure RobinVariationalData (Ω B V : Type) where
  q : ℝ
  hq : 0 < q
  α : ℝ
  E0 : ℝ
  N0 : ℝ
  hN0 : 0 < N0
  /-- Directional derivative of the numerator $\frac{1}{2} E'(u)[\varphi]$ split via Green's identity. -/
  gradPair : V → ℝ
  bdryPair : V → ℝ
  laplacianPair : (Ω → ℝ) → V → ℝ
  normalPair : (B → ℝ) → V → ℝ
  /-- Directional derivative of the $L^q$ functional $\frac{1}{q} N'(u)[\varphi]$. -/
  lqPair : V → ℝ
  /-- Candidate values $\Delta u$, $u^{q-1}$ on $\Omega$, and $\partial_\nu u$, $u$ on $\partial\Omega$. -/
  lapU : Ω → ℝ
  uPow : Ω → ℝ
  dnuU : B → ℝ
  trU : B → ℝ
  /-- Interior-vanishing test functions ($\varphi|_{\partial\Omega} = 0$). -/
  vanishesOnBdry : V → Prop
  /-- Green's first identity: $\int_\Omega \nabla u \cdot \nabla\varphi = -\int_\Omega (\Delta u)\varphi + \oint_{\partial\Omega} (\partial_\nu u)\varphi$. -/
  green_identity : ∀ φ : V, gradPair φ = -laplacianPair lapU φ + normalPair dnuU φ
  /-- Representation of the $L^q$ variation pairing. -/
  lqPair_eq : ∀ φ : V, lqPair φ = laplacianPair uPow φ
  /-- Representation of the boundary Robin pairing. -/
  bdryPair_eq : ∀ φ : V, bdryPair φ = normalPair trU φ
  /-- Linearity of interior and boundary pairings in the first slot. -/
  laplacianPair_add : ∀ (f g : Ω → ℝ) (φ : V),
    laplacianPair (fun x => f x + g x) φ = laplacianPair f φ + laplacianPair g φ
  laplacianPair_smul : ∀ (c : ℝ) (f : Ω → ℝ) (φ : V),
    laplacianPair (fun x => c * f x) φ = c * laplacianPair f φ
  laplacianPair_zero : ∀ φ : V, laplacianPair (fun _ => 0) φ = 0
  normalPair_add : ∀ (f g : B → ℝ) (φ : V),
    normalPair (fun y => f y + g y) φ = normalPair f φ + normalPair g φ
  normalPair_smul : ∀ (c : ℝ) (f : B → ℝ) (φ : V),
    normalPair (fun y => c * f y) φ = c * normalPair f φ
  normalPair_zero : ∀ φ : V, normalPair (fun _ => 0) φ = 0
  /-- Boundary pairings vanish on test functions with compact interior support. -/
  normalPair_vanishes : ∀ (f : B → ℝ) (φ : V), vanishesOnBdry φ → normalPair f φ = 0
  /-- Interior fundamental lemma of the calculus of variations. -/
  fundamental_interior : ∀ f : Ω → ℝ,
    (∀ φ : V, vanishesOnBdry φ → laplacianPair f φ = 0) → ∀ x : Ω, f x = 0
  /-- Boundary fundamental lemma of the calculus of variations. -/
  fundamental_boundary : ∀ g : B → ℝ,
    (∀ φ : V, normalPair g φ = 0) → ∀ y : B, g y = 0

/-- Weak first-variation stationarity condition for the Robin $L^q$-Rayleigh quotient. -/
noncomputable def RobinVariationalData.IsStationary {Ω B V : Type}
    (D : RobinVariationalData Ω B V) : Prop :=
  let lam := D.E0 / D.N0 ^ (2 / D.q)
  ∀ φ : V,
    2 * (D.gradPair φ + D.α * D.bdryPair φ) =
      (2 / D.q) * lam * D.N0 ^ ((2 - D.q) / D.q) * (D.q * D.lqPair φ)

/-- Complete variational characterization of the Euler--Lagrange PDE, Robin boundary
condition, scaling law, and explicit 1D Robin eigenfunction for `mo-200038`. -/
theorem main :
    -- (1) Exact first variation HasDerivAt of the L^q-normalized Rayleigh quotient at s = 0.
    (∀ (q : ℝ) (E N : ℝ → ℝ) (E' N' : ℝ),
      0 < q → 0 < N 0 → HasDerivAt E E' 0 → HasDerivAt N N' 0 →
      let lam := E 0 / (N 0) ^ (2 / q)
      HasDerivAt (rayleighQuotient q E N)
        ((E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') / (N 0) ^ (2 / q)) 0 ∧
      ((E' - (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N') / (N 0) ^ (2 / q) = 0 ↔
        E' = (2 / q) * lam * (N 0) ^ ((2 - q) / q) * N')) ∧
    -- (2) Weak-to-strong equivalence: stationarity iff interior nonlinear PDE + Robin BC.
    (∀ (Ω B V : Type) (D : RobinVariationalData Ω B V),
      let lam := D.E0 / D.N0 ^ (2 / D.q)
      D.IsStationary ↔
        (∀ x : Ω, D.lapU x + lam * D.N0 ^ ((2 - D.q) / D.q) * D.uPow x = 0) ∧
        (∀ y : B, D.dnuU y + D.α * D.trU y = 0)) ∧
    -- (3) Exact 0-homogeneity, PDE scale-covariance, unit-norm/q=2 reduction, and necessity of N0 = 1.
    (∀ (q c E0 N0 : ℝ), 0 < q → 0 < c → 0 < N0 →
      (c ^ 2 * E0) / (c ^ q * N0) ^ (2 / q) = E0 / N0 ^ (2 / q) ∧
      (c ^ q * N0) ^ ((2 - q) / q) * c ^ (q - 1) = c * N0 ^ ((2 - q) / q) ∧
      ((N0 = 1 ∨ q = 2) → N0 ^ ((2 - q) / q) = 1) ∧
      (E0 / N0 ^ (2 / q) ≠ 0 → q ≠ 2 → E0 = (E0 / N0 ^ (2 / q)) * N0 → N0 = 1)) ∧
    -- (4) Explicit 1D Robin eigenfunction u(x) = cos(ω x) on [0, 1] with ω sin ω = α cos ω.
    (∀ (ω α : ℝ), 0 < ω → ω * Real.sin ω = α * Real.cos ω →
      let u : ℝ → ℝ := fun x => Real.cos (ω * x)
      let du : ℝ → ℝ := fun x => -ω * Real.sin (ω * x)
      let d2u : ℝ → ℝ := fun x => -(ω ^ 2) * Real.cos (ω * x)
      let intU2 : ℝ := (1 + Real.sin (2 * ω) / (2 * ω)) / 2
      let intDU2 : ℝ := ω ^ 2 * (1 - Real.sin (2 * ω) / (2 * ω)) / 2
      (∀ x : ℝ, HasDerivAt u (du x) x ∧ HasDerivAt du (d2u x) x ∧ d2u x + ω ^ 2 * u x = 0) ∧
      -du 0 = 0 ∧
      du 1 + α * u 1 = 0 ∧
      intDU2 + α * (u 1) ^ 2 = ω ^ 2 * intU2) := by
  sorry

end OMA.S_mo_200038
