import Mathlib

namespace OMA.S_mo_250851

/-!
Hopf algebra translations of relations in operational calculus (MathOverflow 250851).

1. Exponential-formula polynomial families (refined Lah polynomials L_n, complete Bell
   polynomials B_n, and symmetric-group cycle index polynomials C_n) in MvPolynomial ℕ ℚ,
   together with the primitive-generator Hopf algebra (coproduct Δ, counit ε, antipode S).
2. Question 2: Hopf-algebraic translation of generalized lowering operators via left
   coproduct contractions (id ⊗ ξ_m) ∘ Δ = ∂/∂a_m, yielding the exact lowering formulas
   ∂L_n/∂a_m = (n!/(n-m)!) L_{n-m}, ∂B_n/∂b_m = C(n,m) B_{n-m}, and
   ∂C_n/∂c_m = (n!/(m(n-m)!)) C_{n-m}.
3. Question 1: Formal diffeomorphisms f(x) = x + c_2 x^2 + ... in PowerSeries ℚ, existence
   and uniqueness of the compositional inverse f^{⟨-1⟩} (dual to the Faa di Bruno Hopf
   algebra antipode), its exact characterization via iterations of the Lie derivative
   D_g = g(x) d/dx = d/df(x) (g = (f')⁻¹), and the associated formal group law
   F_f(x, y) = f^{⟨-1⟩}(f(x) + f(y)).
-/

/-- The polynomial Hopf algebra H = ℚ[a_0, a_1, ...] with primitive generators a_m (m ≥ 1):
    comultiplication Δ : H →ₐ[ℚ] ℚ[a_0, ..., a'_0, ...] sending a_m ↦ a_m + a'_m. -/
noncomputable def polyCoprod :
    MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
  MvPolynomial.aeval fun m => MvPolynomial.X (Sum.inl m) + MvPolynomial.X (Sum.inr m)

/-- Left inclusion H →ₐ[ℚ] H ⊗ H (first tensor factor). -/
noncomputable def polyInl : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
  MvPolynomial.rename Sum.inl

/-- Right inclusion H →ₐ[ℚ] H ⊗ H (second tensor factor). -/
noncomputable def polyInr : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial (ℕ ⊕ ℕ) ℚ :=
  MvPolynomial.rename Sum.inr

/-- Counit ε : H →ₐ[ℚ] ℚ sending every generator a_m to 0. -/
noncomputable def polyCounit : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun _ => (0 : ℚ)

/-- Antipode S : H →ₐ[ℚ] H sending every generator a_m to -a_m. -/
noncomputable def polyAntipode : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun m => -MvPolynomial.X m

/-- Infinitesimal dual functional ξ_m(f) = ε(∂f/∂a_m) extracting the linear coefficient of a_m. -/
noncomputable def dualPrim (m : ℕ) (f : MvPolynomial ℕ ℚ) : ℚ :=
  polyCounit (MvPolynomial.pderiv m f)

/-- Left coproduct contraction (id ⊗ ξ_m) ∘ Δ : H → H induced by a primitive dual functional ξ_m. -/
noncomputable def hopfContract (m : ℕ) (f : MvPolynomial ℕ ℚ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval
    (Sum.elim (fun k => MvPolynomial.X k) (fun _ => (0 : MvPolynomial ℕ ℚ)))
    (MvPolynomial.pderiv (Sum.inr m) (polyCoprod f))

/-- Universal ordinary generating series u_Lah(z) = ∑_{m ≥ 1} a_m z^m. -/
noncomputable def ogfSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun m => if m = 0 then 0 else MvPolynomial.X m

/-- Exponential generating series Exp[o.g.f.] = exp(∑_{m ≥ 1} a_m z^m). -/
noncomputable def lahGenSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.subst ogfSeries (PowerSeries.exp (MvPolynomial ℕ ℚ))

/-- Refined Lah polynomials L_n(a_1, ..., a_n) = n! [z^n] exp(∑_{m ≥ 1} a_m z^m). -/
noncomputable def lahPoly (n : ℕ) : MvPolynomial ℕ ℚ :=
  (n.factorial : ℚ) • PowerSeries.coeff n lahGenSeries

/-- Algebra rescaling a_m ↦ b_m / m! converting Exp[o.g.f.] to Exp[e.g.f.] (Bell polynomials). -/
noncomputable def bellScale : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun m => ((m.factorial : ℚ)⁻¹) • MvPolynomial.X m

/-- Complete exponential Bell polynomials B_n(b_1, ..., b_n) = n! [z^n] exp(∑_{m ≥ 1} b_m z^m / m!). -/
noncomputable def bellPoly (n : ℕ) : MvPolynomial ℕ ℚ :=
  bellScale (lahPoly n)

/-- Algebra rescaling a_m ↦ c_m / m converting Exp[o.g.f.] to Exp[l.g.f.] (cycle index polynomials). -/
noncomputable def cipScale : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun m => ((m : ℚ)⁻¹) • MvPolynomial.X m

/-- Cycle index / refined Stirling first-kind polynomials C_n(c_1, ..., c_n). -/
noncomputable def cipPoly (n : ℕ) : MvPolynomial ℕ ℚ :=
  cipScale (lahPoly n)

/-- Formal diffeomorphisms f(x) = x + c_2 x^2 + ... in PowerSeries ℚ (the character group
    of the Faa di Bruno Hopf algebra). -/
def IsFormalDiff (f : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f = 1

/-- Lie derivative / infinitesimal generator D_g(h) = g(x) h'(x) on formal power series. -/
noncomputable def lieDeriv (g : PowerSeries ℚ) (h : PowerSeries ℚ) : PowerSeries ℚ :=
  g * PowerSeries.derivative ℚ h

/-- Formal group law F_f(x, y) = f^{⟨-1⟩}(f(x) + f(y)) conjugated by a formal diffeomorphism f. -/
noncomputable def formalGroupLaw (f finv x y : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.subst x f + PowerSeries.subst y f) finv

theorem main :
    -- Part 1: Primitive Hopf algebra axioms on H = MvPolynomial ℕ ℚ and binomial coproduct
    -- for the refined Lah, Bell, and cycle index polynomials
    ((∀ f : MvPolynomial ℕ ℚ,
        MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : MvPolynomial ℕ ℚ)))
          (polyCoprod f) = f) ∧
      (∀ f : MvPolynomial ℕ ℚ,
        MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial ℕ ℚ)) MvPolynomial.X)
          (polyCoprod f) = f) ∧
      (∀ f : MvPolynomial ℕ ℚ,
        MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun m => polyAntipode (MvPolynomial.X m)))
          (polyCoprod f) = MvPolynomial.C (polyCounit f)) ∧
      (∀ f : MvPolynomial ℕ ℚ, polyAntipode (polyAntipode f) = f) ∧
      (∀ n : ℕ,
        polyCoprod (lahPoly n) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℚ) • (polyInl (lahPoly k) * polyInr (lahPoly (n - k)))) ∧
      (∀ n : ℕ,
        polyCoprod (bellPoly n) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℚ) • (polyInl (bellPoly k) * polyInr (bellPoly (n - k)))) ∧
      (∀ n : ℕ,
        polyCoprod (cipPoly n) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℚ) • (polyInl (cipPoly k) * polyInr (cipPoly (n - k))))) ∧
    -- Part 2 (Question 2): Hopf-algebraic translation of lowering operators
    -- (id ⊗ ξ_m) ∘ Δ = ∂/∂a_m on all of H, and exact lowering formulas for L_n, B_n, C_n
    ((∀ (m : ℕ) (f : MvPolynomial ℕ ℚ),
        hopfContract m f = MvPolynomial.pderiv m f) ∧
      (∀ (m k : ℕ), 1 ≤ m →
        dualPrim m (lahPoly k) = if k = m then (m.factorial : ℚ) else 0) ∧
      (∀ (n m : ℕ), 1 ≤ m → m ≤ n →
        MvPolynomial.pderiv m (lahPoly n) =
          ((n.factorial : ℚ) / ((n - m).factorial : ℚ)) • lahPoly (n - m)) ∧
      (∀ (n m : ℕ), 1 ≤ m → m ≤ n →
        MvPolynomial.pderiv m (bellPoly n) =
          (n.choose m : ℚ) • bellPoly (n - m)) ∧
      (∀ (n m : ℕ), 1 ≤ m → m ≤ n →
        MvPolynomial.pderiv m (cipPoly n) =
          ((n.factorial : ℚ) / ((m : ℚ) * ((n - m).factorial : ℚ))) • cipPoly (n - m))) ∧
    -- Part 3 (Question 1): Faa di Bruno antipode (unique compositional inverse in G_diff),
    -- exact characterization via iterated Lie derivative D_g = g(x) d/dx = d/df(x),
    -- and formal group law conjugation F_f(x, y) = f^{⟨-1⟩}(f(x) + f(y))
    (∀ f : PowerSeries ℚ, IsFormalDiff f →
      (∃! finv : PowerSeries ℚ,
        IsFormalDiff finv ∧
        PowerSeries.subst finv f = PowerSeries.X ∧
        PowerSeries.subst f finv = PowerSeries.X) ∧
      (∀ finv g : PowerSeries ℚ,
        IsFormalDiff finv →
        PowerSeries.subst finv f = PowerSeries.X →
        PowerSeries.subst f finv = PowerSeries.X →
        g * PowerSeries.derivative ℚ f = 1 →
        (∀ u v : PowerSeries ℚ,
          lieDeriv g (u * v) = lieDeriv g u * v + u * lieDeriv g v) ∧
        lieDeriv g f = 1 ∧
        (∀ (u : PowerSeries ℚ) (n : ℕ),
          PowerSeries.constantCoeff ((lieDeriv g)^[n] u) =
            (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.subst finv u)) ∧
        (∀ n : ℕ,
          PowerSeries.coeff n finv =
            ((n.factorial : ℚ)⁻¹) * PowerSeries.constantCoeff ((lieDeriv g)^[n] PowerSeries.X)) ∧
        (∀ x y z : PowerSeries ℚ,
          PowerSeries.constantCoeff x = 0 →
          PowerSeries.constantCoeff y = 0 →
          PowerSeries.constantCoeff z = 0 →
          formalGroupLaw f finv (formalGroupLaw f finv x y) z =
            formalGroupLaw f finv x (formalGroupLaw f finv y z) ∧
          formalGroupLaw f finv x 0 = x ∧
          formalGroupLaw f finv 0 y = y ∧
          PowerSeries.subst (formalGroupLaw f finv x y) f =
            PowerSeries.subst x f + PowerSeries.subst y f))) := by
  sorry

end OMA.S_mo_250851
