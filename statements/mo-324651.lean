import Mathlib

/-!
# Completeness for the Dirichlet well with one point interaction

Source: https://mathoverflow.net/questions/324651

An element of the Dirichlet form domain is represented by its weak
derivative `g` in complex `L²(0,1)`. Its continuous representative is
`x ↦ ∫ t in Iic x, g t`, and zero mean of `g` imposes the right endpoint
condition. The left endpoint condition follows from the absence of atoms.
After dividing the Hamiltonian by the positive kinetic coefficient, its
closed form is the derivative inner product plus the positive point
evaluation term with coefficient `b = 2 m α / ℏ²`. The weak and classical
interface descriptions are equivalent, and the span of the resulting
eigenfunctions is dense in both norms asked about in the question.

For measure-valued potentials, see J. Eckhardt and G. Teschl,
"Sturm-Liouville operators with measure-valued coefficients",
J. Anal. Math. 120 (2013), 151-224, https://arxiv.org/abs/1105.3755.
It treats point interactions and transmission conditions, self-adjoint
realizations, resolvents, and spectral theory in a common framework. Sections
3 and 7 cover the differential expression and boundary conditions; Theorem
8.1 and Corollary 8.2 give the resolvent and discreteness results.
-/

open MeasureTheory Set
open scoped unitInterval ENNReal InnerProductSpace

namespace OMA.S_mo_324651

noncomputable section

abbrev L2I := Lp ℂ 2 (volume : Measure I)

def cut (x : I) : L2I :=
  indicatorConstLp 2 measurableSet_Iic (by finiteness) 1

def primitive (g : L2I) (x : I) : ℂ :=
  ⟪cut x, g⟫_ℂ

abbrev Dirichlet : Submodule ℂ L2I :=
  (innerSL ℂ (cut 1)).ker

def formEquation (a : I) (b : ℝ) (J : Dirichlet →L[ℂ] L2I)
    (lam : ℝ) (u : Dirichlet) : Prop :=
  ∀ v : Dirichlet,
    ⟪(u : L2I), (v : L2I)⟫_ℂ +
        (b : ℂ) * (star (primitive u a) * primitive v a) =
      (lam : ℂ) * ⟪J u, J v⟫_ℂ

def formModes (a : I) (b : ℝ) (J : Dirichlet →L[ℂ] L2I) : Set Dirichlet :=
  {u | u ≠ 0 ∧ ∃ lam : ℝ, formEquation a b J lam u}

/-- Extend by constant values outside the well. Only derivatives within the
closed left and right subintervals are used at their endpoints. -/
def extend (f : I → ℂ) : ℝ → ℂ := IccExtend zero_le_one f

/-- The ordinary eigenvalue ODE holds on both open sides of the interaction.
The derivative jump is imposed separately using the actual one-sided
derivatives of the wave function. -/
def interfaceEquation (a : I) (b lam : ℝ) (f : I → ℂ) : Prop :=
  Continuous f ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) (a : ℝ) ∪ Ioo (a : ℝ) 1,
      DifferentiableAt ℝ (extend f) x ∧
      HasDerivAt (deriv (extend f)) (-(lam : ℂ) * extend f x) x) ∧
    ∃ dl dr : ℂ, HasDerivWithinAt (extend f) dl (Iic (a : ℝ)) a ∧
      HasDerivWithinAt (extend f) dr (Ici (a : ℝ)) a ∧ dr - dl = (b : ℂ) * f a

def interfaceModes (a : I) (b : ℝ) : Set Dirichlet :=
  {u | u ≠ 0 ∧ ∃ lam : ℝ, interfaceEquation a b lam (primitive u)}

def interfaceL2 (a : I) (b : ℝ) : Set L2I :=
  {v | ∃ (f : I → ℂ) (lam : ℝ), f ≠ 0 ∧ interfaceEquation a b lam f ∧
    (v : I → ℂ) =ᵐ[volume] f}

def Completeness : Prop :=
  ∀ (a : I) (b : ℝ), 0 < (a : ℝ) → (a : ℝ) < 1 → 0 < b →
    ∃ J : Dirichlet →L[ℂ] L2I,
      (∀ u : Dirichlet, ∀ᵐ x ∂(volume : Measure I), J u x = primitive u x) ∧
      (∀ (lam : ℝ) (u : Dirichlet),
        formEquation a b J lam u ↔ interfaceEquation a b lam (primitive u)) ∧
      (∀ (lam : ℝ) (f : I → ℂ), interfaceEquation a b lam f →
        ∃ u : Dirichlet, primitive u = f ∧ formEquation a b J lam u) ∧
      (Submodule.span ℂ (interfaceL2 a b)).topologicalClosure = ⊤ ∧
      ∀ u : Dirichlet, ∀ ε : ℝ, 0 < ε →
        ∃ v ∈ Submodule.span ℂ (interfaceModes a b),
          Real.sqrt (‖J (u - v)‖ ^ 2 + ‖(u - v : Dirichlet)‖ ^ 2) < ε

/-- The eigenfunction span is dense in complex `L²` and in the Dirichlet
form domain with the ordinary `H¹` norm. -/
theorem main : Completeness := by
  sorry

end

end OMA.S_mo_324651
