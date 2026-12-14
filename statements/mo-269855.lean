import Mathlib

/-!
# Fredholm index vs. Limit cycle theory

Source: https://mathoverflow.net/questions/269855
Credit: @bufoproover

Let A be the algebra of smooth real-valued functions on the real plane that
are flat at the origin and real analytic at every other point. Flatness
means that every derivative at the origin vanishes, including the derivative
of order zero, which is the value of the function. Let B be the subalgebra
of Schwartz functions in A.

For a polynomial vector field X = P ∂ₓ + Q ∂ᵧ, define
D_X U = P ∂ₓU + Q ∂ᵧU. This operator preserves A and B. Take the Van der Pol
field X = (y − (x³ − x)) ∂ₓ − x ∂ᵧ. What are the codimensions of the ranges
of D_X on A and on B? Are they finite?

The source also asks about the codimension of the range of D_X on the
space of globally real-analytic functions on the plane and the codimensions
of the ranges of the Lie derivative L_X on the space Ω¹ of smooth real
1-forms and on Ω¹/Z¹, where Z¹ is the subspace of closed smooth 1-forms.
The statement asserts finiteness in all five settings.

A 1-form is a smooth assignment of a continuous alternating map with one
slot to each point of the plane. It is closed when its exterior derivative
vanishes everywhere. The Lie derivative is the derivative of pullback
along the forward flow. On a tangent vector v it is given by
(L_X α)(z)(v) = (Dα(z) · X(z))(v) + α(z)(DX(z) · v).

Codimension means real vector-space dimension of the quotient by the actual
range, not by its closure. On the function spaces and on Ω¹ a solution must
belong to the same space as the target and satisfy the operator equation
everywhere on the plane. On Ω¹/Z¹ a class represented by β is in the range
if and only if some smooth 1-form α makes L_X α − β closed. Thus the
cokernel on Ω¹/Z¹ is represented by Ω¹ modulo the sum of the range on Ω¹
and Z¹.
-/

namespace OMA.S_mo_269855

open scoped ContDiff

abbrev Plane := ℝ × ℝ

def flatAtOrigin (f : Plane → ℝ) : Prop :=
  ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0

def functionsA : Set (Plane → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ flatAtOrigin f ∧
    ∀ z : Plane, z ≠ 0 → AnalyticAt ℝ f z}

def functionsB : Set (Plane → ℝ) :=
  functionsA ∩ Set.range (fun f : SchwartzMap Plane ℝ => (f : Plane → ℝ))

def analyticFunctions : Set (Plane → ℝ) :=
  {f | ∀ z : Plane, AnalyticAt ℝ f z}

abbrev OneForm := Plane → ContinuousAlternatingMap ℝ Plane ℝ (Fin 1)

def smoothOneForms : Set OneForm :=
  {a | ContDiff ℝ ∞ a}

def closedOneForm (a : OneForm) : Prop :=
  ∀ z : Plane, extDeriv (n := 1) a z = 0

noncomputable def vanDerPol (z : Plane) : Plane :=
  (z.2 - (z.1 ^ 3 - z.1), -z.1)

noncomputable def vanDerPolDerivative (u : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ u z (vanDerPol z)

def isLieDerivative (a b : OneForm) : Prop :=
  ∀ (z : Plane) (v : Fin 1 → Plane),
    b z v =
      (fderiv ℝ a z (vanDerPol z)) v +
        a z (fun i => fderiv ℝ vanDerPol z (v i))

def hasFiniteCodimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) : Prop :=
  FiniteDimensional ℝ (V ⧸ S)

def finiteRangeOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Set V) (acts : V → V → Prop) : Prop :=
  ∃ (S : Submodule ℝ V) (D : ↥S →ₗ[ℝ] ↥S),
    (S : Set V) = s ∧
    (∀ u : ↥S, acts u.val (D u).val) ∧
    hasFiniteCodimension (V := ↥S) (LinearMap.range D)

def finiteRangesOnSpaceAndQuotient {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Set V) (closed : V → Prop) (acts : V → V → Prop) : Prop :=
  ∃ (S : Submodule ℝ V) (Z : Submodule ℝ ↥S) (L : ↥S →ₗ[ℝ] ↥S),
    (S : Set V) = s ∧
    (∀ a : ↥S, a ∈ Z ↔ closed a.val) ∧
    (∀ a : ↥S, acts a.val (L a).val) ∧
    (∀ a : ↥S, a ∈ Z → L a ∈ Z) ∧
    hasFiniteCodimension (V := ↥S) (LinearMap.range L) ∧
    hasFiniteCodimension (V := ↥S) (LinearMap.range L ⊔ Z)

theorem main :
    finiteRangeOn functionsA (fun u v => v = vanDerPolDerivative u) ∧
    finiteRangeOn functionsB (fun u v => v = vanDerPolDerivative u) ∧
    finiteRangeOn analyticFunctions (fun u v => v = vanDerPolDerivative u) ∧
    finiteRangesOnSpaceAndQuotient smoothOneForms closedOneForm isLieDerivative := by
  sorry

end OMA.S_mo_269855
