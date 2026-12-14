import Mathlib

/-!
# The rectangular plate problem as an equation for its upper flux

Source: https://mathoverflow.net/questions/365922

The fluid exchanges heat with the trace of the plate at its upper edge. The upper
flux has prescribed mean because the bottom flux is constant and the sides are
insulated. Each nonconstant cosine component of the flux determines one harmonic
mode of the plate. The fluid temperature is the integral of the flux, with its
constant fixed by the inlet value. The additive constant in the plate temperature
is then fixed by the upper boundary condition at the inlet.
-/

namespace OMA.S_mo_365922

open Set MeasureTheory
open scoped Interval

abbrev Point := ℝ × ℝ

def rectangle (L H : ℝ) : Set Point := Icc 0 L ×ˢ Icc 0 H

def interiorRect (L H : ℝ) : Set Point := Ioo 0 L ×ˢ Ioo 0 H

/-- First derivatives extend continuously to the closed rectangle. Second derivatives
are used only on the open rectangle. -/
structure PlateField (L H : ℝ) where
  f : Point → ℝ
  dx : Point → ℝ
  dy : Point → ℝ
  cf : ContinuousOn f (rectangle L H)
  cx : ContinuousOn dx (rectangle L H)
  cy : ContinuousOn dy (rectangle L H)
  grad : ∀ p ∈ rectangle L H,
    HasFDerivWithinAt f
      (dx p • ContinuousLinearMap.fst ℝ ℝ ℝ + dy p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (rectangle L H) p
  gradX : Point → Point →L[ℝ] ℝ
  gradY : Point → Point →L[ℝ] ℝ
  derivX : ∀ p ∈ interiorRect L H, HasFDerivAt dx (gradX p) p
  derivY : ∀ p ∈ interiorRect L H, HasFDerivAt dy (gradY p) p
  harmonic : ∀ p ∈ interiorRect L H, gradX p (1, 0) + gradY p (0, 1) = 0

def Plate {L H : ℝ} (γ : ℝ) (T : PlateField L H) : Prop :=
  (∀ y ∈ Icc 0 H, T.dx (0, y) = 0 ∧ T.dx (L, y) = 0) ∧
    (∀ x ∈ Icc 0 L, T.dy (x, 0) = γ)

def Coupled {L H : ℝ} (α ζ γ ti : ℝ) (T : PlateField L H) (t : ℝ → ℝ) : Prop :=
  Plate γ T ∧ t 0 = ti ∧ ∀ x ∈ Icc 0 L,
    HasDerivWithinAt t (α * (T.f (x, H) - t x)) (Icc 0 L) x ∧
    T.dy (x, H) = ζ * (T.f (x, H) - t x)

noncomputable def fluid {L H : ℝ} (α ti : ℝ) (T : PlateField L H) (x : ℝ) : ℝ :=
  Real.exp (-α * x) * (ti + α * ∫ s in 0..x, Real.exp (α * s) * T.f (s, H))

def Eliminated {L H : ℝ} (α ζ γ ti : ℝ) (T : PlateField L H) : Prop :=
  Plate γ T ∧ ∀ x ∈ Icc 0 L, T.dy (x, H) = ζ * (T.f (x, H) - fluid α ti T x)

noncomputable def frequency (L : ℝ) (n : ℤ) : ℝ := (n.natAbs : ℝ) * Real.pi / L

/-- Both signs of each nonzero index are included in the series. -/
noncomputable def coefficient (L : ℝ) (q : ℝ → ℝ) (n : ℤ) : ℝ :=
  (1 / L) * ∫ s in 0..L, q s * Real.cos (frequency L n * s)

/-- The harmonic Neumann extension with zero mean at the bottom. -/
noncomputable def extension (L H : ℝ) (q : ℝ → ℝ) (p : Point) : ℝ :=
  coefficient L q 0 * p.2 + ∑' n : ℤ,
    coefficient L q n * Real.cos (frequency L n * p.1) *
      Real.cosh (frequency L n * p.2) / (frequency L n * Real.sinh (frequency L n * H))

noncomputable def fluxFluid (α ζ ti : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ti + (α / ζ) * ∫ s in 0..x, q s

noncomputable def reconstructed (L H ζ ti : ℝ) (q : ℝ → ℝ) (p : Point) : ℝ :=
  ti + q 0 / ζ + (extension L H q p - extension L H q (0, H))

/-- A scalar equation involving the unknown flux, its primitive, and the explicit
Neumann-to-Dirichlet multiplier. The continuous derivative of the flux is
forced by the Robin condition and the fluid equation in any coupled solution. -/
def FluxEquation (L H α ζ γ : ℝ) (q : ℝ → ℝ) : Prop :=
  (∃ d : ℝ → ℝ, ContinuousOn d (Icc 0 L) ∧
    ∀ x ∈ Icc 0 L, HasDerivWithinAt q (d x) (Icc 0 L) x) ∧
    coefficient L q 0 = γ ∧
    (∀ x ∈ Icc 0 L, q x - q 0 + α * (∫ s in 0..x, q s) =
      ζ * (extension L H q (x, H) - extension L H q (0, H)))

theorem main : ∀ L H α ζ γ ti : ℝ,
    0 < L → 0 < H → 0 < α → 0 < ζ → 0 < γ → 0 < ti →
    (∀ (T : PlateField L H) (t : ℝ → ℝ),
      Coupled α ζ γ ti T t ↔ Eliminated α ζ γ ti T ∧ EqOn t (fluid α ti T) (Icc 0 L)) ∧
    (∀ (T : PlateField L H) (t : ℝ → ℝ), Coupled α ζ γ ti T t →
      let q := fun x => T.dy (x, H)
      FluxEquation L H α ζ γ q ∧ EqOn T.f (reconstructed L H ζ ti q) (rectangle L H) ∧
        EqOn t (fluxFluid α ζ ti q) (Icc 0 L)) ∧
    (∀ q : ℝ → ℝ, FluxEquation L H α ζ γ q →
      ∃ T : PlateField L H, EqOn T.f (reconstructed L H ζ ti q) (rectangle L H) ∧
        (∀ x ∈ Icc 0 L, T.dy (x, H) = q x) ∧
        Coupled α ζ γ ti T (fluxFluid α ζ ti q)) ∧
    (∀ (T : PlateField L H) (t : ℝ → ℝ), Coupled α ζ γ ti T t →
      t L = ti + α / ζ * γ * L) := by
  sorry

end OMA.S_mo_365922
