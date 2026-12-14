import Mathlib

namespace OMA.S_mo_58227

open MeasureTheory Set
open scoped BigOperators ENNReal

abbrev Space := Fin 3 → ℝ
abbrev SpaceTime := Space × ℝ

def cylinder (Ω : Set Space) (T : ℝ) : Set SpaceTime :=
  Ω ×ˢ Ioo 0 T

def SmoothBoundary (Ω : Set Space) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Space) (ρ : Space → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ⊤ ρ U ∧ ρ x = 0 ∧
    fderiv ℝ ρ x ≠ 0 ∧ Ω ∩ U = {y ∈ U | ρ y < 0}

def SmoothCompactIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set SpaceTime) (g : SpaceTime → E) : Prop :=
  ContDiff ℝ ⊤ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Q

def MixedLp {E : Type*} [NormedAddCommGroup E]
    (Ω : Set Space) (T : ℝ) (r s : ℝ≥0∞) (g : SpaceTime → E) : Prop :=
  let spatialNorm := fun t : ℝ =>
    eLpNorm (fun x => g (x, t)) s (volume.restrict Ω)
  let timeMeasure := volume.restrict (Ioo (0 : ℝ) T)
  AEStronglyMeasurable g (volume.restrict (cylinder Ω T)) ∧
    (∀ᵐ t ∂timeMeasure, spatialNorm t < ⊤) ∧
    MemLp (fun t => (spatialNorm t).toReal) r timeMeasure

def HasWeakDerivative (Q : Set SpaceTime) (v : SpaceTime)
    (g d : SpaceTime → ℝ) : Prop :=
  ∀ φ : SpaceTime → ℝ, SmoothCompactIn Q φ →
    (∫ z in Q, g z * (fderiv ℝ φ z) v) = -(∫ z in Q, d z * φ z)

def spaceDirection (i : Fin 3) : SpaceTime :=
  (Pi.single i 1, 0)

def timeDirection : SpaceTime :=
  (0, 1)

structure LpVelocity (Ω : Set Space) (T : ℝ) (q : ℝ≥0∞) where
  u : SpaceTime → Space
  dt : SpaceTime → Space
  dx : Fin 3 → SpaceTime → Space
  dxx : Fin 3 → Fin 3 → SpaceTime → Space
  u_mem : MemLp u q (volume.restrict (cylinder Ω T))
  dt_mem : MemLp dt q (volume.restrict (cylinder Ω T))
  dx_mem : ∀ i, MemLp (dx i) q (volume.restrict (cylinder Ω T))
  dxx_mem : ∀ i k, MemLp (dxx i k) q (volume.restrict (cylinder Ω T))
  weak_dt : ∀ j, HasWeakDerivative (Ω ×ˢ Iio T) timeDirection
    ((cylinder Ω T).indicator (fun z => u z j))
    ((cylinder Ω T).indicator (fun z => dt z j))
  weak_dx : ∀ i j, HasWeakDerivative (univ ×ˢ Ioo 0 T) (spaceDirection i)
    ((cylinder Ω T).indicator (fun z => u z j))
    ((cylinder Ω T).indicator (fun z => dx i z j))
  weak_dxx : ∀ i k j, HasWeakDerivative (cylinder Ω T) (spaceDirection k)
    (fun z => dx i z j) (fun z => dxx i k z j)

def IsSolution {Ω : Set Space} {T : ℝ} {q : ℝ≥0∞}
    (a : SpaceTime → ℝ) (b f : SpaceTime → Space) (v : LpVelocity Ω T q)
    (pressure : SpaceTime → ℝ) (gradPressure : SpaceTime → Space) : Prop :=
  let Q := cylinder Ω T
  LocallyIntegrableOn pressure Q volume ∧
    LocallyIntegrableOn gradPressure Q volume ∧
    (∀ i, HasWeakDerivative Q (spaceDirection i) pressure (fun z => gradPressure z i)) ∧
    ∀ᵐ z ∂volume.restrict Q,
      (∑ i, v.dx i z i) = 0 ∧
        v.dt z - (∑ i, v.dxx i i z) + a z • v.u z +
          (∑ i, b z i • v.dx i z) + gradPressure z = f z

/--
MathOverflow question by jack, https://mathoverflow.net/questions/58227.

For every positive finite T and open subset Ω of three-dimensional Euclidean space with
smooth boundary, do the bounds a ∈ L^r_t L^s_x and b ∈ L^{r₁}_t L^{s₁}_x, with
2/r + 3/s < 2 and 2/r₁ + 3/s₁ < 1, guarantee an L^p solution of the linearized
system with zero initial velocity and zero boundary velocity? The force can be any
smooth vector field compactly supported in the space-time cylinder, and 1 < p < ∞.

The opening sentence specifies a smooth boundary, modeled by local smooth defining
functions with nonzero derivative. In the displayed equation, a u denotes scalar
multiplication and b · ∇u denotes the directional derivative of each velocity component.
The mixed L^r(L^s) hypotheses use Lebesgue measure and allow infinite coefficient
exponents, with reciprocal zero at infinity. The displayed norms of u, u_t and D²u
motivate the strong Sobolev interpretation, in which the velocity and its first time
and first and second spatial derivatives belong to L^p. Arbitrary L^p uses the
range 1 < p < ∞ from the Stokes literature cited in the thread.
https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0730-08.pdf
In the displayed equation, the pressure enters through its spatial gradient. The
pressure and its weak spatial gradient are represented by locally integrable functions.
The displayed zero initial and boundary values are Sobolev traces, encoded by requiring
the first weak derivatives of the corresponding zero extensions to be zero extensions
of the interior derivatives. The equations hold almost everywhere in the cylinder.

Not stated here: the separately requested quantitative norm estimate. The theorem
states the existence question from the title and the first question about L^p.

Checks: for a time-dependent scalar coefficient on a ball, r = 2 and s = 6 give
2/r + 3/s = 1.5, and r₁ = s₁ = 8 give 2/r₁ + 3/s₁ = 0.625. For p = 4,
numerical quadrature of the squared and fourth powers of a time singularity of
order 1/4 on [ε, 1/4] agreed with the square-root and logarithmic integral formulas
within 8 × 10⁻⁹ for ε = 10⁻², 10⁻⁴ and 10⁻⁸.
-/
theorem main :
    ∀ (Ω : Set Space) (_hΩ : IsOpen Ω) (_hboundary : SmoothBoundary Ω)
    (T : ℝ) (_hT : 0 < T)
    (r s r₁ s₁ p : ℝ≥0∞)
    (_hr : 1 ≤ r) (_hs : 1 ≤ s) (_hr₁ : 1 ≤ r₁) (_hs₁ : 1 ≤ s₁)
    (_hp : 1 < p) (_hpFinite : p < ⊤)
    (_haExp : 2 / r + 3 / s < 2) (_hbExp : 2 / r₁ + 3 / s₁ < 1)
    (a : SpaceTime → ℝ) (b f : SpaceTime → Space)
    (_ha : MixedLp Ω T r s a) (_hb : MixedLp Ω T r₁ s₁ b)
    (_hf : SmoothCompactIn (cylinder Ω T) f),
    ∃ (v : LpVelocity Ω T p) (pressure : SpaceTime → ℝ)
      (gradPressure : SpaceTime → Space), IsSolution a b f v pressure gradPressure := by
  sorry

end OMA.S_mo_58227
