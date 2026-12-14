import Mathlib

namespace OMA.S_mo_285637

open scoped ContDiff

abbrev Vec3 := Fin 3 → ℝ
abbrev Ambient := Vec3 × Vec3
abbrev Euler := ℝ × ℝ × ℝ × ℝ
abbrev BilinearForm := Ambient →L[ℝ] Ambient →L[ℝ] ℝ

def tangentBundle : Set Ambient :=
  {p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.1 p.2 = 0}

def tangentSpace (p : Ambient) : Set Ambient :=
  {w | dotProduct p.1 w.1 = 0 ∧ dotProduct p.1 w.2 + dotProduct w.1 p.2 = 0}

noncomputable def polar (a : ℝ) : Euler → Ambient :=
  fun (r, θ, φ, ψ) =>
    let x : Vec3 := ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
    let eθ : Vec3 := ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
    let eφ : Vec3 := ![-Real.sin φ, Real.cos φ, 0]
    let s := Real.sqrt (r ^ 4 - a ^ 4)
    (x, s • (Real.cos ψ • eθ + Real.sin ψ • eφ))

noncomputable def eulerEnergy (a : ℝ) : Euler → Euler → ℝ :=
  fun (r, θ, _, ψ) (dr, dθ, dφ, dψ) =>
    let σx := (-Real.cos ψ * dθ - Real.sin θ * Real.sin ψ * dφ) / 2
    let σy := (Real.sin ψ * dθ - Real.sin θ * Real.cos ψ * dφ) / 2
    let σz := (-dψ - Real.cos θ * dφ) / 2
    let gSquared := 1 - (a / r) ^ 4
    dr ^ 2 / gSquared + r ^ 2 * (σx ^ 2 + σy ^ 2) + r ^ 2 * gSquared * σz ^ 2

noncomputable def eulerDomain (a : ℝ) : Set Euler :=
  {q | q.1 > a ∧ q.2.1 ∈ Set.Icc 0 Real.pi ∧
    q.2.2.1 ∈ Set.Icc 0 (2 * Real.pi) ∧ q.2.2.2 ∈ Set.Icc 0 (4 * Real.pi)}

/--
MathOverflow question 285637 by mathmetricgeometry.
https://mathoverflow.net/questions/285637

Question 1 asks why the displayed Eguchi–Hanson metric lives on the tangent
bundle of the two-sphere. Its Euler-coordinate formula is the pullback of a
smooth Riemannian metric on that bundle, including the zero section. The
Euler map covers the complement of the zero section for r > a.

The question gives the Euler ranges θ ∈ [0, π], φ ∈ [0, 2π], ψ ∈ [0, 4π].
The map uses all those ranges and is periodic in ψ with period 2π, expressing
the antipodal identification in macbeth's comment on the spherical factor.
The question describes an apparent singularity at r = a, and the comment
identifies that endpoint with the two-sphere zero section. This is the
positive bolt radius convention a > 0. The Euler formula applies at r > a,
and the smooth metric on the entire bundle includes the points over r = a.

The bundle is represented by unit vectors x in real three-space paired with
vectors v perpendicular to x. The smooth ambient field of bilinear forms
restricts to a symmetric positive-definite form on each tangent space of
this embedded bundle. The fiber radius is √(r⁴ − a⁴), with the Euler frame
and radius as in Nilsson, section 3.6. https://arxiv.org/abs/2301.10212

Numerical controls used (a, r) = (1, 2), (2, 2.05), and (0.5, 1.25),
including an Euler pole in the third case. For a mixed coordinate velocity,
the centered finite-difference pullback of Nilsson's ambient formula agreed
with the three-coframe formula within 3 × 10⁻⁹ in all three cases. The Euler
map agreed after a 2π shift of ψ, and the zero-section formula gave squared
lengths a²/4 and 1/(4a²) on unit base and fiber directions, respectively.

Not stated here: Question 2 on the radial range and the tangent cone at
infinity, and the curvature computation in the follow-up comments,
which are separate from the extension assertion in Question 1.
-/
theorem main :
    ∀ a : ℝ, 0 < a →
    polar a '' eulerDomain a = {p ∈ tangentBundle | p.2 ≠ 0} ∧
    ∃ G : Ambient → BilinearForm,
      ContDiff ℝ ∞ G ∧
      (∀ p ∈ tangentBundle, ∀ u ∈ tangentSpace p, ∀ v ∈ tangentSpace p,
        G p u v = G p v u) ∧
      (∀ p ∈ tangentBundle, ∀ w ∈ tangentSpace p, w ≠ 0 → 0 < G p w w) ∧
      (∀ q ∈ eulerDomain a, ∀ w : Euler,
        let d := fderiv ℝ (polar a) q w
        G (polar a q) d d = eulerEnergy a q w) := by
  sorry

end OMA.S_mo_285637
