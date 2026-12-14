import Mathlib

namespace OMA.S_mo_6241

open scoped ContDiff

abbrev Coord (n : ℕ) := Fin n → ℂ

abbrev TwoForm (n : ℕ) := Coord n → Coord n [⋀^Fin 2]→L[ℝ] ℝ

/-- A smooth closed real form of type (1,1) with positive value on (v, Jv). -/
def IsKahlerForm {n : ℕ} (U : Set (Coord n)) (form : TwoForm n) : Prop :=
  ContDiffOn ℝ ∞ form U ∧
  (∀ x ∈ U, extDerivWithin form U x = 0) ∧
  (∀ x ∈ U, ∀ u v : Coord n,
    form x ![Complex.I • u, Complex.I • v] = form x ![u, v]) ∧
  (∀ x ∈ U, ∀ v : Coord n, v ≠ 0 → 0 < form x ![v, Complex.I • v])

/-- Lifts of the regular points of the quotient by inversion. -/
def RegularLifts {n : ℕ} (Λ : AddSubgroup (Coord n)) : Set (Coord n) :=
  {z | z + z ∉ Λ}

noncomputable def normSq {n : ℕ} (z : Coord n) : ℝ :=
  ∑ i, Complex.normSq (z i)

/-- Coordinates on the blow-up chart indexed by the nonzero projective coordinate i.
The i-th entry is the squared fiber coordinate. -/
noncomputable def quotientChart {n : ℕ} (c : Coord n) (i : Fin n) (z : Coord n) :
    Coord n :=
  Function.update (fun j => (z j - c j) / (z i - c i)) i ((z i - c i) ^ 2)

/-- The part of the i-th blow-up chart above a ball of radius r about the fixed lift. -/
noncomputable def blowupChartDomain {n : ℕ} (i : Fin n) (r : ℝ) : Set (Coord n) :=
  {w | ‖w i‖ * normSq (Function.update w i 1) < r ^ 2}

/-- Kählerness of the specified blow-up, expressed on the regular covering and on the
affine charts of its exceptional divisors. -/
def BlowupIsKahler {n : ℕ} (Λ : AddSubgroup (Coord n)) : Prop :=
  ∃ regularForm : TwoForm n, IsKahlerForm (RegularLifts Λ) regularForm ∧
    (∀ z ∈ RegularLifts Λ, ∀ a ∈ Λ, regularForm (z + a) = regularForm z) ∧
    (∀ z ∈ RegularLifts Λ, regularForm (-z) = regularForm z) ∧
    ∃ r : ℝ, 0 < r ∧
      (∀ a ∈ Λ, a ≠ 0 → 4 * r ≤ ‖a‖) ∧
      ∀ c : Coord n, c + c ∈ Λ → ∀ i : Fin n,
        ∃ chartForm : TwoForm n, IsKahlerForm (blowupChartDomain i r) chartForm ∧
          ∀ z : Coord n, normSq (z - c) < r ^ 2 → z i ≠ c i →
            ∀ v : Fin 2 → Coord n,
              chartForm (quotientChart c i z) (fun k => fderiv ℝ (quotientChart c i) z (v k)) =
                regularForm z v

/--
Source https://mathoverflow.net/questions/6241, asked by Roberto Svaldi.

For every complex torus of dimension at least two, the blow-up of its quotient by
inversion at the images of the two-torsion points is Kähler.

The opening sentence gives a discrete cocompact additive lattice in complex n-space,
allows nonprojective tori, and gives the range n ≥ 2. The inversion and two-torsion
sentences give the action on regular lifts by translations and sign, with charts
centered at the lifts c with c + c in the lattice. Applying minus the identity to both
arguments of a real alternating two-form leaves its coordinate value unchanged.

The sentence beginning If we blow-up specifies the blow-up of the quotient at
the reduced singular points. Locally the quotient is the cone of matrices
(u_j u_k), where u = z - c. Blowing up its vertex gives the total space of the
square of the tautological line bundle over complex projective (n - 1)-space,
as in Chapter 3, Section 1 of https://theses.gla.ac.uk/2803/.
In the i-th affine chart the coordinates are w_i = u_i² and w_j = u_j / u_i
for j ≠ i. The blow-down is the matrix w_i a_j a_k with a_i = 1 and a_j = w_j
for j ≠ i. The chart domain follows from ∑ ‖u_j‖² = ‖w_i‖ ∑ ‖a_j‖².
The small common radius separates the neighborhoods of distinct fixed lifts.
The pullback equality identifies the chart forms on the regular part, so
continuity identifies them on the entire overlaps as well.

Kählerness in the question is the existence of a smooth closed real two-form
of type (1,1) that is positive on (v, Jv) for each nonzero real tangent vector v.

Numerical checks in dimensions two and three recovered 16 and 64 two-torsion
points for the standard Gaussian lattice by counting inversion-fixed residues.
For Gaussian integer sample vectors, 24 and 144 chart comparisons tested sign
invariance, reconstruction of the matrix (u_j u_k), the squared radius identity,
and chart transitions both off and on the exceptional divisor.

Not stated here: which general group actions admit Kähler desingularizations,
an open-ended question about restrictions on the group and its action.
-/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (Λ : AddSubgroup (Coord n)),
      DiscreteTopology ↥Λ → CompactSpace (Coord n ⧸ Λ) → BlowupIsKahler Λ := by
  sorry

end OMA.S_mo_6241
