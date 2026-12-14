import Mathlib

/-!
# Is this functional maximized by SU(2) coherent states?

Source: https://mathoverflow.net/questions/168131 (posed by jjcale, 2014-05-25)
Listed on the desk as https://lefttosolve.com/p/mo-168131

Source question (quoted from the desk copy of the MathOverflow text): "Let `D : SU(2) ↦ B(ℂ^d)`
be an unitary irreducible representation of SU(2). Denote the spin of this representation by
`S` (i.e. `d = 2S+1`). Define the functional `F` by `F(ψ) = ∫_{SU(2)} |⟨ψ|D(g)|ψ⟩|^4 dg`,
`ψ ∈ ℂ^d`, `‖ψ‖ = 1`, where `dg` is the Haar measure of SU(2). Question: Is `F` maximized by
the coherent states of `D`?"

Which part is stated. The question is a yes/no question, and the source gives no answer. The
statement written here is the affirmative reading "yes", universally over all spins: for every
dimension `d ≥ 1` (spin `S = (d-1)/2`), every continuous irreducible unitary representation `D`
of SU(2) on `ℂ^d`, and every coherent state `D g e` (where `e` is a unit highest-weight vector),
`F` takes no larger value on any unit vector `ψ` than on that coherent state. A counterexample
(some `D`, some unit `ψ` with `F ψ > F(coherent state)`) refutes it.

Conventions and choices (the source does not fix these; each is the standard reading).
- SU(2) is `Matrix.specialUnitaryGroup (Fin 2) ℂ` (unitary `2×2` complex matrices with
  determinant `1`), a group with its topology from `ℂ^{2×2}`.
- A representation `D` is a group homomorphism `SU(2) →* U(d)` into `Matrix.unitaryGroup (Fin d) ℂ`,
  and it is required to be continuous, so the integrand is continuous on a compact group and the
  integral is a genuine integral (no junk value).
- Irreducible: the only `D`-invariant subspaces of `ℂ^d` are `⊥` and `⊤`. Unit vectors are
  `ψ` with `∑ i, ‖ψ i‖^2 = 1`.
- `dg` is an arbitrary Haar measure on SU(2), normalized to total mass `1` (the usual normalization
  for a compact group, unique by Haar uniqueness). Rescaling `dg` does not change which vectors
  maximize `F`, so the normalization does not affect the question.
- `⟨ψ|D(g)|ψ⟩` is `star ψ ⬝ᵥ (D g *ᵥ ψ)`, and `|·|^4` is `‖·‖ ^ 4` on `ℂ`.
- Coherent states: the highest-weight vector `e` of `D` is a unit vector with `D(t_θ) e = e^{i(d-1)θ} e`
  for all `θ`, where `t_θ = diag(e^{iθ}, e^{-iθ})` is the diagonal torus of SU(2) (note `(d-1) = 2S`).
  Such `e` is unique up to a phase in an irreducible `D`, and the coherent states are `{D g e : g ∈ SU(2)}`.
  (The opposite sign convention, `e^{-i(d-1)θ}`, gives the lowest-weight orbit, which is the same set
  of states because a Weyl element maps the highest-weight orbit onto the lowest-weight one.)
- `F` is invariant under `D`, so every coherent state has the same value; the statement quantifies
  over all `g : SU(2)` anyway, so it asserts that each coherent state is a maximizer.
-/

open MeasureTheory

namespace OMA.S_mo_168131

/-- The group `SU(2)`: unitary `2 × 2` complex matrices of determinant `1`. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The measurable structure on SU(2) is the Borel σ-algebra of its topology (the topology is the
subspace topology from `ℂ^{2×2}`). -/
noncomputable instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

/-- `D` is an irreducible unitary representation on `ℂ^d` (`d = 2S+1`): it maps `SU(2)` into the
unitary group `U(d)`, and the only `D`-invariant subspaces of `ℂ^d` are `⊥` and `⊤`. -/
def IsIrreducibleRep {d : ℕ} (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ g : SU2, ∀ w ∈ W, Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `ψ` is a unit vector: `‖ψ‖ = 1`, i.e. `∑ i, |ψ i|^2 = 1`. -/
def IsUnitVec {d : ℕ} (ψ : Fin d → ℂ) : Prop :=
  ∑ i, ‖ψ i‖ ^ 2 = 1

/-- `e` is a highest-weight vector of `D`: for every diagonal `g = diag(e^{iθ}, e^{-iθ})` in SU(2),
`D g e = e^{i(d-1)θ} e`, where `d - 1 = 2S` is the largest weight. -/
def IsHighestWeight {d : ℕ} (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ) (e : Fin d → ℂ) : Prop :=
  ∀ (g : SU2) (θ : ℝ),
    (g : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] →
      Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) e =
        Complex.exp (((d - 1 : ℕ) : ℂ) * (θ * Complex.I)) • e

/-- The functional `F(ψ) = ∫_{SU(2)} |⟨ψ|D(g)|ψ⟩|^4 dμ(g)`, with `μ` the Haar measure. The
integration uses the Borel σ-algebra on SU(2). -/
noncomputable def F {d : ℕ} (μ : Measure SU2)
    (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ) (ψ : Fin d → ℂ) : ℝ :=
  ∫ g, ‖dotProduct (star ψ) (Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) ψ)‖ ^ 4 ∂μ

/-- Is `F` maximized by the coherent states of `D`? Stated affirmatively, for every spin
(every `d ≥ 1`), every probability Haar measure `μ` on SU(2), and every continuous irreducible
unitary representation `D` on `ℂ^d`: there is a highest-weight unit vector `e` such that every
coherent state `D g e` is a maximizer of `F` over all unit vectors `ψ`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∀ (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
        (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ),
        Continuous (fun g : SU2 => (D g : Matrix (Fin d) (Fin d) ℂ)) →
        IsIrreducibleRep D →
        ∃ e : Fin d → ℂ, IsUnitVec e ∧ IsHighestWeight D e ∧
          ∀ g : SU2, ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
            F μ D ψ ≤ F μ D (Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) e) := by
  sorry

end OMA.S_mo_168131
