import Mathlib

/-!
# On sup over boundaries of Sobolev functions

Source: https://mathoverflow.net/questions/369902
Asker: Yongmin Park
Credit: @evnsnclr

The first displayed inequality asks whether the boundary supremum of the sum
of two real Sobolev functions is at most the sum of their boundary suprema.

The opening bounded-domain assumption means a nonempty connected open set
in positive-dimensional Euclidean space. Openness is bundled in `Opens`
and nonemptiness is included in `IsConnected`. The closing question asks
for the inequalities without any regularity assumption on the boundary.

The identification of H¹ with `W^{1,2}` uses real-valued representatives modulo
Lebesgue almost-everywhere equality on the domain. Membership is tested on
ambient representatives using restricted Lebesgue measure and the weak
partial derivative identities against smooth compactly supported test
functions. The identification of H¹₀ with `W^{1,2}_0` uses closure of these test
functions in the Sobolev norm, expressed by simultaneous L² approximation
of the function and each weak partial derivative.

The boundary comparison uses the question's positive-part definition.
The boundary supremum takes the infimum of the real constants in that
definition within the extended reals. The question quantifies over all
H¹ functions, so an empty set of real upper bounds gives +∞.

Not stated here: The second and third items, attainment at a real boundary
upper bound and monotonicity under boundary comparison, are separate claims.

Giorgio Metafune sketches the Sobolev ideal argument in
https://mathoverflow.net/questions/369902#comment934387_369902.

Controls: On (0,1), compared the maximum of the two endpoint sums with
the sum of the endpoint maxima, using exact rational arithmetic. The
constant pair 2 and −3 gave −1 ≤ −1, the affine pair x and 1−x gave
1 ≤ 2, and the affine pair 3−2x and 4−x gave 7 ≤ 7.
-/

namespace OMA.S_mo_369902

open MeasureTheory TopologicalSpace
open scoped Distributions NNReal

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

noncomputable def coordDerivative (i : Fin n) (f : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def HasWeakGradient (Ω : Opens (Ambient n)) (u : Ambient n → ℝ)
    (gradient : Fin n → Ambient n → ℝ) : Prop :=
  ∀ i, MemLp (gradient i) 2 (volume.restrict (Ω : Set (Ambient n))) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set (Ambient n)), u x * coordDerivative i φ x) =
        -(∫ x in (Ω : Set (Ambient n)), gradient i x * φ x)

def MemH1 (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω : Set (Ambient n))) ∧
    ∃ gradient, HasWeakGradient Ω u gradient

def MemH10 (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : Prop :=
  let μ := volume.restrict (Ω : Set (Ambient n))
  MemLp u 2 μ ∧
    ∃ gradient, HasWeakGradient Ω u gradient ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ),
        eLpNorm (fun x => u x - φ x) 2 μ < ε ∧
          ∀ i, eLpNorm (fun x => gradient i x - coordDerivative i φ x) 2 μ < ε

def BoundaryLE (Ω : Opens (Ambient n)) (u v : Ambient n → ℝ) : Prop :=
  MemH10 Ω (fun x => max (u x - v x) 0)

noncomputable def boundarySup (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : EReal :=
  sInf ((fun k : ℝ => (k : EReal)) '' {k : ℝ | BoundaryLE Ω u (fun _ => k)})

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (Ω : Opens (Ambient n)),
      IsConnected (Ω : Set (Ambient n)) → Bornology.IsBounded (Ω : Set (Ambient n)) →
      ∀ (u v : Ambient n → ℝ), MemH1 Ω u → MemH1 Ω v →
        boundarySup Ω (fun x => u x + v x) ≤ boundarySup Ω u + boundarySup Ω v := by
  sorry

end OMA.S_mo_369902
