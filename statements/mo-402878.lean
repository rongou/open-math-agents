import Mathlib

/-!
# Non-existence of local generators for Sobolev tangent subundles

Source: https://mathoverflow.net/questions/402878
Credit: @pankajarm

What is stated: there exist n, r ≤ n, a bounded open set U ⊆ ℝ^n containing 0 and a measurable
rank r subbundle V : U → Gr(r, ℝ^n) such that there is no neighbourhood U' ⊆ U of 0 carrying
maps X_1, ..., X_r ∈ H^{1/2}(U'; ℝ^n) that are orthonormal and span V(x) for almost every x ∈ U'.
Reading choices: V is given at every point by a subspace of dimension r; measurability of V is
measurability of x ↦ orthogonal projection onto V(x) (the usual embedding of the Grassmannian).
H^{1/2}(U'; ℝ^n) means: in L^2(U') and finite Gagliardo energy
∫∫_{U'×U'} |f(x) - f(y)|^2 / |x - y|^{n+1} dx dy, exactly as in the question.
As in the question, V is only assumed measurable, not itself of class H^{1/2}.
Asks left out: the variant where V itself is required to be an H^{1/2} map into the Grassmannian.
How it is settled: proved with n = 2, r = 1, U the unit ball, V(x) = span e_1 if x_1 > 0 and
span e_2 otherwise; a unit frame X then has |X_1| equal to the indicator of a half plane, whose
H^{1/2} energy near 0 diverges (log divergence of ∫ dx_1 / x_1).
-/

open MeasureTheory

namespace OMA.S_mo_402878

/-- Gagliardo H^{1/2} energy on `U` of a map `f : ℝ^n → ℝ^n`. -/
noncomputable def energy (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ (n + 1))

/-- `f ∈ H^{1/2}(U; ℝ^n)`: square integrable on `U` with finite Gagliardo energy. -/
def MemH (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ energy n U f < ⊤

theorem main : ∃ (n r : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    IsOpen U ∧ Bornology.IsBounded U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U ∧ r ≤ n ∧
    (∀ x, Module.finrank ℝ (V x) = r) ∧ Measurable (fun x => (V x).starProjection) ∧
    ¬ ∃ U' : Set (EuclideanSpace ℝ (Fin n)), U' ⊆ U ∧ U' ∈ nhds 0 ∧
      ∃ X : Fin r → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        (∀ i, MemH n U' (X i)) ∧
        ∀ᵐ x ∂(volume.restrict U'),
          (∀ i j, inner ℝ (X i x) (X j x) = if i = j then (1 : ℝ) else 0) ∧
          Submodule.span ℝ (Set.range (fun i => X i x)) = V x := by sorry

end OMA.S_mo_402878
