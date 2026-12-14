import FormalConjectures.GreensOpenProblems.«100»

-- Reduction Green100.green_100.variants.higman_isHyperlinear.R1 of Ben Green's Open Problem 100 — higman isHyperlinear
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Four-Generator Finite-Word Unitary Approximation Reduction (`Green100.green_100.variants.higman_isHyperlinear`)

Reduces `IsHyperlinear HigmanGroup` to finite-word approximate unitary representations of the
4 Higman generators `(i : ZMod 4)` satisfying `U(i + 1)⁻¹ * U i * U(i + 1) ≈ U i ^ 2`:
- `H1` (provable Hilbert-Schmidt metric lemma): `hsDist` on `Matrix.unitaryGroup (Fin n) ℂ` is
  left-invariant, right-invariant, and satisfies the triangle inequality.
- `H2` (provable group-presentation lift): using `H1`, any family of 4 unitary matrices
  approximating the 4 Higman relations while keeping `hsDist (FreeGroup.lift U w) 1 ≥ 1 / 4` on
  any finite set of nontrivial Higman words induces an `IsHyperlinear` approximation on every
  finite subset `F : Finset HigmanGroup`.
- `H3` (equivalent open core): for every finite set `S : Finset (FreeGroup (ZMod 4))` of words
  representing non-identity elements of `HigmanGroup` and every `δ > 0`, there exist `n` and
  `U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ` approximating the 4 Higman relations within `δ`
  and separating `FreeGroup.lift U w` from `1` by at least `1 / 4` for all `w ∈ S`.
-/

namespace OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1

def H1 : Prop :=
  ∀ {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ),
    Green100.hsDist (w * u) (w * v) = Green100.hsDist u v ∧
    Green100.hsDist (u * w) (v * w) = Green100.hsDist u v ∧
    Green100.hsDist u w ≤ Green100.hsDist u v + Green100.hsDist v w

def H2 : Prop :=
  (∀ {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ),
    Green100.hsDist (w * u) (w * v) = Green100.hsDist u v ∧
    Green100.hsDist (u * w) (v * w) = Green100.hsDist u v ∧
    Green100.hsDist u w ≤ Green100.hsDist u v + Green100.hsDist v w) →
  (∀ (S : Finset (FreeGroup (ZMod 4))) (δ : ℝ), 0 < δ →
    (∀ w ∈ S, (PresentedGroup.mk _ w : Green100.HigmanGroup) ≠ 1) →
    ∃ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ i : ZMod 4, Green100.hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) ∧
      (∀ w ∈ S, (1 / 4 : ℝ) ≤ Green100.hsDist (FreeGroup.lift U w) 1)) →
  Green100.IsHyperlinear Green100.HigmanGroup

def H3 : Prop :=
  ∀ (S : Finset (FreeGroup (ZMod 4))) (δ : ℝ), 0 < δ →
    (∀ w ∈ S, (PresentedGroup.mk _ w : Green100.HigmanGroup) ≠ 1) →
    ∃ (n : ℕ) (U : ZMod 4 → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ i : ZMod 4, Green100.hsDist ((U (i + 1))⁻¹ * U i * U (i + 1)) (U i ^ 2) < δ) ∧
      (∀ w ∈ S, (1 / 4 : ℝ) ≤ Green100.hsDist (FreeGroup.lift U w) 1)

theorem main : H1 → H2 → H3 → type_of% @Green100.green_100.variants.higman_isHyperlinear := by
  intro hmet hbridge hwords
  exact hbridge hmet hwords

end OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1
