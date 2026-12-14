import Mathlib

/-!
# Fundamental coefficients of a Kronecker product

Source: https://mathoverflow.net/questions/118664

In positive degree, a composition is specified by its set of cuts. We use
monomial coordinates for homogeneous quasisymmetric functions: the coordinate
at a cut set is the coefficient at the monomial with those successive positive
exponents. The fundamental function indexed by a cut set has coordinate one
at every refinement and zero elsewhere.

The empty set of cuts in degree zero indexes the empty composition. Its
monomial and fundamental functions are both the unit.

The Frobenius image of an irreducible symmetric-group character is the
corresponding Schur function. Applying the formula below to any two irreducible
characters gives the requested expansion in every common degree. For the
empty partition the character is trivial, and the theorem evaluates its product
at the empty composition.
-/

namespace OMA.S_mo_118664

open Finset

noncomputable section

/-- The canonical word whose constant runs have the specified cut set. -/
def cutWord {r : ℕ} (T : Finset (Fin (r - 1))) (i : Fin r) : Fin r :=
  ⟨(T.filter fun j => j.val < i.val).card, by
    have hcard : (T.filter fun j => j.val < i.val).card ≤ r - 1 :=
      (card_filter_le T _).trans (by simpa using card_le_univ T)
    have hi := i.isLt
    omega⟩

/-- The number of occurrences of a letter in a word. -/
def multiplicity {r : ℕ} (w : Fin r → Fin r) (a : Fin r) : ℕ :=
  (univ.filter fun i => w i = a).card

/-- Assign one letter to each permutation cycle, including fixed points.
The number of assignments of the given content is the indicated monomial
coefficient of the product of power sums indexed by the cycle lengths. -/
def cyclePowerSumCoord {r : ℕ} (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) : ℕ := by
  classical
  exact (univ.filter fun w : Fin r → Fin r =>
    (∀ i j, σ.SameCycle i j → w i = w j) ∧ multiplicity w = multiplicity (cutWord T)).card

/-- The same content count, computed by testing just the edges of the permutation. -/
def fixedWords {r : ℕ} (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) : ℕ := by
  classical
  exact (univ.filter fun w : Fin r → Fin r =>
    (∀ i, w (σ i) = w i) ∧ multiplicity w = multiplicity (cutWord T)).card

/-- The monomial coefficients of the Frobenius characteristic, averaged over
permutations rather than grouped by conjugacy class. -/
def characteristic {r : ℕ} (χ : Equiv.Perm (Fin r) → ℂ) (T : Finset (Fin (r - 1))) : ℂ :=
  (∑ σ, χ σ * (cyclePowerSumCoord σ T : ℂ)) / (Fintype.card (Equiv.Perm (Fin r)) : ℂ)

/-- The monomial coordinate of the fundamental quasisymmetric function. -/
def fundamental {α : Type} [DecidableEq α] (D T : Finset α) : ℂ :=
  if D ⊆ T then 1 else 0

/-- A signed character sum for an individual fundamental coefficient. -/
def coefficient {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ) (D : Finset (Fin (r - 1))) : ℂ :=
  (∑ σ, χ σ * ψ σ *
    ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * (fixedWords σ U : ℂ)) /
      (Fintype.card (Equiv.Perm (Fin r)) : ℂ)

/-- The signed character sums give the unique fundamental expansion of the
Frobenius characteristic of the pointwise product of two characters in every
degree. The formula applies to arbitrary complex functions on each permutation
group. For the empty partition, the monomial and fundamental coefficients at
the empty composition are both one. -/
theorem main :
    (∀ (r : ℕ) (χ ψ : Equiv.Perm (Fin r) → ℂ),
      (∀ T, characteristic (χ * ψ) T =
        ∑ D : Finset (Fin (r - 1)), coefficient χ ψ D * fundamental D T) ∧
      ∀ c : Finset (Fin (r - 1)) → ℂ,
        (∀ T, characteristic (χ * ψ) T =
          ∑ D : Finset (Fin (r - 1)), c D * fundamental D T) →
        c = coefficient χ ψ) ∧
    characteristic (r := 0) ((fun _ => 1) * (fun _ => 1)) ∅ = 1 ∧
    coefficient (r := 0) (fun _ => 1) (fun _ => 1) ∅ = 1 := by sorry

end

end OMA.S_mo_118664
