import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.RingTheory.TwoSidedIdeal.Basic

open ZeroAtInfty

namespace OMA.S_mo_365240

/-- A subset of a non-unital ring is a left ideal if it contains `0` and is closed under addition,
negation, and left multiplication. -/
def IsLeftIdeal {R : Type*} [NonUnitalRing R] (L : Set R) : Prop :=
  (0 : R) ∈ L ∧
  (∀ x y, x ∈ L → y ∈ L → x + y ∈ L) ∧
  (∀ x, x ∈ L → -x ∈ L) ∧
  (∀ r x, x ∈ L → r * x ∈ L)

/-- A left ideal `L` of a non-unital ring `R` is modular (regular) and maximal if it is proper,
admits a right modular unit `u`, and no proper left ideal strictly contains `L`. -/
def IsModularMaximalLeftIdeal {R : Type*} [NonUnitalRing R] (L : Set R) : Prop :=
  IsLeftIdeal L ∧ L ≠ Set.univ ∧
  (∃ u : R, ∀ r : R, r - r * u ∈ L) ∧
  ∀ L' : Set R, IsLeftIdeal L' → L ⊆ L' → L' = L ∨ L' = Set.univ

/-- A two-sided ideal of a non-unital ring is (left-)primitive if it is the largest two-sided ideal
contained in a modular maximal left ideal (equivalently, the annihilator of an irreducible left
module). -/
def IsPrimitiveIdeal {R : Type*} [NonUnitalRing R] (P : TwoSidedIdeal R) : Prop :=
  ∃ L : Set R, IsModularMaximalLeftIdeal L ∧ ∀ a : R, a ∈ P ↔ ∀ r : R, a * r ∈ L

/-- A two-sided ideal of a non-unital ring is modular (regular) if the quotient admits a two-sided
unit representative. -/
def IsModularIdeal {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) : Prop :=
  ∃ u : R, ∀ a : R, a - a * u ∈ I ∧ a - u * a ∈ I

/-- Characterization of closed primitive ideals and structure of closed modular ideals of
`C₀(X, A)` for a locally compact Hausdorff space `X` and a `C*`-algebra `A` (MathOverflow 365240):
1. A closed two-sided ideal `P` of `C₀(X, A)` is primitive if and only if there exist `x ∈ X` and
   a closed primitive two-sided ideal `Q` of `A` such that `P = {f ∈ C₀(X, A) | f x ∈ Q}`
   (and `x`, `Q` are unique).
2. Every closed modular two-sided ideal `I` of `C₀(X, A)` is determined on a compact subset `K ⊆ X`
   by a family of proper closed modular two-sided ideals `I_x` of `A`, i.e.,
   `I = {f ∈ C₀(X, A) | ∀ x ∈ K, f x ∈ I_x}`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
      (A : Type) [NonUnitalCStarAlgebra A],
    (∀ P : TwoSidedIdeal C₀(X, A),
      (IsClosed (P : Set C₀(X, A)) ∧ IsPrimitiveIdeal P) ↔
        ∃ (x : X) (Q : TwoSidedIdeal A),
          IsClosed (Q : Set A) ∧ IsPrimitiveIdeal Q ∧
          (∀ f : C₀(X, A), f ∈ P ↔ f x ∈ Q) ∧
          (∀ (x' : X) (Q' : TwoSidedIdeal A),
            IsClosed (Q' : Set A) → IsPrimitiveIdeal Q' →
            (∀ f : C₀(X, A), f ∈ P ↔ f x' ∈ Q') → x' = x ∧ Q' = Q)) ∧
    (∀ I : TwoSidedIdeal C₀(X, A),
      IsClosed (I : Set C₀(X, A)) → IsModularIdeal I →
        ∃ (K : Set X) (Iseq : X → TwoSidedIdeal A),
          IsCompact K ∧
          (∀ x ∈ K, IsClosed (Iseq x : Set A) ∧ IsModularIdeal (Iseq x) ∧ Iseq x ≠ ⊤) ∧
          ∀ f : C₀(X, A), f ∈ I ↔ ∀ x ∈ K, f x ∈ Iseq x) := by
  sorry

end OMA.S_mo_365240
