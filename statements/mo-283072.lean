import Mathlib

/-!
# Continuous words as an initial monoid object

https://mathoverflow.net/questions/283072

Use monoids equipped with interpretations of unbroken paths, subject to
the local laws for cutting a path through an interior point and erasing
a length-zero path. Their tensor product is the amalgamated free product:
two interpretations are combined by identifying their common prescribed
elements. The initial internal monoid thus has the monoid freely presented
by the unbroken paths as its underlying ordinary monoid. The main assertion
identifies it with the geometric monoid for each of the two regularities.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Set
open scoped BigOperators NNReal

namespace OMA.S_mo_283072

abbrev Space (X : Type) := X → ℝ

/-- A Moore curve is represented by its constant extension outside its time interval. -/
structure Curve (X : Type) where
  time : ℝ≥0
  path : ℝ → Space X

def Curve.empty (X : Type) : Curve X := ⟨0, 0⟩

noncomputable def Curve.join {X : Type} (p q : Curve X) : Curve X :=
  ⟨p.time + q.time, fun t =>
    if t ≤ (p.time : ℝ) then p.path t else
      p.path p.time + q.path (t - p.time)⟩

def Velocity {X : Type} [Fintype X] (v : Space X) : Prop :=
  (∀ x, 0 ≤ v x) ∧ (∑ x, v x) = 1

/-- Each piece has the stated derivative constraint on its open interior.
In the linear model every closed interval contained in one piece is affine. -/
def RegularWith {X : Type} [Fintype X] (linear : Bool) (p : Curve X)
    (hasVelocity : Space X → ℝ → Prop) : Prop :=
  ∃ cuts : Finset ℝ,
    (∀ t ∈ Set.Ioo 0 (p.time : ℝ), t ∉ cuts →
      ∃ v, Velocity v ∧ hasVelocity v t) ∧
    (linear = true →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (p.time : ℝ) →
        (∀ c ∈ cuts, c ∉ Set.Ioo a b) →
        ∃ v : Space X, ∀ t ∈ Set.Icc a b, p.path t = p.path a + (t - a) • v)

def Regular {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  RegularWith linear p (HasDerivAt p.path)

/-- The source conditions use only values and derivatives on the time interval. -/
def IntervalAdmissible {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  ContinuousOn p.path (Set.Icc 0 (p.time : ℝ)) ∧ p.path 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 (p.time : ℝ), ∀ x, 0 ≤ p.path t x) ∧
    RegularWith linear p (HasDerivWithinAt p.path · (Set.Icc 0 (p.time : ℝ)))

/-- The paths of the source, parametrized by their durations and extended by
their two endpoint values. The breakpoints are witnesses, not word data. -/
def Admissible {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  Continuous p.path ∧
    (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧
    (∀ t x, 0 ≤ p.path t x) ∧ Regular linear p

abbrev Word (X : Type) [Fintype X] (linear : Bool) :=
  {p : Curve X // Admissible linear p}

/-- One unbroken piece on an interval. Endpoint differentiability is unnecessary. -/
def GoodOn {X : Type} [Fintype X] (linear : Bool) (f : ℝ → Space X) (a b : ℝ) : Prop :=
  (∀ t ∈ Ioo a b, ∃ v, Velocity v ∧ HasDerivAt f v t) ∧
  (linear = true → ∃ v : Space X, ∀ t ∈ Icc a b, f t = f a + (t - a) • v)

/-- The restriction to an interval, with both origins translated to zero. -/
noncomputable def slice {X : Type} (f : ℝ → Space X) (a b : ℝ) (h : a ≤ b) : Curve X :=
  ⟨⟨b - a, sub_nonneg.mpr h⟩, fun t => f (max a (min b (a + t))) - f a⟩

/-- The generators are single pieces, specified by local regularity. -/
def Piece {X : Type} [Fintype X] (linear : Bool) :=
  {p : Curve X // Continuous p.path ∧ (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧
    GoodOn linear p.path 0 p.time}

/-- The unit velocity along the coordinate of a letter. -/
noncomputable def axis {X : Type} (x : X) : Space X := by
  classical
  exact fun y => if x = y then 1 else 0

variable (X : Type) [Fintype X] (linear : Bool)

/-- The relations involve one piece at a time, with no global path equivalence. -/
inductive CutRelation : FreeMonoid (Piece (X := X) linear) →
    FreeMonoid (Piece (X := X) linear) → Prop
  | zero (p : Piece (X := X) linear) (h : p.val.time = 0) :
      CutRelation (FreeMonoid.of p) 1
  | cut (p l r : Piece (X := X) linear) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ p.val.time)
      (hl : l.val = slice p.val.path 0 s hs)
      (hr : r.val = slice p.val.path s p.val.time ht) :
      CutRelation (FreeMonoid.of p) (FreeMonoid.of l * FreeMonoid.of r)

abbrev Presented := PresentedMonoid (CutRelation X linear)

/-- An interpretation of the elementary curves satisfies the cut equations
when it agrees on the two sides of every generating relation. -/
def RespectsCuts (M : MonCat) (f : Piece (X := X) linear → M) : Prop :=
  ∀ a b, CutRelation X linear a b → FreeMonoid.lift f a = FreeMonoid.lift f b

abbrev PieceModels := Under (MonCat.of (Presented X linear))

noncomputable local instance pieceModelsMonoidal : MonoidalCategory (PieceModels X linear) :=
  monoidalOfHasFiniteCoproducts _

/-- The abstract generators and equations recover the actual parametrized
paths in both regularities, with the multiplication induced by concatenation. -/
theorem main :
    ∃ (I : Mon (PieceModels X linear)) (W : Monoid (Word X linear)),
      (∀ M : Mon (PieceModels X linear), ∃! f : I ⟶ M, True) ∧
      (∀ p q : Word X linear, (W.mul p q).val = p.val.join q.val) ∧
      (W.one.val = Curve.empty X) ∧
      (∃ e : letI := W; I.X.right ≃* Word X linear,
        ∀ p : Piece (X := X) linear,
          (e (I.X.hom (PresentedMonoid.of (CutRelation X linear) p))).val = p.val) ∧
      (∀ (M : MonCat) (f : Piece (X := X) linear → M), RespectsCuts X linear M f →
        ∃! k : I.X.right →* M, ∀ p,
          k (I.X.hom (PresentedMonoid.of (CutRelation X linear) p)) = f p) ∧
      (∃ j : letI := W; FreeMonoid X →* Word X linear,
        Function.Injective j ∧ ∀ x : X,
          (j (FreeMonoid.of x)).val.time = 1 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, (j (FreeMonoid.of x)).val.path t = t • axis x) ∧
      (∀ p q : Word X linear, p = q ↔
        p.val.time = q.val.time ∧
          ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t) ∧
      (∀ p, IntervalAdmissible linear p →
        ∃ q : Word X linear, q.val.time = p.time ∧
          ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t) ∧
      (∀ p : Word X linear, IntervalAdmissible linear p.val) := by
  sorry

end OMA.S_mo_283072
