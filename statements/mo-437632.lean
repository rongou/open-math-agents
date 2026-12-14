import Mathlib

open scoped NNReal

/-!
# Growth is not determined by coarse homotopy or coarse motives

Source: https://mathoverflow.net/questions/437632

The closed real ray and the closed real quadrant carry their usual metric
coarse structures (the sup and Euclidean metrics give the same entourages).
Use equality of integer parts in every coordinate as Roe's gauge. A packing
is exactly a family of points with pairwise distinct gauge cells.

For Norouzizadeh, Definition 3.1.1 uses the quadrant as coarse interval, with
the Euclidean radius as its projection and the coordinate axes as endpoints.
The cylinder is the fiber product over the ray. For Bunke and Engel,
Definition 3.21 and Corollary 4.5(4) of arXiv:1607.03657 identify the
flasqueness criterion and its consequence for the universal coarse motive.
The two examples satisfy this criterion with their metric bornologies.
-/

namespace OMA.S_mo_437632

abbrev Orthant (d : ℕ) := Fin d → ℝ≥0

/-- A relation in the bounded coarse structure of a metric space. -/
def Entourage {X : Type*} [PseudoMetricSpace X] (F : X → X → Prop) : Prop :=
  ∃ R : ℝ≥0, ∀ x y, F x y → dist x y ≤ R

/-- A coarse map for metric bornologies, tested on balls about fixed origins. -/
def Coarse {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (p : Y) (f : X → Y) : Prop :=
  (∀ R : ℝ≥0, ∃ S : ℝ≥0, ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ S) ∧
  (∀ R : ℝ≥0, ∃ S : ℝ≥0, ∀ x, dist (f x) p ≤ R → dist x o ≤ S)

noncomputable def cell {d : ℕ} (x : Orthant d) : Fin d → ℕ :=
  fun i => ⌊(x i : ℝ)⌋₊

/-- The controlled equivalence relation used as gauge in Roe's capacity. -/
def gauge {d : ℕ} (x y : Orthant d) : Prop := cell x = cell y

def Packing {d : ℕ} (S : Orthant d → Prop) (k : ℕ) : Prop :=
  ∃ a : Fin k → Orthant d, (∀ j, S (a j)) ∧
    ∀ i j, i ≠ j → ¬ gauge (a i) (a j)

/-- The successive powers of a relation, evaluated at a center. -/
def Walk {X : Type*} (F : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => y = x
  | n + 1, x, y => ∃ z, Walk F n x z ∧ F z y

/-- The cardinal growth comparison allows a uniform linear change of scale. -/
def Dominated (f g : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n, f n ≤ C * g (C * n + C) + C

/-- Roe's capacity is the largest size of a separated family. -/
def Capacity {d : ℕ} (S : Orthant d → Prop) (m : ℕ) : Prop :=
  IsGreatest {k | Packing S k} m

/-- A growth type is attained by an entourage and center, and bounds
the capacity growth of every entourage at every center. -/
def GrowthType (d : ℕ) (g : ℕ → ℕ) : Prop :=
  (∃ F : Orthant d → Orthant d → Prop, Entourage F ∧
    ∃ x, ∀ n, Capacity (Walk F n x) (g n)) ∧
  (∀ (F : Orthant d → Orthant d → Prop), Entourage F → ∀ x,
    ∃ f : ℕ → ℕ, (∀ n, Capacity (Walk F n x) (f n)) ∧ Dominated f g)

/-- Uniform bounds for the two images of a gauge ball required by Roe. -/
def UniformGauge (d : ℕ) : Prop :=
  Entourage (@gauge d) ∧
  ∀ (F : Orthant d → Orthant d → Prop), Entourage F →
    ∃ M : ℕ, ∀ x k,
      (Packing (fun y => ∃ z, gauge x z ∧ F z y) k → k ≤ M) ∧
      (Packing (fun y => ∃ z, gauge x z ∧ F y z) k → k ≤ M)

def projection (x : Orthant 2) : ℝ≥0 := x 0 + x 1

def includeRay (r : ℝ≥0) : Orthant 2 := ![r, 0]

/-- In the fiber product the interval's Euclidean radius is the indicated
basepoint projection. Squaring gives an equivalent equation on nonnegative radii. -/
def Cylinder {X : Type*} (p : X → ℝ≥0) :=
  { z : X × Orthant 2 // (z.2 0 : ℝ)^2 + (z.2 1 : ℝ)^2 = (p z.1 : ℝ)^2 }

instance {X : Type*} [PseudoMetricSpace X] (p : X → ℝ≥0) :
    PseudoMetricSpace (Cylinder p) :=
  inferInstanceAs (PseudoMetricSpace { _z : X × Orthant 2 // _ })

def firstEnd {X : Type*} (p : X → ℝ≥0) (x : X) : Cylinder p :=
  ⟨(x, ![p x, 0]), by simp⟩

def lastEnd {X : Type*} (p : X → ℝ≥0) (x : X) : Cylinder p :=
  ⟨(x, ![0, p x]), by simp⟩

/-- Coarse homotopy with exact endpoint maps, a sufficient form of
Norouzizadeh's endpoint condition up to closeness. -/
def Homotopy {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (q : Y) (p : X → ℝ≥0) (f g : X → Y) : Prop :=
  ∃ H : Cylinder p → Y, Coarse (firstEnd p o) q H ∧
    (∀ x, H (firstEnd p x) = f x) ∧ (∀ x, H (lastEnd p x) = g x)

/-- The three conditions on a flasque endomorphism in metric coordinates. -/
def Flasque {X : Type*} [PseudoMetricSpace X] (o : X) : Prop :=
  ∃ s : X → X, Coarse o o s ∧
    (∃ R : ℝ≥0, ∀ x, dist (s x) x ≤ R) ∧
    (∀ F : X → X → Prop, Entourage F →
      Entourage (fun x y => ∃ n a b, F a b ∧ x = s^[n] a ∧ y = s^[n] b)) ∧
    (∀ B : Set X, (∃ R : ℝ≥0, ∀ x ∈ B, dist x o ≤ R) →
      ∃ n : ℕ, ∀ x, s^[n] x ∉ B)

open CategoryTheory CategoryTheory.Limits

/-- The part of the Bunke--Engel construction needed on metric inputs.
Work on homotopy categories. C is the stage of coarsely invariant sheaves,
y is the image of Yoneda and e represents the empty space. D is the final
local category of motivic coarse spaces and T the stable category.
Remark 3.24 and Lemma 3.25 specify the generating arrows e → y X.
Locality is recorded on components of mapping spaces, which suffices to
detect isomorphisms. Further localizations (including u-continuity) are
allowed. The two adjunctions are reflection and suspension spectrum.
No vanishing or isomorphism of reflected objects is assumed. -/
structure MotivicPresentation (C D T : Type 2) [Category.{1} C] [Category.{1} D]
    [Category.{1} T] where
  y : (X : Type) → [MetricSpace X] → C
  e : C
  emptyInitial : IsInitial e
  L : C ⥤ D
  R : D ⥤ C
  reflectAdj : L ⊣ R
  localAt : ∀ (X : Type) [MetricSpace X] (o : X), Flasque o → ∀ A : D,
    Function.Bijective (fun f : y X ⟶ R.obj A => emptyInitial.to (y X) ≫ f)
  suspension : D ⥤ T
  loops : T ⥤ D
  stableAdj : suspension ⊣ loops

/-- The universal stable coarse motive, evaluated by the defining composite. -/
def motive {C D T : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} T]
    (P : MotivicPresentation C D T) (X : Type) [MetricSpace X] : T :=
  P.suspension.obj (P.L.obj (P.y X))

theorem main :
    UniformGauge 1 ∧ UniformGauge 2 ∧
    GrowthType 1 (fun n => n + 1) ∧ GrowthType 2 (fun n => (n + 1)^2) ∧
    ¬ Dominated (fun n => (n + 1)^2) (fun n => n + 1) ∧
    Coarse (0 : Orthant 2) 0 projection ∧ Coarse (0 : ℝ≥0) 0 includeRay ∧
    (∀ (u v r : ℝ≥0),
      ((u : ℝ)^2 + (v : ℝ)^2 = (r : ℝ)^2) ↔
        Real.sqrt ((u : ℝ)^2 + (v : ℝ)^2) = (r : ℝ)) ∧
    Homotopy (0 : ℝ≥0) 0 id (projection ∘ includeRay) id ∧
    (∃ H : Cylinder projection → Orthant 2,
      Coarse (firstEnd projection 0) 0 H ∧
      (∀ x, H (firstEnd projection x) = x) ∧
      (∀ x, H (lastEnd projection x) = includeRay (projection x)) ∧
      (∀ (r u v : ℝ≥0) (h : (u : ℝ)^2 + (v : ℝ)^2 = (projection (includeRay r) : ℝ)^2),
        H ⟨(includeRay r, ![u, v]), by simpa using h⟩ = includeRay r) ∧
      (∀ z, projection (H z) = projection z.1.1)) ∧
    Flasque (0 : Orthant 1) ∧ Flasque (0 : Orthant 2) ∧
    (∃ e : Orthant 1 ≃ᵢ ℝ≥0, e 0 = 0) ∧
    ∀ (C D T : Type 2) [Category.{1} C] [Category.{1} D] [Category.{1} T]
      [HasZeroMorphisms T] (P : MotivicPresentation C D T),
      IsZero (motive P (Orthant 1)) ∧ IsZero (motive P (Orthant 2)) ∧
      Nonempty (motive P (Orthant 1) ≅ motive P (Orthant 2)) ∧
      ¬ ∃ test : T → Prop, (∀ A B : T, (A ≅ B) → (test A ↔ test B)) ∧
        ∀ d : ℕ, 0 < d → ∀ g, GrowthType d g →
          (test (motive P (Orthant d)) ↔ Dominated g (fun n => n + 1)) := by
  sorry

end OMA.S_mo_437632
