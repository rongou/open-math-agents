import Mathlib

/-!
# Prescribing the obstruction to extending a partial section

Source: https://mathoverflow.net/questions/306923

The disk is modeled by a cube, and φ is the characteristic map of the
cell on the cylinder. The argument is local to this characteristic map.
The usual homeomorphism from the centered cube to the Euclidean disk
rescales each ray by the ratio of the maximum norm to the Euclidean norm.
It commutes with multiplication by 1 - t and preserves the bottom and
lateral faces when applied to the horizontal factor. In centered
coordinates the contraction is exactly x ↦ (1 - t) • x.

The obstruction is the free homotopy class of the endpoint of a lift of
this radial contraction, in the fiber over the image of the center. In
a path-connected center fiber every class is attained. For general
fibers the criterion records the path component determined by a lift
of the prescribed section along the same radial contraction.
-/

open Set Topology unitInterval

noncomputable section

namespace OMA.S_mo_306923

abbrev Cube (n : ℕ) := Fin n → I
abbrev Cylinder (n : ℕ) := I × Cube n

/-- The boundary of the horizontal disk. -/
def rim (n : ℕ) : Set (Cube n) := {x | ∃ i, x i = 0 ∨ x i = 1}

/-- The prescribed bottom and lateral faces. -/
def horn (n : ℕ) : Set (Cylinder n) := {z | z.1 = 0 ∨ z.2 ∈ rim n}

/-- The entire boundary of the cylinder. -/
def boundary (n : ℕ) : Set (Cylinder n) := {z | z ∈ horn n ∨ z.1 = 1}

def hornInclusion (n : ℕ) : C(horn n, boundary n) :=
  ⟨fun z => ⟨z.1, Or.inl z.2⟩, continuous_subtype_val.subtype_mk _⟩

def corner (n : ℕ) : Cylinder n := (0, fun _ => 0)

def hornCorner (n : ℕ) : horn n := ⟨corner n, Or.inl rfl⟩

def boundaryCorner (n : ℕ) : boundary n := hornInclusion n (hornCorner n)

def midpoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

def center (n : ℕ) : Cylinder n := (midpoint, fun _ => midpoint)

def radialCoord (t x : I) : I :=
  ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) / 2, by
    have h : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    constructor
    · linarith [mul_nonneg h x.2.1, t.2.1]
    · linarith [mul_le_mul_of_nonneg_left x.2.2 h, t.2.1]⟩

/-- The radial contraction from the original point to the center. -/
def radial (n : ℕ) (t : I) (z : Cylinder n) : Cylinder n :=
  (radialCoord t z.1, fun i => radialCoord t (z.2 i))

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The relative open-box lifting property for cubical disks and the disk
homotopy lifting property on the cylinder, itself a disk of dimension n + 1.
Both are standard lifting properties of a Serre fibration. -/
def Serre (p : C(E, X)) : Prop :=
  (∀ (n : ℕ) (base : C(Cylinder n, X)) (partialLift : C(horn n, E)),
    (∀ z : horn n, p (partialLift z) = base z.1) →
      ∃ fullLift : C(Cylinder n, E),
        (∀ z, p (fullLift z) = base z) ∧
        (∀ z : horn n, fullLift z.1 = partialLift z)) ∧
  (∀ (n : ℕ) (base : C(I × Cylinder n, X)) (initial : C(Cylinder n, E)),
    (∀ z, p (initial z) = base (0, z)) →
      ∃ fullLift : C(I × Cylinder n, E),
        (∀ tz, p (fullLift tz) = base tz) ∧
        (∀ z, fullLift (0, z) = initial z))

abbrev Fiber (p : C(E, X)) (x : X) := {e : E // p e = x}

/-- A lift of the radial contraction on the faces with prescribed data. -/
structure HornLift {n : ℕ} (p : C(E, X)) (φ : C(Cylinder n, X))
    (s : C(horn n, E)) where
  lift : C(I × horn n, E)
  projects (t : I) (z : horn n) : p (lift (t, z)) = φ (radial n t z.1)
  initial (z : horn n) : lift (0, z) = s z

/-- A boundary section extends the given data and a lift of the radial
contraction ends with a representative of the specified class. -/
def Prescribes {n : ℕ} (p : C(E, X)) (φ : C(Cylinder n, X))
    (s : C(horn n, E)) (f : C(boundary n, Fiber p (φ (center n)))) : Prop :=
  ∃ (extended : C(boundary n, E)) (lift : C(I × boundary n, E))
    (g : C(boundary n, Fiber p (φ (center n)))),
    (∀ b, p (extended b) = φ b.1) ∧
    (∀ z, extended (hornInclusion n z) = s z) ∧
    (∀ t b, p (lift (t, b)) = φ (radial n t b.1)) ∧
    (∀ b, lift (0, b) = extended b) ∧
    (∀ b, lift (1, b) = (g b).1) ∧ g.Homotopic f

theorem main : ∀ {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)), Serre p →
    ∀ (n : ℕ) (φ : C(Cylinder n, X)) (s : C(horn n, E))
      (_hs : ∀ z : horn n, p (s z) = φ z.1)
      (f : C(boundary n, Fiber p (φ (center n)))),
      (Prescribes p φ s f ↔
        ∃ L : HornLift p φ s, ∃ h : p (L.lift (1, hornCorner n)) = φ (center n),
          Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩) ∧
      ((∀ a b : Fiber p (φ (center n)), Joined a b) → Prescribes p φ s f) := by
  sorry

end OMA.S_mo_306923
