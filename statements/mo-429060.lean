import Mathlib

/-! # Does the (Poincare) dual complex represent the same topology?
Source: https://mathoverflow.net/questions/429060 -/

namespace OMA.S_mo_429060

/-- The nonempty faces of an abstract simplicial complex. -/
structure Complex (V : Type*) where
  faces : Set (Finset V)
  nonempty : ∀ s ∈ faces, s.Nonempty
  hered : ∀ s ∈ faces, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ faces

abbrev Face {V : Type*} (K : Complex V) := {s // s ∈ K.faces}

def Point {V : Type*} (K : Complex V) :=
  {x : V → ℝ // (∀ v, 0 ≤ x v) ∧ ∃ s : Face K,
    (∀ v, v ∈ s.val ↔ 0 < x v) ∧ ∑ v ∈ s.val, x v = 1}

def simplex {V : Type*} {K : Complex V} (s : Face K) : Set (Point K) :=
  {x | ∀ v, v ∉ s.val → x.val v = 0}

/-- The closed barycentric dual block consists of points at which every vertex
of the face attains the largest barycentric coordinate. This is the region
spanned by the barycentres in chains of cofaces of the given face. -/
def block {V : Type*} {K : Complex V} (s : Face K) : Set (Point K) :=
  {x | ∀ v ∈ s.val, ∀ w, x.val w ≤ x.val v}

def simplexTopology {V : Type*} {K : Complex V} (s : Face K) : TopologicalSpace (simplex s) :=
  TopologicalSpace.induced (fun x => x.val.val) inferInstance

/-- Weak topology of the original simplicial realization. -/
def primal {V : Type*} (K : Complex V) : TopologicalSpace (Point K) :=
  ⨆ s : Face K, TopologicalSpace.coinduced (Subtype.val : simplex s → Point K)
    (simplexTopology s)

/-- The topology obtained by gluing the closed dual blocks along their common
subsets, with each block carrying its topology as an embedded block. -/
def dual {V : Type*} (K : Complex V) : TopologicalSpace (Point K) :=
  ⨆ s : Face K, TopologicalSpace.coinduced (Subtype.val : block s → Point K)
    (TopologicalSpace.induced Subtype.val (primal K))

/-- The barycentric identification is a homeomorphism. The topological
assertion even holds when the closed blocks are not necessarily balls. -/
theorem main : ∀ (V : Type*) (K : Complex V),
    ∃ h : @Homeomorph (Point K) (Point K) (dual K) (primal K),
      ∀ x, h x = x := by sorry

end OMA.S_mo_429060
