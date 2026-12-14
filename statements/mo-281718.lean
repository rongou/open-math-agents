import Mathlib

namespace OMA.S_mo_281718

universe u

open Topology

abbrev Coord (r : ℕ) := Fin r → ℂ

structure ComplexBundle (X : Type u) [TopologicalSpace X] where
  rank : X → ℕ
  topology : TopologicalSpace (Σ x : X, Coord (rank x))
  continuous_proj : @Continuous _ X topology _ Sigma.fst
  locallyTrivial : ∀ x : X, ∃ (U : Set X) (_ : IsOpen U) (_ : x ∈ U) (r : ℕ)
      (e : @Homeomorph {p : (Σ y : X, Coord (rank y)) // p.1 ∈ U}
        (U × Coord r) (TopologicalSpace.induced Subtype.val topology) inferInstance),
      ∃ l : ∀ y : U, Coord (rank y.val) ≃ₗ[ℂ] Coord r,
        ∀ p, e p = (⟨p.val.1, p.property⟩, l ⟨p.val.1, p.property⟩ p.val.2)

variable {X : Type u} [TopologicalSpace X]

abbrev ComplexBundle.Fiber (E : ComplexBundle X) (x : X) := Coord (E.rank x)

abbrev ComplexBundle.Total (E : ComplexBundle X) := Σ x : X, E.Fiber x

abbrev ComplexBundle.TotalOn (E : ComplexBundle X) (U : Set X) :=
  {p : E.Total // p.1 ∈ U}

def ComplexBundle.ContinuousOnTotal {E F : ComplexBundle X} {U : Set X}
    (f : ∀ x : U, E.Fiber x.val →ₗ[ℂ] F.Fiber x.val) : Prop :=
  @Continuous (E.TotalOn U) F.Total
    (TopologicalSpace.induced Subtype.val E.topology) F.topology
    (fun p => ⟨p.val.1, f ⟨p.val.1, p.property⟩ p.val.2⟩)

structure ComplexBundle.Iso (E F : ComplexBundle X) where
  fiber : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x
  inducing : @Topology.IsInducing E.Total F.Total E.topology F.topology
    (fun p => ⟨p.1, fiber p.1 p.2⟩)

structure ComplexBundle.SumIso (G E F : ComplexBundle X) where
  fiber : ∀ x, G.Fiber x ≃ₗ[ℂ] E.Fiber x × F.Fiber x
  inducing : @Topology.IsInducing G.Total (E.Total × F.Total)
    G.topology (@instTopologicalSpaceProd _ _ E.topology F.topology)
    (fun p => (⟨p.1, (fiber p.1 p.2).1⟩, ⟨p.1, (fiber p.1 p.2).2⟩))

def kRelations (X : Type u) [TopologicalSpace X] :
    Set (FreeAbelianGroup (ComplexBundle X)) :=
  {r | (∃ E F : ComplexBundle X, Nonempty (E.Iso F) ∧
      r = FreeAbelianGroup.of E - FreeAbelianGroup.of F) ∨
    (∃ G E F : ComplexBundle X, Nonempty (G.SumIso E F) ∧
      r = FreeAbelianGroup.of G - (FreeAbelianGroup.of E + FreeAbelianGroup.of F))}

abbrev kGroup (X : Type u) [TopologicalSpace X] :=
  FreeAbelianGroup (ComplexBundle X) ⧸ AddSubgroup.closure (kRelations X)

noncomputable def kRank (p : X) : kGroup X →+ ℤ :=
  QuotientAddGroup.lift (AddSubgroup.closure (kRelations X))
    (FreeAbelianGroup.lift fun E : ComplexBundle X => (E.rank p : ℤ)) (by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ (⟨E, F, ⟨e⟩, rfl⟩ | ⟨G, E, F, ⟨e⟩, rfl⟩)
      · have hr : E.rank p = F.rank p := by
          simpa [ComplexBundle.Fiber, Coord] using (e.fiber p).finrank_eq
        simp [hr]
      · have hr : G.rank p = E.rank p + F.rank p := by
          simpa [ComplexBundle.Fiber, Coord, Module.finrank_prod] using (e.fiber p).finrank_eq
        simp [hr])

noncomputable abbrev reducedK (p : X) := (kRank p).ker

structure BundleSequence (X : Type u) [TopologicalSpace X] (m : ℕ) where
  bundle : Fin (m + 2) → ComplexBundle X
  compactSet : Set X
  isCompact : IsCompact compactSet
  differential : ∀ (i : Fin (m + 1)) (x : ↥compactSetᶜ),
    (bundle i.castSucc).Fiber x.val →ₗ[ℂ] (bundle i.succ).Fiber x.val
  continuous_differential : ∀ i, ComplexBundle.ContinuousOnTotal (differential i)
  injective_first : ∀ x, Function.Injective (differential 0 x)
  exact_middle : ∀ (i : Fin m) x,
    Function.Exact (differential i.castSucc x) (differential i.succ x)
  surjective_last : ∀ x, Function.Surjective (differential (Fin.last m) x)

variable {m : ℕ}

def BundleSequence.Isomorphic (E F : BundleSequence X m) : Prop :=
  ∃ (e : ∀ i, (E.bundle i).Iso (F.bundle i)) (K : Set X), IsCompact K ∧
    ∀ (x : X), x ∉ K → ∀ (hE : x ∉ E.compactSet) (hF : x ∉ F.compactSet)
      (i : Fin (m + 1)) (v : (E.bundle i.castSucc).Fiber x),
      (e i.succ).fiber x (E.differential i ⟨x, hE⟩ v) =
        F.differential i ⟨x, hF⟩ ((e i.castSucc).fiber x v)

def BundleSequence.IsSum (G E F : BundleSequence X m) : Prop :=
  ∃ (e : ∀ i, (G.bundle i).SumIso (E.bundle i) (F.bundle i)) (K : Set X), IsCompact K ∧
    ∀ (x : X), x ∉ K →
      ∀ (hG : x ∉ G.compactSet) (hE : x ∉ E.compactSet) (hF : x ∉ F.compactSet)
        (i : Fin (m + 1)) (v : (G.bundle i.castSucc).Fiber x),
        (e i.succ).fiber x (G.differential i ⟨x, hG⟩ v) =
          (E.differential i ⟨x, hE⟩ ((e i.castSucc).fiber x v).1,
           F.differential i ⟨x, hF⟩ ((e i.castSucc).fiber x v).2)

def BundleSequence.IsElementary (E : BundleSequence X m) : Prop :=
  ∃ (i : Fin (m + 1)) (e : (E.bundle i.castSucc).Iso (E.bundle i.succ))
    (K : Set X), IsCompact K ∧
    (∀ (j : Fin (m + 2)), j ≠ i.castSucc → j ≠ i.succ → ∀ x, (E.bundle j).rank x = 0) ∧
    ∀ (x : X), x ∉ K → ∀ (hE : x ∉ E.compactSet) (v : (E.bundle i.castSucc).Fiber x),
      E.differential i ⟨x, hE⟩ v = e.fiber x v

def BundleSequence.Stabilizes (E F : BundleSequence X m) : Prop :=
  E.Isomorphic F ∨ ∃ P : BundleSequence X m, P.IsElementary ∧ F.IsSum E P

abbrev lClasses (X : Type u) [TopologicalSpace X] (m : ℕ) :=
  Quot (@BundleSequence.Stabilizes X _ m)

def lAdd (a b c : lClasses X m) : Prop :=
  ∃ E F G : BundleSequence X m,
    Quot.mk BundleSequence.Stabilizes E = a ∧
    Quot.mk BundleSequence.Stabilizes F = b ∧
    Quot.mk BundleSequence.Stabilizes G = c ∧ G.IsSum E F

/--
Adam Wegert, https://mathoverflow.net/questions/281718.

For every locally compact Hausdorff space and every positive sequence length,
the compactly supported sequence group is isomorphic under direct sum to the
reduced complex K-group of the one-point compactification.

The sentence introducing `K(X)` for `Y = ∅` specifies reduced K-theory at
infinity. We use the Hausdorff convention for this compactification. For compact
spaces the point at infinity is isolated. Following the question's notation
`K`, the bundles are complex. Their finite rank may vary locally. The reduced
group is the kernel of the rank at the basepoint on the Grothendieck group.
Each bundle fiber is coordinatized by a copy of complex Euclidean space, with
local triviality imposed on the total-space topology.

The sentence referring to sequences exact out of a compact set uses the
construction in Lawson and Michelsohn, Spin Geometry, Chapter I, §9, pp. 64–67.
For `n = m + 1` there are `n + 1` bundle terms on the whole space and
`n` arrows on the complement of a compact set. Exactness includes the two
endpoints. Arrows are compared on a common complement after enlarging the
compact set. The quotient identifies isomorphic sequences and allows adding
elementary adjacent identity pairs. The graph `lAdd` records direct sum on
these classes. The bijection preserves and reflects that graph.
https://djvu.online/file/6BtLPauD7Ucil

For a finite discrete base of one or two points, the rank calculation was
checked for lengths 1 through 4 and term ranks 0 through 3. Alternating
rank was unchanged by adding adjacent rank-one pairs. The resulting
pointwise integers were compared with virtual rank differences on the
compactification with rank difference zero at infinity.

At length two, splitting outside some compact set is invariant under
elementary stabilization and passes to direct summands. For the
complexification of Speyer's nonsplit real extension on the Prüfer
surface, pullback to the product with the real line preserves the
obstruction on a whole slice outside each compact set. This gives a
candidate obstruction to additive inverses.
https://math.stackexchange.com/questions/2857348/examples-for-short-exact-sequences-of-real-vector-bundles-that-dont-split

Not stated here: whether the specific difference element construction in
Atiyah, Bott and Shapiro supplies the isomorphism, which is the second question.
-/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (m : ℕ), ∃ e : lClasses X m ≃ reducedK (OnePoint.infty : OnePoint X),
      ∀ a b c, lAdd a b c ↔ e a + e b = e c := by
  sorry

end OMA.S_mo_281718
