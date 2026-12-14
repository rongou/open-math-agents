import Mathlib

/-!
# First cube theorem for homotopy cartesian squares?

Source: https://mathoverflow.net/questions/321968, asked by Alinas.
Credit: @evnsnclr

In a commutative cube, assume the left and rear faces are homotopy cartesian
and the top and bottom faces are homotopy pushouts. The claim is that the
front and right faces are homotopy cartesian.

The ambient category comes from the sentence specifying that compactly
generated weak Hausdorff spaces suffice. The left upper back corner mentioned
in the first hypothesis is the common initial vertex of the left and rear faces.
Horizontal arrows advance from left to right and rear to front, and vertical
arrows go from top to bottom.

The first hypothesis and Alinas's clarification use weak homotopy equivalences.
Following Shulman's Quillen-model-structure reading, the face conditions test
the canonical comparison maps on path components and all positive homotopy
groups at all source basepoints. The pullback comparison uses the constant
path supplied by commutativity in the compactly generated path-space model.
The pushout comparison collapses each interval in the double mapping cylinder
to the common image of its endpoints.

The numerical check enumerated 597 finite discrete cubes from bottom spans with
at most two points per vertex and fibers of size zero to two over the bottom
side vertices. Used the components of the two double mapping cylinder graphs
as the pushout vertices. Checked that both graphs were forests and compared
the front and right comparison maps with the corresponding sets of pullback
pairs, counting each pair with multiplicity. Excluded nine cyclic bottom
spans, whose cylinder graphs have nontrivial fundamental group.

Dylan Wilson identifies the result as Lemma 6.1.3.14 of Higher Topos Theory.
https://mathoverflow.net/questions/321968#comment803333_321968
-/

namespace OMA.S_mo_321968

open scoped Topology unitInterval

universe u

def IsCGWH (X : TopCat.{u}) : Prop :=
  CompactlyGeneratedSpace X ∧
    ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)

def homotopyGroupMap {X Y : TopCat.{u}} (f : C(X, Y)) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) := by
  unfold HomotopyGroup.Pi HomotopyGroup
  refine Quotient.map (fun p => ⟨f.comp p.val, fun y hy => congrArg f (p.property y hy)⟩) ?_
  intro p q hpq
  exact ContinuousMap.HomotopicRel.comp_continuousMap hpq f

def IsWeakHomotopyEquivalence {X Y : TopCat.{u}} (f : C(X, Y)) : Prop :=
  Function.Bijective
    (ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
      (fun {_ _} p => ZerothHomotopy.sound (p.map f.continuous))) ∧
    ∀ (n : ℕ), 0 < n → ∀ x : X, Function.Bijective (homotopyGroupMap f n x)

structure Square (A B C' D : TopCat.{u}) where
  ab : C(A, B)
  ac : C(A, C')
  bd : C(B, D)
  cd : C(C', D)
  comm : ∀ a : A, bd (ab a) = cd (ac a)

variable {A B C' D : TopCat.{u}}

abbrev PathPullback (bd : C(B, D)) (cd : C(C', D)) :=
  {p : B × C' × C(I, D) // p.2.2 0 = bd p.1 ∧ p.2.2 1 = cd p.2.1}

def pathPullback (bd : C(B, D)) (cd : C(C', D)) : TopCat.{u} :=
  @TopCat.of (PathPullback bd cd) (TopologicalSpace.compactlyGenerated.{u} _)

def Square.toPathPullback (s : Square A B C' D) (hA : CompactlyGeneratedSpace A) :
    C(A, pathPullback s.bd s.cd) := by
  letI := hA
  have hconst : Continuous (ContinuousMap.const I : D → C(I, D)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  let g : C(A, PathPullback s.bd s.cd) :=
    ⟨fun a => ⟨(s.ab a, s.ac a, ContinuousMap.const I (s.bd (s.ab a))), rfl, s.comm a⟩,
      by
        apply Continuous.subtype_mk
        exact s.ab.continuous.prodMk
          (s.ac.continuous.prodMk (hconst.comp
            (s.bd.continuous.comp s.ab.continuous)))⟩
  let rawTopology : TopologicalSpace (PathPullback s.bd s.cd) := inferInstance
  let topology := @TopologicalSpace.compactlyGenerated.{u, u} (PathPullback s.bd s.cd) rawTopology
  refine ⟨g, ?_⟩
  change Continuous[inferInstance, topology] (g : A → PathPullback s.bd s.cd)
  refine continuous_from_uCompactlyGeneratedSpace (tY := topology) g fun K k => ?_
  let probes := (S : CompHaus.{u}) ×
    @ContinuousMap S (PathPullback s.bd s.cd) inferInstance rawTopology
  let evaluate : (Σ i : probes, (i.1 : Type u)) → PathPullback s.bd s.cd :=
    fun ⟨i, x⟩ => i.2 x
  have hevaluate : Continuous[inferInstance, topology] evaluate :=
    continuous_coinduced_rng (f := evaluate)
  let probe : probes := ⟨K, @ContinuousMap.comp K A (PathPullback s.bd s.cd)
    inferInstance inferInstance rawTopology g k⟩
  exact hevaluate.comp (continuous_sigmaMk (i := probe))

def Square.IsHomotopyCartesian (s : Square A B C' D) : Prop :=
  ∃ hA : CompactlyGeneratedSpace A, IsWeakHomotopyEquivalence (s.toPathPullback hA)

inductive CylinderGlue (ab : C(A, B)) (ac : C(A, C')) :
    (B ⊕ (A × I) ⊕ C') → (B ⊕ (A × I) ⊕ C') → Prop
  | zero (a : A) : CylinderGlue ab ac (Sum.inr (Sum.inl (a, 0))) (Sum.inl (ab a))
  | one (a : A) : CylinderGlue ab ac (Sum.inr (Sum.inl (a, 1))) (Sum.inr (Sum.inr (ac a)))

def doubleMappingCylinder (ab : C(A, B)) (ac : C(A, C')) : TopCat.{u} :=
  TopCat.of (Quot (CylinderGlue ab ac))

def Square.fromDoubleMappingCylinder (s : Square A B C' D) :
    C(doubleMappingCylinder s.ab s.ac, D) := by
  let f : B ⊕ (A × I) ⊕ C' → D :=
    Sum.elim s.bd (Sum.elim (fun p => s.bd (s.ab p.1)) s.cd)
  have hf : Continuous f :=
    s.bd.continuous.sumElim
      (((s.bd.continuous.comp s.ab.continuous).comp continuous_fst).sumElim s.cd.continuous)
  have hglue : ∀ x y, CylinderGlue s.ab s.ac x y → f x = f y := by
    intro x y h
    cases h with
    | zero a => rfl
    | one a => exact s.comm a
  exact ⟨Quot.lift f hglue, continuous_quot_lift hglue hf⟩

def Square.IsHomotopyPushout (s : Square A B C' D) : Prop :=
  IsWeakHomotopyEquivalence s.fromDoubleMappingCylinder

structure Cube where
  upperA : TopCat.{u}
  upperB : TopCat.{u}
  upperC : TopCat.{u}
  upperD : TopCat.{u}
  lowerA : TopCat.{u}
  lowerB : TopCat.{u}
  lowerC : TopCat.{u}
  lowerD : TopCat.{u}
  top : Square upperA upperB upperC upperD
  bottom : Square lowerA lowerB lowerC lowerD
  downA : C(upperA, lowerA)
  downB : C(upperB, lowerB)
  downC : C(upperC, lowerC)
  downD : C(upperD, lowerD)
  rearComm : ∀ a : upperA, downB (top.ab a) = bottom.ab (downA a)
  leftComm : ∀ a : upperA, downC (top.ac a) = bottom.ac (downA a)
  rightComm : ∀ b : upperB, downD (top.bd b) = bottom.bd (downB b)
  frontComm : ∀ c : upperC, downD (top.cd c) = bottom.cd (downC c)

def Cube.left (c : Cube.{u}) : Square c.upperA c.upperC c.lowerA c.lowerC :=
  ⟨c.top.ac, c.downA, c.downC, c.bottom.ac, c.leftComm⟩

def Cube.rear (c : Cube.{u}) : Square c.upperA c.upperB c.lowerA c.lowerB :=
  ⟨c.top.ab, c.downA, c.downB, c.bottom.ab, c.rearComm⟩

def Cube.front (c : Cube.{u}) : Square c.upperC c.upperD c.lowerC c.lowerD :=
  ⟨c.top.cd, c.downC, c.downD, c.bottom.cd, c.frontComm⟩

def Cube.right (c : Cube.{u}) : Square c.upperB c.upperD c.lowerB c.lowerD :=
  ⟨c.top.bd, c.downB, c.downD, c.bottom.bd, c.rightComm⟩

def Cube.HasCGWHVertices (c : Cube.{u}) : Prop :=
  ∀ X ∈ [c.upperA, c.upperB, c.upperC, c.upperD, c.lowerA, c.lowerB, c.lowerC, c.lowerD],
    IsCGWH X

theorem main :
    ∀ (c : Cube.{u}), c.HasCGWHVertices →
      c.left.IsHomotopyCartesian → c.rear.IsHomotopyCartesian →
      c.bottom.IsHomotopyPushout → c.top.IsHomotopyPushout →
      c.front.IsHomotopyCartesian ∧ c.right.IsHomotopyCartesian := by
  sorry

end OMA.S_mo_321968
