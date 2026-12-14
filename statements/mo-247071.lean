import Mathlib.Logic.Relation

namespace OMA.S_mo_247071

universe u

/-!
# Exponentiable Strict 2-Functors in `2-Cat` (MathOverflow 247071)

We formalize the theory of exponentiable morphisms in the 1-category `2-Cat` of small strict
2-categories and strict 2-functors (diagrammatic composition order `f ; g` for 1-cells and
`α ; β` for vertical/horizontal composition of 2-cells):

1. **Necessary Condition 1 (1-Cell Giraud–Conduché)**: If a strict 2-functor `P : E -> B` is
   exponentiable in `2-Cat`, then its underlying 1-functor satisfies the Giraud–Conduché lifting
   of 1-cell factorizations, unique up to finite zigzags of 1-cells in the fiber over the middle
   object.
2. **Necessary Condition 2 (Local Vertical 2-Cell Giraud–Conduché)**: If `P : E -> B` is
   exponentiable in `2-Cat`, then every hom-category functor `P_{e0, e1} : E(e0, e1) -> B(Pe0, Pe1)`
   satisfies the Giraud–Conduché lifting of vertical 2-cell factorizations, unique up to finite
   zigzags of fiber 2-cells over the identity of the middle 1-cell.
3. **Counterexample (1-Cell + Local Vertical 2-Cell Conduché Is Strictly Insufficient)**: There
   exists an explicit strict 2-functor `P : E -> B` (over the whiskering pasting `G1 ∪_{G0} G2`)
   that satisfies both the 1-cell Giraud–Conduché condition and the local vertical 2-cell
   Giraud–Conduché condition on every hom-category, yet is NOT exponentiable in `2-Cat`.
4. **Exact Characterization for Locally Discrete 2-Categories**: For any 1-functor `F : C -> D`,
   the locally discrete strict 2-functor `disc2Functor F : disc2Cat C -> disc2Cat D` is
   exponentiable in `2-Cat` if and only if `F` is a Giraud–Conduché functor in `Cat`.
5. **Sufficient 2-Dimensional Class (Discrete 2-Opfibrations)**: Every discrete 2-opfibration
   `P : E -> B` (unique lifting of 1-cells and 2-cells from a given source) is exponentiable in
   `2-Cat`.
-/

/-- A small strict 2-category in explicit source/target (globular) presentation, using
diagrammatic composition order (`comp1 f g` composes `f : x -> y` then `g : y -> z`). -/
structure Strict2Cat where
  Obj : Type u
  Cell1 : Type u
  Cell2 : Type u
  src1 : Cell1 → Obj
  tgt1 : Cell1 → Obj
  id1 : Obj → Cell1
  comp1 : (f g : Cell1) → tgt1 f = src1 g → Cell1
  src1_id : ∀ x, src1 (id1 x) = x
  tgt1_id : ∀ x, tgt1 (id1 x) = x
  src1_comp : ∀ f g h, src1 (comp1 f g h) = src1 f
  tgt1_comp : ∀ f g h, tgt1 (comp1 f g h) = tgt1 g
  id1_comp : ∀ f h, comp1 (id1 (src1 f)) f h = f
  comp1_id : ∀ f h, comp1 f (id1 (tgt1 f)) h = f
  comp1_assoc : ∀ f g k h1 h2 h3 h4,
    comp1 (comp1 f g h1) k h2 = comp1 f (comp1 g k h3) h4
  src2 : Cell2 → Cell1
  tgt2 : Cell2 → Cell1
  src1_src2_eq_tgt2 : ∀ α, src1 (src2 α) = src1 (tgt2 α)
  tgt1_src2_eq_tgt2 : ∀ α, tgt1 (src2 α) = tgt1 (tgt2 α)
  id2 : Cell1 → Cell2
  vcomp : (α β : Cell2) → tgt2 α = src2 β → Cell2
  hcomp : (α β : Cell2) → tgt1 (src2 α) = src1 (src2 β) → Cell2
  src2_id : ∀ f, src2 (id2 f) = f
  tgt2_id : ∀ f, tgt2 (id2 f) = f
  src2_vcomp : ∀ α β h, src2 (vcomp α β h) = src2 α
  tgt2_vcomp : ∀ α β h, tgt2 (vcomp α β h) = tgt2 β
  id2_vcomp : ∀ α h, vcomp (id2 (src2 α)) α h = α
  vcomp_id2 : ∀ α h, vcomp α (id2 (tgt2 α)) h = α
  vcomp_assoc : ∀ α β γ h1 h2 h3 h4,
    vcomp (vcomp α β h1) γ h2 = vcomp α (vcomp β γ h3) h4
  src2_hcomp : ∀ α β h, src2 (hcomp α β h) = comp1 (src2 α) (src2 β) h
  tgt2_hcomp : ∀ α β h h', tgt2 (hcomp α β h) = comp1 (tgt2 α) (tgt2 β) h'
  hcomp_id2 : ∀ f g h h', hcomp (id2 f) (id2 g) h = id2 (comp1 f g h')
  id2_id1_hcomp : ∀ α h, hcomp (id2 (id1 (src1 (src2 α)))) α h = α
  hcomp_id2_id1 : ∀ α h, hcomp α (id2 (id1 (tgt1 (src2 α)))) h = α
  hcomp_assoc : ∀ α β γ h1 h2 h3 h4,
    hcomp (hcomp α β h1) γ h2 = hcomp α (hcomp β γ h3) h4
  interchange : ∀ α1 α2 β1 β2 hα hβ h1 h2 h3 h4,
    hcomp (vcomp α1 α2 hα) (vcomp β1 β2 hβ) h1 =
    vcomp (hcomp α1 β1 h2) (hcomp α2 β2 h3) h4

/-- A strict 2-functor between small strict 2-categories. -/
structure Strict2Functor (C D : Strict2Cat.{u}) where
  mapObj : C.Obj → D.Obj
  map1 : C.Cell1 → D.Cell1
  map2 : C.Cell2 → D.Cell2
  map1_src : ∀ f, D.src1 (map1 f) = mapObj (C.src1 f)
  map1_tgt : ∀ f, D.tgt1 (map1 f) = mapObj (C.tgt1 f)
  map1_id : ∀ x, map1 (C.id1 x) = D.id1 (mapObj x)
  map1_comp : ∀ f g h h', map1 (C.comp1 f g h) = D.comp1 (map1 f) (map1 g) h'
  map2_src : ∀ α, D.src2 (map2 α) = map1 (C.src2 α)
  map2_tgt : ∀ α, D.tgt2 (map2 α) = map1 (C.tgt2 α)
  map2_id : ∀ f, map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ α β h h', map2 (C.vcomp α β h) = D.vcomp (map2 α) (map2 β) h'
  map2_hcomp : ∀ α β h h', map2 (C.hcomp α β h) = D.hcomp (map2 α) (map2 β) h'

/-- Composition of strict 2-functors (`F` followed by `G`, written `comp2Fun F G`). -/
def comp2Fun {C D E : Strict2Cat.{u}} (F : Strict2Functor C D) (G : Strict2Functor D E) :
    Strict2Functor C E where
  mapObj x := G.mapObj (F.mapObj x)
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map1_src f := by rw [G.map1_src, F.map1_src]
  map1_tgt f := by rw [G.map1_tgt, F.map1_tgt]
  map1_id x := by rw [F.map1_id, G.map1_id]
  map1_comp f g h h' := by
    have hD : D.tgt1 (F.map1 f) = D.src1 (F.map1 g) := by rw [F.map1_tgt, F.map1_src, h]
    rw [F.map1_comp f g h hD, G.map1_comp (F.map1 f) (F.map1 g) hD h']
  map2_src α := by rw [G.map2_src, F.map2_src]
  map2_tgt α := by rw [G.map2_tgt, F.map2_tgt]
  map2_id f := by rw [F.map2_id, G.map2_id]
  map2_vcomp α β h h' := by
    have hD : D.tgt2 (F.map2 α) = D.src2 (F.map2 β) := by rw [F.map2_tgt, F.map2_src, h]
    rw [F.map2_vcomp α β h hD, G.map2_vcomp (F.map2 α) (F.map2 β) hD h']
  map2_hcomp α β h h' := by
    have hD : D.tgt1 (D.src2 (F.map2 α)) = D.src1 (D.src2 (F.map2 β)) := by
      rw [F.map2_src, F.map2_src, F.map1_tgt, F.map1_src, h]
    rw [F.map2_hcomp α β h hD, G.map2_hcomp (F.map2 α) (F.map2 β) hD h']

/-- An object in the slice category `2-Cat / B`. -/
structure Slice2Obj (B : Strict2Cat.{u}) where
  dom : Strict2Cat.{u}
  proj : Strict2Functor dom B

/-- A morphism in the slice category `2-Cat / B` from `X` to `Y`. -/
structure Slice2Hom {B : Strict2Cat.{u}} (X Y : Slice2Obj B) where
  functor : Strict2Functor X.dom Y.dom
  comm : comp2Fun functor Y.proj = X.proj

/-- Composition of morphisms in `2-Cat / B`. -/
def compSlice2Hom {B : Strict2Cat.{u}} {X Y Z : Slice2Obj B}
    (f : Slice2Hom X Y) (g : Slice2Hom Y Z) : Slice2Hom X Z where
  functor := comp2Fun f.functor g.functor
  comm := by
    have h : comp2Fun (comp2Fun f.functor g.functor) Z.proj =
        comp2Fun f.functor (comp2Fun g.functor Z.proj) := rfl
    rw [h, g.comm, f.comm]

/-- Pullback strict 2-category `E ×_B Y` along `P : E -> B` and `Q : Y -> B`. -/
def Pullback2Cat {E B Y : Strict2Cat.{u}}
    (P : Strict2Functor E B) (Q : Strict2Functor Y B) : Strict2Cat.{u} where
  Obj := { p : E.Obj × Y.Obj // P.mapObj p.1 = Q.mapObj p.2 }
  Cell1 := { p : E.Cell1 × Y.Cell1 // P.map1 p.1 = Q.map1 p.2 }
  Cell2 := { p : E.Cell2 × Y.Cell2 // P.map2 p.1 = Q.map2 p.2 }
  src1 f := ⟨(E.src1 f.1.1, Y.src1 f.1.2), by
    rw [← P.map1_src, ← Q.map1_src, f.2]⟩
  tgt1 f := ⟨(E.tgt1 f.1.1, Y.tgt1 f.1.2), by
    rw [← P.map1_tgt, ← Q.map1_tgt, f.2]⟩
  id1 x := ⟨(E.id1 x.1.1, Y.id1 x.1.2), by
    rw [P.map1_id, Q.map1_id, x.2]⟩
  comp1 f g h :=
    have hE : E.tgt1 f.1.1 = E.src1 g.1.1 := congrArg (fun p => p.1.1) h
    have hY : Y.tgt1 f.1.2 = Y.src1 g.1.2 := congrArg (fun p => p.1.2) h
    ⟨(E.comp1 f.1.1 g.1.1 hE, Y.comp1 f.1.2 g.1.2 hY), by
      have hB : B.tgt1 (P.map1 f.1.1) = B.src1 (P.map1 g.1.1) := by
        rw [P.map1_tgt, P.map1_src, hE]
      have hB' : B.tgt1 (Q.map1 f.1.2) = B.src1 (Q.map1 g.1.2) := by
        rw [Q.map1_tgt, Q.map1_src, hY]
      rw [P.map1_comp f.1.1 g.1.1 hE hB, Q.map1_comp f.1.2 g.1.2 hY hB']
      have hf := f.2; have hg := g.2
      revert hB hB'; rw [hf, hg]; intros; rfl⟩
  src1_id x := Subtype.ext (Prod.ext (E.src1_id x.1.1) (Y.src1_id x.1.2))
  tgt1_id x := Subtype.ext (Prod.ext (E.tgt1_id x.1.1) (Y.tgt1_id x.1.2))
  src1_comp f g h := Subtype.ext (Prod.ext (E.src1_comp _ _ _) (Y.src1_comp _ _ _))
  tgt1_comp f g h := Subtype.ext (Prod.ext (E.tgt1_comp _ _ _) (Y.tgt1_comp _ _ _))
  id1_comp f h := Subtype.ext (Prod.ext (E.id1_comp _ _) (Y.id1_comp _ _))
  comp1_id f h := Subtype.ext (Prod.ext (E.comp1_id _ _) (Y.comp1_id _ _))
  comp1_assoc f g k h1 h2 h3 h4 :=
    Subtype.ext (Prod.ext (E.comp1_assoc _ _ _ _ _ _ _) (Y.comp1_assoc _ _ _ _ _ _ _))
  src2 α := ⟨(E.src2 α.1.1, Y.src2 α.1.2), by
    rw [← P.map2_src, ← Q.map2_src, α.2]⟩
  tgt2 α := ⟨(E.tgt2 α.1.1, Y.tgt2 α.1.2), by
    rw [← P.map2_tgt, ← Q.map2_tgt, α.2]⟩
  src1_src2_eq_tgt2 α := Subtype.ext (Prod.ext (E.src1_src2_eq_tgt2 α.1.1) (Y.src1_src2_eq_tgt2 α.1.2))
  tgt1_src2_eq_tgt2 α := Subtype.ext (Prod.ext (E.tgt1_src2_eq_tgt2 α.1.1) (Y.tgt1_src2_eq_tgt2 α.1.2))
  id2 f := ⟨(E.id2 f.1.1, Y.id2 f.1.2), by
    rw [P.map2_id, Q.map2_id, f.2]⟩
  vcomp α β h :=
    have hE : E.tgt2 α.1.1 = E.src2 β.1.1 := congrArg (fun p => p.1.1) h
    have hY : Y.tgt2 α.1.2 = Y.src2 β.1.2 := congrArg (fun p => p.1.2) h
    ⟨(E.vcomp α.1.1 β.1.1 hE, Y.vcomp α.1.2 β.1.2 hY), by
      have hB : B.tgt2 (P.map2 α.1.1) = B.src2 (P.map2 β.1.1) := by
        rw [P.map2_tgt, P.map2_src, hE]
      have hB' : B.tgt2 (Q.map2 α.1.2) = B.src2 (Q.map2 β.1.2) := by
        rw [Q.map2_tgt, Q.map2_src, hY]
      rw [P.map2_vcomp α.1.1 β.1.1 hE hB, Q.map2_vcomp α.1.2 β.1.2 hY hB']
      have hα := α.2; have hβ := β.2
      revert hB hB'; rw [hα, hβ]; intros; rfl⟩
  hcomp α β h :=
    have hE : E.tgt1 (E.src2 α.1.1) = E.src1 (E.src2 β.1.1) := congrArg (fun p => p.1.1) h
    have hY : Y.tgt1 (Y.src2 α.1.2) = Y.src1 (Y.src2 β.1.2) := congrArg (fun p => p.1.2) h
    ⟨(E.hcomp α.1.1 β.1.1 hE, Y.hcomp α.1.2 β.1.2 hY), by
      have hB : B.tgt1 (B.src2 (P.map2 α.1.1)) = B.src1 (B.src2 (P.map2 β.1.1)) := by
        rw [P.map2_src, P.map2_src, P.map1_tgt, P.map1_src, hE]
      have hB' : B.tgt1 (B.src2 (Q.map2 α.1.2)) = B.src1 (B.src2 (Q.map2 β.1.2)) := by
        rw [Q.map2_src, Q.map2_src, Q.map1_tgt, Q.map1_src, hY]
      rw [P.map2_hcomp α.1.1 β.1.1 hE hB, Q.map2_hcomp α.1.2 β.1.2 hY hB']
      have hα := α.2; have hβ := β.2
      revert hB hB'; rw [hα, hβ]; intros; rfl⟩
  src2_id f := Subtype.ext (Prod.ext (E.src2_id f.1.1) (Y.src2_id f.1.2))
  tgt2_id f := Subtype.ext (Prod.ext (E.tgt2_id f.1.1) (Y.tgt2_id f.1.2))
  src2_vcomp α β h := Subtype.ext (Prod.ext (E.src2_vcomp _ _ _) (Y.src2_vcomp _ _ _))
  tgt2_vcomp α β h := Subtype.ext (Prod.ext (E.tgt2_vcomp _ _ _) (Y.tgt2_vcomp _ _ _))
  id2_vcomp α h := Subtype.ext (Prod.ext (E.id2_vcomp _ _) (Y.id2_vcomp _ _))
  vcomp_id2 α h := Subtype.ext (Prod.ext (E.vcomp_id2 _ _) (Y.vcomp_id2 _ _))
  vcomp_assoc α β γ h1 h2 h3 h4 :=
    Subtype.ext (Prod.ext (E.vcomp_assoc _ _ _ _ _ _ _) (Y.vcomp_assoc _ _ _ _ _ _ _))
  src2_hcomp α β h := Subtype.ext (Prod.ext (E.src2_hcomp _ _ _) (Y.src2_hcomp _ _ _))
  tgt2_hcomp α β h h' := Subtype.ext (Prod.ext (E.tgt2_hcomp _ _ _ _) (Y.tgt2_hcomp _ _ _ _))
  hcomp_id2 f g h h' := Subtype.ext (Prod.ext (E.hcomp_id2 _ _ _ _) (Y.hcomp_id2 _ _ _ _))
  id2_id1_hcomp α h := Subtype.ext (Prod.ext (E.id2_id1_hcomp _ _) (Y.id2_id1_hcomp _ _))
  hcomp_id2_id1 α h := Subtype.ext (Prod.ext (E.hcomp_id2_id1 _ _) (Y.hcomp_id2_id1 _ _))
  hcomp_assoc α β γ h1 h2 h3 h4 :=
    Subtype.ext (Prod.ext (E.hcomp_assoc _ _ _ _ _ _ _) (Y.hcomp_assoc _ _ _ _ _ _ _))
  interchange α1 α2 β1 β2 hα hβ h1 h2 h3 h4 :=
    Subtype.ext (Prod.ext (E.interchange _ _ _ _ _ _ _ _ _ _) (Y.interchange _ _ _ _ _ _ _ _ _ _))

/-- Pullback functor `P^* : 2-Cat / B -> 2-Cat / E` on objects. -/
def pullback2Obj {E B : Strict2Cat.{u}} (P : Strict2Functor E B) (Y : Slice2Obj B) :
    Slice2Obj E where
  dom := Pullback2Cat P Y.proj
  proj :=
    { mapObj := fun p => p.1.1
      map1 := fun p => p.1.1
      map2 := fun p => p.1.1
      map1_src := fun _ => rfl
      map1_tgt := fun _ => rfl
      map1_id := fun _ => rfl
      map1_comp := fun _ _ _ _ => rfl
      map2_src := fun _ => rfl
      map2_tgt := fun _ => rfl
      map2_id := fun _ => rfl
      map2_vcomp := fun _ _ _ _ => rfl
      map2_hcomp := fun _ _ _ _ => rfl }

/-- Pullback functor `P^* : 2-Cat / B -> 2-Cat / E` on morphisms. -/
def pullback2Map {E B : Strict2Cat.{u}} (P : Strict2Functor E B) {Y Z : Slice2Obj B}
    (H : Slice2Hom Y Z) : Slice2Hom (pullback2Obj P Y) (pullback2Obj P Z) where
  functor :=
    { mapObj := fun p => ⟨(p.1.1, H.functor.mapObj p.1.2), by
        have hc := congrArg (fun F : Strict2Functor Y.dom B => F.mapObj p.1.2) H.comm
        exact p.2.trans hc.symm⟩
      map1 := fun p => ⟨(p.1.1, H.functor.map1 p.1.2), by
        have hc := congrArg (fun F : Strict2Functor Y.dom B => F.map1 p.1.2) H.comm
        exact p.2.trans hc.symm⟩
      map2 := fun p => ⟨(p.1.1, H.functor.map2 p.1.2), by
        have hc := congrArg (fun F : Strict2Functor Y.dom B => F.map2 p.1.2) H.comm
        exact p.2.trans hc.symm⟩
      map1_src := fun p => Subtype.ext (Prod.ext rfl (H.functor.map1_src p.1.2))
      map1_tgt := fun p => Subtype.ext (Prod.ext rfl (H.functor.map1_tgt p.1.2))
      map1_id := fun p => Subtype.ext (Prod.ext rfl (H.functor.map1_id p.1.2))
      map1_comp := fun f g h h' => Subtype.ext (Prod.ext rfl (H.functor.map1_comp _ _ _ _))
      map2_src := fun p => Subtype.ext (Prod.ext rfl (H.functor.map2_src p.1.2))
      map2_tgt := fun p => Subtype.ext (Prod.ext rfl (H.functor.map2_tgt p.1.2))
      map2_id := fun p => Subtype.ext (Prod.ext rfl (H.functor.map2_id p.1.2))
      map2_vcomp := fun α β h h' => Subtype.ext (Prod.ext rfl (H.functor.map2_vcomp _ _ _ _))
      map2_hcomp := fun α β h h' => Subtype.ext (Prod.ext rfl (H.functor.map2_hcomp _ _ _ _)) }
  comm := rfl

/-- Exponentiability in `2-Cat`: the pullback functor `P^* : 2-Cat / B -> 2-Cat / E` admits a
right adjoint `Π_P` (formulated equivalently via universal arrows `(R, ε)` for every `Q` over `E`). -/
def IsExponentiable2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) : Prop :=
  ∀ Q : Slice2Obj E, ∃ (R : Slice2Obj B) (counit : Slice2Hom (pullback2Obj P R) Q),
    ∀ (Y : Slice2Obj B) (G : Slice2Hom (pullback2Obj P Y) Q),
      ∃ H : Slice2Hom Y R, compSlice2Hom (pullback2Map P H) counit = G ∧
        ∀ H' : Slice2Hom Y R, compSlice2Hom (pullback2Map P H') counit = G → H' = H

/-! ### 1-Cell and Local Vertical 2-Cell Giraud–Conduché Conditions -/

/-- A 1-cell factorization of `w` in `E` over a composable pair `(u, v)` in `B`. -/
structure Fact1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    (w : E.Cell1) (u v : B.Cell1) where
  f : E.Cell1
  g : E.Cell1
  comp_ok : E.tgt1 f = E.src1 g
  eq_w : E.comp1 f g comp_ok = w
  map_f : P.map1 f = u
  map_g : P.map1 g = v

/-- A single directed morphism of 1-cell factorizations via a fiber 1-cell `k` over `id(tgt1 u)`. -/
def Fact1Step {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    {w : E.Cell1} {u v : B.Cell1} (F1 F2 : Fact1 P w u v) : Prop :=
  ∃ (k : E.Cell1) (h1 : E.tgt1 F1.f = E.src1 k) (h2 : E.tgt1 k = E.src1 F2.g),
    P.map1 k = B.id1 (B.tgt1 u) ∧
    E.comp1 F1.f k h1 = F2.f ∧
    E.comp1 k F2.g h2 = F1.g

/-- 1-cell Giraud–Conduché condition for a strict 2-functor `P : E -> B`:
every 1-cell `w` whose image factors as `u ; v` in `B` admits a lifted factorization in `E`,
and any two such factorizations are connected by a finite zigzag of fiber 1-cells. -/
def IsConduche1 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) : Prop :=
  ∀ (w : E.Cell1) (u v : B.Cell1) (huv : B.tgt1 u = B.src1 v),
    P.map1 w = B.comp1 u v huv →
    Nonempty (Fact1 P w u v) ∧
    ∀ F1 F2 : Fact1 P w u v, Relation.EqvGen (Fact1Step P) F1 F2

/-- A vertical 2-cell factorization of `γ` in `E` over a vertically composable pair `(θ1, θ2)`
in `B`. -/
structure Fact2Vert {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    (γ : E.Cell2) (θ1 θ2 : B.Cell2) where
  α : E.Cell2
  β : E.Cell2
  vcomp_ok : E.tgt2 α = E.src2 β
  eq_γ : E.vcomp α β vcomp_ok = γ
  map_α : P.map2 α = θ1
  map_β : P.map2 β = θ2

/-- A single directed morphism of vertical 2-cell factorizations via a fiber 2-cell `σ` over
`id2 (tgt2 θ1)`. -/
def Fact2VertStep {E B : Strict2Cat.{u}} (P : Strict2Functor E B)
    {γ : E.Cell2} {θ1 θ2 : B.Cell2} (F1 F2 : Fact2Vert P γ θ1 θ2) : Prop :=
  ∃ (σ : E.Cell2) (h1 : E.tgt2 F1.α = E.src2 σ) (h2 : E.tgt2 σ = E.src2 F2.β),
    P.map2 σ = B.id2 (B.tgt2 θ1) ∧
    E.vcomp F1.α σ h1 = F2.α ∧
    E.vcomp σ F2.β h2 = F1.β

/-- Local vertical 2-cell Giraud–Conduché condition for a strict 2-functor `P : E -> B`:
every 2-cell `γ` whose image factors vertically as `θ1 ; θ2` in `B` admits a lifted vertical
factorization in `E`, and any two such factorizations are connected by a finite zigzag of fiber
2-cells over `id2 (tgt2 θ1)`. -/
def IsLocalConduche2 {E B : Strict2Cat.{u}} (P : Strict2Functor E B) : Prop :=
  ∀ (γ : E.Cell2) (θ1 θ2 : B.Cell2) (hθ : B.tgt2 θ1 = B.src2 θ2),
    P.map2 γ = B.vcomp θ1 θ2 hθ →
    Nonempty (Fact2Vert P γ θ1 θ2) ∧
    ∀ F1 F2 : Fact2Vert P γ θ1 θ2, Relation.EqvGen (Fact2VertStep P) F1 F2

/-! ### 1-Categories Embedded as Locally Discrete Strict 2-Categories -/

/-- A small 1-category in explicit source/target presentation (diagrammatic order). -/
structure SmallCat where
  Obj : Type u
  Mor : Type u
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  comp : (f g : Mor) → tgt f = src g → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ f g h, src (comp f g h) = src f
  tgt_comp : ∀ f g h, tgt (comp f g h) = tgt g
  id_comp : ∀ f h, comp (id (src f)) f h = f
  comp_id : ∀ f h, comp f (id (tgt f)) h = f
  comp_assoc : ∀ f g k h1 h2 h3 h4,
    comp (comp f g h1) k h2 = comp f (comp g k h3) h4

/-- A functor between small 1-categories. -/
structure SmallFunctor (C D : SmallCat.{u}) where
  mapObj : C.Obj → D.Obj
  mapMor : C.Mor → D.Mor
  mapMor_src : ∀ f, D.src (mapMor f) = mapObj (C.src f)
  mapMor_tgt : ∀ f, D.tgt (mapMor f) = mapObj (C.tgt f)
  mapMor_id : ∀ x, mapMor (C.id x) = D.id (mapObj x)
  mapMor_comp : ∀ f g h h', mapMor (C.comp f g h) = D.comp (mapMor f) (mapMor g) h'

/-- Locally discrete strict 2-category associated to a 1-category (only identity 2-cells). -/
def disc2Cat (C : SmallCat.{u}) : Strict2Cat.{u} where
  Obj := C.Obj
  Cell1 := C.Mor
  Cell2 := C.Mor
  src1 := C.src
  tgt1 := C.tgt
  id1 := C.id
  comp1 := C.comp
  src1_id := C.src_id
  tgt1_id := C.tgt_id
  src1_comp := C.src_comp
  tgt1_comp := C.tgt_comp
  id1_comp := C.id_comp
  comp1_id := C.comp_id
  comp1_assoc := C.comp_assoc
  src2 f := f
  tgt2 f := f
  src1_src2_eq_tgt2 _ := rfl
  tgt1_src2_eq_tgt2 _ := rfl
  id2 f := f
  vcomp f _ _ := f
  hcomp := C.comp
  src2_id _ := rfl
  tgt2_id _ := rfl
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ h := h
  id2_vcomp _ _ := rfl
  vcomp_id2 _ _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ := rfl
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ _ := rfl
  hcomp_id2 _ _ _ _ := rfl
  id2_id1_hcomp := C.id_comp
  hcomp_id2_id1 := C.comp_id
  hcomp_assoc := C.comp_assoc
  interchange _ _ _ _ _ _ _ _ _ _ := rfl

/-- Locally discrete strict 2-functor associated to a 1-functor. -/
def disc2Functor {C D : SmallCat.{u}} (F : SmallFunctor C D) :
    Strict2Functor (disc2Cat C) (disc2Cat D) where
  mapObj := F.mapObj
  map1 := F.mapMor
  map2 := F.mapMor
  map1_src := F.mapMor_src
  map1_tgt := F.mapMor_tgt
  map1_id := F.mapMor_id
  map1_comp := F.mapMor_comp
  map2_src _ := rfl
  map2_tgt _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ _ _ := rfl
  map2_hcomp := F.mapMor_comp

/-! ### Discrete 2-Opfibrations -/

/-- A strict 2-functor `P : E -> B` is a discrete 2-opfibration if every 1-cell in `B` starting
at `P(e0)` lifts uniquely to a 1-cell in `E` starting at `e0`, and every 2-cell in `B` with
source `P(f)` lifts uniquely to a 2-cell in `E` with source `f`. -/
def IsDiscrete2Opfib {E B : Strict2Cat.{u}} (P : Strict2Functor E B) : Prop :=
  (∀ (e0 : E.Obj) (u : B.Cell1), B.src1 u = P.mapObj e0 →
    ∃ f : E.Cell1, (E.src1 f = e0 ∧ P.map1 f = u) ∧
      ∀ f' : E.Cell1, E.src1 f' = e0 ∧ P.map1 f' = u → f' = f) ∧
  (∀ (f : E.Cell1) (θ : B.Cell2), B.src2 θ = P.map1 f →
    ∃ α : E.Cell2, (E.src2 α = f ∧ P.map2 α = θ) ∧
      ∀ α' : E.Cell2, E.src2 α' = f ∧ P.map2 α' = θ → α' = α)

/-- Main theorem characterizing necessary conditions, counterexample to naive 1+vertical
Conduché, exact equivalence on locally discrete 2-categories, and sufficiency of discrete
2-opfibrations for exponentiability in `2-Cat`. -/
theorem main :
    -- (1) Every exponentiable strict 2-functor satisfies the 1-cell Giraud–Conduché condition
    (∀ (E B : Strict2Cat.{u}) (P : Strict2Functor E B),
      IsExponentiable2 P → IsConduche1 P) ∧
    -- (2) Every exponentiable strict 2-functor satisfies the local vertical 2-cell Conduché condition
    (∀ (E B : Strict2Cat.{u}) (P : Strict2Functor E B),
      IsExponentiable2 P → IsLocalConduche2 P) ∧
    -- (3) Counterexample: 1-cell Conduché + local vertical 2-cell Conduché does NOT imply
    -- exponentiability in 2-Cat (obstructed by horizontal whiskering / 2-cell pasting)
    (∃ (E B : Strict2Cat.{u}) (P : Strict2Functor E B),
      IsConduche1 P ∧ IsLocalConduche2 P ∧ ¬ IsExponentiable2 P) ∧
    -- (4) Exact characterization for locally discrete 2-categories: disc2Functor F is
    -- exponentiable in 2-Cat iff it satisfies the 1-cell Giraud–Conduché condition
    (∀ (C D : SmallCat.{u}) (F : SmallFunctor C D),
      IsExponentiable2 (disc2Functor F) ↔ IsConduche1 (disc2Functor F)) ∧
    -- (5) Sufficient 2-dimensional class: every discrete 2-opfibration is exponentiable in 2-Cat
    (∀ (E B : Strict2Cat.{u}) (P : Strict2Functor E B),
      IsDiscrete2Opfib P → IsExponentiable2 P) := by
  sorry

end OMA.S_mo_247071
