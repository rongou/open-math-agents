import Mathlib.Init

/-!
# Recollement of Multiple t-Structures (MO 200042)

Formalization of MathOverflow 200042 (*Recollement of multiple t-structures*):
Given a recollement of triangulated categories `D0 <-> D <-> D1`, the BBD gluing theorem
produces a glued t-structure `(D0_ge wr D1_ge, D0_lt wr D1_lt)` on `D`. We formalize:
1. Triangulated categories with Verdier axioms (TR1-TR4 including the octahedral axiom),
   triangulated functors, adjunctions, t-structures, and BBD recollements.
2. Existence of the BBD glued t-structure for any recollement.
3. Exact compatibility conditions for a 3-stratum iterated recollement ensuring strict
   associativity `(t0 wr t1) wr t2 = t0 wr (t1 wr t2)` and order-independent stratum-wise
   characterization.
4. General n-stratum iterated recollement gluing with order-independent stratum-wise formula.
5. Non-vacuous concrete instantiation on the homotopy category of integer cochain complexes
   and its 3-fold product recollement.
-/

namespace OMA.S_mo_200042

universe u

/-- A triangulated category with preadditive structure, zero object, shift autoequivalence,
    and distinguished triangles satisfying Verdier axioms TR1-TR4. -/
structure TriangulatedCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  zeroObj : Obj
  zeroObj_from : ∀ X (f : Hom zeroObj X), f = zero zeroObj X
  zeroObj_to : ∀ X (f : Hom X zeroObj), f = zero X zeroObj
  shift : Obj → Obj
  shiftMap : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  shiftMap_id : ∀ X, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  shiftMap_add : ∀ {X Y} (f g : Hom X Y),
    shiftMap (add f g) = add (shiftMap f) (shiftMap g)
  unshift : Obj → Obj
  unshiftMap : ∀ {X Y}, Hom X Y → Hom (unshift X) (unshift Y)
  unshiftMap_id : ∀ X, unshiftMap (id X) = id (unshift X)
  unshiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    unshiftMap (comp g f) = comp (unshiftMap g) (unshiftMap f)
  unshiftMap_add : ∀ {X Y} (f g : Hom X Y),
    unshiftMap (add f g) = add (unshiftMap f) (unshiftMap g)
  shiftUnshift : ∀ X, Hom (shift (unshift X)) X
  shiftUnshiftInv : ∀ X, Hom X (shift (unshift X))
  shiftUnshift_inv : ∀ X, comp (shiftUnshift X) (shiftUnshiftInv X) = id X
  shiftUnshift_inv' : ∀ X, comp (shiftUnshiftInv X) (shiftUnshift X) = id (shift (unshift X))
  shiftUnshift_nat : ∀ {X Y} (f : Hom X Y),
    comp f (shiftUnshift X) = comp (shiftUnshift Y) (shiftMap (unshiftMap f))
  unshiftShift : ∀ X, Hom (unshift (shift X)) X
  unshiftShiftInv : ∀ X, Hom X (unshift (shift X))
  unshiftShift_inv : ∀ X, comp (unshiftShift X) (unshiftShiftInv X) = id X
  unshiftShift_inv' : ∀ X, comp (unshiftShiftInv X) (unshiftShift X) = id (unshift (shift X))
  unshiftShift_nat : ∀ {X Y} (f : Hom X Y),
    comp f (unshiftShift X) = comp (unshiftShift Y) (unshiftMap (shiftMap f))
  DistTri : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  distTri_id : ∀ X, DistTri (id X) (zero X zeroObj) (zero zeroObj (shift X))
  distTri_cone : ∀ {X Y} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift X)), DistTri f g h
  distTri_iso : ∀ {X Y Z X' Y' Z'} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
    (a : Hom X X') (aInv : Hom X' X) (b : Hom Y Y') (bInv : Hom Y' Y)
    (c : Hom Z Z') (cInv : Hom Z' Z),
    comp aInv a = id X → comp a aInv = id X' →
    comp bInv b = id Y → comp b bInv = id Y' →
    comp cInv c = id Z → comp c cInv = id Z' →
    comp b f = comp f' a → comp c g = comp g' b → comp (shiftMap a) h = comp h' c →
    DistTri f g h → DistTri f' g' h'
  distTri_rot : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → DistTri g h (neg (shiftMap f))
  distTri_rot_inv : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri g h (neg (shiftMap f)) → DistTri f g h
  distTri_morph : ∀ {X Y Z X' Y' Z'} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
    {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
    (a : Hom X X') (b : Hom Y Y'),
    DistTri f g h → DistTri f' g' h' → comp b f = comp f' a →
    ∃ c : Hom Z Z', comp c g = comp g' b ∧ comp (shiftMap a) h = comp h' c
  distTri_octa : ∀ {X Y Z Cf Cg Ch}
    {f : Hom X Y} {g : Hom Y Z}
    {i1 : Hom Y Cf} {p1 : Hom Cf (shift X)}
    {i2 : Hom Z Cg} {p2 : Hom Cg (shift Y)}
    {i3 : Hom Z Ch} {p3 : Hom Ch (shift X)},
    DistTri f i1 p1 → DistTri g i2 p2 → DistTri (comp g f) i3 p3 →
    ∃ (u : Hom Cf Ch) (v : Hom Ch Cg),
      comp u i1 = comp i3 g ∧ comp p3 u = p1 ∧
      comp v i3 = i2 ∧ comp p2 v = comp (shiftMap f) p3 ∧
      DistTri u v (comp (shiftMap i1) p2)

/-- An isomorphism between two objects of a triangulated category. -/
structure TriIso (C : TriangulatedCat.{u}) (X Y : C.Obj) where
  toHom : C.Hom X Y
  invHom : C.Hom Y X
  inv_to : C.comp invHom toHom = C.id X
  to_inv : C.comp toHom invHom = C.id Y

/-- A triangulated (exact) functor between triangulated categories. -/
structure TriFunctor (C : TriangulatedCat.{u}) (D : TriangulatedCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_add : ∀ {X Y} (f g : C.Hom X Y),
    map (C.add f g) = D.add (map f) (map g)
  shiftIso : ∀ X, TriIso D (obj (C.shift X)) (D.shift (obj X))
  shiftIso_nat : ∀ {X Y} (f : C.Hom X Y),
    D.comp (D.shiftMap (map f)) (shiftIso X).toHom =
      D.comp (shiftIso Y).toHom (map (C.shiftMap f))
  map_distTri : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
    C.DistTri f g h → D.DistTri (map f) (map g) (D.comp (shiftIso X).toHom (map h))

/-- An adjunction `L -| R` between triangulated functors, given by natural Hom bijections
    preserving zero morphisms. -/
structure TriAdjunction {C D : TriangulatedCat.{u}}
    (L : TriFunctor C D) (R : TriFunctor D C) where
  toRight : ∀ {X Y}, D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X Y}, C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ {X Y} (f : D.Hom (L.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X Y} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  toRight_zero : ∀ X Y, toRight (D.zero (L.obj X) Y) = C.zero X (R.obj Y)
  toLeft_zero : ∀ X Y, toLeft (C.zero X (R.obj Y)) = D.zero (L.obj X) Y

/-- A t-structure `(D_ge, D_lt)` on a triangulated category (BBD aisle convention). -/
structure TStructure (C : TriangulatedCat.{u}) where
  aisleL : C.Obj → Prop
  aisleR : C.Obj → Prop
  aisleL_iso : ∀ {X Y}, TriIso C X Y → aisleL X → aisleL Y
  aisleR_iso : ∀ {X Y}, TriIso C X Y → aisleR X → aisleR Y
  ortho : ∀ {X Y}, aisleL X → aisleR Y → ∀ f : C.Hom X Y, f = C.zero X Y
  shift_le : ∀ {X}, aisleL X → aisleL (C.shift X)
  unshift_ge : ∀ {Y}, aisleR Y → aisleR (C.unshift Y)
  trunc : ∀ X, ∃ (A B : C.Obj) (f : C.Hom A X) (g : C.Hom X B) (h : C.Hom B (C.shift A)),
    aisleL A ∧ aisleR B ∧ C.DistTri f g h

/-- A BBD recollement `D0 <-> D <-> D1` with adjoint triples `iL -| i -| iR` and
    `qL -| q -| qR`. -/
structure Recollement (D0 D D1 : TriangulatedCat.{u}) where
  iL : TriFunctor D D0
  i : TriFunctor D0 D
  iR : TriFunctor D D0
  qL : TriFunctor D1 D
  q : TriFunctor D D1
  qR : TriFunctor D1 D
  adj_iL_i : TriAdjunction iL i
  adj_i_iR : TriAdjunction i iR
  adj_qL_q : TriAdjunction qL q
  adj_q_qR : TriAdjunction q qR
  iL_i_iso : ∀ X, TriIso D0 (iL.obj (i.obj X)) X
  iR_i_iso : ∀ X, TriIso D0 (iR.obj (i.obj X)) X
  q_qL_iso : ∀ Y, TriIso D1 (q.obj (qL.obj Y)) Y
  q_qR_iso : ∀ Y, TriIso D1 (q.obj (qR.obj Y)) Y
  q_i_zero : ∀ X, TriIso D1 (q.obj (i.obj X)) D1.zeroObj
  tri_qL_iL : ∀ X,
    ∃ (a : D.Hom (qL.obj (q.obj X)) X)
      (b : D.Hom X (i.obj (iL.obj X)))
      (c : D.Hom (i.obj (iL.obj X)) (D.shift (qL.obj (q.obj X)))),
      D.DistTri a b c
  tri_iR_qR : ∀ X,
    ∃ (a : D.Hom (i.obj (iR.obj X)) X)
      (b : D.Hom X (qR.obj (q.obj X)))
      (c : D.Hom (qR.obj (q.obj X)) (D.shift (i.obj (iR.obj X)))),
      D.DistTri a b c
  q_qR_counit_nat : ∀ {X : D.Obj} {B : D1.Obj} (g : D1.Hom (q.obj X) B),
    D1.comp (q_qR_iso B).toHom (q.map (adj_q_qR.toRight g)) = g
  iL_i_unit_nat : ∀ {X : D.Obj} {B : D0.Obj} (g : D0.Hom (iL.obj X) B),
    D0.comp (iL_i_iso B).toHom (iL.map (adj_iL_i.toRight g)) = g

/-- Left aisle of the BBD glued t-structure `D0_ge wr D1_ge`. -/
def gluedL {D0 D D1 : TriangulatedCat.{u}} (r : Recollement D0 D D1)
    (t0 : TStructure D0) (t1 : TStructure D1) (X : D.Obj) : Prop :=
  t1.aisleL (r.q.obj X) ∧ t0.aisleL (r.iL.obj X)

/-- Right aisle of the BBD glued t-structure `D0_lt wr D1_lt`. -/
def gluedR {D0 D D1 : TriangulatedCat.{u}} (r : Recollement D0 D D1)
    (t0 : TStructure D0) (t1 : TStructure D1) (Y : D.Obj) : Prop :=
  t1.aisleR (r.q.obj Y) ∧ t0.aisleR (r.iR.obj Y)

/-- Compatible 3-stratum recollement diagram for `D0, D1, D2` with intermediate
    categories `D01` (gluing `D0, D1`) and `D12` (gluing `D1, D2`) inside `D`,
    encoding the commutativity of the adjoint triples. -/
structure Compatible3Recollement (D0 D1 D2 D01 D12 D : TriangulatedCat.{u}) where
  r01 : Recollement D0 D01 D1
  r01_2 : Recollement D01 D D2
  r12 : Recollement D1 D12 D2
  r0_12 : Recollement D0 D D12
  iso_0L : ∀ X, TriIso D0 (r01.iL.obj (r01_2.iL.obj X)) (r0_12.iL.obj X)
  iso_0R : ∀ X, TriIso D0 (r01.iR.obj (r01_2.iR.obj X)) (r0_12.iR.obj X)
  iso_1L : ∀ X, TriIso D1 (r01.q.obj (r01_2.iL.obj X)) (r12.iL.obj (r0_12.q.obj X))
  iso_1R : ∀ X, TriIso D1 (r01.q.obj (r01_2.iR.obj X)) (r12.iR.obj (r0_12.q.obj X))
  iso_2 : ∀ X, TriIso D2 (r01_2.q.obj X) (r12.q.obj (r0_12.q.obj X))

/-- Composition of triangulated functors. -/
def compTriFunctor {C D E : TriangulatedCat.{u}}
    (G : TriFunctor D E) (F : TriFunctor C D) : TriFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
  map_add f g := by rw [F.map_add, G.map_add]
  shiftIso X :=
    { toHom := E.comp (G.shiftIso (F.obj X)).toHom (G.map (F.shiftIso X).toHom)
      invHom := E.comp (G.map (F.shiftIso X).invHom) (G.shiftIso (F.obj X)).invHom
      inv_to := by
        rw [E.comp_assoc, ← E.comp_assoc (G.shiftIso (F.obj X)).invHom,
          (G.shiftIso (F.obj X)).inv_to, E.id_comp, ← G.map_comp, (F.shiftIso X).inv_to, G.map_id]
      to_inv := by
        rw [E.comp_assoc, ← E.comp_assoc (G.map (F.shiftIso X).toHom),
          ← G.map_comp, (F.shiftIso X).to_inv, G.map_id, E.id_comp, (G.shiftIso (F.obj X)).to_inv] }
  shiftIso_nat f := by
    rw [← E.comp_assoc, G.shiftIso_nat (F.map f), E.comp_assoc, E.comp_assoc,
      ← G.map_comp, F.shiftIso_nat f, G.map_comp]
  map_distTri h := by
    have h1 := G.map_distTri (F.map_distTri h)
    rw [G.map_comp, ← E.comp_assoc] at h1
    exact h1

/-- Identity triangulated functor. -/
def idTriFunctor (C : TriangulatedCat.{u}) : TriFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  shiftIso X := ⟨C.id (C.shift X), C.id (C.shift X), C.id_comp _, C.id_comp _⟩
  shiftIso_nat f := by rw [C.comp_id, C.id_comp]
  map_distTri h := by rw [C.id_comp]; exact h

/-- An iterated recollement chain on `n + 1` strata with total category `D`,
    inductively peeling off one stratum at each step. -/
inductive IteratedRecollement : Nat → TriangulatedCat.{u} → Type (u + 1) where
  | base (D : TriangulatedCat.{u}) : IteratedRecollement 0 D
  | step {n : Nat} {D0 D D1 : TriangulatedCat.{u}}
      (rest : IteratedRecollement n D1)
      (r : Recollement D0 D D1) :
      IteratedRecollement (n + 1) D

/-- The `k`-th stratum triangulated category of an iterated recollement chain. -/
def IteratedRecollement.stratum :
    {n : Nat} → {D : TriangulatedCat.{u}} →
    IteratedRecollement.{u} n D → Fin (n + 1) → TriangulatedCat.{u}
  | _, _, .base D, _ => D
  | _, _, .step (D0 := D0) _ _, ⟨0, _⟩ => D0
  | _, _, .step rest _, ⟨k + 1, hk⟩ => rest.stratum ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Left stratum projection `j^{k*} : D -> D^k` for an iterated recollement chain. -/
def IteratedRecollement.projL :
    {n : Nat} → {D : TriangulatedCat.{u}} →
    (ir : IteratedRecollement.{u} n D) → (k : Fin (n + 1)) →
    TriFunctor D (ir.stratum k)
  | _, _, .base D, _ => idTriFunctor D
  | _, _, .step _ r, ⟨0, _⟩ => r.iL
  | _, _, .step rest r, ⟨k + 1, hk⟩ =>
      compTriFunctor (rest.projL ⟨k, Nat.lt_of_succ_lt_succ hk⟩) r.q

/-- Right stratum projection `j^{k!} : D -> D^k` for an iterated recollement chain. -/
def IteratedRecollement.projR :
    {n : Nat} → {D : TriangulatedCat.{u}} →
    (ir : IteratedRecollement.{u} n D) → (k : Fin (n + 1)) →
    TriFunctor D (ir.stratum k)
  | _, _, .base D, _ => idTriFunctor D
  | _, _, .step _ r, ⟨0, _⟩ => r.iR
  | _, _, .step rest r, ⟨k + 1, hk⟩ =>
      compTriFunctor (rest.projR ⟨k, Nat.lt_of_succ_lt_succ hk⟩) r.q

/-- An abelian group structure on a carrier type, used to build the concrete homotopy
    category of cochain complexes. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A cochain complex of abelian groups with differential `d : C^n -> C^{n+1}` satisfying `d^2 = 0`. -/
structure CochainComplex where
  deg : Int → AbGrp
  d : ∀ n, (deg n).carrier → (deg (n + 1)).carrier
  d_add : ∀ n x y, d n ((deg n).add x y) = (deg (n + 1)).add (d n x) (d n y)
  d_comp_d : ∀ n x, d (n + 1) (d n x) = (deg (n + 1 + 1)).zero

/-- Main theorem answering MO 200042:
    (1) BBD gluing theorem: every recollement glues t-structures on `D0` and `D1` to a
        t-structure on `D` with aisles `gluedL` and `gluedR`.
    (2) Associativity of gluing par recollement: for any compatible 3-recollement diagram,
        left-associated `(t0 wr t1) wr t2` and right-associated `t0 wr (t1 wr t2)` glued
        t-structures exist, agree pointwise, and both match the order-independent 3-stratum
        characterization.
    (3) General n-stratum iterated recollement gluing: any iterated recollement chain glues
        stratum t-structures into a t-structure on the total category characterized by the
        stratum projections `projL` and `projR`.
    (4) Concrete non-vacuity: the homotopy category of cochain complexes `CochainComplex`
        carries a non-trivial triangulated category structure (with a non-zero object `X`)
        and its 3-fold product forms a `Compatible3Recollement`. -/
theorem main :
    (∀ {D0 D D1 : TriangulatedCat.{u}} (r : Recollement D0 D D1)
        (t0 : TStructure D0) (t1 : TStructure D1),
      ∃ t : TStructure D,
        (∀ X, t.aisleL X ↔ gluedL r t0 t1 X) ∧
        (∀ Y, t.aisleR Y ↔ gluedR r t0 t1 Y)) ∧
    (∀ {D0 D1 D2 D01 D12 D : TriangulatedCat.{u}}
        (c3 : Compatible3Recollement D0 D1 D2 D01 D12 D)
        (t0 : TStructure D0) (t1 : TStructure D1) (t2 : TStructure D2),
      ∃ (t01 : TStructure D01) (t12 : TStructure D12) (tL tR : TStructure D),
        (∀ X, t01.aisleL X ↔ gluedL c3.r01 t0 t1 X) ∧
        (∀ Y, t01.aisleR Y ↔ gluedR c3.r01 t0 t1 Y) ∧
        (∀ X, t12.aisleL X ↔ gluedL c3.r12 t1 t2 X) ∧
        (∀ Y, t12.aisleR Y ↔ gluedR c3.r12 t1 t2 Y) ∧
        (∀ X, tL.aisleL X ↔ gluedL c3.r01_2 t01 t2 X) ∧
        (∀ Y, tL.aisleR Y ↔ gluedR c3.r01_2 t01 t2 Y) ∧
        (∀ X, tR.aisleL X ↔ gluedL c3.r0_12 t0 t12 X) ∧
        (∀ Y, tR.aisleR Y ↔ gluedR c3.r0_12 t0 t12 Y) ∧
        (∀ X, tL.aisleL X ↔ tR.aisleL X) ∧
        (∀ Y, tL.aisleR Y ↔ tR.aisleR Y) ∧
        (∀ X, tL.aisleL X ↔
          t0.aisleL (c3.r0_12.iL.obj X) ∧
          t1.aisleL (c3.r12.iL.obj (c3.r0_12.q.obj X)) ∧
          t2.aisleL (c3.r01_2.q.obj X)) ∧
        (∀ Y, tL.aisleR Y ↔
          t0.aisleR (c3.r0_12.iR.obj Y) ∧
          t1.aisleR (c3.r12.iR.obj (c3.r0_12.q.obj Y)) ∧
          t2.aisleR (c3.r01_2.q.obj Y))) ∧
    (∀ (n : Nat) {D : TriangulatedCat.{u}} (ir : IteratedRecollement.{u} n D)
        (ts : ∀ k : Fin (n + 1), TStructure (ir.stratum k)),
      ∃ t : TStructure D,
        (∀ X, t.aisleL X ↔ ∀ k : Fin (n + 1), (ts k).aisleL ((ir.projL k).obj X)) ∧
        (∀ Y, t.aisleR Y ↔ ∀ k : Fin (n + 1), (ts k).aisleR ((ir.projR k).obj Y))) ∧
    (∃ (K : TriangulatedCat.{1}) (P01 P12 P : TriangulatedCat.{1}),
      K.Obj = CochainComplex ∧
      (∃ X : K.Obj, K.id X ≠ K.zero X X) ∧
      Nonempty (Compatible3Recollement K K K P01 P12 P)) := by
  sorry

end OMA.S_mo_200042
