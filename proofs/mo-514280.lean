-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @harryxo, commit ca78c1b88dcfbfb1de46c75165ec0a4fb655d342.
-- Proof adapted from lefttosolve2/open-math-agents PR #188241 by @harryxo, Apache-2.0.

import OMAStatements.S_mo_514280
import Mathlib

open CategoryTheory CategoryTheory.Functor Opposite Simplicial
open OMA.S_mo_514280

universe u

namespace OMA.P_mo_514280

abbrev J := SemiSimplexCategory.toSimplexCategory

/-- An object with a chosen idempotent. The idempotent acts as the identity after splitting. -/
structure Split (C : Semicategory.{u}) where
  carrier : C.Obj
  idem : C.Hom carrier carrier
  idem_comp : C.comp idem idem = idem

abbrev Split.Arrow {C : Semicategory.{u}} (a b : Split C) :=
  {f : C.Hom a.carrier b.carrier // C.comp a.idem f = f ∧ C.comp f b.idem = f}

instance (C : Semicategory.{u}) : Category (Split C) where
  Hom := Split.Arrow
  id a := ⟨a.idem, a.idem_comp, a.idem_comp⟩
  comp f g := ⟨C.comp f.val g.val, by rw [← C.assoc, f.property.1],
    by rw [C.assoc, g.property.2]⟩
  id_comp f := Subtype.ext f.property.1
  comp_id f := Subtype.ext f.property.2
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

variable {C : Semicategory.{u}}

def forgetSimplex {n : ℕ} (x : ComposableArrows (Split C) n) : SemiSimplex C n where
  vertex i := (x.obj i).carrier
  edge h := (x.map (homOfLE h.le)).val
  triangle h k := by
    have he := x.map_comp (homOfLE h.le) (homOfLE k.le)
    exact (congrArg Subtype.val he).symm

def counit (C : Semicategory.{u}) : J.op ⋙ nerve (Split C) ⟶ semiNerve C where
  app _ := ↾forgetSimplex
  naturality _ _ _ := rfl

def simplexHom {D : SimplexCategory} {m : ℕ} (f : Fin (m + 1) →o Fin (D.len + 1)) :
    ⦋m⦌ ⟶ D := SimplexCategory.Hom.mk f

section Evaluation

variable {X : SSet.{u}} (β : J.op ⋙ X ⟶ semiNerve C)
variable {D : SimplexCategory} (x : X.obj (op D))

/-- Pull a simplex back along an arbitrary simplex map before applying the semi-nerve map. -/
def sample {m : ℕ} (f : Fin (m + 1) →o Fin (D.len + 1)) : SemiSimplex C m :=
  β.app (op (SemiSimplexCategory.mk m)) (X.map (simplexHom f).op x)

theorem sample_restrict {m n : ℕ} (f : Fin (n + 1) →o Fin (D.len + 1))
    (g : Fin (m + 1) ↪o Fin (n + 1)) :
    (sample β x f).restrict g = sample β x (f.comp g.toOrderHom) := by
  let k : SemiSimplexCategory.mk m ⟶ SemiSimplexCategory.mk n :=
    SemiSimplexCategory.homEquiv.symm g
  change (semiNerve C).map k.op (β.app _ (X.map (simplexHom f).op x)) = _
  refine (β.naturality_apply k.op (X.map (simplexHom f).op x)).symm.trans ?_
  change β.app _ (X.map (J.map k).op (X.map (simplexHom f).op x)) = _
  exact congrArg (fun y => β.app (op (SemiSimplexCategory.mk m)) y)
    (X.map_comp_apply (simplexHom f).op (J.map k).op x).symm

def point {n : ℕ} (i : Fin (n + 1)) : Fin 1 ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun _ => i) (by
    intro a b hab
    rw [Subsingleton.elim a b] at hab
    exact (lt_irrefl _ hab).elim)

def pair {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

def pairEmbedding {n : ℕ} {i j : Fin (n + 1)} (h : i < j) : Fin 2 ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

def triple {n : ℕ} {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) :
    Fin 3 →o Fin (n + 1) :=
  ⟨![i, j, k], by
    have hik := h.trans h'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

def vertex (i : Fin (D.len + 1)) : C.Obj :=
  (sample β x (point i).toOrderHom).vertex 0

theorem sample_vertex {n : ℕ} (f : Fin (n + 1) →o Fin (D.len + 1)) (i : Fin (n + 1)) :
    (sample β x f).vertex i = vertex β x (f i) :=
  congrArg (fun s : SemiSimplex C 0 => s.vertex 0) (sample_restrict β x f (point i))

def relabelEdge {n : ℕ} (s : SemiSimplex C n) {i j : Fin (n + 1)}
    (h : i < j) {a b : C.Obj} (ha : s.vertex i = a) (hb : s.vertex j = b) : C.Hom a b :=
  ha ▸ hb ▸ s.edge h

theorem relabelEdge_congr {n : ℕ} {s t : SemiSimplex C n} (e : s = t)
    {i j : Fin (n + 1)} (h : i < j) {a b : C.Obj}
    (ha : s.vertex i = a) (hb : s.vertex j = b) (ha' : t.vertex i = a) (hb' : t.vertex j = b) :
    relabelEdge s h ha hb = relabelEdge t h ha' hb' := by
  subst e
  rfl

theorem relabelEdge_comp {n : ℕ} (s : SemiSimplex C n) {i j k : Fin (n + 1)}
    (h : i < j) (h' : j < k) {a b c : C.Obj}
    (ha : s.vertex i = a) (hb : s.vertex j = b) (hc : s.vertex k = c) :
    C.comp (relabelEdge s h ha hb) (relabelEdge s h' hb hc) =
      relabelEdge s (h.trans h') ha hc := by
  subst a b c
  exact s.triangle h h'

def edge {i j : Fin (D.len + 1)} (h : i ≤ j) : C.Hom (vertex β x i) (vertex β x j) :=
  relabelEdge (sample β x (pair h)) (by decide : (0 : Fin 2) < 1)
    (sample_vertex β x (pair h) 0) (sample_vertex β x (pair h) 1)

theorem sample_edge {n : ℕ} (f : Fin (n + 1) →o Fin (D.len + 1))
    {i j : Fin (n + 1)} (h : i < j) :
    relabelEdge (sample β x f) h (sample_vertex β x f i) (sample_vertex β x f j) =
      edge β x (f.monotone h.le) := by
  let g := pairEmbedding h
  have eq : f.comp g.toOrderHom = pair (f.monotone h.le) := by
    ext q
    fin_cases q <;> rfl
  have hs := (sample_restrict β x f g).trans (congrArg (sample β x) eq)
  exact relabelEdge_congr hs (by decide : (0 : Fin 2) < 1)
    (sample_vertex β x f i) (sample_vertex β x f j)
    (sample_vertex β x (pair (f.monotone h.le)) 0)
    (sample_vertex β x (pair (f.monotone h.le)) 1)

theorem edge_comp {i j k : Fin (D.len + 1)} (h : i ≤ j) (h' : j ≤ k) :
    C.comp (edge β x h) (edge β x h') = edge β x (h.trans h') := by
  let t := triple h h'
  have ht := relabelEdge_comp (sample β x t) (by decide : (0 : Fin 3) < 1)
    (by decide : (1 : Fin 3) < 2) (sample_vertex β x t 0) (sample_vertex β x t 1)
    (sample_vertex β x t 2)
  simp only [sample_edge] at ht
  exact ht

/-- Repeated-vertex edges turn the sampled semicategory arrows into an ordinary functor. -/
def liftSimplex : ComposableArrows (Split C) D.len where
  obj i := ⟨vertex β x i, edge β x le_rfl, edge_comp β x le_rfl le_rfl⟩
  map f := ⟨edge β x (leOfHom f), edge_comp β x le_rfl (leOfHom f),
    edge_comp β x (leOfHom f) le_rfl⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (edge_comp β x (leOfHom f) (leOfHom g)).symm

end Evaluation


abbrev orderFunctor {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 1) ⥤ Fin (n + 1) := f.toFunctor

theorem semiSimplex_ext {m : ℕ} {s t : SemiSimplex C m}
    (hv : ∀ i, s.vertex i = t.vertex i)
    (he : ∀ i j (h : i < j), HEq (s.edge h) (t.edge h)) : s = t := by
  cases s with
  | mk sv se st =>
    cases t with
    | mk tv te tt =>
      dsimp at hv he
      have h : sv = tv := funext hv
      subst tv
      have h' : @se = @te := by
        funext i j hij
        exact eq_of_heq (he i j hij)
      subst te
      rfl

theorem relabelEdge_heq {m : ℕ} (s : SemiSimplex C m) {i j : Fin (m + 1)}
    (h : i < j) {a b : C.Obj} (ha : s.vertex i = a) (hb : s.vertex j = b) :
    HEq (relabelEdge s h ha hb) (s.edge h) := by
  subst a b
  rfl

theorem forget_lift_whisker {X : SSet.{u}} (β : J.op ⋙ X ⟶ semiNerve C)
    {D : SimplexCategory} (x : X.obj (op D)) {m : ℕ} (f : Fin (m + 1) →o Fin (D.len + 1)) :
    forgetSimplex ((liftSimplex β x).whiskerLeft (orderFunctor f)) = sample β x f := by
  apply semiSimplex_ext
  · intro i
    exact (sample_vertex β x f i).symm
  · intro i j h
    change HEq (edge β x (f.monotone h.le)) ((sample β x f).edge h)
    rw [← sample_edge β x f h]
    exact relabelEdge_heq _ _ _ _

theorem split_ext {a b : Split C} (h : a.carrier = b.carrier) (e : HEq a.idem b.idem) :
    a = b := by
  cases a with
  | mk av ae ah =>
    cases b with
    | mk bv be bh =>
      dsimp at h e
      subst bv
      cases eq_of_heq e
      rfl

theorem split_arrow_eq {a b a' b' : Split C} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (h : HEq f.val g.val) :
    f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
  subst a' b'
  simpa using (Subtype.ext (eq_of_heq h) : f = g)

theorem edge_heq_of_simplex_eq {m : ℕ} {s t : SemiSimplex C m} (e : s = t)
    {i j : Fin (m + 1)} (h : i < j) : HEq (s.edge h) (t.edge h) := by
  cases e
  rfl

theorem functor_eq_of_pairs {n : ℕ} {F G : ComposableArrows (Split C) n}
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      forgetSimplex (F.whiskerLeft (orderFunctor (pair hij))) =
        forgetSimplex (G.whiskerLeft (orderFunctor (pair hij)))) : F = G := by
  have hv (i : Fin (n + 1)) : F.obj i = G.obj i := by
    have hi := h i i le_rfl
    refine split_ext (congrArg (fun s : SemiSimplex C 1 => s.vertex 0) hi) ?_
    have he := edge_heq_of_simplex_eq hi (by decide : (0 : Fin 2) < 1)
    change HEq (F.map (𝟙 i)).val (G.map (𝟙 i)).val at he
    have hf := congrArg Subtype.val (F.map_id i)
    have hg := congrArg Subtype.val (G.map_id i)
    exact (heq_of_eq hf.symm).trans (he.trans (heq_of_eq hg))
  apply ComposableArrows.ext hv
  intro i hi
  have hij : (⟨i, by omega⟩ : Fin (n + 1)) ≤ ⟨i + 1, by omega⟩ := by
    exact Nat.le_succ i
  apply split_arrow_eq (hv _) (hv _)
  exact edge_heq_of_simplex_eq (h _ _ hij) (by decide : (0 : Fin 2) < 1)

theorem sample_precompose {X : SSet.{u}} (β : J.op ⋙ X ⟶ semiNerve C)
    {D E : SimplexCategory} (f : D ⟶ E) (x : X.obj (op E)) {m : ℕ}
    (g : Fin (m + 1) →o Fin (D.len + 1)) :
    sample β (X.map f.op x) g = sample β x (f.toOrderHom.comp g) := by
  unfold sample
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

def liftNerve {X : SSet.{u}} (β : J.op ⋙ X ⟶ semiNerve C) : X ⟶ nerve (Split C) where
  app D := ↾fun x => liftSimplex β (D := D.unop) x
  naturality D E f := by
    apply ConcreteCategory.hom_ext
    intro x
    change liftSimplex β (X.map f x) =
      (liftSimplex β x).whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    apply functor_eq_of_pairs
    intro i j hij
    calc
      _ = sample β (X.map f x) (pair hij) := forget_lift_whisker β _ _
      _ = sample β x (f.unop.toOrderHom.comp (pair hij)) :=
        sample_precompose β f.unop x (pair hij)
      _ = _ := (forget_lift_whisker β x (f.unop.toOrderHom.comp (pair hij))).symm

theorem liftNerve_fac {X : SSet.{u}} (β : J.op ⋙ X ⟶ semiNerve C) :
    whiskerLeft J.op (liftNerve β) ≫ counit C = β := by
  apply NatTrans.ext
  funext D
  apply ConcreteCategory.hom_ext
  intro x
  change forgetSimplex (liftSimplex β (D := J.obj D.unop) x) = β.app D x
  rcases D with ⟨⟨n⟩⟩
  let e : Fin (n + 1) →o Fin (n + 1) := OrderHom.id
  have hid : simplexHom (D := ⦋n⦌) e = 𝟙 (⦋n⦌) := rfl
  have hmap : X.map (simplexHom (D := ⦋n⦌) e).op x = x :=
    (congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => X.map f.op x) hid).trans (X.map_id_apply _ x)
  exact (forget_lift_whisker β x e).trans
    (congrArg (fun y => β.app (op (SemiSimplexCategory.mk n)) y) hmap)

theorem liftNerve_uniq {X : SSet.{u}} (γ : X ⟶ nerve (Split C)) :
    liftNerve (whiskerLeft J.op γ ≫ counit C) = γ := by
  apply NatTrans.ext
  funext D
  apply ConcreteCategory.hom_ext
  intro x
  change liftSimplex (whiskerLeft J.op γ ≫ counit C) (D := D.unop) x = γ.app D x
  apply functor_eq_of_pairs
  intro i j hij
  have h := γ.naturality_apply (simplexHom (D := D.unop) (pair hij)).op x
  exact (forget_lift_whisker (whiskerLeft J.op γ ≫ counit C) x (pair hij)).trans
    (congrArg (fun s : ComposableArrows (Split C) 1 => forgetSimplex s) h)

instance (C : Semicategory.{u}) : (nerve (Split C)).IsRightKanExtension (counit C) where
  nonempty_isUniversal := ⟨Limits.IsTerminal.ofUniqueHom
    (fun g => CostructuredArrow.homMk (liftNerve g.hom) (liftNerve_fac g.hom)) (by
      intro g f
      apply CostructuredArrow.hom_ext
      let γ : g.left ⟶ nerve (Split C) := f.left
      have hf : whiskerLeft J.op γ ≫ counit C = g.hom := CostructuredArrow.w f
      exact (liftNerve_uniq γ).symm.trans (congrArg (fun β => liftNerve β) hf))⟩

theorem segal_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [X.IsStrictSegal] : Y.IsStrictSegal where
  segal n := by
    have spine_natural (p : X.obj (op ⦋n⦌)) :
        (X.spine n p).map e.hom = Y.spine n (e.hom.app _ p) := by
      apply SSet.Path.ext
      · funext i
        simp only [SSet.Path.map_vertex, SSet.spine_vertex, NatTrans.naturality_apply]
      · funext i
        simp only [SSet.Path.map_arrow, SSet.spine_arrow, NatTrans.naturality_apply]
    have hinv (p : Y.Path n) : (p.map e.inv).map e.hom = p := by
      apply SSet.Path.ext <;> funext i
      · simp only [SSet.Path.map_vertex, Iso.inv_hom_id_app_apply]
      · simp only [SSet.Path.map_arrow, Iso.inv_hom_id_app_apply]
    have hhom (p : X.Path n) : (p.map e.hom).map e.inv = p := by
      apply SSet.Path.ext <;> funext i
      · simp only [SSet.Path.map_vertex, Iso.hom_inv_id_app_apply]
      · simp only [SSet.Path.map_arrow, Iso.hom_inv_id_app_apply]
    have hX := SSet.IsStrictSegal.segal (X := X) n
    constructor
    · intro a b hab
      let a' := e.inv.app (op ⦋n⦌) a
      let b' := e.inv.app (op ⦋n⦌) b
      have ha : e.hom.app (op ⦋n⦌) a' = a := Iso.inv_hom_id_app_apply e _ a
      have hb : e.hom.app (op ⦋n⦌) b' = b := Iso.inv_hom_id_app_apply e _ b
      have he : Y.spine n (e.hom.app _ a') = Y.spine n (e.hom.app _ b') := by
        rwa [ha, hb]
      rw [← spine_natural, ← spine_natural] at he
      have h := congrArg (fun p : Y.Path n => p.map e.inv) he
      simp only [hhom] at h
      exact ha.symm.trans ((congrArg (fun x => e.hom.app (op ⦋n⦌) x) (hX.injective h)).trans hb)
    · intro p
      obtain ⟨x, hx⟩ := hX.surjective (p.map e.inv)
      refine ⟨e.hom.app _ x, ?_⟩
      rw [← spine_natural, hx, hinv]


theorem segal_rightKan (C : Semicategory.{u}) :
    SSet.IsStrictSegal ((J.op.ran (H := Type u)).obj (semiNerve C)) :=
  segal_of_iso ((nerve (Split C)).rightKanExtensionUnique (counit C)
    ((J.op.ran (H := Type u)).obj (semiNerve C)) (J.op.ranCounit.app (semiNerve C)))

end OMA.P_mo_514280

open OMA.P_mo_514280

theorem OMA.solution : type_of% @OMA.S_mo_514280.main := by
  exact segal_rightKan
