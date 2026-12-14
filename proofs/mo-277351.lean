import OMAStatements.S_mo_277351
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected

/- Crux: For all topological spaces X and Y, all maps f : Y → X, all sheaves
F : AbSheaf Y and G : AbSheaf X, every morphism φ : AbSheafHom F (invImage f G),
every open U ⊆ Y with open image and preconnected fibers over its image, and
every s ∈ F(U), the values of φ(U)(s) agree at any two points of U over the
same x ∈ f '' U. Moreover, for every x ∈ f '' U there are an open neighborhood
V ⊆ f '' U of x and a section t ∈ G(V) such that for all y ∈ U with f y ∈ V,
the value of φ(U)(s) at y is the germ of t at f y. -/

namespace OMA.S_mo_277351

open Set
noncomputable section

private theorem germ_res_eq {X : Type} [TopologicalSpace X] (F : AbSheaf X)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : V ⊆ U) {x : X}
    (hx : x ∈ V) (s : F.sec U hU) :
    germ F hV hx (F.res hU hV h s) = germ F hU (h hx) s :=
  Quotient.sound (s := germSetoid F x)
    ⟨V, hV, hx, subset_rfl, h, F.res_id hV _⟩

private def germHom {X : Type} [TopologicalSpace X] (F : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    F.sec U hU →+ Stalk F x where
  toFun := germ F hU hx
  map_zero' := by
    have h := germ_res_eq F isOpen_univ hU (subset_univ U) hx 0
    rw [map_zero] at h
    exact h
  map_add' a b := by
    have h : U ⊆ U ∩ U := fun _ hu => ⟨hu, hu⟩
    refine Quotient.sound (s := germSetoid F x) ⟨U, hU, hx, subset_rfl, h, ?_⟩
    change F.res hU hU subset_rfl (a + b) =
      F.res (hU.inter hU) hU h
        (F.res hU (hU.inter hU) inter_subset_left a +
         F.res hU (hU.inter hU) inter_subset_right b)
    rw [F.res_id, map_add, F.res_comp, F.res_comp, F.res_id, F.res_id]

private theorem germs_inj {X : Type} [TopologicalSpace X] (F : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {s t : F.sec U hU}
    (h : ∀ x : U, germ F hU x.2 s = germ F hU x.2 t) : s = t := by
  classical
  have hex (x : U) := Quotient.exact (s := germSetoid F x.1) (h x)
  change ∀ x : U, ∃ (W : Set X) (hW : IsOpen W) (_ : x.1 ∈ W)
    (hs ht : W ⊆ U), F.res hU hW hs s = F.res hU hW ht t at hex
  choose W hW hx hs ht he using hex
  exact F.locality hU U W hW hs (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
    s t he

private theorem addHomExt {X : Type} [TopologicalSpace X] {F G : AbSheaf X}
    {a b : AbSheafHom F G} (h : ∀ U hU s, a.app U hU s = b.app U hU s) : a = b := by
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      congr
      funext U hU
      exact AddMonoidHom.ext (h U hU)

private theorem preconn_const {X A : Type} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (a : S → A)
    (ha : ∀ x : S, ∃ V : Set X, IsOpen V ∧ x.1 ∈ V ∧
      ∀ z : S, z.1 ∈ V → a z = a x) (x y : S) : a x = a y := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hc : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨V, hV, hz, h⟩ := ha z
    have hh : a =ᶠ[nhds z] fun _ => a z :=
      Filter.eventually_of_mem ((hV.preimage continuous_subtype_val).mem_nhds hz) h
    exact continuousAt_const.congr hh.symm
  exact (isPreconnected_univ.image a hc.continuousOn).subsingleton
    (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))

private structure GoodOpen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) where
  U : Set Y
  openU : IsOpen U
  openImage : IsOpen (f '' U)
  fiber : ∀ x ∈ f '' U, IsPreconnected (U ∩ f ⁻¹' {x})

private theorem fiber_values {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {G : AbSheaf X} (U : GoodOpen f)
    (s : (invImage f G).sec U.U U.openU) {x : X}
    (y z : U.U) (hy : f y = x) (hz : f z = x) :
    (hy ▸ s.1 y : Stalk G x) = (hz ▸ s.1 z : Stalk G x) := by
  let S := U.U ∩ f ⁻¹' {x}
  let a : S → Stalk G x := fun w => (show f w.1 = x from w.2.2) ▸ s.1 ⟨w.1, w.2.1⟩
  apply preconn_const (U.fiber x ⟨y, y.2, hy⟩) a _ ⟨y, y.2, hy⟩ ⟨z, z.2, hz⟩
  intro w
  obtain ⟨V, hV, B, hB, hw, _, hBV, t, ht⟩ := s.2 ⟨w.1, w.2.1⟩
  refine ⟨B, hB, hw, fun v hv => ?_⟩
  have hvx : f v.1 = x := v.2.2
  have hwx : f w.1 = x := w.2.2
  have he (p : Y) (hp : p ∈ U.U) (hpx : f p = x) (hpB : p ∈ B) :
      (hpx ▸ s.1 ⟨p, hp⟩ : Stalk G x) =
        germ G hV (hpx ▸ hBV ⟨p, hpB, rfl⟩) t := by
    cases hpx
    exact ht ⟨p, hp⟩ hpB
  exact (he v v.2.1 hvx hv).trans (he w w.2.1 hwx hw).symm

private def fiberPick {X Y : Type} {f : Y → X} {U : Set Y} {x : X} (hx : x ∈ f '' U) :
    {y : U // f y = x} :=
  ⟨⟨Classical.choose hx, (Classical.choose_spec hx).1⟩, (Classical.choose_spec hx).2⟩

private theorem fiber_descends {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsOpenMap f) {G : AbSheaf X} (U : GoodOpen f)
    (s : (invImage f G).sec U.U U.openU) (x : f '' U.U) :
    ∃ (V : Set X) (hV : IsOpen V) (_ : x.1 ∈ V) (hVU : V ⊆ f '' U.U) (t : G.sec V hV),
      ∀ z : V, let p := fiberPick (hVU z.2)
        (p.2 ▸ s.1 p.1 : Stalk G z.1) = germ G hV z.2 t := by
  let p := fiberPick x.2
  obtain ⟨A, hA, B, hB, hpB, hBU, hBA, t, ht⟩ := s.2 p.1
  refine ⟨f '' B, hf B hB, ⟨p.1, hpB, p.2⟩, image_mono hBU,
    G.res hA (hf B hB) hBA t, fun z => ?_⟩
  dsimp only
  let w := fiberPick z.2
  rw [fiber_values U s _ (⟨w.1, hBU w.1.2⟩ : U.U) (fiberPick (image_mono hBU z.2)).2 w.2,
    germ_res_eq]
  have he (y : B) (q : X) (hq : f y.1 = q) :
      (hq ▸ s.1 ⟨y.1, hBU y.2⟩ : Stalk G q) =
        germ G hA (hBA ⟨y.1, y.2, hq⟩) t := by
    cases hq
    exact ht ⟨y.1, hBU y.2⟩ y.2
  exact he w.1 z.1 w.2

private theorem map_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (h : IsLocallyConnectedMap f) : IsOpenMap f := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨U, _, hyU, hUW, ho, _⟩ := h.2 W hW y hy
  exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem _ hyU)) (image_mono hUW)

private def pullStalk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X}
    (φ : AbSheafHom F (invImage f G)) (y : Y) : Stalk F y →+ Stalk G (f y) where
  toFun := Quotient.lift (fun a => (φ.app a.U a.hU a.s).1 ⟨y, a.hx⟩) (by
    rintro a b ⟨V, hV, hy, ha, hb, he⟩
    have ea := congrArg (fun s : (invImage f G).sec V hV => s.1 ⟨y, hy⟩)
      (φ.naturality a.hU hV ha a.s)
    have eb := congrArg (fun s : (invImage f G).sec V hV => s.1 ⟨y, hy⟩)
      (φ.naturality b.hU hV hb b.s)
    exact ea.trans ((congrArg (fun t => (φ.app V hV t).1 ⟨y, hy⟩) he).trans eb.symm))
  map_zero' := by
    change (φ.app univ isOpen_univ 0).1 ⟨y, mem_univ y⟩ = 0
    rw [map_zero]
    rfl
  map_add' := by
    intro a b
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    let h := a.hU.inter b.hU
    let w : ↥(a.U ∩ b.U) := ⟨y, a.hx, b.hx⟩
    change (φ.app _ h (F.res a.hU h inter_subset_left a.s +
      F.res b.hU h inter_subset_right b.s)).1 w =
      (φ.app a.U a.hU a.s).1 ⟨y, a.hx⟩ + (φ.app b.U b.hU b.s).1 ⟨y, b.hx⟩
    rw [map_add, ← φ.naturality, ← φ.naturality]
    rfl

private abbrev FiberSymbol {X Y : Type} [TopologicalSpace Y]
    (f : Y → X) (F : AbSheaf Y) (x : X) := (y : {y : Y // f y = x}) × Stalk F y.1

private def testFree {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (φ : AbSheafHom F (invImage f G))
    (x : X) : FreeAbelianGroup (FiberSymbol f F x) →+ Stalk G x :=
  FreeAbelianGroup.lift fun ⟨y, a⟩ => y.2 ▸ pullStalk φ y.1 a

private def fiberKernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (F : AbSheaf Y) (x : X) : AddSubgroup (FreeAbelianGroup (FiberSymbol f F x)) where
  carrier := {a | ∀ (G : AbSheaf X) (φ : AbSheafHom F (invImage f G)), testFree φ x a = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' ha hb G φ := by rw [map_add, ha G φ, hb G φ, add_zero]
  neg_mem' ha G φ := by rw [map_neg, ha G φ, neg_zero]

private abbrev FiberGroup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (F : AbSheaf Y) (x : X) := _ ⧸ fiberKernel f F x

private def fiberEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (φ : AbSheafHom F (invImage f G))
    (x : X) : FiberGroup f F x →+ Stalk G x :=
  QuotientAddGroup.lift _ (testFree φ x) (fun _ h => h G φ)

private theorem fiber_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {x : X} {a b : FiberGroup f F x}
    (h : ∀ (G : AbSheaf X) (φ : AbSheafHom F (invImage f G)), fiberEval φ x a = fiberEval φ x b) :
    a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  apply QuotientAddGroup.leftRel_apply.mpr
  intro G φ
  have he := h G φ
  change testFree φ x a = testFree φ x b at he
  change testFree φ x (-a + b) = 0
  rw [map_add, map_neg, he, neg_add_cancel]

private def fiberGen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {x : X} (y : Y) (hy : f y = x) (a : Stalk F y) :
    FiberGroup f F x := QuotientAddGroup.mk (FreeAbelianGroup.of ⟨⟨y, hy⟩, a⟩)

private theorem fiberEval_gen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (φ : AbSheafHom F (invImage f G))
    {x : X} (y : Y) (hy : f y = x) (a : Stalk F y) :
    fiberEval φ x (fiberGen y hy a) = (hy ▸ pullStalk φ y a) := by
  unfold fiberEval fiberGen
  change testFree φ x (FreeAbelianGroup.of (⟨⟨y, hy⟩, a⟩ : FiberSymbol f F x)) = _
  exact FreeAbelianGroup.lift_apply_of _ _

private def familyRes {X : Type} {A : X → Type} [∀ x, AddCommGroup (A x)]
    {V W : Set X} (h : V ⊆ W) : ((x : W) → A x.1) →+ ((x : V) → A x.1) where
  toFun s x := s ⟨x.1, h x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def localSpan {X : Type} [TopologicalSpace X] {A : X → Type}
    [∀ x, AddCommGroup (A x)] (J : ∀ V : Set X, AddSubgroup ((x : V) → A x.1))
    (restrict : ∀ {V W} (h : V ⊆ W) {s}, s ∈ J W → familyRes h s ∈ J V)
    (W : Set X) (hW : IsOpen W) : AddSubgroup ((x : W) → A x.1) where
  carrier := {s | ∀ x : W, ∃ (V : Set X), IsOpen V ∧ x.1 ∈ V ∧
    ∃ h : V ⊆ W, familyRes h s ∈ J V}
  zero_mem' x := ⟨W, hW, x.2, subset_rfl, (J W).zero_mem⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V, hV, hxV, hsV, es⟩ := hs x
    obtain ⟨U, hU, hxU, htU, et⟩ := ht x
    refine ⟨V ∩ U, hV.inter hU, ⟨hxV, hxU⟩, inter_subset_left.trans hsV, ?_⟩
    exact (J (V ∩ U)).add_mem (restrict inter_subset_left es) (restrict inter_subset_right et)
  neg_mem' := by
    intro s hs x
    obtain ⟨V, hV, hxV, hVW, h⟩ := hs x
    exact ⟨V, hV, hxV, hVW, (J V).neg_mem h⟩

private def localSheaf {X : Type} [TopologicalSpace X] {A : X → Type}
    [∀ x, AddCommGroup (A x)] (J : ∀ V : Set X, AddSubgroup ((x : V) → A x.1))
    (restrict : ∀ {V W} (h : V ⊆ W) {s}, s ∈ J W → familyRes h s ∈ J V) :
    AbSheaf X where
  sec W hW := localSpan J restrict W hW
  instAddCommGroup _ _ := inferInstance
  res {_ V} _ hV h :=
    { toFun := fun s => ⟨familyRes h s.1, fun x => by
        obtain ⟨U, hU, hx, hUW, hu⟩ := s.2 ⟨x.1, h x.2⟩
        exact ⟨U ∩ V, hU.inter hV, ⟨hx, x.2⟩, inter_subset_right, restrict inter_subset_left hu⟩⟩
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
  res_id _ _ := Subtype.ext rfl
  res_comp _ _ _ _ _ _ := Subtype.ext rfl
  locality _ _ V _ hsub hcov s t hst := by
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov x.2)
    exact congrArg (fun a => a.1 ⟨x.1, hi⟩) (hst i)
  gluing {W} _ _ V hV hsub hcov s hcompat := by
    classical
    let ix := fun x hx => Classical.choose (mem_iUnion.mp (hcov (show x ∈ _ from hx)))
    have hix x hx : x ∈ V (ix x hx) := Classical.choose_spec (mem_iUnion.mp (hcov hx))
    let g := fun x : W => (s (ix x.1 x.2)).1 ⟨x.1, hix x.1 x.2⟩
    have hg (i) (x : V i) : g ⟨x.1, hsub i x.2⟩ = (s i).1 x :=
      congrArg (fun a => a.1 ⟨x.1, hix x.1 (hsub i x.2), x.2⟩)
        (hcompat (ix x.1 (hsub i x.2)) i)
    refine ⟨⟨g, fun x => ?_⟩, fun i => Subtype.ext (funext (hg i))⟩
    let i := ix x.1 x.2
    obtain ⟨U, hU, hx, hUi, hUmem⟩ := (s i).2 ⟨x.1, hix x.1 x.2⟩
    refine ⟨U, hU, hx, hUi.trans (hsub i), ?_⟩
    exact (show familyRes (hUi.trans (hsub i)) g = familyRes hUi (s i).1 from
      funext fun z => hg i ⟨z.1, hUi z.2⟩) ▸ hUmem

private def chart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} (U : GoodOpen f) (s : F.sec U.U U.openU)
    (x : f '' U.U) : FiberGroup f F x.1 :=
  let p := fiberPick x.2
  fiberGen p.1 p.2 (germ F U.openU p.1.2 s)

private theorem chart_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} (U : GoodOpen f) (s : F.sec U.U U.openU)
    (x : f '' U.U) (y : U.U) (hy : f y = x.1) :
    chart U s x = fiberGen (f := f) (F := F) y.1 hy (germ F U.openU y.2 s) := by
  apply fiber_ext
  intro G φ
  unfold chart
  rw [fiberEval_gen, fiberEval_gen]
  exact fiber_values U (φ.app U.U U.openU s) (fiberPick x.2).1 y (fiberPick x.2).2 hy

private def chartSpan {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (F : AbSheaf Y) (V : Set X) :
    AddSubgroup ((x : V) → FiberGroup f F x.1) :=
  AddSubgroup.closure {a | ∃ (U : GoodOpen f) (s : F.sec U.U U.openU)
    (h : V ⊆ f '' U.U), a = familyRes h (chart U s)}

private theorem chartSpan_res {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {V W : Set X} (h : V ⊆ W) {s}
    (hs : s ∈ chartSpan f F W) : familyRes h s ∈ chartSpan f F V := by
  apply (show chartSpan f F W ≤ (chartSpan f F V).comap (familyRes h) from ?_) hs
  rw [chartSpan, AddSubgroup.closure_le]
  rintro _ ⟨U, t, hW, rfl⟩
  exact AddSubgroup.subset_closure ⟨U, t, h.trans hW, rfl⟩

private def leftSheaf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (F : AbSheaf Y) : AbSheaf X :=
  localSheaf (chartSpan f F) chartSpan_res

private def chartSec {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} (U : GoodOpen f) (s : F.sec U.U U.openU) :
    (leftSheaf f F).sec (f '' U.U) U.openImage :=
  ⟨chart U s, fun x => ⟨f '' U.U, U.openImage, x.2, subset_rfl,
    AddSubgroup.subset_closure ⟨U, s, subset_rfl, rfl⟩⟩⟩

private theorem realizable {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {W : Set X} (hW : IsOpen W) (a : (x : W) → Stalk G x.1)
    (ha : IsLocallyPulledBack id G W a) :
    ∃ s : G.sec W hW, ∀ x : W, germ G hW x.2 s = a x := by
  classical
  have hloc (x : W) : ∃ (U : Set X) (hU : IsOpen U) (_ : x.1 ∈ U)
      (hUW : U ⊆ W) (s : G.sec U hU), ∀ z : U, germ G hU z.2 s = a ⟨z.1, hUW z.2⟩ := by
    obtain ⟨V, hV, U, hU, hx, hUW, hUV, t, ht⟩ := ha x
    let h : U ⊆ V := fun z hz => hUV ⟨z, hz, rfl⟩
    exact ⟨U, hU, hx, hUW, G.res hV hU h t,
      fun z => (germ_res_eq G hV hU h z.2 t).trans (ht ⟨z.1, hUW z.2⟩ z.2).symm⟩
  choose U hU hx hsub s hs using hloc
  have hcov : W ⊆ ⋃ x : W, U x := fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx _⟩
  obtain ⟨t, ht⟩ := G.gluing hW W U hU hsub hcov s (fun i j => by
    apply germs_inj
    intro z
    rw [germ_res_eq, germ_res_eq]
    exact (hs i ⟨z.1, z.2.1⟩).trans (hs j ⟨z.1, z.2.2⟩).symm)
  refine ⟨t, fun x => ?_⟩
  exact (germ_res_eq G hW (hU x) (hsub x) (hx x) t).symm.trans
    ((congrArg (germ G (hU x) (hx x)) (ht x)).trans (hs x ⟨x.1, hx x⟩))

private def evaluateFamily {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (φ : AbSheafHom F (invImage f G))
    (W : Set X) : ((x : W) → FiberGroup f F x.1) →+ ((x : W) → Stalk G x.1) where
  toFun a x := fiberEval φ x.1 (a x)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private theorem eval_span {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (hf : IsOpenMap f)
    (φ : AbSheafHom F (invImage f G)) {W : Set X} (hW : IsOpen W) {a}
    (ha : a ∈ chartSpan f F W) : IsLocallyPulledBack id G W (evaluateFamily φ W a) := by
  apply (show chartSpan f F W ≤ (invImageSubgroup id G W hW).comap (evaluateFamily φ W) from ?_) ha
  rw [chartSpan, AddSubgroup.closure_le]
  rintro _ ⟨U, s, h, rfl⟩ x
  obtain ⟨V, hV, hx, hsub, t, ht⟩ :=
    fiber_descends hf U (φ.app U.U U.openU s) ⟨x.1, h x.2⟩
  refine ⟨V, hV, V ∩ W, hV.inter hW, ⟨hx, x.2⟩, inter_subset_right,
    fun z ⟨w, hw, hwz⟩ => hwz ▸ hw.1, t, fun z hz => ?_⟩
  change fiberEval φ z.1 (chart U s ⟨z.1, h z.2⟩) = _
  unfold chart
  rw [fiberEval_gen]
  exact ht ⟨z.1, hz.1⟩

private theorem eval_local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (hf : IsOpenMap f)
    (φ : AbSheafHom F (invImage f G)) {W : Set X} (hW : IsOpen W)
    (a : (leftSheaf f F).sec W hW) :
    IsLocallyPulledBack id G W (evaluateFamily φ W a.1) := by
  intro x
  obtain ⟨V, hV, hx, hVW, hv⟩ := a.2 x
  obtain ⟨B, hB, U, hU, hxU, hUV, hUB, t, ht⟩ :=
    eval_span hf φ hV hv ⟨x.1, hx⟩
  exact ⟨B, hB, U, hU, hxU, hUV.trans hVW, hUB, t, fun z hz => ht ⟨z.1, hUV hz⟩ hz⟩

private def extendApp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (hf : IsOpenMap f)
    (φ : AbSheafHom F (invImage f G)) (W : Set X) (hW : IsOpen W)
    (a : (leftSheaf f F).sec W hW) : G.sec W hW :=
  Classical.choose (realizable G hW _ (eval_local hf φ hW a))

private theorem extend_germ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (hf : IsOpenMap f)
    (φ : AbSheafHom F (invImage f G)) {W : Set X} (hW : IsOpen W)
    (a : (leftSheaf f F).sec W hW) (x : W) :
    germ G hW x.2 (extendApp hf φ W hW a) = fiberEval φ x.1 (a.1 x) :=
  Classical.choose_spec (realizable G hW _ (eval_local hf φ hW a)) x

private def extendHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} (hf : IsOpenMap f)
    (φ : AbSheafHom F (invImage f G)) : AbSheafHom (leftSheaf f F) G where
  app W hW :=
    { toFun := extendApp hf φ W hW
      map_zero' := by
        apply germs_inj
        intro x
        change germ G hW x.2 (extendApp hf φ W hW 0) = germHom G hW x.2 0
        rw [extend_germ, map_zero]
        exact map_zero _
      map_add' := by
        intro a b
        apply germs_inj
        intro x
        change germ G hW x.2 (extendApp hf φ W hW (a + b)) =
          germHom G hW x.2 (extendApp hf φ W hW a + extendApp hf φ W hW b)
        rw [extend_germ, map_add]
        change fiberEval φ x.1 (a.1 x + b.1 x) =
          germ G hW x.2 (extendApp hf φ W hW a) + germ G hW x.2 (extendApp hf φ W hW b)
        rw [extend_germ, extend_germ, map_add] }
  naturality hW hV h a := by
    apply germs_inj
    intro x
    change germ G hV x.2 (G.res hW hV h (extendApp hf φ _ hW a)) =
      germ G hV x.2 (extendApp hf φ _ hV _)
    exact (germ_res_eq G hW hV h x.2 _).trans
      ((extend_germ hf φ hW a ⟨x.1, h x.2⟩).trans
        (extend_germ hf φ hV ((leftSheaf f F).res hW hV h a) x).symm)

private def spanSec {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {W : Set X} (hW : IsOpen W) :
    chartSpan f F W →+ (leftSheaf f F).sec W hW where
  toFun a := ⟨a.1, fun x => ⟨W, hW, x.2, subset_rfl, a.2⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private theorem hom_chart_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} {G : AbSheaf X} {α β : AbSheafHom (leftSheaf f F) G}
    (h : ∀ (U : GoodOpen f) (s : F.sec U.U U.openU),
      α.app _ U.openImage (chartSec U s) = β.app _ U.openImage (chartSec U s)) : α = β := by
  have span (W : Set X) (hW : IsOpen W) (a : (x : W) → FiberGroup f F x.1)
      (ha : a ∈ chartSpan f F W) :
      α.app W hW (spanSec hW ⟨a, ha⟩) = β.app W hW (spanSec hW ⟨a, ha⟩) := by
    refine AddSubgroup.closure_induction (p := fun a ha =>
      α.app W hW (spanSec hW ⟨a, ha⟩) = β.app W hW (spanSec hW ⟨a, ha⟩)) ?_ ?_ ?_ ?_ ha
    · intro b hb
      obtain ⟨U, s, hsub, rfl⟩ := hb
      have he : spanSec hW ⟨familyRes hsub (chart U s),
          AddSubgroup.subset_closure ⟨U, s, hsub, rfl⟩⟩ =
          (leftSheaf f F).res U.openImage hW hsub (chartSec U s) := Subtype.ext rfl
      rw [he, ← α.naturality, ← β.naturality, h]
    · change ((α.app W hW).comp (spanSec hW)) 0 = ((β.app W hW).comp (spanSec hW)) 0
      rw [map_zero, map_zero]
    · intro a b ha hb ea eb
      change ((α.app W hW).comp (spanSec hW)) (⟨a, ha⟩ + ⟨b, hb⟩) =
        ((β.app W hW).comp (spanSec hW)) (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ea eb
    · intro a ha ea
      change ((α.app W hW).comp (spanSec hW)) (-⟨a, ha⟩) =
        ((β.app W hW).comp (spanSec hW)) (-⟨a, ha⟩)
      rw [map_neg, map_neg]
      exact congrArg Neg.neg ea
  apply addHomExt
  intro W hW s
  apply germs_inj
  intro x
  obtain ⟨V, hV, hx, hVW, hv⟩ := s.2 x
  have he := span V hV _ hv
  change α.app V hV ((leftSheaf f F).res hW hV hVW s) =
    β.app V hV ((leftSheaf f F).res hW hV hVW s) at he
  rw [← α.naturality, ← β.naturality] at he
  exact (germ_res_eq G hW hV hVW hx _).symm.trans
    ((congrArg (germ G hV hx) he).trans (germ_res_eq G hW hV hVW hx _))

private theorem unitFamily_exists {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {W : Set Y} (hW : IsOpen W) (y : W) :
    ∃ U : GoodOpen f, y.1 ∈ U.U ∧ U.U ⊆ W := by
  obtain ⟨U, hU, hy, hUW, hI, hp⟩ := hf.2 W hW y.1 y.2
  exact ⟨⟨U, hU, hI, hp⟩, hy, hUW⟩

private def unitValue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {F : AbSheaf Y} {W : Set Y}
    (hW : IsOpen W) (s : F.sec W hW) (y : W) : Stalk (leftSheaf f F) (f y.1) :=
  let U := Classical.choose (unitFamily_exists hf hW y)
  let h := Classical.choose_spec (unitFamily_exists hf hW y)
  germ (leftSheaf f F) U.openImage (mem_image_of_mem _ h.1)
    (chartSec U (F.res hW U.openU h.2 s))

private theorem unitValue_chart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {F : AbSheaf Y} {W : Set Y}
    (hW : IsOpen W) (s : F.sec W hW) (y : W) (U : GoodOpen f)
    (hy : y.1 ∈ U.U) (hUW : U.U ⊆ W) :
    unitValue hf hW s y = germ (leftSheaf f F) U.openImage (mem_image_of_mem _ hy)
      (chartSec U (F.res hW U.openU hUW s)) := by
  let B := Classical.choose (unitFamily_exists hf hW y)
  let hB := Classical.choose_spec (unitFamily_exists hf hW y)
  obtain ⟨C, hyC, hC⟩ := unitFamily_exists hf (B.openU.inter U.openU)
    ⟨y.1, hB.1, hy⟩
  refine Quotient.sound (s := germSetoid (leftSheaf f F) (f y.1))
    ⟨f '' C.U, C.openImage, mem_image_of_mem _ hyC, image_mono (hC.trans inter_subset_left),
      image_mono (hC.trans inter_subset_right), ?_⟩
  apply Subtype.ext
  funext x
  let p := fiberPick x.2
  change chart B (F.res hW B.openU hB.2 s) ⟨x.1, _⟩ =
    chart U (F.res hW U.openU hUW s) ⟨x.1, _⟩
  rw [chart_at B _ _ ⟨p.1, (hC p.1.2).1⟩ p.2, chart_at U _ _ ⟨p.1, (hC p.1.2).2⟩ p.2]
  rw [germ_res_eq, germ_res_eq]

private theorem transport_zero {X : Type} {A : X → Type} [∀ x, AddCommGroup (A x)]
    {x y : X} (h : x = y) : (h ▸ (0 : A x) : A y) = 0 := by cases h; rfl

private theorem transport_add {X : Type} {A : X → Type} [∀ x, AddCommGroup (A x)]
    {x y : X} (h : x = y) (a b : A x) :
    (h ▸ (a + b) : A y) = (h ▸ a : A y) + (h ▸ b : A y) := by cases h; rfl

private def chartHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {F : AbSheaf Y} (U : GoodOpen f) :
    F.sec U.U U.openU →+ (leftSheaf f F).sec (f '' U.U) U.openImage where
  toFun := chartSec U
  map_zero' := by
    apply Subtype.ext
    funext x
    apply fiber_ext
    intro G φ
    change fiberEval φ x.1 (chart U 0 x) = fiberEval φ x.1 0
    let p := fiberPick x.2
    rw [chart_at U _ x p.1 p.2, fiberEval_gen, map_zero]
    change (p.2 ▸ (φ.app _ U.openU 0).1 p.1 : Stalk G x.1) = 0
    rw [map_zero]
    exact transport_zero (A := Stalk G) p.2
  map_add' s t := by
    apply Subtype.ext
    funext x
    apply fiber_ext
    intro G φ
    change fiberEval φ x.1 (chart U (s + t) x) =
      fiberEval φ x.1 (chart U s x + chart U t x)
    rw [map_add]
    let p := fiberPick x.2
    rw [chart_at U (s + t) x p.1 p.2, chart_at U s x p.1 p.2, chart_at U t x p.1 p.2,
      fiberEval_gen, fiberEval_gen, fiberEval_gen]
    change (p.2 ▸ (φ.app _ U.openU (s + t)).1 p.1 : Stalk G x.1) =
      (p.2 ▸ (φ.app _ U.openU s).1 p.1 : Stalk G x.1) +
        (p.2 ▸ (φ.app _ U.openU t).1 p.1 : Stalk G x.1)
    rw [map_add]
    exact transport_add (A := Stalk G) p.2 _ _

private def unitApp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {F : AbSheaf Y} {W : Set Y}
    (hW : IsOpen W) (s : F.sec W hW) : (invImage f (leftSheaf f F)).sec W hW :=
  ⟨unitValue hf hW s, fun y => by
    obtain ⟨U, hy, hUW⟩ := unitFamily_exists hf hW y
    exact ⟨f '' U.U, U.openImage, U.U, U.openU, hy, hUW, subset_rfl,
      chartSec U (F.res hW U.openU hUW s), fun z hz => unitValue_chart hf hW s z U hz hUW⟩⟩

private def unitHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y) :
    AbSheafHom F (invImage f (leftSheaf f F)) where
  app W hW :=
    { toFun := unitApp hf hW
      map_zero' := by
        apply Subtype.ext
        funext y
        obtain ⟨U, hy, hUW⟩ := unitFamily_exists hf hW y
        change unitValue hf hW 0 y = 0
        rw [unitValue_chart hf hW 0 y U hy hUW]
        exact ((germHom (leftSheaf f F) U.openImage (mem_image_of_mem _ hy)).comp
          ((chartHom U).comp (F.res hW U.openU hUW))).map_zero
      map_add' s t := by
        apply Subtype.ext
        funext y
        obtain ⟨U, hy, hUW⟩ := unitFamily_exists hf hW y
        change unitValue hf hW (s + t) y = unitValue hf hW s y + unitValue hf hW t y
        rw [unitValue_chart hf hW (s + t) y U hy hUW, unitValue_chart hf hW s y U hy hUW,
          unitValue_chart hf hW t y U hy hUW]
        exact ((germHom (leftSheaf f F) U.openImage (mem_image_of_mem _ hy)).comp
          ((chartHom U).comp (F.res hW U.openU hUW))).map_add s t }
  naturality hW hV hVW s := by
    apply Subtype.ext
    funext y
    obtain ⟨U, hy, hUV⟩ := unitFamily_exists hf hV y
    change unitValue hf hW s ⟨y.1, hVW y.2⟩ = unitValue hf hV (F.res hW hV hVW s) y
    rw [unitValue_chart hf hW s _ U hy (hUV.trans hVW),
      unitValue_chart hf hV (F.res hW hV hVW s) y U hy hUV, F.res_comp]

private def transposeHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {F : AbSheaf Y} {G : AbSheaf X}
    (α : AbSheafHom (leftSheaf f F) G) : AbSheafHom F (invImage f G) :=
  (unitHom hf F).comp (invImageMap f α)

private theorem transpose_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) {F : AbSheaf Y} {G : AbSheaf X}
    (α : AbSheafHom (leftSheaf f F) G) {W : Set Y} (hW : IsOpen W) (s : F.sec W hW)
    (y : W) (U : GoodOpen f) (hy : y.1 ∈ U.U) (hUW : U.U ⊆ W) :
    ((transposeHom hf α).app W hW s).1 y =
      germ G U.openImage (mem_image_of_mem _ hy)
        (α.app _ U.openImage (chartSec U (F.res hW U.openU hUW s))) := by
  change stalkMap α (f y.1) (unitValue hf hW s y) = _
  rw [unitValue_chart hf hW s y U hy hUW]
  rfl

private theorem adjoint_of_local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : IsLocallyConnectedMap f) : HasLeftAdjoint f := by
  let ho := map_open hf
  refine ⟨leftSheaf f, fun F G =>
    { toFun := transposeHom hf
      invFun := extendHom ho
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · intro α
    apply hom_chart_ext
    intro U s
    apply germs_inj
    intro x
    let p := fiberPick x.2
    have h (y : U.U) (z : X) (hy : f y = z) (hz : z ∈ f '' U.U) :
        fiberEval (transposeHom hf α) z (chart U s ⟨z, hz⟩) =
          germ G U.openImage hz (α.app _ U.openImage (chartSec U s)) := by
      cases hy
      rw [chart_at U s _ y rfl, fiberEval_gen]
      change ((transposeHom hf α).app U.U U.openU s).1 y = _
      rw [transpose_at hf α U.openU s y U y.2 subset_rfl, F.res_id]
    exact (extend_germ ho _ U.openImage (chartSec U s) x).trans (h p.1 x.1 p.2 x.2)
  · intro φ
    apply addHomExt
    intro W hW s
    apply Subtype.ext
    funext y
    obtain ⟨U, hy, hUW⟩ := unitFamily_exists hf hW y
    rw [transpose_at hf (extendHom ho φ) hW s y U hy hUW]
    change germ G U.openImage (mem_image_of_mem f hy) (extendApp ho φ _ U.openImage _) = _
    rw [extend_germ ho φ U.openImage _ ⟨f y.1, mem_image_of_mem _ hy⟩]
    change fiberEval φ (f y.1) (chart U _ ⟨f y.1, mem_image_of_mem _ hy⟩) = _
    rw [chart_at U _ _ ⟨y.1, hy⟩ rfl, fiberEval_gen]
    exact (congrArg (fun t : (invImage f G).sec U.U U.openU => t.1 ⟨y.1, hy⟩)
      (φ.naturality hW U.openU hUW s)).symm
  · intro F G₁ G₂ φ α
    apply addHomExt
    intro W hW s
    apply Subtype.ext
    funext y
    change stalkMap (α.comp φ) (f y.1) (unitValue hf hW s y) =
      stalkMap φ (f y.1) (stalkMap α (f y.1) (unitValue hf hW s y))
    generalize unitValue hf hW s y = a
    induction a using Quotient.ind with | _ a => rfl

private def ptConst {A : Type} [AddCommGroup A] (U : Set PUnit) (hU : IsOpen U) :
    A →+ (ptSheaf A).sec U hU where
  toFun a _ := a
  map_zero' := rfl
  map_add' _ _ := rfl

private def ptGerm {A : Type} [AddCommGroup A] : A →+ Stalk (ptSheaf A) PUnit.unit :=
  (germHom (ptSheaf A) isOpen_univ (mem_univ PUnit.unit)).comp (ptConst univ isOpen_univ)

private theorem ptGerm_eq {A : Type} [AddCommGroup A] {U : Set PUnit}
    (hU : IsOpen U) (hx : PUnit.unit ∈ U) (a : (ptSheaf A).sec U hU) :
    germ (ptSheaf A) hU hx a = ptGerm (a ⟨hx⟩) := by
  refine Quotient.sound (s := germSetoid (ptSheaf A) PUnit.unit)
    ⟨U, hU, hx, subset_rfl, subset_univ _, ?_⟩
  funext b
  rfl

private theorem ptGerm_inj {A : Type} [AddCommGroup A] : Function.Injective (ptGerm (A := A)) := by
  intro a b h
  obtain ⟨U, hU, hx, ha, hb, he⟩ := Quotient.exact (s := germSetoid (ptSheaf A) PUnit.unit) h
  exact congrArg (fun s : (ptSheaf A).sec U hU => s ⟨hx⟩) he

private def ptMap {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    AbSheafHom (ptSheaf A) (ptSheaf B) where
  app W hW :=
    { toFun := fun a x => g (a x)
      map_zero' := funext fun _ => map_zero _
      map_add' _ _ := funext fun _ => map_add _ _ _ }
  naturality _ _ _ _ := rfl

private def toPtProduct {ι : Type} {H : AbSheaf PUnit}
    (α : ι → AbSheafHom H (ptSheaf ℤ)) : AbSheafHom H (ptSheaf (ι → ℤ)) where
  app W hW :=
    { toFun := fun a x i => (α i).app W hW a x
      map_zero' := by
        funext x i
        exact congrFun (map_zero ((α i).app W hW)) x
      map_add' a b := by
        funext x i
        exact congrFun (map_add ((α i).app W hW) a b) x }
  naturality hW hV h a := by
    funext x i
    exact congrFun ((α i).naturality hW hV h a) x

private def pointMap (Y : Type) : Y → PUnit := fun _ => PUnit.unit

private theorem point_open (Y : Type) [TopologicalSpace Y] : IsOpenMap (pointMap Y) :=
  fun _ _ => isOpen_discrete _

private theorem point_local (Y : Type) [TopologicalSpace Y] [LocallyConnectedSpace Y] :
    IsLocallyConnectedMap (pointMap Y) := by
  refine ⟨continuous_const, fun W hW y hy => ?_⟩
  obtain ⟨U, hUW, hU, hyU, hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace Y›
      y W (hW.mem_nhds hy)
  refine ⟨U, hU, hyU, hUW, point_open Y U hU, fun x _ => ?_⟩
  convert hc.isPreconnected using 1
  ext z
  simp [pointMap, Subsingleton.elim x PUnit.unit]

private def supportedConstants {Y : Type} (W V : Set Y) : AddSubgroup (↥V → ℤ) where
  carrier := {s | (∀ x y : V, s x = s y) ∧ ∀ x : V, x.1 ∉ W → s x = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' {s t} hs ht := ⟨fun x y => congrArg₂ (· + ·) (hs.1 x y) (ht.1 x y),
    fun x hx => by change s x + t x = 0; rw [hs.2 x hx, ht.2 x hx, add_zero]⟩
  neg_mem' {s} hs := ⟨fun x y => congrArg Neg.neg (hs.1 x y),
    fun x hx => by change -s x = 0; rw [hs.2 x hx, neg_zero]⟩

private theorem supported_res {Y : Type} {W U V : Set Y} (h : U ⊆ V)
    {s : ↥V → ℤ} (hs : s ∈ supportedConstants W V) :
    familyRes (A := fun _ => ℤ) h s ∈ supportedConstants W U :=
  ⟨fun x y => hs.1 ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩, fun x hx => hs.2 ⟨x.1, h x.2⟩ hx⟩

private def testSheaf {Y : Type} [TopologicalSpace Y] (W : Set Y) : AbSheaf Y :=
  localSheaf (A := fun _ => ℤ) (supportedConstants W) supported_res

private def testOne {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W) :
    (testSheaf W).sec W hW :=
  ⟨fun _ => 1, fun x => ⟨W, hW, x.2, subset_rfl,
    ⟨fun _ _ => rfl, fun z hz => (hz z.2).elim⟩⟩⟩

private def testValue {Y : Type} {W : Set Y} (a : ↥W → ℤ) (y : Y) : ℤ := by
  classical
  exact if hy : y ∈ W then a ⟨y, hy⟩ else 0

private theorem testValue_at {Y : Type} {W : Set Y} (a : ↥W → ℤ) (y : W) :
    testValue a y.1 = a y := by
  unfold testValue
  rw [dif_pos y.2]

private def testApp {Y : Type} [TopologicalSpace Y] {W : Set Y} (a : ↥W → ℤ)
    (ha : ∀ x : W, ∃ B : Set Y, IsOpen B ∧ x.1 ∈ B ∧
      ∀ z : W, z.1 ∈ B → a z = a x)
    {V : Set Y} (hV : IsOpen V) (s : (testSheaf W).sec V hV) :
    (invImage (pointMap Y) (ptSheaf ℤ)).sec V hV :=
  ⟨fun y => ptGerm (s.1 y * testValue a y.1), fun y => by
    obtain ⟨U, hU, hy, hUV, hs⟩ := s.2 y
    have eq (z : V) (hz : z.1 ∈ U) : s.1 z = s.1 y := hs.1 ⟨z.1, hz⟩ ⟨y.1, hy⟩
    by_cases e : s.1 y = 0
    · refine ⟨univ, isOpen_univ, U, hU, hy, hUV, subset_univ _, ptConst _ _ 0, fun z hz => ?_⟩
      change ptGerm (s.1 z * testValue a z.1) = ptGerm 0
      rw [eq z hz, e, zero_mul]
    · have hUW : U ⊆ W := fun z hz => by
        by_contra hn
        exact e ((eq ⟨z, hUV hz⟩ hz).symm.trans (hs.2 ⟨z, hz⟩ hn))
      obtain ⟨B, hB, hyB, hBval⟩ := ha ⟨y.1, hUW hy⟩
      refine ⟨univ, isOpen_univ, U ∩ B, hU.inter hB, ⟨hy, hyB⟩,
        inter_subset_left.trans hUV, subset_univ _,
        ptConst _ _ (s.1 y * a ⟨y.1, hUW hy⟩), fun z hz => ?_⟩
      change ptGerm (s.1 z * testValue a z.1) = ptGerm (s.1 y * a ⟨y.1, hUW hy⟩)
      rw [eq z hz.1, testValue_at a ⟨z.1, hUW hz.1⟩, hBval _ hz.2]⟩

private def testHom {Y : Type} [TopologicalSpace Y] {W : Set Y} (a : ↥W → ℤ)
    (ha : ∀ x : W, ∃ B : Set Y, IsOpen B ∧ x.1 ∈ B ∧
      ∀ z : W, z.1 ∈ B → a z = a x) : AbSheafHom (testSheaf W) (invImage (pointMap Y) (ptSheaf ℤ)) where
  app V hV :=
    { toFun := testApp a ha hV
      map_zero' := by
        apply Subtype.ext
        funext y
        change ptGerm (0 * testValue a y.1) = 0
        rw [zero_mul, map_zero]
      map_add' s t := by
        apply Subtype.ext
        funext y
        change ptGerm ((s.1 y + t.1 y) * testValue a y.1) =
          ptGerm (s.1 y * testValue a y.1) + ptGerm (t.1 y * testValue a y.1)
        rw [add_mul, map_add] }
  naturality _ _ _ _ := Subtype.ext rfl

private theorem testHom_one {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W)
    (a : ↥W → ℤ) (ha : ∀ x : W, ∃ B : Set Y, IsOpen B ∧ x.1 ∈ B ∧
      ∀ z : W, z.1 ∈ B → a z = a x) (y : W) :
    ((testHom a ha).app W hW (testOne hW)).1 y = ptGerm (a y) := by
  change ptGerm (1 * testValue a y.1) = _
  rw [one_mul, testValue_at]

private theorem point_const_local {Y : Type} [TopologicalSpace Y] {G : AbSheaf PUnit}
    {W : Set Y} (hW : IsOpen W) (s : (invImage (pointMap Y) G).sec W hW) (y : W) :
    ∃ B : Set Y, IsOpen B ∧ y.1 ∈ B ∧ ∀ z : W, z.1 ∈ B → s.1 z = s.1 y := by
  obtain ⟨V, hV, B, hB, hy, _, hBV, t, ht⟩ := s.2 y
  exact ⟨B, hB, hy, fun z hz => (ht z hz).trans (ht y hy).symm⟩

private def coord {ι : Type} (i : ι) : (ι → ℤ) →+ ℤ where
  toFun a := a i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem joint_const {Y ι : Type} [TopologicalSpace Y]
    (h : HasLeftAdjoint (pointMap Y)) {W : Set Y} (hW : IsOpen W)
    (a : ι → ↥W → ℤ)
    (ha : ∀ i (x : W), ∃ B : Set Y, IsOpen B ∧ x.1 ∈ B ∧
      ∀ z : W, z.1 ∈ B → a i z = a i x) (x : W) :
    ∃ B : Set Y, IsOpen B ∧ x.1 ∈ B ∧ ∀ (z : W), z.1 ∈ B → ∀ i, a i z = a i x := by
  obtain ⟨L, adj, nat⟩ := h
  let F := testSheaf W
  let α (i : ι) := (adj F (ptSheaf ℤ)).symm (testHom (a i) (ha i))
  let αall := toPtProduct α
  let β := adj F (ptSheaf (ι → ℤ)) αall
  let s := β.app W hW (testOne hW)
  have proj (i : ι) : αall.comp (ptMap (coord i)) = α i := addHomExt fun _ _ _ => rfl
  have he (i : ι) : β.comp (invImageMap (pointMap Y) (ptMap (coord i))) =
      testHom (a i) (ha i) := by
    rw [← nat, proj]
    exact (adj F (ptSheaf ℤ)).apply_symm_apply _
  have val (i : ι) (y : W) :
      stalkMap (ptMap (coord i)) PUnit.unit (s.1 y) = ptGerm (a i y) :=
    (congrArg (fun ψ : AbSheafHom F (invImage (pointMap Y) (ptSheaf ℤ)) =>
      (ψ.app W hW (testOne hW)).1 y) (he i)).trans (testHom_one hW (a i) (ha i) y)
  obtain ⟨B, hB, hx, hs⟩ := point_const_local hW s x
  refine ⟨B, hB, hx, fun z hz i => ptGerm_inj ?_⟩
  rw [← val i z, ← val i x, hs z hz]

private theorem locallyConnected_of_point {Y : Type} [TopologicalSpace Y]
    (h : HasLeftAdjoint (pointMap Y)) : LocallyConnectedSpace Y := by
  classical
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x N hN
  obtain ⟨W, hWN, hW, hx⟩ := mem_nhds_iff.mp hN
  let xw : W := ⟨x, hx⟩
  let ι := {B : Set ↥W // IsClopen B ∧ xw ∈ B}
  let Q : Set ↥W := ⋂ i : ι, i.1
  have hxQ : xw ∈ Q := mem_iInter.mpr fun i => i.2.2
  let a (i : ι) (z : W) : ℤ := if z ∈ i.1 then 1 else 0
  have ha (i : ι) (z : W) : ∃ B : Set Y, IsOpen B ∧ z.1 ∈ B ∧
      ∀ v : W, v.1 ∈ B → a i v = a i z := by
    by_cases hz : z ∈ i.1
    · obtain ⟨B, hB, he⟩ := isOpen_induced_iff.mp i.2.1.2
      refine ⟨B, hB, show z ∈ Subtype.val ⁻¹' B from he ▸ hz, fun v hv => ?_⟩
      have hv' : v ∈ i.1 := he ▸ (show v ∈ Subtype.val ⁻¹' B from hv)
      simp [a, hz, hv']
    · obtain ⟨B, hB, he⟩ := isOpen_induced_iff.mp i.2.1.1.isOpen_compl
      refine ⟨B, hB, show z ∈ Subtype.val ⁻¹' B from he ▸ hz, fun v hv => ?_⟩
      have hv' : v ∈ (i.1)ᶜ := he ▸ (show v ∈ Subtype.val ⁻¹' B from hv)
      change v ∉ i.1 at hv'
      simp [a, hz, hv']
  have hQo : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨B, hB, hzB, he⟩ := joint_const h hW a ha z
    apply Filter.mem_of_superset ((hB.preimage continuous_subtype_val).mem_nhds hzB)
    intro v hv
    apply mem_iInter.mpr
    intro i
    have hz' : z ∈ i.1 := mem_iInter.mp hz i
    have hv' := he v hv i
    by_contra hn
    simp [a, hn, hz'] at hv'
  have hQc : IsClopen Q := ⟨isClosed_iInter fun i => i.2.1.1, hQo⟩
  have hQp : IsPreconnected Q := by
    rw [hQc.isPreconnected_iff]
    intro A B hA hB hAn hBn hd he
    have hxAB : xw ∈ A ∪ B := he ▸ hxQ
    rcases hxAB with hxA | hxB
    · obtain ⟨z, hz⟩ := hBn
      have hzAB : z ∈ A ∪ B := Or.inr hz
      have hzQ : z ∈ Q := he.symm ▸ hzAB
      have hza : z ∈ A := mem_iInter.mp hzQ (⟨A, hA, hxA⟩ : ι)
      exact disjoint_left.mp hd hza hz
    · obtain ⟨z, hz⟩ := hAn
      have hzAB : z ∈ A ∪ B := Or.inl hz
      have hzQ : z ∈ Q := he.symm ▸ hzAB
      have hzb : z ∈ B := mem_iInter.mp hzQ (⟨B, hB, hxB⟩ : ι)
      exact disjoint_left.mp hd hz hzb
  exact ⟨Subtype.val '' Q, (fun _ ⟨z, _, hz⟩ => hz ▸ hWN z.2),
    hW.isOpenMap_subtype_val Q hQo, ⟨xw, hxQ, rfl⟩,
    ⟨⟨x, xw, hxQ, rfl⟩, hQp.image Subtype.val continuous_subtype_val.continuousOn⟩⟩

private def sheafId {X : Type} [TopologicalSpace X] (F : AbSheaf X) : AbSheafHom F F where
  app _ _ := AddMonoidHom.id _
  naturality _ _ _ _ := rfl

private def sheafZero {X : Type} [TopologicalSpace X] (F G : AbSheaf X) : AbSheafHom F G where
  app _ _ := 0
  naturality _ _ _ _ := map_zero _

private abbrev realConstant := invImage (pointMap ℝ) (ptSheaf ℤ)

private theorem compact_zero (s : compactSupportGlobalSec realConstant) : s = 0 := by
  obtain ⟨K, hK, hs⟩ := s.2
  obtain ⟨b, hb⟩ := hK.bddAbove
  let x : ℝ := b + 1
  have hx : x ∉ K := fun h => (not_le_of_gt (lt_add_one b)) (hb h)
  have he := congrArg (pullStalk (sheafId realConstant) x) (hs x hx)
  change s.1.1 ⟨x, mem_univ x⟩ = pullStalk (sheafId realConstant) x 0 at he
  rw [map_zero] at he
  apply Subtype.ext
  apply Subtype.ext
  funext y
  exact (preconn_const (A := Stalk (ptSheaf ℤ) PUnit.unit)
    isPreconnected_univ s.1.1 (point_const_local isOpen_univ s.1)
    y ⟨x, mem_univ x⟩).trans he

private theorem point_sections_zero (G : AbSheaf PUnit)
    (h : ∀ a : G.sec univ isOpen_univ, a = 0)
    (U : Set PUnit) (hU : IsOpen U) (s : G.sec U hU) : s = 0 := by
  by_cases hu : PUnit.unit ∈ U
  · have he : U = univ := eq_univ_of_forall fun x => (Subsingleton.elim x PUnit.unit).symm ▸ hu
    subst U
    exact h s
  · apply G.locality hU Empty (fun _ => ∅) (fun _ => isOpen_empty)
      (fun _ => empty_subset _) (fun x hx => (hu ((Subsingleton.elim x PUnit.unit) ▸ hx)).elim)
    exact fun i => i.elim

private def realOne : realConstant.sec univ isOpen_univ :=
  ⟨fun _ => ptGerm 1, fun y =>
    ⟨univ, isOpen_univ, univ, isOpen_univ, y.2, subset_rfl, subset_univ _,
      ptConst _ _ 1, fun _ _ => rfl⟩⟩

private theorem compact_mismatch (L : AbSheaf ℝ → AbSheaf PUnit)
    (adj : ∀ (F : AbSheaf ℝ) (G : AbSheaf PUnit),
      AbSheafHom (L F) G ≃ AbSheafHom F (invImage (pointMap ℝ) G)) :
    ¬ Nonempty ((L realConstant).sec univ isOpen_univ ≃+ compactSupportGlobalSec realConstant) := by
  rintro ⟨e⟩
  have h : ∀ a : (L realConstant).sec univ isOpen_univ, a = 0 :=
    fun a => e.injective ((compact_zero (e a)).trans (map_zero e).symm)
  let α := (adj realConstant (ptSheaf ℤ)).symm (sheafId realConstant)
  let β := (adj realConstant (ptSheaf ℤ)).symm (sheafZero realConstant realConstant)
  have hab : α = β := addHomExt fun U hU s => by
    rw [point_sections_zero (L realConstant) h U hU s, map_zero, map_zero]
  have he : sheafId realConstant = sheafZero realConstant realConstant :=
    ((adj realConstant (ptSheaf ℤ)).apply_symm_apply _).symm.trans
      ((congrArg (adj realConstant (ptSheaf ℤ)) hab).trans
        ((adj realConstant (ptSheaf ℤ)).apply_symm_apply _))
  have hv := congrArg (fun φ : AbSheafHom realConstant realConstant =>
    (φ.app univ isOpen_univ realOne).1 ⟨0, mem_univ (0 : ℝ)⟩) he
  change ptGerm (1 : ℤ) = 0 at hv
  exact one_ne_zero (ptGerm_inj (hv.trans (map_zero ptGerm).symm))

private theorem onePoint_not_local : ¬ LocallyConnectedSpace (OnePoint ℕ) := by
  intro h
  obtain ⟨U, _, hU, hin, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp h
    OnePoint.infty univ Filter.univ_mem
  obtain ⟨K, ⟨_, hK⟩, hKU⟩ :=
    OnePoint.hasBasis_nhds_infty.mem_iff.mp (hU.mem_nhds hin)
  obtain ⟨b, hb⟩ := hK.finite_of_discrete.bddAbove
  let n := b + 1
  have hn : n ∉ K := fun hn => (not_le_of_gt (Nat.lt_succ_self b)) (hb hn)
  have hnU : OnePoint.some n ∈ U := hKU (Or.inl ⟨n, hn, rfl⟩)
  let B : Set (OnePoint ℕ) := {OnePoint.some n}
  have hB : IsOpen B := by
    change IsOpen {OnePoint.some n}
    rw [← image_singleton]
    exact OnePoint.isOpenMap_coe _ (isOpen_discrete _)
  have hBc : IsOpen Bᶜ := isClosed_singleton.isOpen_compl
  have hinB : OnePoint.infty ∉ B := fun he => OnePoint.coe_ne_infty n (mem_singleton_iff.mp he).symm
  have hUB := hc.isPreconnected.subset_left_of_subset_union hB hBc disjoint_compl_right
    (by rw [union_compl_self]; exact subset_univ _) ⟨OnePoint.some n, hnU, rfl⟩
  exact hinB (hUB hin)

private theorem localHomeomorph_local {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (hf : IsLocalHomeomorph f) : IsLocallyConnectedMap f := by
  refine ⟨hf.continuous, fun W hW y hy => ?_⟩
  obtain ⟨A, hA, hEmb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hf y
  obtain ⟨U, hUAW, hU, hyU⟩ := mem_nhds_iff.mp (Filter.inter_mem hA (hW.mem_nhds hy))
  refine ⟨U, hU, hyU, hUAW.trans inter_subset_right, hf.isOpenMap U hU, fun x _ => ?_⟩
  apply Set.Subsingleton.isPreconnected
  intro a ha b hb
  have e : (⟨a, (hUAW ha.1).1⟩ : A) = ⟨b, (hUAW hb.1).1⟩ :=
    hEmb.isEmbedding.injective ((mem_singleton_iff.mp ha.2).trans (mem_singleton_iff.mp hb.2).symm)
  exact congrArg Subtype.val e

private theorem projection_local {F X : Type} [TopologicalSpace F] [TopologicalSpace X]
    [LocallyConnectedSpace F] : IsLocallyConnectedMap (Prod.snd : F × X → X) := by
  refine ⟨continuous_snd, fun W hW y hy => ?_⟩
  obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := isOpen_prod_iff.mp hW y.1 y.2 hy
  obtain ⟨C, hCA, hC, hyC, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    ‹LocallyConnectedSpace F› y.1 A (hA.mem_nhds hyA)
  refine ⟨C ×ˢ B, hC.prod hB, ⟨hyC, hyB⟩, (prod_mono hCA subset_rfl).trans hAB,
    isOpenMap_snd _ (hC.prod hB), fun x hx => ?_⟩
  have hxB : x ∈ B := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hz.2
  convert hc.isPreconnected.prod (isPreconnected_singleton (x := x)) using 1
  ext z
  constructor
  · exact fun hz => ⟨hz.1.1, hz.2⟩
  · exact fun hz => ⟨⟨hz.1, (mem_singleton_iff.mp hz.2).symm ▸ hxB⟩, hz.2⟩

private theorem real_locallyConnected : LocallyConnectedSpace ℝ := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, ?_, hεU⟩
  rw [Real.ball_eq_Ioo]
  exact isPreconnected_Ioo

private theorem real_projection_not_homeomorph : ¬ IsLocalHomeomorph (Prod.snd : ℝ × ℝ → ℝ) := by
  intro h
  obtain ⟨U, hU, hEmb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp h (0, 0)
  obtain ⟨V, hVU, hV, hz⟩ := mem_nhds_iff.mp hU
  obtain ⟨A, B, hA, _, h0A, h0B, hAB⟩ := isOpen_prod_iff.mp hV 0 0 hz
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds h0A)
  have hm : ε / 2 ∈ A := hεA (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  let p : U := ⟨(ε / 2, 0), hVU (hAB (show (ε / 2, 0) ∈ A ×ˢ B from ⟨hm, h0B⟩))⟩
  let q : U := ⟨(0, 0), mem_of_mem_nhds hU⟩
  have he : p = q := hEmb.isEmbedding.injective rfl
  exact (ne_of_gt (half_pos hε)) (congrArg (fun z : U => z.1.1) he)

end
end OMA.S_mo_277351

theorem OMA.solution : type_of% @OMA.S_mo_277351.main := by
  open OMA.S_mo_277351 in
  letI : LocallyConnectedSpace ℝ := real_locallyConnected
  refine ⟨⟨continuous_const, point_open _, fun h => onePoint_not_local (locallyConnected_of_point h)⟩,
    fun Y _ => ⟨locallyConnected_of_point, fun h => ?_⟩,
    fun L adj _ => compact_mismatch L adj,
    fun f hf => adjoint_of_local hf,
    ⟨localHomeomorph_local, projection_local, projection_local, real_projection_not_homeomorph⟩⟩
  letI : LocallyConnectedSpace Y := h
  exact adjoint_of_local (point_local Y)
