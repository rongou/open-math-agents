import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Group.Pi.Basic

namespace OMA.S_mo_277351

/-- A sheaf of abelian groups on a topological space `X`. -/
structure AbSheaf (X : Type) [TopologicalSpace X] where
  sec : (U : Set X) → IsOpen U → Type
  instAddCommGroup : ∀ (U : Set X) (hU : IsOpen U), AddCommGroup (sec U hU)
  res : ∀ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V), V ⊆ U → sec U hU →+ sec V hV
  res_id : ∀ {U : Set X} (hU : IsOpen U) (s : sec U hU), res hU hU subset_rfl s = s
  res_comp : ∀ {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hVU : V ⊆ U) (hWV : W ⊆ V) (s : sec U hU),
    res hV hW hWV (res hU hV hVU s) = res hU hW (hWV.trans hVU) s
  locality : ∀ {U : Set X} (hU : IsOpen U) (ι : Type) (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hsub : ∀ i, V i ⊆ U) (_ : U ⊆ ⋃ i, V i)
    (s t : sec U hU),
    (∀ i, res hU (hV i) (hsub i) s = res hU (hV i) (hsub i) t) → s = t
  gluing : ∀ {U : Set X} (hU : IsOpen U) (ι : Type) (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hsub : ∀ i, V i ⊆ U) (_ : U ⊆ ⋃ i, V i)
    (s : ∀ i, sec (V i) (hV i)),
    (∀ i j, res (hV i) ((hV i).inter (hV j)) Set.inter_subset_left (s i) =
      res (hV j) ((hV i).inter (hV j)) Set.inter_subset_right (s j)) →
    ∃ g : sec U hU, ∀ i, res hU (hV i) (hsub i) g = s i

instance abSheafSecAddCommGroup {X : Type} [TopologicalSpace X] (F : AbSheaf X)
    (U : Set X) (hU : IsOpen U) : AddCommGroup (F.sec U hU) :=
  F.instAddCommGroup U hU

/-- A morphism of sheaves of abelian groups on `X`. -/
structure AbSheafHom {X : Type} [TopologicalSpace X] (F G : AbSheaf X) where
  app : ∀ (U : Set X) (hU : IsOpen U), F.sec U hU →+ G.sec U hU
  naturality : ∀ {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (s : F.sec U hU),
    G.res hU hV hVU (app U hU s) = app V hV (F.res hU hV hVU s)

/-- Composition of sheaf morphisms. -/
def AbSheafHom.comp {X : Type} [TopologicalSpace X] {F G H : AbSheaf X}
    (φ : AbSheafHom F G) (ψ : AbSheafHom G H) : AbSheafHom F H where
  app U hU := (ψ.app U hU).comp (φ.app U hU)
  naturality {U V} hU hV hVU s := by
    change H.res hU hV hVU (ψ.app U hU (φ.app U hU s)) = ψ.app V hV (φ.app V hV (F.res hU hV hVU s))
    rw [ψ.naturality, φ.naturality]

/-- A pre-germ of a sheaf `G` at a point `x : X`. -/
structure PreGerm {X : Type} [TopologicalSpace X] (G : AbSheaf X) (x : X) where
  U : Set X
  hU : IsOpen U
  hx : x ∈ U
  s : G.sec U hU

/-- Equivalence of pre-germs at `x`: agreement on some open neighborhood of `x`. -/
def germEquiv {X : Type} [TopologicalSpace X] {G : AbSheaf X} {x : X}
    (a b : PreGerm G x) : Prop :=
  ∃ (W : Set X) (hW : IsOpen W) (_ : x ∈ W) (hWa : W ⊆ a.U) (hWb : W ⊆ b.U),
    G.res a.hU hW hWa a.s = G.res b.hU hW hWb b.s

def germSetoid {X : Type} [TopologicalSpace X] (G : AbSheaf X) (x : X) :
    Setoid (PreGerm G x) where
  r := germEquiv
  iseqv :=
    { refl := fun a => ⟨a.U, a.hU, a.hx, subset_rfl, subset_rfl, rfl⟩
      symm := fun ⟨W, hW, hxW, hWa, hWb, h⟩ => ⟨W, hW, hxW, hWb, hWa, h.symm⟩
      trans := fun {a b c} ⟨W₁, hW₁, hx₁, hW₁a, hW₁b, h₁⟩ ⟨W₂, hW₂, hx₂, hW₂b, hW₂c, h₂⟩ =>
        ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩,
         Set.inter_subset_left.trans hW₁a, Set.inter_subset_right.trans hW₂c,
         by
           rw [← G.res_comp a.hU hW₁ (hW₁.inter hW₂) hW₁a Set.inter_subset_left, h₁,
               G.res_comp b.hU hW₁ (hW₁.inter hW₂) hW₁b Set.inter_subset_left,
               ← G.res_comp b.hU hW₂ (hW₁.inter hW₂) hW₂b Set.inter_subset_right, h₂,
               G.res_comp c.hU hW₂ (hW₁.inter hW₂) hW₂c Set.inter_subset_right]⟩ }

/-- The stalk `G_x` of a sheaf `G` at `x : X`. -/
def Stalk {X : Type} [TopologicalSpace X] (G : AbSheaf X) (x : X) : Type :=
  Quotient (germSetoid G x)

/-- The canonical germ map `G(U) → G_x` for `x ∈ U`. -/
def germ {X : Type} [TopologicalSpace X] (G : AbSheaf X) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) (s : G.sec U hU) : Stalk G x :=
  Quotient.mk (germSetoid G x) ⟨U, hU, hx, s⟩

/-- Addition on stalks induced by section addition on intersections. -/
def stalkAdd {X : Type} [TopologicalSpace X] {G : AbSheaf X} {x : X} :
    Stalk G x → Stalk G x → Stalk G x :=
  Quotient.lift₂
    (fun a b => germ G (a.hU.inter b.hU) (Set.mem_inter a.hx b.hx)
      (G.res a.hU (a.hU.inter b.hU) Set.inter_subset_left a.s +
       G.res b.hU (a.hU.inter b.hU) Set.inter_subset_right b.s))
    (fun a₁ b₁ a₂ b₂ h₁ h₂ => by
      rcases h₁ with ⟨W₁, hW₁, hx₁, h₁a, h₁b, heq₁⟩
      rcases h₂ with ⟨W₂, hW₂, hx₂, h₂a, h₂b, heq₂⟩
      refine Quotient.sound (s := germSetoid G x)
        ⟨W₁ ∩ W₂, hW₁.inter hW₂, Set.mem_inter hx₁ hx₂,
         Set.inter_subset_inter h₁a h₂a,
         Set.inter_subset_inter h₁b h₂b, ?_⟩
      dsimp only
      rw [map_add, map_add,
          G.res_comp a₁.hU (a₁.hU.inter b₁.hU) (hW₁.inter hW₂),
          G.res_comp b₁.hU (a₁.hU.inter b₁.hU) (hW₁.inter hW₂),
          G.res_comp a₂.hU (a₂.hU.inter b₂.hU) (hW₁.inter hW₂),
          G.res_comp b₂.hU (a₂.hU.inter b₂.hU) (hW₁.inter hW₂)]
      have hA : G.res a₁.hU (hW₁.inter hW₂) (Set.inter_subset_left.trans h₁a) a₁.s =
          G.res a₂.hU (hW₁.inter hW₂) (Set.inter_subset_left.trans h₁b) a₂.s := by
        rw [← G.res_comp a₁.hU hW₁ (hW₁.inter hW₂) h₁a Set.inter_subset_left, heq₁,
            G.res_comp a₂.hU hW₁ (hW₁.inter hW₂) h₁b Set.inter_subset_left]
      have hB : G.res b₁.hU (hW₁.inter hW₂) (Set.inter_subset_right.trans h₂a) b₁.s =
          G.res b₂.hU (hW₁.inter hW₂) (Set.inter_subset_right.trans h₂b) b₂.s := by
        rw [← G.res_comp b₁.hU hW₂ (hW₁.inter hW₂) h₂a Set.inter_subset_right, heq₂,
            G.res_comp b₂.hU hW₂ (hW₁.inter hW₂) h₂b Set.inter_subset_right]
      exact congr_arg₂ (· + ·) hA hB)

/-- Zero element of a stalk. -/
def stalkZero {X : Type} [TopologicalSpace X] {G : AbSheaf X} {x : X} : Stalk G x :=
  germ G isOpen_univ (Set.mem_univ x) 0

/-- Negation on a stalk. -/
def stalkNeg {X : Type} [TopologicalSpace X] {G : AbSheaf X} {x : X} :
    Stalk G x → Stalk G x :=
  Quotient.lift
    (fun a => germ G a.hU a.hx (-a.s))
    (fun a₁ a₂ h => by
      rcases h with ⟨W, hW, hxW, h₁, h₂, heq⟩
      exact Quotient.sound (s := germSetoid G x)
        ⟨W, hW, hxW, h₁, h₂, by dsimp only; rw [map_neg, map_neg, heq]⟩)

instance stalkAddCommGroup {X : Type} [TopologicalSpace X] (G : AbSheaf X) (x : X) :
    AddCommGroup (Stalk G x) where
  add := stalkAdd
  zero := stalkZero
  neg := stalkNeg
  add_assoc a b c := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    induction c using Quotient.ind with | _ c =>
    have hsub : a.U ∩ b.U ∩ c.U ⊆ a.U ∩ (b.U ∩ c.U) :=
      fun _ h => ⟨h.1.1, h.1.2, h.2⟩
    refine Quotient.sound (s := germSetoid G x)
      ⟨a.U ∩ b.U ∩ c.U, (a.hU.inter b.hU).inter c.hU,
       Set.mem_inter (Set.mem_inter a.hx b.hx) c.hx,
       subset_rfl, hsub, ?_⟩
    change G.res ((a.hU.inter b.hU).inter c.hU) ((a.hU.inter b.hU).inter c.hU) subset_rfl
        (G.res (a.hU.inter b.hU) ((a.hU.inter b.hU).inter c.hU) Set.inter_subset_left
          (G.res a.hU (a.hU.inter b.hU) Set.inter_subset_left a.s +
           G.res b.hU (a.hU.inter b.hU) Set.inter_subset_right b.s) +
         G.res c.hU ((a.hU.inter b.hU).inter c.hU) Set.inter_subset_right c.s) =
      G.res (a.hU.inter (b.hU.inter c.hU)) ((a.hU.inter b.hU).inter c.hU) hsub
        (G.res a.hU (a.hU.inter (b.hU.inter c.hU)) Set.inter_subset_left a.s +
         G.res (b.hU.inter c.hU) (a.hU.inter (b.hU.inter c.hU)) Set.inter_subset_right
          (G.res b.hU (b.hU.inter c.hU) Set.inter_subset_left b.s +
           G.res c.hU (b.hU.inter c.hU) Set.inter_subset_right c.s))
    rw [G.res_id, map_add, map_add, map_add, map_add,
        G.res_comp a.hU (a.hU.inter b.hU) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp b.hU (a.hU.inter b.hU) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp a.hU (a.hU.inter (b.hU.inter c.hU)) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp (b.hU.inter c.hU) (a.hU.inter (b.hU.inter c.hU)) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp (b.hU.inter c.hU) (a.hU.inter (b.hU.inter c.hU)) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp b.hU (b.hU.inter c.hU) ((a.hU.inter b.hU).inter c.hU),
        G.res_comp c.hU (b.hU.inter c.hU) ((a.hU.inter b.hU).inter c.hU),
        add_assoc]
  zero_add a := by
    induction a using Quotient.ind with | _ a =>
    have hsub : a.U ⊆ Set.univ ∩ a.U := fun _ h => ⟨Set.mem_univ _, h⟩
    refine Quotient.sound (s := germSetoid G x)
      ⟨a.U, a.hU, a.hx, hsub, subset_rfl, ?_⟩
    change G.res (isOpen_univ.inter a.hU) a.hU hsub
        (G.res isOpen_univ (isOpen_univ.inter a.hU) Set.inter_subset_left 0 +
         G.res a.hU (isOpen_univ.inter a.hU) Set.inter_subset_right a.s) =
      G.res a.hU a.hU subset_rfl a.s
    rw [G.res_id, map_add,
        G.res_comp isOpen_univ (isOpen_univ.inter a.hU) a.hU,
        G.res_comp a.hU (isOpen_univ.inter a.hU) a.hU,
        map_zero, zero_add, G.res_id]
  add_zero a := by
    induction a using Quotient.ind with | _ a =>
    have hsub : a.U ⊆ a.U ∩ Set.univ := fun _ h => ⟨h, Set.mem_univ _⟩
    refine Quotient.sound (s := germSetoid G x)
      ⟨a.U, a.hU, a.hx, hsub, subset_rfl, ?_⟩
    change G.res (a.hU.inter isOpen_univ) a.hU hsub
        (G.res a.hU (a.hU.inter isOpen_univ) Set.inter_subset_left a.s +
         G.res isOpen_univ (a.hU.inter isOpen_univ) Set.inter_subset_right 0) =
      G.res a.hU a.hU subset_rfl a.s
    rw [G.res_id, map_add,
        G.res_comp a.hU (a.hU.inter isOpen_univ) a.hU,
        G.res_comp isOpen_univ (a.hU.inter isOpen_univ) a.hU,
        map_zero, add_zero, G.res_id]
  nsmul := @nsmulRec _ ⟨stalkZero⟩ ⟨stalkAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨stalkZero⟩ ⟨stalkAdd⟩ ⟨stalkNeg⟩ (@nsmulRec _ ⟨stalkZero⟩ ⟨stalkAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    induction a using Quotient.ind with | _ a =>
    have hsub : a.U ⊆ a.U ∩ a.U := fun _ h => ⟨h, h⟩
    refine Quotient.sound (s := germSetoid G x)
      ⟨a.U, a.hU, a.hx, hsub, Set.subset_univ _, ?_⟩
    change G.res (a.hU.inter a.hU) a.hU hsub
        (G.res a.hU (a.hU.inter a.hU) Set.inter_subset_left (-a.s) +
         G.res a.hU (a.hU.inter a.hU) Set.inter_subset_right a.s) =
      G.res isOpen_univ a.hU (Set.subset_univ _) 0
    rw [map_add,
        G.res_comp a.hU (a.hU.inter a.hU) a.hU,
        G.res_comp a.hU (a.hU.inter a.hU) a.hU,
        map_neg, map_zero, neg_add_cancel]
  add_comm a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    have hsub : a.U ∩ b.U ⊆ b.U ∩ a.U := fun _ h => ⟨h.2, h.1⟩
    refine Quotient.sound (s := germSetoid G x)
      ⟨a.U ∩ b.U, a.hU.inter b.hU, Set.mem_inter a.hx b.hx,
       subset_rfl, hsub, ?_⟩
    change G.res (a.hU.inter b.hU) (a.hU.inter b.hU) subset_rfl
        (G.res a.hU (a.hU.inter b.hU) Set.inter_subset_left a.s +
         G.res b.hU (a.hU.inter b.hU) Set.inter_subset_right b.s) =
      G.res (b.hU.inter a.hU) (a.hU.inter b.hU) hsub
        (G.res b.hU (b.hU.inter a.hU) Set.inter_subset_left b.s +
         G.res a.hU (b.hU.inter a.hU) Set.inter_subset_right a.s)
    rw [G.res_id, map_add,
        G.res_comp b.hU (b.hU.inter a.hU) (a.hU.inter b.hU),
        G.res_comp a.hU (b.hU.inter a.hU) (a.hU.inter b.hU),
        add_comm]

/-- A section `s : (y : W) → Stalk G (f y)` is locally pulled back from `G` along `f`. -/
def IsLocallyPulledBack {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (G : AbSheaf X) (W : Set Y) (s : (y : W) → Stalk G (f y.1)) : Prop :=
  ∀ y : W, ∃ (V : Set X) (hV : IsOpen V) (U : Set Y) (_ : IsOpen U) (_ : y.1 ∈ U)
    (_ : U ⊆ W) (hUV : f '' U ⊆ V) (t : G.sec V hV),
    ∀ (y' : W) (hy' : y'.1 ∈ U), s y' = germ G hV (hUV ⟨y'.1, hy', rfl⟩) t

/-- The subgroup of locally pulled-back sections on an open set `W ⊆ Y`. -/
def invImageSubgroup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (G : AbSheaf X) (W : Set Y) (hW : IsOpen W) :
    AddSubgroup ((y : W) → Stalk G (f y.1)) where
  carrier := { s | IsLocallyPulledBack f G W s }
  zero_mem' y :=
    ⟨Set.univ, isOpen_univ, W, hW, y.2, subset_rfl, fun _ _ => Set.mem_univ _, 0,
      fun _ _ => by show stalkZero = _; rfl⟩
  add_mem' {s₁ s₂} hs₁ hs₂ y := by
    rcases hs₁ y with ⟨V₁, hV₁, U₁, hU₁, hy₁, hU₁W, hU₁V₁, t₁, h₁⟩
    rcases hs₂ y with ⟨V₂, hV₂, U₂, hU₂, hy₂, hU₂W, hU₂V₂, t₂, h₂⟩
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hy₁, hy₂⟩,
      Set.inter_subset_left.trans hU₁W,
      fun x ⟨z, hz, hzx⟩ => ⟨hU₁V₁ ⟨z, hz.1, hzx⟩, hU₂V₂ ⟨z, hz.2, hzx⟩⟩,
      G.res hV₁ (hV₁.inter hV₂) Set.inter_subset_left t₁ +
        G.res hV₂ (hV₁.inter hV₂) Set.inter_subset_right t₂,
      fun y' hy' => ?_⟩
    change stalkAdd (s₁ y') (s₂ y') = _
    rw [h₁ y' hy'.1, h₂ y' hy'.2]
    rfl
  neg_mem' {s} hs y := by
    rcases hs y with ⟨V, hV, U, hU, hy, hUW, hUV, t, h⟩
    refine ⟨V, hV, U, hU, hy, hUW, hUV, -t, fun y' hy' => ?_⟩
    change stalkNeg (s y') = _
    rw [h y' hy']
    rfl

/-- The inverse image sheaf `f⁻¹ G` of a sheaf of abelian groups `G` along `f : Y → X`. -/
def invImage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (G : AbSheaf X) : AbSheaf Y where
  sec W hW := invImageSubgroup f G W hW
  instAddCommGroup W hW := inferInstance
  res {_ V} _ hV hVU :=
    { toFun := fun s =>
        ⟨fun y => s.1 ⟨y.1, hVU y.2⟩, show IsLocallyPulledBack f G V _ from fun y => by
          rcases (show IsLocallyPulledBack f G _ s.1 from s.2) ⟨y.1, hVU y.2⟩ with
            ⟨V₀, hV₀, U, hU, hyU, hUW, hUV₀, t, hs⟩
          exact ⟨V₀, hV₀, U ∩ V, hU.inter hV, ⟨hyU, y.2⟩, Set.inter_subset_right,
            (Set.image_mono Set.inter_subset_left).trans hUV₀, t,
            fun y' hy' => hs ⟨y'.1, hVU y'.2⟩ hy'.1⟩⟩
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  res_id _ _ := Subtype.ext (funext fun _ => rfl)
  res_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => rfl)
  locality _ _ V _ hsub hcov s t hst := by
    apply Subtype.ext
    funext y
    rcases Set.mem_iUnion.mp (hcov y.2) with ⟨i, hyi⟩
    exact congr_fun (congr_arg Subtype.val (hst i)) ⟨y.1, hyi⟩
  gluing _ _ V hV hsub hcov s hcompat := by
    classical
    refine ⟨⟨fun y =>
      let i := Classical.choose (Set.mem_iUnion.mp (hcov y.2))
      (s i).1 ⟨y.1, Classical.choose_spec (Set.mem_iUnion.mp (hcov y.2))⟩,
      show IsLocallyPulledBack f G _ _ from fun y => by
        let i := Classical.choose (Set.mem_iUnion.mp (hcov y.2))
        have hyi : y.1 ∈ V i := Classical.choose_spec (Set.mem_iUnion.mp (hcov y.2))
        rcases (show IsLocallyPulledBack f G (V i) (s i).1 from (s i).2) ⟨y.1, hyi⟩ with
          ⟨V₀, hV₀, U, hU, hyU, hUVi, hUV₀, t, hs⟩
        refine ⟨V₀, hV₀, U, hU, hyU, hUVi.trans (hsub i), hUV₀, t, fun y' hy' => ?_⟩
        let j := Classical.choose (Set.mem_iUnion.mp (hcov y'.2))
        have hyj : y'.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov y'.2))
        have hc := congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨y'.1, ⟨hyj, hUVi hy'⟩⟩
        exact hc.trans (hs ⟨y'.1, hUVi hy'⟩ hy')⟩,
      fun i => by
        apply Subtype.ext
        funext y
        let j := Classical.choose (Set.mem_iUnion.mp (hcov (hsub i y.2)))
        have hyj : y.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov (hsub i y.2)))
        exact congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨y.1, ⟨hyj, y.2⟩⟩⟩

/-- Induced homomorphism on stalks `G₁_x →+ G₂_x`. -/
def stalkMap {X : Type} [TopologicalSpace X] {G₁ G₂ : AbSheaf X}
    (φ : AbSheafHom G₁ G₂) (x : X) : Stalk G₁ x →+ Stalk G₂ x where
  toFun := Quotient.lift (fun a => germ G₂ a.hU a.hx (φ.app a.U a.hU a.s))
    (fun a₁ a₂ h => by
      rcases h with ⟨V, hV, hxV, h₁, h₂, heq⟩
      exact Quotient.sound (s := germSetoid G₂ x)
        ⟨V, hV, hxV, h₁, h₂, by rw [φ.naturality, φ.naturality, heq]⟩)
  map_zero' := by
    change germ G₂ isOpen_univ (Set.mem_univ x) (φ.app Set.univ isOpen_univ 0) = stalkZero
    rw [map_zero]; rfl
  map_add' a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    refine Quotient.sound (s := germSetoid G₂ x)
      ⟨a.U ∩ b.U, a.hU.inter b.hU, Set.mem_inter a.hx b.hx, subset_rfl, subset_rfl, ?_⟩
    change G₂.res (a.hU.inter b.hU) (a.hU.inter b.hU) subset_rfl
        (φ.app (a.U ∩ b.U) (a.hU.inter b.hU)
          (G₁.res a.hU (a.hU.inter b.hU) Set.inter_subset_left a.s +
           G₁.res b.hU (a.hU.inter b.hU) Set.inter_subset_right b.s)) =
      G₂.res (a.hU.inter b.hU) (a.hU.inter b.hU) subset_rfl
        (G₂.res a.hU (a.hU.inter b.hU) Set.inter_subset_left (φ.app a.U a.hU a.s) +
         G₂.res b.hU (a.hU.inter b.hU) Set.inter_subset_right (φ.app b.U b.hU b.s))
    rw [map_add, φ.naturality, φ.naturality]

/-- Functorial action of `invImage f` on sheaf morphisms. -/
def invImageMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) {G₁ G₂ : AbSheaf X} (φ : AbSheafHom G₁ G₂) :
    AbSheafHom (invImage f G₁) (invImage f G₂) where
  app W _ :=
    { toFun := fun s =>
        ⟨fun y => stalkMap φ (f y.1) (s.1 y),
         show IsLocallyPulledBack f G₂ W _ from fun y => by
          rcases (show IsLocallyPulledBack f G₁ W s.1 from s.2) y with
            ⟨V, hV, U, hU, hyU, hUW, hUV, t, hs⟩
          exact ⟨V, hV, U, hU, hyU, hUW, hUV, φ.app V hV t,
            fun y' hy' => by rw [hs y' hy']; rfl⟩⟩
      map_zero' := Subtype.ext (funext fun y => map_zero (stalkMap φ (f y.1)))
      map_add' := fun s₁ s₂ => Subtype.ext (funext fun y => map_add (stalkMap φ (f y.1)) (s₁.1 y) (s₂.1 y)) }
  naturality _ _ _ _ := Subtype.ext (funext fun _ => rfl)

/-- The inverse image functor `f⁻¹ : AbSheaf X → AbSheaf Y` has a left adjoint `L ⊣ f⁻¹`. -/
def HasLeftAdjoint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → X) : Prop :=
  ∃ (L : AbSheaf Y → AbSheaf X)
    (adj : ∀ (F : AbSheaf Y) (G : AbSheaf X), AbSheafHom (L F) G ≃ AbSheafHom F (invImage f G)),
    ∀ (F : AbSheaf Y) (G₁ G₂ : AbSheaf X) (φ : AbSheafHom G₁ G₂) (α : AbSheafHom (L F) G₁),
      adj F G₂ (AbSheafHom.comp α φ) = AbSheafHom.comp (adj F G₁ α) (invImageMap f φ)

/-- The sheaf on the one-point space `PUnit` corresponding to an abelian group `A`. -/
def ptSheaf (A : Type) [AddCommGroup A] : AbSheaf PUnit where
  sec U _ := PLift (PUnit.unit ∈ U) → A
  instAddCommGroup _ _ := inferInstance
  res _ _ hVU :=
    { toFun := fun s hv => s ⟨hVU hv.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  res_id _ _ := rfl
  res_comp _ _ _ _ _ _ := rfl
  locality _ _ V _ _ hcov s t hst := by
    funext ⟨hu⟩
    rcases Set.mem_iUnion.mp (hcov hu) with ⟨i, hi⟩
    exact congr_fun (hst i) ⟨hi⟩
  gluing _ _ V _ hsub hcov s hcompat := by
    classical
    refine ⟨fun ⟨hu⟩ =>
      s (Classical.choose (Set.mem_iUnion.mp (hcov hu)))
        ⟨Classical.choose_spec (Set.mem_iUnion.mp (hcov hu))⟩,
      fun i => funext fun ⟨hi⟩ => ?_⟩
    exact congr_fun (hcompat (Classical.choose (Set.mem_iUnion.mp (hcov (hsub i hi)))) i)
      ⟨⟨Classical.choose_spec (Set.mem_iUnion.mp (hcov (hsub i hi))), hi⟩⟩

/-- Subgroup of compactly supported global sections `Γ_c(X, F)`. -/
def compactSupportGlobalSec {X : Type} [TopologicalSpace X] (F : AbSheaf X) :
    AddSubgroup (F.sec Set.univ isOpen_univ) where
  carrier := { s | ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, germ F isOpen_univ (Set.mem_univ x) s = 0 }
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ => by show _ = stalkZero; rfl⟩
  add_mem' := fun {a b} ⟨K₁, hK₁, ha⟩ ⟨K₂, hK₂, hb⟩ =>
    ⟨K₁ ∪ K₂, hK₁.union hK₂, fun x hx => by
      have h1 : germ F isOpen_univ (Set.mem_univ x) (a + b) =
          germ F isOpen_univ (Set.mem_univ x) a + germ F isOpen_univ (Set.mem_univ x) b := by
        show germ F isOpen_univ (Set.mem_univ x) (a + b) =
          stalkAdd (germ F isOpen_univ (Set.mem_univ x) a) (germ F isOpen_univ (Set.mem_univ x) b)
        have hsub : (Set.univ : Set X) ⊆ Set.univ ∩ Set.univ := fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
        refine Quotient.sound (s := germSetoid F x)
          ⟨Set.univ, isOpen_univ, Set.mem_univ x, subset_rfl, hsub, ?_⟩
        change F.res isOpen_univ isOpen_univ subset_rfl (a + b) =
          F.res (isOpen_univ.inter isOpen_univ) isOpen_univ hsub
            (F.res isOpen_univ (isOpen_univ.inter isOpen_univ) Set.inter_subset_left a +
             F.res isOpen_univ (isOpen_univ.inter isOpen_univ) Set.inter_subset_right b)
        rw [F.res_id, map_add,
            F.res_comp isOpen_univ (isOpen_univ.inter isOpen_univ) isOpen_univ,
            F.res_comp isOpen_univ (isOpen_univ.inter isOpen_univ) isOpen_univ,
            F.res_id, F.res_id]
      rw [h1, ha x (fun h => hx (Or.inl h)), hb x (fun h => hx (Or.inr h)), add_zero]⟩
  neg_mem' := fun {a} ⟨K, hK, ha⟩ =>
    ⟨K, hK, fun x hx => by
      have h1 : germ F isOpen_univ (Set.mem_univ x) (-a) =
          -(germ F isOpen_univ (Set.mem_univ x) a) := by
        show _ = stalkNeg _
        rfl
      rw [h1, ha x hx, neg_zero]⟩

/-- A continuous map `f : Y → X` is locally connected (has a basis of open sets with open image
and connected fibers). -/
def IsLocallyConnectedMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) : Prop :=
  Continuous f ∧
  ∀ (W : Set Y), IsOpen W → ∀ y ∈ W,
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ W ∧ IsOpen (f '' U) ∧
      ∀ x ∈ f '' U, IsPreconnected (U ∩ f ⁻¹' {x})

/-- MO 277351: Conditions for the inverse image of sheaves of abelian groups to admit a left
adjoint:
1. Openness alone is insufficient: `OnePoint ℕ → PUnit` is continuous and open, yet its inverse
   image has no left adjoint.
2. For the terminal map `Y → PUnit`, a left adjoint exists if and only if `Y` is locally connected.
3. On the locally compact, locally connected space `ℝ`, the left adjoint applied to the constant
   sheaf `ℤ` does not agree with compactly supported global sections `Γ_c(ℝ, ℤ)`.
4. Any locally connected map `f : Y → X` admits a left adjoint to `f⁻¹`.
5. This strictly generalizes local homeomorphisms and subsumes product projections along locally
   connected fibers. -/
theorem main :
    (Continuous (fun _ : OnePoint ℕ => PUnit.unit) ∧
      IsOpenMap (fun _ : OnePoint ℕ => PUnit.unit) ∧
      ¬ HasLeftAdjoint (fun _ : OnePoint ℕ => PUnit.unit)) ∧
    (∀ (Y : Type) [TopologicalSpace Y],
      HasLeftAdjoint (fun _ : Y => PUnit.unit) ↔ LocallyConnectedSpace Y) ∧
    (∀ (L : AbSheaf ℝ → AbSheaf PUnit)
      (adj : ∀ (F : AbSheaf ℝ) (G : AbSheaf PUnit),
        AbSheafHom (L F) G ≃ AbSheafHom F (invImage (fun _ : ℝ => PUnit.unit) G)),
      (∀ (F : AbSheaf ℝ) (G₁ G₂ : AbSheaf PUnit) (φ : AbSheafHom G₁ G₂) (α : AbSheafHom (L F) G₁),
        adj F G₂ (AbSheafHom.comp α φ) =
          AbSheafHom.comp (adj F G₁ α) (invImageMap (fun _ : ℝ => PUnit.unit) φ)) →
      ¬ Nonempty
        ((L (invImage (fun _ : ℝ => PUnit.unit) (ptSheaf ℤ))).sec Set.univ isOpen_univ ≃+
          compactSupportGlobalSec (invImage (fun _ : ℝ => PUnit.unit) (ptSheaf ℤ)))) ∧
    (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → X),
      IsLocallyConnectedMap f → HasLeftAdjoint f) ∧
    ((∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → X),
        IsLocalHomeomorph f → IsLocallyConnectedMap f) ∧
     (∀ {F X : Type} [TopologicalSpace F] [TopologicalSpace X] [LocallyConnectedSpace F],
        IsLocallyConnectedMap (Prod.snd : F × X → X)) ∧
     (IsLocallyConnectedMap (Prod.snd : ℝ × ℝ → ℝ) ∧
        ¬ IsLocalHomeomorph (Prod.snd : ℝ × ℝ → ℝ))) := by
  sorry

end OMA.S_mo_277351
