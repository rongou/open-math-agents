import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Pushforward of a vector bundle along a finite covering as a G-quotient

Formalization of MathOverflow 283395:
Let f : X → Y be a covering map, V → X a vector bundle over X (modeled fiberwise as a family
of k-vector spaces), and p : Z → Y a regular covering with deck group G (so Y = Z / G)
factoring through f. Let Hom_Y(Z, X) be the set of covering lifts h : Z → X with f ∘ h = p,
equipped with the right deck action (h · g)(z) = h(g · z), and let
  E = ⨁_{h ∈ Hom_Y(Z, X)} h*(V)
be the direct sum of the pullback bundles over Z with the induced G-action on its total space.

1. Total-space quotient isomorphism (f_*(V) ≃ E / G):
   The canonical G-invariant bundle map Φ : Tot(E) → Tot(f_*(V)) descends to a bijection
   Tot(E) / G ≃ Tot(f_*(V)) over Y, agreeing on every fiber E(z) with the inverse of the
   pullback-comparison isomorphism (f_*(V))(p(z)) ≃ₗ[k] E(z).
2. Pullback-equivariance (p*(f_*(V)) ≃_G ⨁_{h} h*(V)):
   For every z ∈ Z, the canonical k-linear map (f_*(V))(p(z)) →ₗ[k] E(z) sending
   w ↦ (h ↦ w(h(z))) is bijective and intertwines the canonical identification
   (f_*(V))(p(g · z)) = (f_*(V))(p(z)) with the G-action E(z) → E(g · z).
3. Galois descent via G-invariant sections:
   For every y ∈ Y, the k-module of G-invariant sections of E over the fiber p⁻¹(y) is
   canonically k-linearly isomorphic to the pushforward fiber (f_*(V))(y).
4. Universal realization for every free G-space Z and subgroup H ≤ G:
   For any group G acting freely on Z and any subgroup H ≤ G, the intermediate quotient
   X = Z / H → Y = Z / G with covering lifts Hom_Y(Z, X) = { z ↦ [g · z]_H | g ∈ G }
   satisfies all regular-covering axioms (including bijectivity of evaluation at every z ∈ Z).
-/

namespace OMA.S_mo_283395

/-- A vector bundle over a base space X: a family of k-modules indexed by points of X. -/
structure VecBundle (k X : Type) [CommRing k] where
  fiber : X → Type
  [addCommGroup : ∀ x : X, AddCommGroup (fiber x)]
  [module : ∀ x : X, Module k (fiber x)]

instance {k X : Type} [CommRing k] (V : VecBundle k X) (x : X) :
    AddCommGroup (V.fiber x) :=
  V.addCommGroup x

instance {k X : Type} [CommRing k] (V : VecBundle k X) (x : X) :
    Module k (V.fiber x) :=
  V.module x

/-- Total space of a vector bundle over X. -/
abbrev TotalSpace {k X : Type} [CommRing k] (V : VecBundle k X) : Type :=
  Sigma V.fiber

/-- Pushforward bundle f_*(V) over Y along f : X → Y: the fiber at y ∈ Y is the product
(direct sum for finite covers) of fibers V(x) over x ∈ f⁻¹(y). -/
def pushforward {k X Y : Type} [CommRing k] (f : X → Y) (V : VecBundle k X) :
    VecBundle k Y where
  fiber y := ∀ x : {x : X // f x = y}, V.fiber x.1

/-- Regular covering data: a group G acting on Z with quotient p : Z → Y, an intermediate
cover f : X → Y, and the set HomSet of covering lifts h : Z → X over p closed under the
deck action whose evaluation at every z ∈ Z bijects onto the fiber f⁻¹(p(z)). -/
structure RegularCoverData (G Z X Y : Type) [Group G] where
  act : G → Z → Z
  act_one : ∀ z : Z, act 1 z = z
  act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z)
  p : Z → Y
  f : X → Y
  p_surj : Function.Surjective p
  p_orbit : ∀ z₁ z₂ : Z, p z₁ = p z₂ ↔ ∃ g : G, act g z₁ = z₂
  HomSet : Set (Z → X)
  hom_over : ∀ h ∈ HomSet, ∀ z : Z, f (h z) = p z
  hom_act_mem : ∀ h ∈ HomSet, ∀ g : G, (fun z => h (act g z)) ∈ HomSet
  eval_bij : ∀ z : Z,
    Function.Bijective (fun h : HomSet => (⟨h.1 z, hom_over h.1 h.2 z⟩ : {x : X // f x = p z}))

/-- Right deck action of G on the set of covering lifts Hom_Y(Z, X): (h · g)(z) = h(g · z). -/
def deckAct {G Z X Y : Type} [Group G] (D : RegularCoverData G Z X Y)
    (h : D.HomSet) (g : G) : D.HomSet :=
  ⟨fun z => h.1 (D.act g z), D.hom_act_mem h.1 h.2 g⟩

/-- Direct sum of pullbacks E = ⨁_{h ∈ Hom_Y(Z, X)} h*(V) as a vector bundle over Z. -/
def sumPullback {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) : VecBundle k Z where
  fiber z := ∀ h : D.HomSet, V.fiber (h.1 z)

/-- Left G-action on fibers of E = ⨁_h h*(V) covering z ↦ g · z:
(g · v)_{h'} = v_{h' · g} ∈ V(h'(g · z)). -/
def fiberAct {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X)
    (g : G) (z : Z) :
    (sumPullback D V).fiber z →ₗ[k] (sumPullback D V).fiber (D.act g z) where
  toFun v h' := v (deckAct D h' g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left G-action on the total space Tot(E). -/
def totalAct {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X)
    (g : G) (e : TotalSpace (sumPullback D V)) : TotalSpace (sumPullback D V) :=
  ⟨D.act g e.1, fiberAct D V g e.1 e.2⟩

/-- G-orbit equivalence relation on Tot(E) defining the quotient bundle E / G. -/
def totalSetoid {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) :
    Setoid (TotalSpace (sumPullback D V)) where
  r e₁ e₂ := ∃ g : G, totalAct D V g e₁ = e₂
  iseqv :=
    { refl := fun e => ⟨1, by
        rcases e with ⟨z, v⟩
        have hz : D.act 1 z = z := D.act_one z
        have hv : ∀ h' : D.HomSet, deckAct D h' 1 = h' := fun h' =>
          Subtype.ext (funext fun w => congrArg h'.1 (D.act_one w))
        have hstep : ∀ (z' : Z) (hz' : z' = z) (w : (sumPullback D V).fiber z'),
            (∀ h' : D.HomSet, HEq (w h') (v h')) →
            (⟨z', w⟩ : TotalSpace (sumPullback D V)) = ⟨z, v⟩ := by
          intro z' hz' w hw
          subst hz'
          congr 1
          funext h'
          exact eq_of_heq (hw h')
        exact hstep (D.act 1 z) hz (fiberAct D V 1 z v) (fun h' => by
          change HEq (v (deckAct D h' 1)) (v h')
          rw [hv h'])⟩
      symm := fun {e₁ e₂} ⟨g, hg⟩ => ⟨g⁻¹, by
        subst hg
        rcases e₁ with ⟨z, v⟩
        have hz : D.act g⁻¹ (D.act g z) = z := by
          rw [← D.act_mul, inv_mul_cancel, D.act_one]
        have hv : ∀ h' : D.HomSet, deckAct D (deckAct D h' g⁻¹) g = h' := fun h' =>
          Subtype.ext (funext fun w => by
            change h'.1 (D.act g⁻¹ (D.act g w)) = h'.1 w
            rw [← D.act_mul, inv_mul_cancel, D.act_one])
        have hstep : ∀ (z' : Z) (hz' : z' = z) (w : (sumPullback D V).fiber z'),
            (∀ h' : D.HomSet, HEq (w h') (v h')) →
            (⟨z', w⟩ : TotalSpace (sumPullback D V)) = ⟨z, v⟩ := by
          intro z' hz' w hw
          subst hz'
          congr 1
          funext h'
          exact eq_of_heq (hw h')
        exact hstep _ hz _ (fun h' => by
          change HEq (v (deckAct D (deckAct D h' g⁻¹) g)) (v h')
          rw [hv h'])⟩
      trans := fun {e₁ e₂ e₃} ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₂ * g₁, by
        subst hg₁ hg₂
        rcases e₁ with ⟨z, v⟩
        have hz : D.act (g₂ * g₁) z = D.act g₂ (D.act g₁ z) := D.act_mul g₂ g₁ z
        have hv : ∀ h' : D.HomSet, deckAct D h' (g₂ * g₁) = deckAct D (deckAct D h' g₂) g₁ :=
          fun h' => Subtype.ext (funext fun w => by
            change h'.1 (D.act (g₂ * g₁) w) = h'.1 (D.act g₂ (D.act g₁ w))
            rw [D.act_mul])
        have hstep : ∀ (z' : Z) (hz' : z' = D.act g₂ (D.act g₁ z))
            (w : (sumPullback D V).fiber z'),
            (∀ h' : D.HomSet, HEq (w h') (fiberAct D V g₂ (D.act g₁ z) (fiberAct D V g₁ z v) h')) →
            (⟨z', w⟩ : TotalSpace (sumPullback D V)) =
              ⟨D.act g₂ (D.act g₁ z), fiberAct D V g₂ (D.act g₁ z) (fiberAct D V g₁ z v)⟩ := by
          intro z' hz' w hw
          subst hz'
          congr 1
          funext h'
          exact eq_of_heq (hw h')
        exact hstep _ hz _ (fun h' => by
          change HEq (v (deckAct D h' (g₂ * g₁))) (v (deckAct D (deckAct D h' g₂) g₁))
          rw [hv h'])⟩ }

/-- Total space of the quotient bundle (⨁_h h*(V)) / G. -/
abbrev QuotientBundle {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) : Type :=
  Quotient (totalSetoid D V)

/-- Projection of the quotient bundle E / G onto Y = Z / G. -/
def quotientProj {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) :
    QuotientBundle D V → Y :=
  Quotient.lift (fun e => D.p e.1) (fun e₁ e₂ ⟨g, hg⟩ => by
    subst hg
    exact (D.p_orbit e₁.1 (D.act g e₁.1)).mpr ⟨g, rfl⟩)

/-- Canonical pullback-comparison map (f_*(V))(p(z)) →ₗ[k] E(z), sending w ↦ (h ↦ w(h(z))). -/
def pullbackComparison {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) :
    (pushforward D.f V).fiber (D.p z) →ₗ[k] (sumPullback D V).fiber z where
  toFun w h := w ⟨h.1 z, D.hom_over h.1 h.2 z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The k-module of G-invariant sections of E = ⨁_h h*(V) over the fiber p⁻¹(y). -/
def invSections {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (y : Y) :
    Submodule k (∀ z : {z : Z // D.p z = y}, (sumPullback D V).fiber z.1) where
  carrier := { s | ∀ (g : G) (z : {z : Z // D.p z = y}),
    s ⟨D.act g z.1, ((D.p_orbit z.1 (D.act g z.1)).mpr ⟨g, rfl⟩).symm.trans z.2⟩ =
      fiberAct D V g z.1 (s z) }
  add_mem' {s₁ s₂} hs₁ hs₂ g z := by
    let z' : {z : Z // D.p z = y} :=
      ⟨D.act g z.1, ((D.p_orbit z.1 (D.act g z.1)).mpr ⟨g, rfl⟩).symm.trans z.2⟩
    change s₁ z' + s₂ z' = fiberAct D V g z.1 (s₁ z + s₂ z)
    rw [map_add, hs₁ g z, hs₂ g z]
  zero_mem' g z := by
    change (0 : (sumPullback D V).fiber (D.act g z.1)) = fiberAct D V g z.1 0
    rw [map_zero]
  smul_mem' c {s} hs g z := by
    let z' : {z : Z // D.p z = y} :=
      ⟨D.act g z.1, ((D.p_orbit z.1 (D.act g z.1)).mpr ⟨g, rfl⟩).symm.trans z.2⟩
    change c • s z' = fiberAct D V g z.1 (c • s z)
    rw [map_smul, hs g z]

/-- Canonical map from the pushforward fiber (f_*(V))(y) to G-invariant sections over p⁻¹(y). -/
def pushforwardToInvSections {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (y : Y) :
    (pushforward D.f V).fiber y →ₗ[k] invSections D V y where
  toFun w :=
    ⟨fun z h => w ⟨h.1 z.1, (D.hom_over h.1 h.2 z.1).trans z.2⟩, fun g z => by
      funext h'
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Orbit setoid on Z induced by a subgroup H ≤ G acting via a left G-action. -/
def subgroupOrbitSetoid {G Z : Type} [Group G] (act : G → Z → Z)
    (act_one : ∀ z : Z, act 1 z = z)
    (act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z))
    (H : Subgroup G) : Setoid Z where
  r z₁ z₂ := ∃ h : H, act h.1 z₁ = z₂
  iseqv :=
    { refl := fun z => ⟨1, act_one z⟩
      symm := fun {z₁ z₂} ⟨h, hh⟩ => ⟨h⁻¹, by
        rw [← hh, ← act_mul, Subgroup.coe_inv, inv_mul_cancel, act_one]⟩
      trans := fun {z₁ z₂ z₃} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, by
        rw [Subgroup.coe_mul, act_mul, hh₁, hh₂]⟩ }

/-- Full G-orbit setoid on Z defining the base quotient Y = Z / G. -/
def groupOrbitSetoid {G Z : Type} [Group G] (act : G → Z → Z)
    (act_one : ∀ z : Z, act 1 z = z)
    (act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z)) : Setoid Z where
  r z₁ z₂ := ∃ g : G, act g z₁ = z₂
  iseqv :=
    { refl := fun z => ⟨1, act_one z⟩
      symm := fun {z₁ z₂} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg, ← act_mul, inv_mul_cancel, act_one]⟩
      trans := fun {z₁ z₂ z₃} ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₂ * g₁, by
        rw [act_mul, hg₁, hg₂]⟩ }

theorem main :
    (∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X),
      ∃ Φ : QuotientBundle D V → TotalSpace (pushforward D.f V),
        Function.Bijective Φ ∧
        (∀ q : QuotientBundle D V, (Φ q).1 = quotientProj D V q) ∧
        (∀ (z : Z) (v : (sumPullback D V).fiber z),
          ∃ w : (pushforward D.f V).fiber (D.p z),
            Φ ⟦⟨z, v⟩⟧ = ⟨D.p z, w⟩ ∧ pullbackComparison D V z w = v) ∧
        (∀ (z : Z) (w : (pushforward D.f V).fiber (D.p z)),
          Φ ⟦⟨z, pullbackComparison D V z w⟩⟧ = ⟨D.p z, w⟩)) ∧
    (∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z),
      Function.Bijective (pullbackComparison D V z) ∧
      ∀ (g : G) (w : (pushforward D.f V).fiber (D.p z)),
        fiberAct D V g z (pullbackComparison D V z w) =
          pullbackComparison D V (D.act g z)
            (fun x => w ⟨x.1, x.2.trans ((D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩).symm⟩)) ∧
    (∀ (k G Z X Y : Type) [CommRing k] [Group G]
      (D : RegularCoverData G Z X Y) (V : VecBundle k X) (y : Y),
      Function.Bijective (pushforwardToInvSections D V y)) ∧
    (∀ (G Z : Type) [Group G] (act : G → Z → Z)
      (act_one : ∀ z : Z, act 1 z = z)
      (act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z)),
      (∀ (g : G) (z : Z), act g z = z → g = 1) →
      ∀ H : Subgroup G,
        ∃ D : RegularCoverData G Z
          (Quotient (subgroupOrbitSetoid act act_one act_mul H))
          (Quotient (groupOrbitSetoid act act_one act_mul)),
          D.act = act ∧
          (∀ z : Z, D.p z = Quotient.mk (groupOrbitSetoid act act_one act_mul) z) ∧
          (∀ z : Z, D.f (Quotient.mk (subgroupOrbitSetoid act act_one act_mul H) z) = D.p z)) := by
  sorry

end OMA.S_mo_283395
