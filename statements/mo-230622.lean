import Mathlib

namespace OMA.S_mo_230622

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

noncomputable def composeArrows
    {U R T : Scheme.{u}} {s t : R ⟶ U} (m : pullback t s ⟶ R)
    (a b : T ⟶ R) (h : a ≫ t = b ≫ s) : T ⟶ R :=
  pullback.lift a b h ≫ m

structure EtalePresentation (B : Scheme.{u}) where
  U : Scheme.{u}
  R : Scheme.{u}
  base : U ⟶ B
  s : R ⟶ U
  t : R ⟶ U
  overBase : s ≫ base = t ≫ base
  sourceEtale : Etale s
  targetEtale : Etale t
  e : U ⟶ R
  es : e ≫ s = 𝟙 U
  et : e ≫ t = 𝟙 U
  m : pullback t s ⟶ R
  ms : m ≫ s = pullback.fst t s ≫ s
  mt : m ≫ t = pullback.snd t s ≫ t
  unitLeft : ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ R),
    composeArrows m (a ≫ s ≫ e) a (by simp [et]) = a
  unitRight : ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ R),
    composeArrows m a (a ≫ t ≫ e) (by simp [es]) = a
  assoc : ∀ ⦃T : Scheme.{u}⦄ (a b c : T ⟶ R) (hab : a ≫ t = b ≫ s)
      (hbc : b ≫ t = c ≫ s),
    composeArrows m (composeArrows m a b hab) c
        (by rw [composeArrows, Category.assoc, mt, ← Category.assoc, pullback.lift_snd, hbc]) =
      composeArrows m a (composeArrows m b c hbc)
        (by rw [composeArrows, Category.assoc, ms, ← Category.assoc, pullback.lift_fst, hab])
  inverse : R ⟶ R
  inverseSource : inverse ≫ s = t
  inverseTarget : inverse ≫ t = s
  leftInverse : composeArrows m inverse (𝟙 R) (by simp [inverseTarget]) = t ≫ e
  rightInverse : composeArrows m (𝟙 R) inverse (by simp [inverseSource]) = s ≫ e

noncomputable def baseChangedArrow {B U R T : Scheme.{u}}
    {r : R ⟶ B} {p : U ⟶ B} (q : T ⟶ B) (a : R ⟶ U)
    (h : a ≫ p = r) : pullback r q ⟶ pullback p q :=
  pullback.lift (pullback.fst r q ≫ a) (pullback.snd r q)
    (by rw [Category.assoc, h, pullback.condition])

def ProperPresentation {B : Scheme.{u}} (G : EtalePresentation B) : Prop :=
  LocallyOfFiniteType G.base ∧ QuasiCompact G.base ∧
    IsProper (pullback.lift G.s G.t G.overBase) ∧
    ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ B) (C : Set (pullback G.base q).carrier),
      IsClosed C →
      (baseChangedArrow (p := G.base) q G.s rfl).base ⁻¹' C =
        (baseChangedArrow (p := G.base) q G.t G.overBase.symm).base ⁻¹' C →
      IsClosed ((pullback.snd G.base q).base '' C)

def CohenMacaulayPureCurve (U : Scheme.{u}) : Prop :=
  Nonempty U ∧
    (∀ Z ∈ irreducibleComponents U, topologicalKrullDim Z = 1) ∧
    ∀ x : U, IsClosed ({x} : Set U) →
      ∃ a : U.presheaf.stalk x, ¬ IsUnit a ∧ a ∈ nonZeroDivisors (U.presheaf.stalk x)

def IsLineBundle {U : Scheme.{u}} (L : U.Modules) : Prop :=
  ∀ x : U, ∃ V : U.Opens, x ∈ V ∧
    Nonempty (L.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

noncomputable def pullIso {U R T : Scheme.{u}} {s t : R ⟶ U} (a : T ⟶ R)
    (L : U.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ (Scheme.Modules.pullback t).obj L) :
    (Scheme.Modules.pullback (a ≫ s)).obj L ≅ (Scheme.Modules.pullback (a ≫ t)).obj L :=
  ((Scheme.Modules.pullbackComp a s).app L).symm ≪≫
    (Scheme.Modules.pullback a).mapIso α ≪≫ (Scheme.Modules.pullbackComp a t).app L

structure DescendingLineBundle {B : Scheme.{u}} (G : EtalePresentation B) where
  L : G.U.Modules
  isLine : IsLineBundle L
  α : (Scheme.Modules.pullback G.s).obj L ≅ (Scheme.Modules.pullback G.t).obj L
  cocycle :
    pullIso (pullback.fst G.t G.s) L α ≪≫
      (Scheme.Modules.pullbackCongr (pullback.condition (f := G.t) (g := G.s))).app L ≪≫
      pullIso (pullback.snd G.t G.s) L α =
    (Scheme.Modules.pullbackCongr G.ms.symm).app L ≪≫
      pullIso G.m L α ≪≫ (Scheme.Modules.pullbackCongr G.mt).app L

noncomputable def pullSection {U R : Scheme.{u}} (f : R ⟶ U) (L : U.Modules)
    (V : U.Opens) (a : Γ(L, V)) :
    Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app V a

def HasNonzeroCoarsePushforward {B : Scheme.{u}} (G : EtalePresentation B)
    (M : DescendingLineBundle G) : Prop :=
  ∃ (V : G.U.Opens) (h : G.s ⁻¹ᵁ V = G.t ⁻¹ᵁ V) (a : Γ(M.L, V)),
    a ≠ 0 ∧
      M.α.hom.app (G.s ⁻¹ᵁ V) (pullSection G.s M.L V a) =
        ((Scheme.Modules.pullback G.t).obj M.L).presheaf.map
          (eqToHom h).op (pullSection G.t M.L V a)

/--
O-Ren Ishii, https://mathoverflow.net/questions/230622.

The precise nonvanishing question in the first part asks whether the pushforward of
every line bundle to the coarse space is nonzero. The asker writes,
*For instance, why can't it happen that this pushforward is zero?*

An étale atlas presents the Deligne–Mumford stack by its groupoid of arrows
(https://stacks.math.columbia.edu/tag/04TJ). A proper Deligne–Mumford stack
admits a quasi-compact étale scheme atlas, and its arrow space is a scheme
because the diagonal is finite.
The opening sentence specifies properness, Cohen–Macaulayness, and pure
dimension one. Properness is finite type, proper diagonal, and closed images
of saturated closed sets after base change. On an atlas of a pure curve the
Cohen–Macaulay condition is the existence of a nonunit nonzerodivisor at each
closed point. The nonempty atlas records dimension one. A line bundle is a
locally trivial rank-one module on the atlas with descent isomorphism and cocycle.
The separated one-dimensional coarse space is a scheme
(https://stacks.math.columbia.edu/tag/0DUY and https://stacks.math.columbia.edu/tag/0ADD).
Its opens correspond to saturated opens on the atlas via the coarse map
(https://stacks.math.columbia.edu/tag/0DUT and https://stacks.math.columbia.edu/tag/04XL).
A section of the pushforward on
such an open is a section on the atlas whose two pullbacks agree via descent.
The pushforward is nonzero if some such section differs from zero.

Controls. On the projective line over an algebraically closed field of
characteristic zero, a trivial group action on the trivial bundle fixes the
section 1. For the trivial action of the group of order two on the same curve
and its sign action on the trivial bundle, the descent equation requires
each local section a to satisfy a = −a, which forces zero on every open.
This is the action in HYL's example
(https://mathoverflow.net/questions/230622#comment573672_231687).
For a numerical check of the scalar equation, enumeration modulo 3, 5, and 7
gave only zero for the sign action and every residue for the identity action.

Not stated here: the broader definition of a rational section, the order and degree
construction, and independence, base change, and specialization of degree are separate parts.
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (G : EtalePresentation (Spec (CommRingCat.of k))),
      ProperPresentation G → CohenMacaulayPureCurve G.U →
        ∀ L : DescendingLineBundle G, HasNonzeroCoarsePushforward G L := by
  sorry

end OMA.S_mo_230622
