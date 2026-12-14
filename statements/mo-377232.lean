import Mathlib

namespace OMA.S_mo_377232

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ structureModule U.toScheme)

noncomputable def pullbackUnit {T X : Scheme.{u}} (f : T ⟶ X) :
    (Scheme.Modules.pullback f).obj (structureModule X) ≅ structureModule T := by
  let F := TopologicalSpace.Opens.map f.base
  haveI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  haveI : PreservesLimit (Functor.empty.{0} X.Opens) F :=
    preservesTerminal_of_iso F
      (F.mapIso (terminalIsTerminal.uniqueUpToIso (isTerminalTop : IsTerminal (⊤ : X.Opens))) ≪≫
        (isTerminalTop : IsTerminal (⊤ : T.Opens)).uniqueUpToIso terminalIsTerminal)
  haveI : F.Final := inferInstance
  exact @asIso (SheafOfModules.{u} T.ringCatSheaf) _ _ _
    (SheafOfModules.pullbackObjUnitToUnit (F := F) f.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := F) f.toRingCatSheafHom)

/-- A regular section of an invertible sheaf, with its zero scheme. -/
structure CartierDivisor (X : Scheme.{u}) where
  D : Scheme.{u}
  ι : D ⟶ X
  closed : IsClosedImmersion ι
  twist : X.Modules
  invertible : IsLineBundle twist
  sectionMap : structureModule X ⟶ twist
  regular : Mono sectionMap
  zeroScheme : ∃ w : sectionMap ≫ (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app twist = 0,
    (ShortComplex.mk sectionMap
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app twist) w).Exact

noncomputable def presentedModule {X : Scheme.{u}} (D : CartierDivisor X)
    {L : X.Modules} (s : structureModule X ⟶ L) : X.Modules :=
  cokernel (biprod.lift s D.sectionMap)

structure LineQuotient {X : Scheme.{u}} (M : X.Modules) where
  line : X.Modules
  invertible : IsLineBundle line
  hom : M ⟶ line
  epi : Epi hom

def LineQuotient.isoSetoid {X : Scheme.{u}} (M : X.Modules) : Setoid (LineQuotient M) where
  r q r := ∃ e : q.line ≅ r.line, q.hom ≫ e.hom = r.hom
  iseqv := by
    constructor
    · intro q
      exact ⟨Iso.refl _, by simp⟩
    · rintro q r ⟨e, he⟩
      exact ⟨e.symm, by rw [← he, Category.assoc]; simp⟩
    · rintro q r t ⟨e, he⟩ ⟨d, hd⟩
      exact ⟨e ≪≫ d, by change q.hom ≫ (e.hom ≫ d.hom) = t.hom; rw [← Category.assoc, he, hd]⟩

noncomputable def LineQuotient.pullback {T X : Scheme.{u}} (f : T ⟶ X)
    {M : X.Modules} (q : LineQuotient M) :
    LineQuotient ((Scheme.Modules.pullback f).obj M) where
  line := (Scheme.Modules.pullback f).obj q.line
  invertible := by
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := q.invertible (f x)
    let V := f ⁻¹ᵁ U
    let g := f.resLE U V le_rfl
    have w : g ≫ U.ι = V.ι ≫ f := f.resLE_comp_ι le_rfl
    refine ⟨V, hx, ⟨(Scheme.Modules.pullbackComp V.ι f).app q.line ≪≫ ?_⟩⟩
    exact (Scheme.Modules.pullbackCongr w.symm).app q.line ≪≫
      ((Scheme.Modules.pullbackComp g U.ι).app q.line).symm ≪≫
      (Scheme.Modules.pullback g).mapIso e ≪≫ pullbackUnit g
  hom := (Scheme.Modules.pullback f).map q.hom
  epi := by
    have := q.epi
    infer_instance

noncomputable def LineQuotient.precompose {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : LineQuotient N) : LineQuotient M where
  line := q.line
  invertible := q.invertible
  hom := e.hom ≫ q.hom
  epi := by
    have := q.epi
    infer_instance

/-- Points of the relative Proj of the symmetric algebra, over a test scheme over X. -/
noncomputable def projectivePoints {T X : Scheme.{u}} (f : T ⟶ X) (M : X.Modules) :
    Type (u + 1) :=
  Quotient (LineQuotient.isoSetoid ((Scheme.Modules.pullback f).obj M))

noncomputable def pullbackPoint {T S X : Scheme.{u}} {f : T ⟶ X} {f' : S ⟶ X}
    {g : S ⟶ T} (w : g ≫ f = f') (M : X.Modules) :
    projectivePoints f M → projectivePoints f' M := by
  let e := (Scheme.Modules.pullbackCongr w.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp g f).app M).symm
  refine Quotient.map (fun q ↦ (LineQuotient.pullback g q).precompose e) ?_
  rintro q r ⟨d, hd⟩
  refine ⟨(Scheme.Modules.pullback g).mapIso d, ?_⟩
  change (e.hom ≫ (Scheme.Modules.pullback g).map q.hom) ≫
    (Scheme.Modules.pullback g).map d.hom = e.hom ≫ (Scheme.Modules.pullback g).map r.hom
  rw [Category.assoc, ← Functor.map_comp, hd]

/-- A natural isomorphism of the functors of points over X. -/
structure ProjectiveIso {X : Scheme.{u}} (M N : X.Modules) where
  equiv : ∀ {T : Scheme.{u}} (f : T ⟶ X), projectivePoints f M ≃ projectivePoints f N
  naturality : ∀ {T S : Scheme.{u}} {f : T ⟶ X} {f' : S ⟶ X}
      {g : S ⟶ T} (w : g ≫ f = f') (q : projectivePoints f M),
    equiv f' (pullbackPoint w M q) = pullbackPoint w N (equiv f q)

/--
MathOverflow question 377232, asked by azaha89.
https://mathoverflow.net/questions/377232

Given two line bundles with sections and an isomorphism of their restrictions
to an effective Cartier divisor carrying one restricted section to the other,
the two projectivized cokernels are isomorphic over the base scheme.

The opening sentence allows an arbitrary scheme and an effective Cartier
divisor. A line bundle is a locally free sheaf of rank one, and a section is
a map from the structure sheaf. The second summand in the displayed
presentation is the divisor line bundle with its canonical section. For the
closed immersion ι, the divisor condition says that this section embeds the
structure sheaf as the kernel of the restriction map from the divisor line
bundle to the pushforward of its restriction. In a local trivialization this
is multiplication by a non-zero-divisor generating the ideal of the divisor.

The sentence beginning with Specifically uses s' in the matching
condition. Accordingly s' denotes the section of the second line bundle.
Restriction of both sections uses the same pullback of the structure sheaf.
The phrase exists a (canonical) isomorphism is formalized as existence, with
naturality in every test scheme over the base expressing compatibility with
the projections.

For the displayed relative Proj of a symmetric algebra, the quasi-coherent
cokernel determines a functor of points. It assigns to each test scheme the
isomorphism classes of invertible quotients of the pulled-back cokernel,
using the quotient convention of
https://stacks.math.columbia.edu/tag/01OA.
By Yoneda, a natural isomorphism of these functors is an isomorphism of the
two relative Proj schemes over the base.

Controls. For affine tests over Z/4Z and Z/6Z, enumerated the unimodular
pairs (u,v) satisfying s*u + f*v = 0, with f the local divisor equation,
up to multiplication by units. For s' = g*s + f*b with g a unit, compared
the orbits for s' to the orbits for s via (u,v) ↦ (g*u,v+b*u). Also checked
that changing the unit lift g modulo f gave the same orbit. Checked 384 and
1512 parameter tuples, respectively, including divisor equations whose
images were zero or zero divisors on the test scheme.
-/
theorem main :
    ∀ {X : Scheme.{u}} (D : CartierDivisor X) {L L' : X.Modules},
    IsLineBundle L → IsLineBundle L' →
    ∀ (s : structureModule X ⟶ L) (s' : structureModule X ⟶ L')
      (φ : (Scheme.Modules.pullback D.ι).obj L ≅ (Scheme.Modules.pullback D.ι).obj L'),
    (Scheme.Modules.pullback D.ι).map s ≫ φ.hom = (Scheme.Modules.pullback D.ι).map s' →
    Nonempty (ProjectiveIso (presentedModule D s) (presentedModule D s')) := by
  sorry

end OMA.S_mo_377232
