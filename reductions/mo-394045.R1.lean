import OMAStatements.S_mo_394045

/-!
Credit: @bigdegenenergy.

Work on the given étale atlas, without assuming the target is a scheme.
The scheme case used here is that an open immersion into a locally finite type
complex scheme cannot miss any point if it hits all complex points: a nonempty
closed complement would contain a closed point with residue field ℂ.
The remaining geometric step is to show that the projection of the atlas
pullback is an open immersion. Bijectivity on complex points gives surjectivity
on complex points of this projection by the pullback property. Once the
projection is an isomorphism, existence and uniqueness of lifts can be checked
on the étale covers obtained by pulling the atlas back to test schemes.
-/

namespace OMA.R_mo_394045_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_394045 (ComplexSpectrum SmoothProperSpace SchemeFiberProduct
  mapSectionsOver SectionsOver)

/-- The Jacobson/Nullstellensatz special case, on schemes. -/
def H1 : Prop :=
  ∀ (W U : Scheme.{0}) (u : U ⟶ ComplexSpectrum) (g : W ⟶ U),
    LocallyOfFiniteType u → IsOpenImmersion g →
    (∀ y : ComplexSpectrum ⟶ U, y ≫ u = 𝟙 _ →
      ∃ x : ComplexSpectrum ⟶ W, x ≫ g = y) → IsIso g

/-- The complementary geometric step: rule out failure of open immersion
for the projection to the atlas. No representability of the target is assumed. -/
def H2 : Prop :=
  ∀ (X : Scheme.{0}) (pX : X ⟶ ComplexSpectrum),
    IrreducibleSpace X → IsSeparated pX → QuasiCompact pX → Smooth pX →
    ∀ (Y : SmoothProperSpace ComplexSpectrum)
      (f : yoneda.obj X ⟶ Y.F) (hf : f ≫ Y.p = yoneda.map pX),
      Function.Bijective (mapSectionsOver f hf) →
      ∀ P : SchemeFiberProduct Y.a f, IsOpenImmersion P.left

open OMA.S_mo_394045 (SchemePresheaf)

private theorem scheme_open_case : H1 := by
  intro W U u g hu hg h
  letI : LocallyOfFiniteType u := hu
  letI : IsOpenImmersion g := hg
  letI : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace u
  refine (isIso_iff_isOpenImmersion_and_surjective g).2 ⟨hg, ⟨?_⟩⟩
  by_contra hns
  have hn : (Set.range g)ᶜ.Nonempty := by
    by_contra he
    apply hns
    intro z
    by_contra hz
    exact he ⟨z, hz⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints hn
    (IsOpenImmersion.isOpen_range g).isClosed_compl.isLocallyClosed
  let e := residueFieldIsoBase u z (mem_closedPoints_iff.mp hzc)
  let y : ComplexSpectrum ⟶ U := Spec.map e.hom ≫ U.fromSpecResidueField z
  have hy : y ≫ u = 𝟙 _ := by
    change Spec.map e.hom ≫ U.fromSpecResidueField z ≫ u = _
    rw [← SpecMap_residueFieldIsoBase_inv u z (mem_closedPoints_iff.mp hzc)]
    change Spec.map e.hom ≫ Spec.map e.inv = _
    rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  obtain ⟨x, hx⟩ := h y hy
  apply hz
  let c : ComplexSpectrum := IsLocalRing.closedPoint ℂ
  refine ⟨x c, ?_⟩
  change (x ≫ g) c = z
  rw [hx]
  exact U.fromSpecResidueField_apply z _

private lemma projection_hits_complex_points {X : Scheme.{0}} {pX : X ⟶ ComplexSpectrum}
    {Y : SmoothProperSpace ComplexSpectrum} {f : yoneda.obj X ⟶ Y.F}
    {hf : f ≫ Y.p = yoneda.map pX} (hs : Function.Surjective (mapSectionsOver f hf))
    (P : SchemeFiberProduct Y.a f) (y : ComplexSpectrum ⟶ Y.U)
    (hy : y ≫ Y.u = 𝟙 _) : ∃ x : ComplexSpectrum ⟶ P.W, x ≫ P.left = y := by
  let b : SectionsOver Y.p := ⟨yoneda.map y ≫ Y.a, by
    rw [Category.assoc, Y.overBase, ← yoneda.map_comp, hy, yoneda.map_id]⟩
  obtain ⟨x, hx⟩ := hs b
  have hx' : yoneda.map y ≫ Y.a = x.val ≫ f :=
    (congrArg Subtype.val hx).symm
  let l : yoneda.obj ComplexSpectrum ⟶ yoneda.obj P.W :=
    PullbackCone.IsLimit.lift P.isLimit (yoneda.map y) x.val hx'
  refine ⟨yoneda.preimage l, yoneda.map_injective ?_⟩
  rw [yoneda.map_comp, Functor.map_preimage]
  exact PullbackCone.IsLimit.lift_fst P.isLimit _ _ hx'

private lemma unique_lift_from_atlas {U X T : Scheme.{0}} {F : SchemePresheaf}
    {a : yoneda.obj U ⟶ F} {f : yoneda.obj X ⟶ F}
    (P : SchemeFiberProduct a f) [IsIso P.left] (g : T ⟶ U) :
    ∃! l : yoneda.obj T ⟶ yoneda.obj X, l ≫ f = yoneda.map g ≫ a := by
  let m := yoneda.map g ≫ inv (yoneda.map P.left)
  have hm : m ≫ yoneda.map P.left = yoneda.map g := by simp [m]
  refine ⟨m ≫ yoneda.map P.right, ?_, ?_⟩
  · change (m ≫ yoneda.map P.right) ≫ f = yoneda.map g ≫ a
    rw [Category.assoc, ← P.comm, ← Category.assoc, hm]
  · intro l hl
    change l = m ≫ yoneda.map P.right
    let k : yoneda.obj T ⟶ yoneda.obj P.W :=
      PullbackCone.IsLimit.lift P.isLimit (yoneda.map g) l hl.symm
    have hk₁ : k ≫ yoneda.map P.left = yoneda.map g :=
      PullbackCone.IsLimit.lift_fst P.isLimit _ _ hl.symm
    have hk₂ : k ≫ yoneda.map P.right = l :=
      PullbackCone.IsLimit.lift_snd P.isLimit _ _ hl.symm
    have hkm : k = m := (cancel_mono (yoneda.map P.left)).mp (hk₁.trans hm.symm)
    rw [← hk₂, hkm]

private lemma etale_cover_sieve {V T : Scheme.{0}} (q : V ⟶ T)
    (hq : Etale q) (hs : Surjective q) :
    Sieve.generate (Presieve.singleton q) ∈ Scheme.etaleTopology T := by
  apply Precoverage.generate_mem_toGrothendieck
  exact (Scheme.singleton_mem_precoverage_iff (P := @Etale) q).2 ⟨hs.1, hq⟩

private lemma iso_of_atlas_projection_iso {S X : Scheme.{0}} (Y : SmoothProperSpace S)
    (f : yoneda.obj X ⟶ Y.F) (P : SchemeFiberProduct Y.a f) [IsIso P.left] : IsIso f := by
  let J : GrothendieckTopology Scheme.{0} := Scheme.etaleTopology
  haveI : J.Subcanonical := .of_le Scheme.etaleTopology_le_proetaleTopology
  let G : Sheaf J (Type) := J.yoneda.obj X
  let F : Sheaf J (Type) := ⟨Y.F, Y.sheaf⟩
  let k : G ⟶ F := ⟨f⟩
  have local_lift (T : Scheme.{0}) (b : yoneda.obj T ⟶ Y.F) :
      ∃ (V : Scheme.{0}) (q : V ⟶ T),
        Sieve.generate (Presieve.singleton q) ∈ J T ∧
        ∃! l : yoneda.obj V ⟶ yoneda.obj X, l ≫ f = yoneda.map q ≫ b := by
    obtain ⟨Q, he, hs⟩ := Y.atlas T b
    refine ⟨Q.W, Q.right, etale_cover_sieve Q.right he hs, ?_⟩
    rw [← Q.comm]
    exact unique_lift_from_atlas P Q.left
  have hsurj : Presheaf.IsLocallySurjective J f := by
    constructor
    intro T b
    obtain ⟨V, q, hq, l, hl, _⟩ := local_lift T (yonedaEquiv.symm b)
    apply J.superset_covering _ hq
    apply (Sieve.generate_le_iff _ _).2
    intro Z r hr
    cases hr
    refine ⟨yonedaEquiv l, ?_⟩
    change f.app (op V) (yonedaEquiv l) = Y.F.map q.op b
    rw [← yonedaEquiv_comp, hl, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  have hinj : Presheaf.IsLocallyInjective J f := by
    constructor
    intro T x y hxy
    obtain ⟨T⟩ := T
    change f.app (op T) x = f.app (op T) y at hxy
    let b : yoneda.obj T ⟶ Y.F := yonedaEquiv.symm (f.app (op T) x)
    obtain ⟨V, q, hq, l, _, hl⟩ := local_lift T b
    apply J.superset_covering _ hq
    apply (Sieve.generate_le_iff _ _).2
    intro Z r hr
    cases hr
    change (yoneda.obj X).map q.op x = (yoneda.obj X).map q.op y
    have hx : yonedaEquiv.symm x ≫ f = b :=
      yonedaEquiv_symm_naturality_right T f x
    have hy : yonedaEquiv.symm y ≫ f = b := by
      rw [yonedaEquiv_symm_naturality_right, ← hxy]
    have uniq (s : yoneda.obj T ⟶ yoneda.obj X) (hs : s ≫ f = b) :
        yoneda.map q ≫ s = l := by
      apply hl
      show (yoneda.map q ≫ s) ≫ f = yoneda.map q ≫ b
      rw [Category.assoc, hs]
    have eq := (uniq _ hx).trans (uniq _ hy).symm
    simpa only [← yonedaEquiv_naturality, Equiv.apply_symm_apply] using
      congrArg yonedaEquiv eq
  have hk : IsIso k := (Sheaf.isLocallyBijective_iff_isIso k).1 ⟨hinj, hsurj⟩
  exact (sheafToPresheaf J (Type)).map_isIso k

theorem main : H1 → H2 → type_of% @OMA.S_mo_394045.main := by
  intro h₁ h₂ X pX hX hs hqc hsm Y f hf hb
  obtain ⟨P, _, _⟩ := Y.atlas X f
  letI : Smooth Y.u := Y.smooth
  haveI : IsIso P.left :=
    h₁ P.W Y.U Y.u P.left inferInstance (h₂ X pX hX hs hqc hsm Y f hf hb P)
      (projection_hits_complex_points hb.2 P)
  exact iso_of_atlas_projection_iso Y f P

end OMA.R_mo_394045_R1
