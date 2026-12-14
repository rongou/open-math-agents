import OMAStatements.S_mo_499865

/-
Crux. For every group Q in universe u, every bounded-above cochain complex
K of representations in Rep Integers Q, every integer d with K.IsStrictlyLE d,
and every proof that groupHomology (K.X n) (p + 1) is zero for all n : ℤ
and p : ℕ, applying Q-coinvariants to any bounded-above cochain complex L of
projective representations and any quasi-isomorphism f : L ⟶ K gives a
quasi-isomorphism. In full, for every Q : Type u with Group Q,
K L : CochainComplex (Rep Integers.{u} Q) ℤ, d : ℤ, K.IsStrictlyLE d,
L.IsStrictlyLE d, (∀ n : ℤ, Projective (L.X n)),
(∀ (n : ℤ) (p : ℕ), IsZero (groupHomology (K.X n) (p + 1))),
and f : L ⟶ K with QuasiIso f,
QuasiIso (((Rep.coinvariantsFunctor Integers.{u} Q).mapHomologicalComplex
  (ComplexShape.up ℤ)).map f).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Representation
open OMA.S_mo_499865
open CategoryTheory.ComposableArrows CategoryTheory.Abelian CategoryTheory.Pretriangulated
open scoped MonoidAlgebra

universe u

namespace OMA.LHS499865

variable {k G Q : Type u} [CommRing k] [Group G] [Group Q]

noncomputable abbrev quotientF (π : G →* Q) (surj : Function.Surjective π) :
    Rep.{u} k G ⥤ Rep.{u} k Q :=
  Rep.quotientToCoinvariantsFunctor k π.ker ⋙
    Rep.resFunctor (k := k) (QuotientGroup.quotientKerEquivOfSurjective π surj).symm.toMonoidHom

variable (π : G →* Q) (surj : Function.Surjective π)

private lemma quotientF_rho_mk (A : Rep.{u} k G) (g : G) (x : A) :
    ((quotientF (k := k) π surj).obj A).ρ (π g) (Coinvariants.mk (A.ρ.comp π.ker.subtype) x) =
      Coinvariants.mk (A.ρ.comp π.ker.subtype) (A.ρ g x) := by
  change (A.ρ.quotientToCoinvariants π.ker)
    ((QuotientGroup.quotientKerEquivOfSurjective π surj).symm (π g)) _ = _
  rw [show (QuotientGroup.quotientKerEquivOfSurjective π surj).symm (π g) =
    QuotientGroup.mk' π.ker g from
      (MulEquiv.symm_apply_eq _).2 (by rfl)]
  rfl

private lemma quotientInvariant {A : Rep.{u} k G} {B : Rep.{u} k Q}
    (f : A ⟶ Rep.res π B) (s : π.ker) :
    f.hom.toLinearMap ∘ₗ (A.ρ.comp π.ker.subtype) s = f.hom.toLinearMap := by
  apply LinearMap.ext
  intro x
  change f.hom (A.ρ s x) = f.hom x
  rw [Rep.hom_comm_apply f]
  change B.ρ (π s) _ = _
  rw [show π s = 1 from s.2, map_one]
  rfl

noncomputable def quotientHomEquiv (A : Rep.{u} k G) (B : Rep.{u} k Q) :
    ((quotientF π surj).obj A ⟶ B) ≃ (A ⟶ Rep.res π B) where
  toFun f := Rep.ofHom ⟨f.hom.toLinearMap ∘ₗ Coinvariants.mk (A.ρ.comp π.ker.subtype),
    fun g => LinearMap.ext fun x => by
      change f.hom (Coinvariants.mk _ (A.ρ g x)) =
        B.ρ (π g) (f.hom (Coinvariants.mk _ x))
      rw [← quotientF_rho_mk π surj]
      exact Rep.hom_comm_apply f (π g) _⟩
  invFun f := Rep.ofHom ⟨Coinvariants.lift _ f.hom.toLinearMap (quotientInvariant π f),
    fun g => LinearMap.ext fun x => by
      obtain ⟨g, rfl⟩ := surj g
      obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (A.ρ.comp π.ker.subtype) x
      change Coinvariants.lift (A.ρ.comp π.ker.subtype) f.hom.toLinearMap (quotientInvariant π f)
          (((quotientF π surj).obj A).ρ (π g) (Coinvariants.mk _ x)) =
        B.ρ (π g) (Coinvariants.lift (A.ρ.comp π.ker.subtype) f.hom.toLinearMap (quotientInvariant π f)
          (Coinvariants.mk _ x))
      rw [quotientF_rho_mk π surj]
      simp only [Coinvariants.lift_mk]
      exact Rep.hom_comm_apply f g x⟩
  left_inv f := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (A.ρ.comp π.ker.subtype) x
    rfl
  right_inv f := by ext x; rfl

noncomputable def quotientAdjunction :
    quotientF (k := k) π surj ⊣ Rep.resFunctor π :=
  Adjunction.mkOfHomEquiv
    { homEquiv := quotientHomEquiv π surj
      homEquiv_naturality_left_symm := by
        intro A A' B f g
        apply Rep.hom_ext
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (A.ρ.comp π.ker.subtype) x
        rfl
      homEquiv_naturality_right := by intros; rfl }

noncomputable def coinvariantsFactorIso :
    quotientF (k := k) π surj ⋙ Rep.coinvariantsFunctor k Q ≅ Rep.coinvariantsFunctor k G := by
  apply Adjunction.leftAdjointUniq
  · exact (quotientAdjunction π surj).comp (Rep.coinvariantsAdjunction k Q)
  · exact Rep.coinvariantsAdjunction k G


private noncomputable def isoOfHomEquiv {C : Type*} [Category C] {X Y : C}
    (e : ∀ T : C, (X ⟶ T) ≃ (Y ⟶ T))
    (he : ∀ {T U : C} (f : X ⟶ T) (g : T ⟶ U), e U (f ≫ g) = e T f ≫ g) : X ≅ Y where
  hom := (e Y).symm (𝟙 Y)
  inv := e X (𝟙 X)
  hom_inv_id := (e X).injective (by rw [he, Equiv.apply_symm_apply, Category.id_comp])
  inv_hom_id := by rw [← he, Category.id_comp, Equiv.apply_symm_apply]

variable (A : Rep.{u} k G) (α : Type u)

private noncomputable def freeQuotientHomEquiv (B : Rep.{u} k Q) :
    ((quotientF π surj).obj (A ⊗ Rep.free k G α) ⟶ B) ≃ (α → A.V →ₗ[k] B.V) :=
  (quotientHomEquiv π surj _ B).trans
    ((Rep.tensorHomEquiv A (Rep.free k G α) (Rep.res π B)).trans
      (Rep.freeLiftLEquiv k G α _).toEquiv)

private noncomputable abbrev bottomRep : Rep.{u} k (⊥ : Subgroup Q) :=
  Rep.trivial k (⊥ : Subgroup Q) (α →₀ A.V)

private noncomputable def bottomHomEquiv (B : Rep.{u} k Q) :
    (bottomRep (Q := Q) A α ⟶ Rep.res (⊥ : Subgroup Q).subtype B) ≃
      ((α →₀ A.V) →ₗ[k] B.V) where
  toFun f := f.hom.toLinearMap
  invFun f := Rep.ofHom ⟨f, fun g => by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    simp only [map_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]⟩
  left_inv f := by ext; rfl
  right_inv _ := rfl

private noncomputable def inducedHomEquiv (B : Rep.{u} k Q) :
    (Rep.ind (⊥ : Subgroup Q).subtype (bottomRep A α) ⟶ B) ≃ (α → A.V →ₗ[k] B.V) :=
  (Rep.indResHomEquiv (⊥ : Subgroup Q).subtype (bottomRep A α) B).toEquiv.trans
    ((bottomHomEquiv A α B).trans (Finsupp.lsum k).symm.toEquiv)

private lemma freeQuotientHomEquiv_comp {B C : Rep.{u} k Q}
    (f : (quotientF π surj).obj (A ⊗ Rep.free k G α) ⟶ B) (g : B ⟶ C)
    (a : α) (x : A.V) :
    freeQuotientHomEquiv π surj A α C (f ≫ g) a x =
      g.hom (freeQuotientHomEquiv π surj A α B f a x) := rfl

private lemma inducedHomEquiv_comp {B C : Rep.{u} k Q}
    (f : Rep.ind (⊥ : Subgroup Q).subtype (bottomRep A α) ⟶ B) (g : B ⟶ C)
    (a : α) (x : A.V) :
    inducedHomEquiv A α C (f ≫ g) a x = g.hom (inducedHomEquiv A α B f a x) := rfl

private noncomputable def freeQuotientIso :
    (quotientF π surj).obj (A ⊗ Rep.free k G α) ≅
      Rep.ind (⊥ : Subgroup Q).subtype (bottomRep A α) := by
  let e := fun B => (freeQuotientHomEquiv π surj A α B).trans (inducedHomEquiv A α B).symm
  refine isoOfHomEquiv e ?_
  intro B C f g
  apply (inducedHomEquiv A α C).injective
  funext a
  apply LinearMap.ext
  intro x
  have he (D : Rep.{u} k Q) (z : (quotientF π surj).obj (A ⊗ Rep.free k G α) ⟶ D) :
      inducedHomEquiv A α D (e D z) = freeQuotientHomEquiv π surj A α D z :=
    Equiv.apply_symm_apply _ _
  rw [he]
  change freeQuotientHomEquiv π surj A α C (f ≫ g) a x =
    inducedHomEquiv A α C (e B f ≫ g) a x
  rw [freeQuotientHomEquiv_comp, inducedHomEquiv_comp]
  rw [he]

private theorem quotientAcyclic (V : Rep.{u} k G) [Projective V] (n : ℕ) :
    IsZero (groupHomology ((quotientF π surj).obj (A ⊗ V)) (n + 1)) := by
  classical
  let e : Rep.free k G V.V ⟶ V := Rep.freeLift k G V id
  haveI : Epi e := (Rep.epi_iff_surjective e).2 fun x =>
    ⟨Finsupp.single x (MonoidAlgebra.single 1 1), by
      change Representation.freeLift V.ρ id _ = x
      simp⟩
  let s := Projective.factorThru (𝟙 V) e
  let F := tensorLeft A ⋙ quotientF π surj ⋙ groupHomology.functor k Q (n + 1)
  have hz : IsZero (F.obj (Rep.free k G V.V)) :=
    (isZero_groupHomology_succ_of_subsingleton (bottomRep (Q := Q) A V.V) n).of_iso
      (((groupHomology.functor k Q (n + 1)).mapIso (freeQuotientIso π surj A V.V)) ≪≫
        groupHomology.indIso (⊥ : Subgroup Q) (bottomRep A V.V) (n + 1))
  change IsZero (F.obj V)
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← Projective.factorThru_comp (𝟙 V) e,
    F.map_comp, hz.eq_of_tgt (F.map s) 0, zero_comp]



section CoefficientComplexes

variable {G Q : Type u} [Group G] [Group Q]
  (π : G →* Q) (surj : Function.Surjective π)
  (P : ChainComplex (Rep Integers.{u} G) ℤ) (M : Rep Integers.{u} G)

private lemma quotientComplexIsZero (n : ℤ) (h : IsZero (P.X n)) :
    IsZero ((quotientComplex π surj P M).X n) :=
  (quotientF π surj).map_isZero ((tensorLeft M).map_isZero h)

private lemma quotientComplexAcyclic (n : ℤ) [Projective (P.X n)] (p : ℕ) :
    IsZero (groupHomology ((quotientComplex π surj P M).X n) (p + 1)) :=
  quotientAcyclic π surj M (P.X n) p

private noncomputable def coefficientComplexIso :
    ((Rep.coinvariantsFunctor Integers.{u} Q).mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (quotientComplex π surj P M) ≅ coefficientComplex P M :=
  (NatIso.mapHomologicalComplex (coinvariantsFactorIso π surj) (ComplexShape.down ℤ)).app
    (diagonalTensor P M)

end CoefficientComplexes

section AcyclicComparison

open HomologicalComplex

variable {k G : Type u} [CommRing k] [Group G]

private abbrev CoinvariantAcyclic (A : Rep.{u} k G) : Prop :=
  ∀ n : ℕ, IsZero (groupHomology A (n + 1))

private lemma CoinvariantAcyclic.of_zero {A : Rep.{u} k G} (hA : IsZero A) :
    CoinvariantAcyclic A := fun n => (groupHomology.functor k G (n + 1)).map_isZero hA

private lemma CoinvariantAcyclic.of_iso {A B : Rep.{u} k G} (hA : CoinvariantAcyclic A)
    (e : B ≅ A) : CoinvariantAcyclic B :=
  fun n => (hA n).of_iso ((groupHomology.functor k G (n + 1)).mapIso e)

private lemma CoinvariantAcyclic.of_shortExact {S : ShortComplex (Rep.{u} k G)}
    (h : S.ShortExact) (h₂ : CoinvariantAcyclic S.X₂) (h₃ : CoinvariantAcyclic S.X₃) :
    CoinvariantAcyclic S.X₁ := by
  intro n
  exact (groupHomology.mapShortComplex₁_exact h (i := n + 2) (j := n + 1) rfl).isZero_of_both_isZero
    (h₃ (n + 1)) (h₂ n)

private noncomputable def groupHomologyZeroIso :
    groupHomology.functor k G 0 ≅ Rep.coinvariantsFunctor k G :=
  NatIso.ofComponents groupHomology.H0Iso (fun {A B} f => by
    apply (cancel_epi (groupHomology.H0π A)).mp
    change groupHomology.H0π A ≫ groupHomology.map (MonoidHom.id G) f 0 ≫
      (groupHomology.H0Iso B).hom =
        groupHomology.H0π A ≫ (groupHomology.H0Iso A).hom ≫ (Rep.coinvariantsFunctor k G).map f
    simp only [← Category.assoc, groupHomology.H0π_comp_map, groupHomology.H0π_comp_H0Iso_hom]
    rw [Category.assoc, groupHomology.H0π_comp_H0Iso_hom]
    exact (Rep.coinvariantsMk k G).naturality f)

private lemma coinvariants_shortExact {S : ShortComplex (Rep.{u} k G)} (h : S.ShortExact)
    (h₃ : CoinvariantAcyclic S.X₃) :
    (S.map (Rep.coinvariantsFunctor k G)).ShortExact := by
  let T := S.map (groupHomology.functor k G 0)
  have he : T.Exact := groupHomology.mapShortComplex₂_exact h 0
  have hm : Mono T.f :=
    (groupHomology.mapShortComplex₁_exact h (i := 1) (j := 0) rfl).mono_g
      ((h₃ 0).eq_of_src _ 0)
  let e := S.mapNatIso groupHomologyZeroIso
  letI := h.epi_g
  apply ShortComplex.ShortExact.mk' (ShortComplex.exact_of_iso e he)
  · letI : Mono T.f := hm
    letI : IsIso e.inv.τ₁ := inferInstanceAs (IsIso (ShortComplex.π₁.mapIso e.symm).hom)
    have hh : Mono (e.inv.τ₁ ≫ T.f) := inferInstance
    rw [e.inv.comm₁₂] at hh
    exact mono_of_mono (S.map (Rep.coinvariantsFunctor k G)).f e.inv.τ₂
  · exact inferInstanceAs (Epi ((Rep.coinvariantsFunctor k G).map S.g))

private noncomputable def cyclesShortComplex (K : CochainComplex (Rep.{u} k G) ℤ) (n : ℤ) :
    ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1)) (by
    rw [← cancel_mono (K.iCycles (n + 1)), Category.assoc, K.toCycles_i,
      K.iCycles_d, zero_comp])

private lemma cyclesShortComplex_shortExact (K : CochainComplex (Rep.{u} k G) ℤ) (n : ℤ)
    (h : K.ExactAt (n + 1)) : (cyclesShortComplex K n).ShortExact := by
  let S := cyclesShortComplex K n
  have he : S.Exact := by
    apply S.exact_of_f_is_kernel
    exact isKernelOfComp (K.iCycles (n + 1)) (K.d n (n + 1))
      (K.cyclesIsKernel n (n + 1) (by simp)) S.zero (K.toCycles_i n (n + 1))
  refine ShortComplex.ShortExact.mk' he (inferInstanceAs (Mono (K.iCycles n))) ?_
  have h' : (K.sc (n + 1)).Exact := h
  have hprev : (ComplexShape.up ℤ).prev (n + 1) = n := by simp
  have hg := h'.epi_toCycles
  change Epi (K.toCycles ((ComplexShape.up ℤ).prev (n + 1)) (n + 1)) at hg
  rw [hprev] at hg
  exact hg

private lemma cycles_acyclic (K : CochainComplex (Rep.{u} k G) ℤ)
    (hK : K.Acyclic) (d : ℤ) [K.IsStrictlyLE d]
    (hX : ∀ n, CoinvariantAcyclic (K.X n)) (n : ℤ) :
    CoinvariantAcyclic (K.cycles n) := by
  let P := fun i : ℤ => CoinvariantAcyclic (K.cycles i)
  have step (i : ℤ) (hi : P (i + 1)) : P i :=
    CoinvariantAcyclic.of_shortExact (cyclesShortComplex_shortExact K i (hK (i + 1))) (hX i) hi
  have base (i : ℤ) (hi : d < i) : P i :=
    CoinvariantAcyclic.of_zero (IsZero.of_mono (K.iCycles i) (K.isZero_of_isStrictlyLE d i hi))
  by_cases hn : n ≤ d
  · exact Int.leInductionDown (m := d + 1) (motive := fun i _ => P i)
      (base (d + 1) (by omega)) (fun i _ h => step (i - 1) (by convert h using 1 <;> omega))
      n (by omega)
  · exact base n (by omega)

private lemma coinvariants_map_acyclic (K : CochainComplex (Rep.{u} k G) ℤ) (hK : K.Acyclic)
    (d : ℤ) [K.IsStrictlyLE d] (hX : ∀ n, CoinvariantAcyclic (K.X n)) :
    (((Rep.coinvariantsFunctor k G).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  intro n
  let F := Rep.coinvariantsFunctor k G
  let he (i : ℤ) := coinvariants_shortExact (cyclesShortComplex_shortExact K i (hK (i + 1)))
    (cycles_acyclic K hK d hX (i + 1))
  let L := (F.mapHomologicalComplex (.up ℤ)).obj K
  have e : n - 1 + 1 = n := by omega
  let S := (cyclesShortComplex K n).map F
  let T := L.sc' (n - 1) n (n + 1)
  let pre : T.X₁ ⟶ S.X₁ := F.map (K.toCycles (n - 1) n)
  let post : S.X₃ ⟶ T.X₃ := F.map (K.iCycles (n + 1))
  have hpre : Epi pre := by
    have h := (he (n - 1)).epi_g
    change Epi (F.map (K.toCycles (n - 1) (n - 1 + 1))) at h
    rw [e] at h
    exact h
  have hpost : Mono post := (he (n + 1)).mono_f
  have hf : pre ≫ S.f = T.f := by
    change F.map (K.toCycles (n - 1) n) ≫ F.map (K.iCycles n) = F.map (K.d (n - 1) n)
    rw [← F.map_comp, K.toCycles_i]
  have hg : S.g ≫ post = T.g := by
    change F.map (K.toCycles n (n + 1)) ≫ F.map (K.iCycles (n + 1)) = F.map (K.d n (n + 1))
    rw [← F.map_comp, K.toCycles_i]
  apply (L.exactAt_iff' (i := n - 1) (j := n) (k := n + 1) (by simp) (by simp)).2
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker T).2
  have hS := (he n).exact.moduleCat_range_eq_ker
  change LinearMap.range T.f.hom = LinearMap.ker T.g.hom
  rw [← hf, ← hg]
  change LinearMap.range (S.f.hom.comp pre.hom) = LinearMap.ker (post.hom.comp S.g.hom)
  rw [LinearMap.range_comp, LinearMap.ker_comp]
  change LinearMap.range S.f.hom = LinearMap.ker S.g.hom at hS
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective pre).mp hpre),
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective post).mp hpost),
    Submodule.map_top]
  exact hS


open CochainComplex DerivedCategory CategoryTheory.Pretriangulated

private lemma CoinvariantAcyclic.of_biprod {A B : Rep.{u} k G}
    (hA : CoinvariantAcyclic A) (hB : CoinvariantAcyclic B) :
    CoinvariantAcyclic (A ⊞ B) := by
  intro p
  exact (groupHomology.mapShortComplex₂_exact
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact p.succ).isZero_of_both_isZero
      (hA p) (hB p)

private lemma coinvariants_map_quasiIso {K L : CochainComplex (Rep.{u} k G) ℤ}
    (d : ℤ) [K.IsStrictlyLE d] [L.IsStrictlyLE d] (f : K ⟶ L) [QuasiIso f]
    (hK : ∀ n, CoinvariantAcyclic (K.X n)) (hL : ∀ n, CoinvariantAcyclic (L.X n)) :
    QuasiIso (((Rep.coinvariantsFunctor k G).mapHomologicalComplex (.up ℤ)).map f) := by
  letI := HasDerivedCategory.standard (Rep.{u} k G)
  letI := HasDerivedCategory.standard (ModuleCat.{u} k)
  let F := Rep.coinvariantsFunctor k G
  let f' := (F.mapHomologicalComplex (.up ℤ)).map f
  have hz : IsZero (Q.obj (mappingCone f)) :=
    (Q.mapTriangle.obj (mappingCone.triangle f)).isZero₃_of_isIso₁
      (mappingCone_triangle_distinguished f) (inferInstanceAs (IsIso (Q.map f)))
  have hacyc : (mappingCone f).Acyclic := fun n =>
    (exactAt_iff_isZero_homology _ _).2
      (((homologyFunctor _ n).map_isZero hz).of_iso ((homologyFunctorFactors _ n).app _).symm)
  haveI hb : (mappingCone f).IsStrictlyLE d := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    exact (mappingCone.isZero_X_iff f n).2
      ⟨K.isZero_of_isStrictlyLE d (n + 1) (by omega), L.isZero_of_isStrictlyLE d n hn⟩
  have hacyc' := coinvariants_map_acyclic (mappingCone f) hacyc d (fun n =>
    (CoinvariantAcyclic.of_biprod (hK (n + 1)) (hL n)).of_iso
      (homotopyCofiber.XIsoBiprod f n (n + 1) rfl))
  let C := (F.mapHomologicalComplex (.up ℤ)).obj (mappingCone f)
  let Z : CochainComplex (ModuleCat.{u} k) ℤ := HomologicalComplex.zero
  have hzZ : IsZero Z := HomologicalComplex.isZero_zero
  let z : Z ⟶ C := 0
  haveI hq : QuasiIso z :=
    (quasiIso_iff z).2 fun n =>
      (quasiIsoAt_iff_exactAt z n (acyclic_of_isZero _ hzZ n)).2 (hacyc' n)
  have hz' : IsZero (Q.obj C) :=
    (Q.map_isZero hzZ).of_iso (asIso (Q.map z)).symm
  have hm : IsZero (Q.obj (mappingCone f')) :=
    hz'.of_iso (Q.mapIso (mappingCone.mapHomologicalComplexIso f F)).symm
  exact (isIso_Q_map_iff_quasiIso (ModuleCat.{u} k) f').mp
    (((Q.mapTriangle.obj (mappingCone.triangle f')).isZero₃_iff_isIso₁
      (mappingCone_triangle_distinguished f')).mp hm)



end AcyclicComparison

section BarParameters

variable {k G : Type u} [CommRing k] [Group G]
section Bar


open HomologicalComplex

private noncomputable def quotientIdIso : quotientF (k := k) (MonoidHom.id G)
    (Function.surjective_id) ≅ 𝟭 (Rep k G) :=
  Adjunction.leftAdjointUniq (quotientAdjunction _ _) (Adjunction.id (C := Rep k G))

private lemma tensorFreeAcyclic (A : Rep.{u} k G) (α : Type u) (p : ℕ) :
    IsZero (groupHomology (A ⊗ Rep.free k G α) (p + 1)) :=
  (quotientAcyclic (MonoidHom.id G) Function.surjective_id A (Rep.free k G α) p).of_iso
    ((groupHomology.functor k G (p + 1)).mapIso ((quotientIdIso (k := k) (G := G)).symm.app _))

private lemma projectiveCoinvariantAcyclic (A : Rep.{u} k G) [Projective A] (p : ℕ) :
    IsZero (groupHomology A (p + 1)) :=
  (quotientAcyclic (MonoidHom.id G) Function.surjective_id (𝟙_ (Rep k G)) A p).of_iso
    ((groupHomology.functor k G (p + 1)).mapIso
      ((λ_ A).symm ≪≫ (quotientIdIso (k := k) (G := G)).symm.app _))

private noncomputable abbrev tensorBar (A : Rep.{u} k G) : ChainComplex (Rep.{u} k G) ℕ :=
  ((tensorLeft A).mapHomologicalComplex (.down ℕ)).obj (Rep.barComplex k G)

private noncomputable def tensorBarAug (A : Rep.{u} k G) :
    tensorBar A ⟶ (ChainComplex.single₀ _).obj A :=
  ((tensorLeft A).mapHomologicalComplex (.down ℕ)).map (Rep.barResolution k G).π ≫
    (singleMapHomologicalComplex (tensorLeft A) (.down ℕ) 0).hom.app _ ≫
    (ChainComplex.single₀ _).map ((ρ_ A).hom)

set_option maxHeartbeats 800000 in
private lemma tensorBarAug_quasiIso (A : Rep.{u} k G) : QuasiIso (tensorBarAug A) := by
  let U := forget₂ (Rep.{u} k G) (ModuleCat.{u} k)
  let T := tensorLeft A
  let V := tensorLeft (U.obj A)
  let c : ComplexShape ℕ := .down ℕ
  have e : T ⋙ U ≅ U ⋙ V := Iso.refl _
  let e' := Functor.mapHomologicalComplexCompIso (F := T) (G := U) e c ≪≫
    (Functor.mapHomologicalComplexCompIso (F := U) (G := V) (Iso.refl (U ⋙ V)) c).symm
  have h' : QuasiIso (((U.mapHomologicalComplex c) ⋙ (V.mapHomologicalComplex c)).map
      (Rep.standardComplex.εToSingle₀ k G)) := by
    have hh : QuasiIso ((V.mapHomologicalComplex c).map
        (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G).hom) :=
      (V.mapHomotopyEquiv (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G)).quasiIso_hom
    let f := (U.mapHomologicalComplex c).map (Rep.standardComplex.εToSingle₀ k G)
    let g := (singleMapHomologicalComplex U c 0).hom.app (Rep.trivial k G k)
    let W := V.mapHomologicalComplex c
    letI : IsIso g := inferInstance
    letI : IsIso (W.map g) := Functor.map_isIso W g
    letI : QuasiIso (W.map g) := quasiIso_of_isIso (W.map g)
    have eq : W.map f ≫ W.map g =
        W.map (Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv k G).hom :=
      (W.map_comp f g).symm.trans (congrArg W.map (Rep.standardComplex.εToSingle₀_comp_eq k G))
    have hcomp : QuasiIso (W.map f ≫ W.map g) := eq.symm ▸ hh
    exact quasiIso_of_comp_right (W.map f) (W.map g) (hφφ' := hcomp)
  have h'' : QuasiIso (((T.mapHomologicalComplex c) ⋙ (U.mapHomologicalComplex c)).map
      (Rep.standardComplex.εToSingle₀ k G)) := by
    let f := Rep.standardComplex.εToSingle₀ k G
    have h : QuasiIso (((T.mapHomologicalComplex c) ⋙ (U.mapHomologicalComplex c)).map f ≫
        e'.hom.app _) := by
      rw [e'.hom.naturality]
      infer_instance
    exact quasiIso_of_comp_right (hφφ' := h)
  have hT := (quasiIso_map_iff_of_preservesHomology
    ((T.mapHomologicalComplex c).map (Rep.standardComplex.εToSingle₀ k G)) U).mp h''
  dsimp only [tensorBarAug, Rep.barResolution]
  rw [Functor.map_comp]
  infer_instance

section Extend

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c')

private noncomputable def mapExtendXIso (j : ι') :
    ((F.mapHomologicalComplex c').obj (K.extend e)).X j ≅
      (((F.mapHomologicalComplex c).obj K).extend e).X j := by
  classical
  exact if h : ∃ i, e.f i = j then
    F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm
  else
    (F.map_isZero (K.isZero_extend_X e _ (fun i hi => h ⟨i, hi⟩))).iso
      (((F.mapHomologicalComplex c).obj K).isZero_extend_X e _ (fun i hi => h ⟨i, hi⟩))

private lemma mapExtendXIso_of_mem (j : ι') (h : ∃ i, e.f i = j) :
    mapExtendXIso F K e j = F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm := by
  classical
  unfold mapExtendXIso
  exact dif_pos h

set_option maxHeartbeats 800000 in
private noncomputable def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  classical
  refine HomologicalComplex.Hom.isoOfComponents (mapExtendXIso F K e) ?_
  intro i j _
  by_cases hi : ∃ x, e.f x = i
  · by_cases hj : ∃ y, e.f y = j
    · rw [mapExtendXIso_of_mem F K e i hi, mapExtendXIso_of_mem F K e j hj]
      simp only [Functor.mapHomologicalComplex_obj_d]
      rw [K.extend_d_eq e hi.choose_spec hj.choose_spec]
      rw [((F.mapHomologicalComplex c).obj K).extend_d_eq e hi.choose_spec hj.choose_spec]
      let a := K.extendXIso e hi.choose_spec
      let b := K.extendXIso e hj.choose_spec
      let a' := ((F.mapHomologicalComplex c).obj K).extendXIso e hi.choose_spec
      let b' := ((F.mapHomologicalComplex c).obj K).extendXIso e hj.choose_spec
      let d := K.d hi.choose hj.choose
      change (F.map a.hom ≫ a'.inv) ≫ a'.hom ≫ F.map d ≫ b'.inv =
        F.map (a.hom ≫ d ≫ b.inv) ≫ (F.map b.hom ≫ b'.inv)
      have h₁ : (F.map a.hom ≫ a'.inv) ≫ a'.hom ≫ F.map d ≫ b'.inv =
          F.map a.hom ≫ F.map d ≫ b'.inv :=
        (Category.assoc _ _ _).trans
          (congrArg (fun f => F.map a.hom ≫ f) (a'.inv_hom_id_assoc _))
      have h₂ : (a.hom ≫ d ≫ b.inv) ≫ b.hom = a.hom ≫ d :=
        (Category.assoc _ _ _).trans (congrArg (fun f => a.hom ≫ f)
          ((Category.assoc _ _ _).trans ((congrArg (fun f => d ≫ f) b.inv_hom_id).trans
            (Category.comp_id d))))
      calc
        _ = F.map a.hom ≫ F.map d ≫ b'.inv := h₁
        _ = (F.map a.hom ≫ F.map d) ≫ b'.inv := (Category.assoc _ _ _).symm
        _ = F.map (a.hom ≫ d) ≫ b'.inv :=
          congrArg (fun f => f ≫ b'.inv) (F.map_comp a.hom d).symm
        _ = F.map ((a.hom ≫ d ≫ b.inv) ≫ b.hom) ≫ b'.inv :=
          congrArg (fun f => F.map f ≫ b'.inv) h₂.symm
        _ = (F.map (a.hom ≫ d ≫ b.inv) ≫ F.map b.hom) ≫ b'.inv :=
          congrArg (fun f => f ≫ b'.inv) (F.map_comp _ _)
        _ = _ := Category.assoc _ _ _
    · exact (((F.mapHomologicalComplex c).obj K).isZero_extend_X e _
        (fun y hy => hj ⟨y, hy⟩)).eq_of_tgt _ _
  · exact (F.map_isZero (K.isZero_extend_X e _
      (fun x hx => hi ⟨x, hx⟩))).eq_of_src _ _

end Extend

private noncomputable abbrev tensorBarAt (A : Rep.{u} k G) (n : ℤ) : CochainComplex (Rep.{u} k G) ℤ :=
  (tensorBar A).extend (ComplexShape.embeddingUpIntLE n)

private noncomputable def tensorBarAtAug (A : Rep.{u} k G) (n : ℤ) :
    tensorBarAt A n ⟶ (CochainComplex.singleFunctor (Rep.{u} k G) n).obj A :=
  extendMap (tensorBarAug A) (ComplexShape.embeddingUpIntLE n) ≫
    (extendSingleIso (ComplexShape.embeddingUpIntLE n) A 0 n (by simp)).hom

private lemma tensorBarAtAug_quasiIso (A : Rep.{u} k G) (n : ℤ) :
    QuasiIso (tensorBarAtAug A n) := by
  let e := ComplexShape.embeddingUpIntLE n
  let f := extendMap (tensorBarAug A) e
  let g := (extendSingleIso e A 0 n (by simp [e])).hom
  haveI : QuasiIso f := (quasiIso_extendMap_iff (tensorBarAug A) e).2 (tensorBarAug_quasiIso A)
  haveI : IsIso g := inferInstance
  exact quasiIso_comp f g

private instance tensorBarAt_bound (A : Rep.{u} k G) (n : ℤ) :
    (tensorBarAt A n).IsStrictlyLE n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro j hj
  exact (tensorBar A).isZero_extend_X (ComplexShape.embeddingUpIntLE n) j
    ((ComplexShape.notMem_range_embeddingUpIntLE_iff n j).2 hj)

private lemma tensorBarAt_acyclic (A : Rep.{u} k G) (n j : ℤ) (p : ℕ) :
    IsZero (groupHomology ((tensorBarAt A n).X j) (p + 1)) := by
  let e := ComplexShape.embeddingUpIntLE n
  let F := groupHomology.functor k G (p + 1)
  by_cases h : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := h
    exact (tensorFreeAcyclic A (Fin i → G) p).of_iso
      (F.mapIso ((tensorBar A).extendXIso e hi))
  · exact F.map_isZero ((tensorBar A).isZero_extend_X e _ (fun i hi => h ⟨i, hi⟩))

set_option maxHeartbeats 800000 in
private noncomputable def tensorBarAtHomologyIso (A : Rep.{u} k G) (n : ℤ) (p : ℕ) :
    (((Rep.coinvariantsFunctor k G).mapHomologicalComplex (.up ℤ)).obj (tensorBarAt A n)).homology
      (n - (p : ℤ)) ≅ groupHomology A p := by
  classical
  let F := Rep.coinvariantsFunctor k G
  let e := ComplexShape.embeddingUpIntLE n
  exact homologyMapIso (mapExtendIso F (tensorBar A) e) _ ≪≫
    ((F.mapHomologicalComplex (.down ℕ)).obj (tensorBar A)).extendHomologyIso e (j := p) rfl ≪≫
    (homologyMapIso (groupHomology.inhomogeneousChainsIso A) p).symm

end Bar

end BarParameters

section ProjectiveReplacement

open HomologicalComplex Opposite

variable {C : Type*} [Category C] [Abelian C]

private lemma reverseDegrees_quasiIsoAt {K L : ChainComplex C ℤ} (f : K ⟶ L) (i : ℤ) :
    QuasiIsoAt ((ChainComplex.cochainComplexEquivalence C).functor.map f) i ↔
      QuasiIsoAt f (-i) := by
  let reindex := ChainComplex.cochainComplexEquivalence C
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-(i - 1)) (-i) (-(i + 1)) (by simp; omega) (by simp; omega)]
  let edge (V : ChainComplex C ℤ) :=
    HomologicalComplex.restriction.sc'Iso V ComplexShape.embeddingUpIntDownInt
      (i - 1) i (i + 1) rfl rfl rfl (by simp; omega) (by simp; omega)
  apply ShortComplex.quasiIso_iff_of_arrow_mk_iso
  refine Arrow.isoMk (edge K) (edge L) ?_
  ext <;>
    change 𝟙 _ ≫ f.f _ = f.f _ ≫ 𝟙 _ <;>
    rw [Category.id_comp, Category.comp_id]

private lemma opCochain_quasiIso {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((CochainComplex.opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  simp only [quasiIso_iff]
  constructor
  · intro hf i
    have hh := hf (-i)
    change QuasiIsoAt ((ChainComplex.cochainComplexEquivalence Cᵒᵖ).functor.map
      ((opFunctor C (.up ℤ)).map f.op)) (-i) at hh
    have h := (reverseDegrees_quasiIsoAt ((opFunctor C (.up ℤ)).map f.op) (-i)).mp hh
    rw [neg_neg] at h
    apply (quasiIsoAt_opFunctor_map_iff f i).mp
    with_unfolding_all exact h
  · intro hf i
    change QuasiIsoAt ((ChainComplex.cochainComplexEquivalence Cᵒᵖ).functor.map
      ((opFunctor C (.up ℤ)).map f.op)) i
    exact (reverseDegrees_quasiIsoAt ((opFunctor C (.up ℤ)).map f.op) i).mpr
      ((quasiIsoAt_opFunctor_map_iff f (-i)).mpr (hf (-i)))

private lemma exists_projective_quasiIso [EnoughProjectives C] (K : CochainComplex C ℤ)
    (d : ℤ) [K.IsStrictlyLE d] :
    ∃ (L : CochainComplex C ℤ) (f : L ⟶ K) (_ : QuasiIso f)
      (_ : ∀ n : ℤ, Projective (L.X n)), L.IsStrictlyLE d := by
  let equiv := CochainComplex.opEquivalence C
  let K' := equiv.functor.obj (op K)
  have hK' : K'.IsStrictlyGE (-d) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (K.isZero_of_isStrictlyLE d (-i) (by omega)).op
  obtain ⟨J, f, hf, hJ, hJbound⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K' (-d)
  let L := (equiv.inverse.obj J).unop
  let map := equiv.functor.preimage (f ≫ (equiv.counitIso.app J).inv)
  refine ⟨L, map.unop, ?_, ?_, ?_⟩
  · apply (opCochain_quasiIso map.unop).mp
    change QuasiIso (equiv.functor.map map)
    rw [Functor.map_preimage]
    infer_instance
  · intro n
    apply Injective.projective_iff_injective_op.mpr
    have hinj : Injective (J.X (-n)) := hJ (-n)
    let e := (HomologicalComplex.eval Cᵒᵖ (.up ℤ) (-n)).mapIso (equiv.counitIso.app J)
    have h := Injective.of_iso e.symm hinj
    change Injective (op (L.X (-(-n)))) at h
    simpa only [neg_neg] using h
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    let e := (HomologicalComplex.eval Cᵒᵖ (.up ℤ) (-i)).mapIso (equiv.counitIso.app J)
    have hz := (J.isZero_of_isStrictlyGE (-d) (-i) (by omega)).of_iso e
    change IsZero (op (L.X (-(-i)))) at hz
    have hz' : IsZero (op (L.X i)) := by simpa only [neg_neg] using hz
    exact hz'.unop

private noncomputable def reverseDegrees_homologyIso (K : ChainComplex C ℤ) (i : ℤ) :
    ((ChainComplex.cochainComplexEquivalence C).functor.obj K).homology i ≅ K.homology (-i) :=
  K.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt
    (i - 1) i (i + 1) (by simp) (by simp)
    rfl rfl rfl (by simp; omega) (by simp; omega)

variable [HasDerivedCategory C]

private lemma exists_projective_Qh_obj_iso [EnoughProjectives C] (X : DerivedCategory C)
    (d : ℤ) [X.IsLE d] :
    ∃ (L : CochainComplex C ℤ) (_ : ∀ n : ℤ, Projective (L.X n)) (_ : L.IsStrictlyLE d),
      Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj L) ≅ X) := by
  obtain ⟨K, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isLE d
  obtain ⟨L, f, _, hp, hb⟩ := exists_projective_quasiIso K d
  exact ⟨L, hp, hb, ⟨(DerivedCategory.quotientCompQhIso C).app L ≪≫
    asIso (DerivedCategory.Q.map f) ≪≫ e.symm⟩⟩

open CategoryTheory.Triangulated

private abbrev boundedAbove (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] :
    ObjectProperty (DerivedCategory C) :=
  (DerivedCategory.TStructure.t (C := C)).minus

private abbrev KProjectiveAbove (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] :
    ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  ((boundedAbove C).inverseImage DerivedCategory.Qh) ⊓
    (HomotopyCategory.subcategoryAcyclic C).leftOrthogonal

private noncomputable def projectiveToDerived :
    (KProjectiveAbove C).FullSubcategory ⥤ (boundedAbove C).FullSubcategory :=
  (boundedAbove C).lift ((KProjectiveAbove C).ι ⋙ DerivedCategory.Qh) (fun K => K.property.1)

private noncomputable instance : (projectiveToDerived (C := C)).CommShift ℤ := by
  exact Functor.CommShift.ofComp
    ((boundedAbove C).liftCompιIso ((KProjectiveAbove C).ι ⋙ DerivedCategory.Qh)
      (fun K => K.property.1)) ℤ

private instance : (projectiveToDerived (C := C)).IsTriangulated := by
  let e : (projectiveToDerived (C := C)) ⋙ (boundedAbove C).ι ≅
      (KProjectiveAbove C).ι ⋙ DerivedCategory.Qh :=
    (boundedAbove C).liftCompιIso _ _
  letI : NatTrans.CommShift e.hom ℤ := by
    apply Functor.CommShift.ofComp_compatibility
  exact (Functor.isTriangulated_iff_comp_right e).mpr inferInstance

private lemma projectiveToDerived_bijective (K L : (KProjectiveAbove C).FullSubcategory) :
    Function.Bijective (projectiveToDerived.map : (K ⟶ L) → _) := by
  obtain ⟨K', hK⟩ := HomotopyCategory.quotient_obj_surjective K.obj
  have horth := K.property.2
  rw [← hK] at horth
  letI : CochainComplex.IsKProjective K' := (CochainComplex.isKProjective_iff_leftOrthogonal K').mpr horth
  have h := CochainComplex.IsKProjective.Qh_map_bijective K' L.obj
  revert h
  rw [hK]
  intro h
  rw [← Function.Bijective.of_comp_iff _
    ((KProjectiveAbove C).fullyFaithfulι.map_bijective K L)] at h
  rwa [← Function.Bijective.of_comp_iff' ((boundedAbove C).fullyFaithfulι.map_bijective _ _)]

private instance : (projectiveToDerived (C := C)).Full where
  map_surjective := projectiveToDerived_bijective _ _ |>.surjective

private instance : (projectiveToDerived (C := C)).Faithful where
  map_injective h := (projectiveToDerived_bijective _ _).injective h

private instance [EnoughProjectives C] : (projectiveToDerived (C := C)).EssSurj where
  mem_essImage := by
    rintro ⟨X, d, hd⟩
    obtain ⟨K, hp, hb, ⟨e⟩⟩ := exists_projective_Qh_obj_iso X d
    letI : CochainComplex.IsKProjective K := CochainComplex.isKProjective_of_projective K d
    let K' : (KProjectiveAbove C).FullSubcategory :=
      ⟨(HomotopyCategory.quotient C (.up ℤ)).obj K, ⟨⟨d,
        (DerivedCategory.TStructure.t (C := C)).isLE_of_iso e.symm d⟩, CochainComplex.IsKProjective.leftOrthogonal K⟩⟩
    exact ⟨K', ⟨(boundedAbove C).fullyFaithfulι.preimageIso e⟩⟩

private instance [EnoughProjectives C] : (projectiveToDerived (C := C)).IsEquivalence where

private noncomputable abbrev boundedProjectiveEquivalence [EnoughProjectives C] :
    (KProjectiveAbove C).FullSubcategory ≌ (boundedAbove C).FullSubcategory :=
  (projectiveToDerived (C := C)).asEquivalence

private noncomputable instance [EnoughProjectives C] :
    (boundedProjectiveEquivalence (C := C)).functor.CommShift ℤ :=
  inferInstanceAs ((projectiveToDerived (C := C)).CommShift ℤ)

private noncomputable instance [EnoughProjectives C] :
    (boundedProjectiveEquivalence (C := C)).inverse.CommShift ℤ :=
  (boundedProjectiveEquivalence (C := C)).commShiftInverse ℤ

private instance [EnoughProjectives C] :
    (boundedProjectiveEquivalence (C := C)).CommShift ℤ :=
  (boundedProjectiveEquivalence (C := C)).commShift_of_functor ℤ

private instance [EnoughProjectives C] :
    (boundedProjectiveEquivalence (C := C)).IsTriangulated :=
  .mk' _ (inferInstanceAs (projectiveToDerived (C := C)).IsTriangulated)

variable {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]

private noncomputable def leftDerivedMinus [EnoughProjectives C] (F : C ⥤ D) [F.Additive] :
    (boundedAbove C).FullSubcategory ⥤ DerivedCategory D :=
  (boundedProjectiveEquivalence (C := C)).inverse ⋙ (KProjectiveAbove C).ι ⋙
    F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

private noncomputable instance [EnoughProjectives C] (F : C ⥤ D) [F.Additive] :
    (leftDerivedMinus F).CommShift ℤ := by
  dsimp only [leftDerivedMinus]
  infer_instance

private instance [EnoughProjectives C] (F : C ⥤ D) [F.Additive] :
    (leftDerivedMinus F).IsTriangulated := by
  dsimp only [leftDerivedMinus]
  infer_instance

private noncomputable def leftDerivedMinusObjIsoQh [EnoughProjectives C]
    (F : C ⥤ D) [F.Additive] (X : (boundedAbove C).FullSubcategory)
    (K : CochainComplex C ℤ) [K.IsKProjective]
    (e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≅ X.obj) :
    (leftDerivedMinus F).obj X ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  let K' : (KProjectiveAbove C).FullSubcategory :=
    ⟨(HomotopyCategory.quotient C (.up ℤ)).obj K,
      ⟨(boundedAbove C).prop_of_iso e.symm X.property, CochainComplex.IsKProjective.leftOrthogonal K⟩⟩
  let Eq := boundedProjectiveEquivalence (C := C)
  let h : Eq.functor.obj K' ≅ X := (boundedAbove C).fullyFaithfulι.preimageIso e
  let H := (KProjectiveAbove C).ι ⋙ F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  exact H.mapIso ((Eq.inverse.mapIso h).symm ≪≫ (Eq.unitIso.app K').symm) ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app K) ≪≫
    (DerivedCategory.quotientCompQhIso D).app _

private lemma leftDerivedMinusObj_isLE [EnoughProjectives C] (F : C ⥤ D) [F.Additive]
    (X : (boundedAbove C).FullSubcategory) (d : ℤ) [X.obj.IsLE d] :
    ((leftDerivedMinus F).obj X).IsLE d := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := exists_projective_Qh_obj_iso X.obj d
  letI := CochainComplex.isKProjective_of_projective K d
  letI : CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (.up ℤ)).obj K) d := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact F.map_isZero (K.isZero_of_isStrictlyLE d i hi)
  exact (DerivedCategory.TStructure.t (C := D)).isLE_of_iso
    (leftDerivedMinusObjIsoQh F X K e).symm d

end ProjectiveReplacement

section HomologicalSpectral

variable {C A ι : Type*} [Category C] [Category A] [Category ι]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Abelian A]

noncomputable def homologicalSpectralObject (T : Triangulated.SpectralObject C ι)
    (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ] : Abelian.SpectralObject A ι where
  H n := T.ω₁ ⋙ F.shift n
  δ' n₀ n₁ h :=
    { app D := F.homologySequenceδ (T.ω₂.obj D) n₀ n₁ h
      naturality _ _ f :=
        F.homologySequenceδ_naturality _ _ (T.ω₂.map f) n₀ n₁ h }
  exact₁' n₀ n₁ h D :=
    (F.homologySequence_exact₁ _ (T.ω₂_obj_distinguished D) n₀ n₁ h).exact_toComposableArrows
  exact₂' n D :=
    (F.homologySequence_exact₂ _ (T.ω₂_obj_distinguished D) n).exact_toComposableArrows
  exact₃' n₀ n₁ h D :=
    (F.homologySequence_exact₃ _ (T.ω₂_obj_distinguished D) n₀ n₁ h).exact_toComposableArrows

end HomologicalSpectral

section Spectral

def pageData : SpectralObject.SpectralSequenceDataCore EInt pageShape 2 where
  deg pq := -(pq.1 : ℤ) - pq.2
  i₀ r pq _ := ↑(-pq.2 - r + 2)
  i₁ pq := ↑(-pq.2)
  i₂ pq := ↑(-pq.2 + 1)
  i₃ r pq _ := ↑(-pq.2 + r - 1)
  le₀₁ r pq hr := by simp; omega
  le₁₂ pq := by simp
  le₂₃ r pq hr := by simp; omega
  hc r pq pq' hpq hr := by
    change (pq.1 : ℤ) - r = pq'.1 ∧ pq.2 + r - 1 = pq'.2 at hpq
    omega
  hc₀₂ r pq pq' hpq hr := by
    change (pq.1 : ℤ) - r = pq'.1 ∧ pq.2 + r - 1 = pq'.2 at hpq
    congr 1
    omega
  hc₁₃ r pq pq' hpq hr := by
    change (pq.1 : ℤ) - r = pq'.1 ∧ pq.2 + r - 1 = pq'.2 at hpq
    congr 1
    omega
  antitone_i₀ r r' pq hr hrr' := by simp; omega
  monotone_i₃ r r' pq hr hrr' := by simp; omega
  i₀_prev r r' pq pq' hpq hrr' hr := by
    change (pq.1 : ℤ) - r = pq'.1 ∧ pq.2 + r - 1 = pq'.2 at hpq
    congr 1
    omega
  i₃_next r r' pq pq' hpq hrr' hr := by
    change (pq.1 : ℤ) - r = pq'.1 ∧ pq.2 + r - 1 = pq'.2 at hpq
    congr 1
    omega

instance : pageData.HasFirstPageComputation where
  hi₀₁ pq := by change (↑(-pq.2 - 2 + 2) : EInt) = ↑(-pq.2); congr 1; omega
  hi₂₃ pq := by change (↑(-pq.2 + 1) : EInt) = ↑(-pq.2 + 2 - 1); congr 1; omega

variable {C : Type*} [Category C] [Abelian C] (S : SpectralObject C EInt)

def HasUpperBound : Prop :=
  ∀ (i j : EInt) (h : i ≤ j) (n : ℤ), j ≤ (n : EInt) →
    IsZero ((S.H n).obj (mk₁ (homOfLE h)))

def HasRowBound (b : ℤ) : Prop :=
  ∀ (i j : EInt) (h : i ≤ j) (n : ℤ), (↑(-b) : EInt) < i →
    IsZero ((S.H n).obj (mk₁ (homOfLE h)))

lemma pageExists (hS : HasUpperBound S) : S.HasSpectralSequence pageData where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    apply hS
    change (↑(-pq.2 - r + 2) : EInt) ≤ ↑n
    simp only [WithBotTop.coe_le_coe]
    change n = -(pq.1 : ℤ) - pq.2 + 1 at hn
    have h : (pq.1 : ℤ) < r := by
      by_contra! hh
      apply hpq (((pq.1 : ℤ) - r).toNat, pq.2 + r - 1)
      change (pq.1 : ℤ) - r = (((pq.1 : ℤ) - r).toNat : ℤ) ∧
        pq.2 + r - 1 = pq.2 + r - 1
      exact ⟨(Int.toNat_of_nonneg (by omega)).symm, rfl⟩
    omega
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    exfalso
    apply hpq (pq.1 + r.toNat, pq.2 - r + 1)
    change ((pq.1 + r.toNat : ℕ) : ℤ) - r = pq.1 ∧ (pq.2 - r + 1) + r - 1 = pq.2
    omega

lemma belowRows (hS : HasUpperBound S) (b : ℤ) (hb : HasRowBound S b)
    (r : ℤ) (hr : 2 ≤ r) (p : ℕ) (q : ℤ) (hq : q < b) :
    letI := pageExists S hS
    IsZero (((S.spectralSequence pageData).page r hr).X (p, q)) := by
  letI := pageExists S hS
  apply S.isZero_spectralSequence_page_X_of_isZero_H' pageData r hr (p, q)
  apply hb
  change (↑(-b) : EInt) < ↑(-q)
  simp only [WithBotTop.coe_lt_coe]
  omega

private noncomputable abbrev interval (n : ℤ) {i j : EInt} (h : i ≤ j) : C :=
  (S.H n).obj (mk₁ (homOfLE h))

private noncomputable def intervalMap (n : ℤ) {i j a b : EInt} (hij : i ≤ j) (hab : a ≤ b)
    (hia : i ≤ a) (hjb : j ≤ b) : interval S n hij ⟶ interval S n hab :=
  (S.H n).map (homMk₁ (homOfLE hia) (homOfLE hjb))

private lemma intervalMap_comp (n : ℤ) {i j a b c d : EInt} (hij : i ≤ j) (hab : a ≤ b)
    (hcd : c ≤ d) (hia : i ≤ a) (hjb : j ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    intervalMap S n hij hab hia hjb ≫ intervalMap S n hab hcd hac hbd =
      intervalMap S n hij hcd (hia.trans hac) (hjb.trans hbd) := by
  rw [intervalMap, intervalMap, ← Functor.map_comp]
  congr 1

section Graded

variable {k : Type u} [CommRing k] (X : SpectralObject (ModuleCat.{u} k) EInt)
  (n : ℤ) {A : ModuleCat.{u} k} (e : interval X n (bot_le : ⊥ ≤ (⊤ : EInt)) ≅ A)

private noncomputable def intoAbutment (i : EInt) : interval X n (bot_le : ⊥ ≤ i) ⟶ A :=
  intervalMap X n bot_le bot_le le_rfl le_top ≫ e.hom

private noncomputable def fromAbutment (i : EInt) : A ⟶ interval X n (le_top : i ≤ ⊤) :=
  e.inv ≫ intervalMap X n bot_le le_top bot_le le_rfl

private lemma into_fromAbutment (i j : EInt) :
    intoAbutment X n e i ≫ fromAbutment X n e j =
      intervalMap X n (bot_le : ⊥ ≤ i) (le_top : j ≤ ⊤) bot_le le_top := by
  dsimp only [intoAbutment, fromAbutment]
  rw [Category.assoc, Iso.hom_inv_id_assoc, intervalMap_comp]

private noncomputable def abutmentRange (i : EInt) : Submodule k A :=
  LinearMap.range (intoAbutment X n e i).hom

private lemma abutmentRange_mono : Monotone (abutmentRange X n e) := by
  intro i j hij y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨intervalMap X n bot_le bot_le le_rfl hij x, ?_⟩
  have h : intervalMap X n bot_le bot_le le_rfl hij ≫ intoAbutment X n e j =
      intoAbutment X n e i := by
    dsimp only [intoAbutment]
    rw [← Category.assoc, intervalMap_comp]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

private lemma abutmentRange_eq_ker (i : EInt) :
    abutmentRange X n e i = LinearMap.ker (fromAbutment X n e i).hom := by
  have ex := X.exact₂ (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE (le_top : i ≤ ⊤))
    (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt))) (Subsingleton.elim _ _) n
  let T := X.sc₂ (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE (le_top : i ≤ ⊤))
    (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt))) (Subsingleton.elim _ _) n
  let U := ShortComplex.mk (intoAbutment X n e i) (fromAbutment X n e i) (by
    dsimp only [intoAbutment, fromAbutment]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact T.zero)
  have eq : T ≅ U := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (by change 𝟙 _ ≫ (intervalMap X n _ _ _ _ ≫ e.hom) = T.f ≫ e.hom
        rw [Category.id_comp]
        rfl)
    (by change e.hom ≫ (e.inv ≫ intervalMap X n _ _ _ _) = T.g ≫ 𝟙 _
        rw [Iso.hom_inv_id_assoc, Category.comp_id]
        rfl)
  exact (ShortComplex.exact_of_iso eq ex).moduleCat_range_eq_ker

private noncomputable def intervalGradedIso {i j : EInt} (hij : i ≤ j) :
    X.E (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE hij) (homOfLE (le_top : j ≤ ⊤))
        (n - 1) n (n + 1) ≅
      ModuleCat.of k ((abutmentRange X n e j) ⧸
        (abutmentRange X n e i).comap (abutmentRange X n e j).subtype) := by
  let f := homOfLE (bot_le : ⊥ ≤ i)
  let g := homOfLE hij
  let h := homOfLE (le_top : j ≤ ⊤)
  let fg := homOfLE (bot_le : ⊥ ≤ j)
  let tail := homOfLE (le_top : i ≤ ⊤)
  have hfg : f ≫ g = fg := Subsingleton.elim _ _
  have htail : g ≫ h = tail := Subsingleton.elim _ _
  let rep := X.toCycles f g fg hfg n ≫ X.πE f g h (n - 1) n (n + 1)
  let incl := X.ιE f g h (n - 1) n (n + 1) ≫ X.fromOpcycles g h tail htail n
  have rep_epi : Epi rep := by dsimp only [rep]; infer_instance
  have incl_mono : Mono incl := by dsimp only [incl]; infer_instance
  have hcomp : rep ≫ incl = intoAbutment X n e j ≫ fromAbutment X n e i := by
    rw [into_fromAbutment]
    dsimp only [rep, incl]
    rw [Category.assoc, X.πE_ιE_assoc f g h (n - 1) n (n + 1) (by omega) rfl,
      X.p_fromOpcycles, X.toCycles_i_assoc, ← Functor.map_comp]
    congr 1
  let l := (fromAbutment X n e i).hom.domRestrict (abutmentRange X n e j)
  have hker : LinearMap.ker l =
      (abutmentRange X n e i).comap (abutmentRange X n e j).subtype := by
    exact congrArg (Submodule.comap (abutmentRange X n e j).subtype)
      (abutmentRange_eq_ker X n e i).symm
  have hrange : LinearMap.range incl.hom = LinearMap.range l := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective rep).mp rep_epi z
      exact ⟨⟨intoAbutment X n e j y, ⟨y, rfl⟩⟩,
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) y).symm⟩
    · rintro ⟨⟨x, ⟨y, rfl⟩⟩, rfl⟩
      exact ⟨rep y, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) y⟩
  exact ((LinearEquiv.ofInjective incl.hom ((ModuleCat.mono_iff_injective incl).mp incl_mono)).trans
    ((LinearEquiv.ofEq _ _ hrange).trans
      (l.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)))).toModuleIso

end Graded

private noncomputable def stableIntervalIso (hS : HasUpperBound S) (b : ℤ) (hb : HasRowBound S b)
    (p : ℕ) (q : ℤ) :
    letI := pageExists S hS
    let r := stablePage b p q
    let n := -(p : ℤ) - q
    ((S.spectralSequence pageData).page r (le_max_left _ _)).X (p, q) ≅
      S.E (homOfLE (bot_le : ⊥ ≤ (↑(-q) : EInt)))
        (homOfLE (pageData.le₁₂ (p, q)))
        (homOfLE (le_top : (↑(-q + 1) : EInt) ≤ ⊤)) (n - 1) n (n + 1) := by
  letI := pageExists S hS
  let r := stablePage b p q
  let n := -(p : ℤ) - q
  have hr : 2 ≤ r := le_max_left _ _
  have hp : (p : ℤ) + 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hq : q - b + 2 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  let a := pageData.i₀ r (p, q) hr
  let c := pageData.i₁ (p, q)
  let d := pageData.i₂ (p, q)
  let z := pageData.i₃ r (p, q) hr
  have ha : IsZero (interval S (n + 1) (bot_le : ⊥ ≤ a)) := hS _ _ _ _ (by
    change (↑(-q - r + 2) : EInt) ≤ ↑(n + 1)
    simp only [WithBotTop.coe_le_coe]
    dsimp [n]
    omega)
  have hz : IsZero (interval S (n - 1) (le_top : z ≤ ⊤)) := hb _ _ _ _ (by
    change (↑(-b) : EInt) < ↑(-q + r - 1)
    simp only [WithBotTop.coe_lt_coe]
    omega)
  let h₁ := pageData.le₀₁ r (p, q) hr
  let h₂ := pageData.le₁₂ (p, q)
  let h₃ := pageData.le₂₃ r (p, q) hr
  exact (S.spectralSequencePageXIso pageData r hr (p, q) a c d z
      rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) rfl) ≪≫
    (S.isoMapFourδ₁Toδ₀' ⊥ a c d z bot_le h₁ h₂ h₃ (n - 1) n (n + 1) ha
      (by omega) rfl).symm ≪≫
    S.isoMapFourδ₄Toδ₃' ⊥ c d z ⊤ bot_le h₂ h₃ le_top (n - 1) n (n + 1) hz
      (by omega) rfl

private lemma spectralObjectConverges
    (X : SpectralObject (ModuleCat.{u} Integers.{u}) EInt)
    (hX : HasUpperBound X) (b : ℤ) (hb : HasRowBound X b)
    (H : ℤ → ModuleCat.{u} Integers.{u})
    (e : ∀ n : ℤ, interval X (-n) (bot_le : ⊥ ≤ (⊤ : EInt)) ≅ H n) :
    letI := pageExists X hX
    ConvergesTo (X.spectralSequence pageData) b H := by
  letI := pageExists X hX
  let F (n : ℤ) (i : ℕ) := abutmentRange X (-n) (e n) (↑(-n + (i : ℤ)) : EInt)
  refine ⟨belowRows X hX b hb, F, ?_, ?_, ?_, ?_⟩
  · intro n i j hij
    apply abutmentRange_mono
    simp only [WithBotTop.coe_le_coe, add_le_add_iff_left]
    exact_mod_cast hij
  · intro n
    have hz := hX ⊥ (↑(-n + (0 : ℕ)) : EInt) bot_le (-n) (by simp)
    change LinearMap.range (intoAbutment X (-n) (e n) _).hom = ⊥
    rw [hz.eq_of_src (intoAbutment X (-n) (e n) _) 0]
    simp
  · intro n i hi
    change abutmentRange X (-n) (e n) (↑(-n + (i : ℤ)) : EInt) = ⊤
    rw [abutmentRange_eq_ker]
    have hz := hb (↑(-n + (i : ℤ)) : EInt) ⊤ le_top (-n) (by
      simp only [WithBotTop.coe_lt_coe]
      omega)
    rw [hz.eq_of_tgt (fromAbutment X (-n) (e n) _) 0]
    simp
  · intro p q
    let n := (p : ℤ) + q
    have hi : (-n + (p : ℤ)) = -q := by dsimp [n]; omega
    have hj : (-n + ((p + 1 : ℕ) : ℤ)) = -q + 1 := by dsimp [n]; omega
    have hdeg : -(p : ℤ) - q = -n := by dsimp [n]; omega
    have h := stableIntervalIso X hX b hb p q
    simp only [hdeg] at h
    have compIso (i j : ℤ) (hi' : i = -q) (hj' : j = -q + 1) :
        ((X.spectralSequence pageData).page (stablePage b p q) (le_max_left _ _)).X (p, q) ≅
          ModuleCat.of Integers ((abutmentRange X (-n) (e n) (↑j : EInt)) ⧸
            (abutmentRange X (-n) (e n) (↑i : EInt)).comap
              (abutmentRange X (-n) (e n) (↑j : EInt)).subtype) := by
      subst i j
      exact h ≪≫ intervalGradedIso X (-n) (e n) (pageData.le₁₂ (p, q))
    exact ⟨compIso _ _ hi hj⟩

private theorem buildFromSpectralObject
    (X : SpectralObject (ModuleCat.{u} Integers.{u}) EInt) (hX : HasUpperBound X)
    (b : ℤ) (hb : HasRowBound X b) (H : ℤ → ModuleCat.{u} Integers.{u})
    (EH : ℕ → ℤ → ModuleCat.{u} Integers.{u})
    (hp : ∀ p q, Nonempty (interval X (pageData.deg (p, q)) (pageData.le₁₂ (p, q)) ≅ EH p q))
    (e : ∀ n : ℤ, interval X (-n) (bot_le : ⊥ ≤ (⊤ : EInt)) ≅ H n) :
    ∃ E : HomologicalSpectralSequence.{u},
      (∀ (p : ℕ) (q : ℤ), Nonempty ((E.page 2 (le_refl 2)).X (p, q) ≅ EH p q)) ∧
      ConvergesTo E b H := by
  letI := pageExists X hX
  refine ⟨X.spectralSequence pageData, ?_, spectralObjectConverges X hX b hb H e⟩
  intro p q
  obtain ⟨ep⟩ := hp p q
  exact ⟨X.spectralSequenceFirstPageXIso pageData (p, q) _ _ rfl rfl _ rfl ≪≫ ep⟩

end Spectral


section Truncations

open CategoryTheory.Triangulated

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

private noncomputable abbrev t := DerivedCategory.TStructure.t (C := C)

private noncomputable def truncationInterval (X : DerivedCategory C) (a b : EInt) :
    DerivedCategory C :=
  ((t.eTruncGE.obj a).obj ((t.eTruncLT.obj b).obj X))

private lemma truncationInterval_isLE_of_bound (X : DerivedCategory C) (a b : EInt)
    (n : ℤ) [X.IsLE n] : (truncationInterval X a b).IsLE n := by
  have h' : ((t.eTruncLT.obj b).obj X).IsLE n := inferInstance
  induction a using WithBotTop.rec with
  | bot => exact h'
  | top => exact t.isLE_of_isZero (Functor.zero_obj _) _
  | coe a =>
    change ((t.truncGE a).obj ((t.eTruncLT.obj b).obj X)).IsLE n
    infer_instance

private lemma truncationInterval_isLE_of_end (X : DerivedCategory C) (a b : EInt)
    (n : ℤ) (h : b ≤ (↑(n + 1) : EInt)) : (truncationInterval X a b).IsLE n := by
  letI : t.IsLE ((t.eTruncGE.obj a ⋙ t.eTruncLT.obj b).obj X) n :=
    t.isLE_eTruncLT_obj_obj n b h _
  exact t.isLE_of_iso ((t.eTruncLTGEIsoGELT a b).app X) n

private lemma truncationInterval_isZero_of_start (X : DerivedCategory C) (a b : EInt)
    (n : ℤ) [X.IsLE n] (h : (↑n : EInt) < a) : IsZero (truncationInterval X a b) :=
  t.isZero_eTruncGE_obj_obj _ n a h

private noncomputable def truncationSpectralFunctor (X : DerivedCategory.Minus C) :
    ComposableArrows EInt 1 ⥤ DerivedCategory.Minus C :=
  t.minus.lift (t.spectralObject X.obj).ω₁ (fun D => by
    obtain ⟨n, hn⟩ := X.property
    exact ⟨n, truncationInterval_isLE_of_bound X.obj (D.obj 0) (D.obj 1) n⟩)

private noncomputable def truncationSpectralObject (X : DerivedCategory.Minus C) :
    Triangulated.SpectralObject (DerivedCategory.Minus C) EInt where
  ω₁ := truncationSpectralFunctor X
  δ'.app D := ObjectProperty.homMk ((t.spectralObject X.obj).δ'.app D ≫
    (t.minus.ι.commShiftIso (1 : ℤ)).inv.app
      ((functorArrows EInt 0 1 2 ⋙ truncationSpectralFunctor X).obj D))
  δ'.naturality D D' f := by
    apply t.minus.ι.map_injective
    let J := (t (C := C)).minus.ι
    let f₀ := (functorArrows EInt 0 1 2 ⋙ truncationSpectralFunctor X).map f
    let e₁ := (J.commShiftIso (1 : ℤ)).inv.app
      ((functorArrows EInt 0 1 2 ⋙ truncationSpectralFunctor X).obj D')
    let d := (t.spectralObject X.obj).δ'.app D
    have hn := J.commShiftIso_inv_naturality f₀ (1 : ℤ)
    have hn' := (t.spectralObject X.obj).δ'.naturality f
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun g => g ≫ e₁) hn').trans ((Category.assoc _ _ _).trans
        ((congrArg (fun g => d ≫ g) hn).trans (Category.assoc _ _ _).symm)))
  distinguished' D := by
    apply (t.minus.ι.map_distinguished_iff _).mp
    let T := (t.spectralObject X.obj).ω₂.obj D
    let e := (t (C := C)).minus.ι.commShiftIso (1 : ℤ)
    let Y := (functorArrows EInt 0 1 2 ⋙ truncationSpectralFunctor X).obj D
    change Triangle.mk T.mor₁ T.mor₂ ((T.mor₃ ≫ e.inv.app Y) ≫ e.hom.app Y) ∈ distTriang _
    have h : (T.mor₃ ≫ e.inv.app Y) ≫ e.hom.app Y = T.mor₃ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun f => T.mor₃ ≫ f) (e.inv_hom_id_app Y)).trans (Category.comp_id _))
    have heq : Triangle.mk T.mor₁ T.mor₂ ((T.mor₃ ≫ e.inv.app Y) ≫ e.hom.app Y) = T :=
      (congrArg (fun f => Triangle.mk T.mor₁ T.mor₂ f) h).trans (by cases T; rfl)
    exact (congrArg (fun U => U ∈ distTriang (DerivedCategory C)) heq).mpr
      ((t.spectralObject X.obj).ω₂_obj_distinguished D)

private lemma truncationInterval_at_isLE (X : DerivedCategory C) (n : ℤ) :
    (truncationInterval X (↑n) (↑(n + 1))).IsLE n :=
  truncationInterval_isLE_of_end X _ _ n le_rfl

private lemma truncationInterval_at_isGE (X : DerivedCategory C) (n : ℤ) :
    (truncationInterval X (↑n) (↑(n + 1))).IsGE n :=
  t.isGE_eTruncGE_obj_obj n (↑n) le_rfl _

open DerivedCategory

private noncomputable def truncationInterval_homologyIso (X : DerivedCategory C) (n : ℤ) :
    (homologyFunctor C n).obj (truncationInterval X (↑n) (↑(n + 1))) ≅
      (homologyFunctor C n).obj X := by
  let T := (t.eTriangleLTGE.obj (↑(n + 1))).obj X
  have hT := t.eTriangleLTGE_distinguished (↑(n + 1)) X
  let U := (t.eTriangleLTGE.obj (↑n)).obj T.obj₁
  have hU := t.eTriangleLTGE_distinguished (↑n) T.obj₁
  have h₁ : T.obj₃.IsGE (n + 1) := t.isGE_eTruncGE_obj_obj _ _ le_rfl _
  have h₂ : U.obj₁.IsLE (n - 1) := t.isLE_eTruncLT_obj_obj _ _ (by
    change (↑n : EInt) ≤ ↑(n - 1 + 1)
    simp) _
  let F := homologyFunctor C n
  have hmonoT : Mono (F.map T.mor₁) := by
    apply (HomologySequence.exact₁ T hT (n - 1) n (by omega)).mono_g
    exact (isZero_of_isGE T.obj₃ (n + 1) (n - 1) (by omega)).eq_of_src _ 0
  have hepiT : Epi (F.map T.mor₁) := by
    apply (HomologySequence.exact₂ T hT n).epi_f
    exact (isZero_of_isGE T.obj₃ (n + 1) n (by omega)).eq_of_tgt _ 0
  have hmonoU : Mono (F.map U.mor₂) := by
    apply (HomologySequence.exact₂ U hU n).mono_g
    exact (isZero_of_isLE U.obj₁ (n - 1) n (by omega)).eq_of_src _ 0
  have hepiU : Epi (F.map U.mor₂) := by
    apply (HomologySequence.exact₃ U hU n (n + 1) rfl).epi_f
    exact (isZero_of_isLE U.obj₁ (n - 1) (n + 1) (by omega)).eq_of_tgt _ 0
  letI hIsoT : IsIso (F.map T.mor₁) := isIso_of_mono_of_epi (F.map T.mor₁)
  letI hIsoU : IsIso (F.map U.mor₂) := isIso_of_mono_of_epi (F.map U.mor₂)
  let eT := asIso (F.map T.mor₁)
  let eU := asIso (F.map U.mor₂)
  exact eU.symm ≪≫ eT

private noncomputable def truncationInterval_singleIso (X : DerivedCategory C) (n : ℤ) :
    truncationInterval X (↑n) (↑(n + 1)) ≅
      (singleFunctor C n).obj ((homologyFunctor C n).obj X) := by
  classical
  let V := truncationInterval X (↑n) (↑(n + 1))
  letI : V.IsLE n := truncationInterval_at_isLE X n
  letI : V.IsGE n := truncationInterval_at_isGE X n
  let data := exists_iso_singleFunctor_obj_of_isGE_of_isLE V n
  let A := data.choose
  let e := data.choose_spec.some
  let h := (homologyFunctor C n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C n).app A
  exact e ≪≫ (singleFunctor C n).mapIso (h.symm ≪≫ truncationInterval_homologyIso X n)


end Truncations

section DerivedCoinvariants

open DerivedCategory CategoryTheory.Triangulated HomologicalComplex

variable {k G : Type u} [CommRing k] [Group G]
  [HasDerivedCategory (Rep.{u} k G)] [HasDerivedCategory (ModuleCat.{u} k)]

private noncomputable def leftDerivedCoinvariantsObjIso
    (X : DerivedCategory.Minus (Rep.{u} k G))
    (K : CochainComplex (Rep.{u} k G) ℤ) (d : ℤ) [K.IsStrictlyLE d]
    (hK : ∀ n, CoinvariantAcyclic (K.X n))
    (e : DerivedCategory.Q.obj K ≅ X.obj) :
    (leftDerivedMinus (Rep.coinvariantsFunctor k G)).obj X ≅
      DerivedCategory.Q.obj (((Rep.coinvariantsFunctor k G).mapHomologicalComplex (.up ℤ)).obj K) := by
  classical
  let F : Rep.{u} k G ⥤ ModuleCat.{u} k := Rep.coinvariantsFunctor k G
  let data := exists_projective_quasiIso K d
  let L := data.choose
  let f := data.choose_spec.choose
  have hf := data.choose_spec.choose_spec
  letI : QuasiIso f := hf.choose
  letI : ∀ n, Projective (L.X n) := hf.choose_spec.choose
  letI : L.IsStrictlyLE d := hf.choose_spec.choose_spec
  letI : L.IsKProjective := CochainComplex.isKProjective_of_projective L d
  letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) :=
    coinvariants_map_quasiIso d f (fun n => projectiveCoinvariantAcyclic (L.X n)) hK
  exact leftDerivedMinusObjIsoQh F X L
    ((DerivedCategory.quotientCompQhIso _).app _ ≪≫ asIso (DerivedCategory.Q.map f) ≪≫ e) ≪≫
      asIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f))

private noncomputable abbrev derivedCoinvariantSpectral
    (X : DerivedCategory.Minus (Rep.{u} k G)) :
    Abelian.SpectralObject (ModuleCat.{u} k) EInt :=
  homologicalSpectralObject (truncationSpectralObject X)
    (leftDerivedMinus (Rep.coinvariantsFunctor k G) ⋙ DerivedCategory.homologyFunctor _ 0)

private noncomputable abbrev boundedTruncation
    (X : DerivedCategory.Minus (Rep.{u} k G)) {i j : EInt} (h : i ≤ j) :
    DerivedCategory.Minus (Rep.{u} k G) :=
  (truncationSpectralFunctor X).obj (mk₁ (homOfLE h))

private lemma derivedCoinvariantSpectral_upper
    (X : DerivedCategory.Minus (Rep.{u} k G)) :
    HasUpperBound (derivedCoinvariantSpectral X) := by
  intro i j h n hj
  let Y := boundedTruncation X h
  let L := leftDerivedMinus (Rep.coinvariantsFunctor k G)
  change IsZero ((DerivedCategory.homologyFunctor _ n).obj (L.obj Y))
  letI : Y.obj.IsLE (n - 1) := truncationInterval_isLE_of_end X.obj i j (n - 1) (by
    simpa only [sub_add_cancel] using hj)
  letI : (L.obj Y).IsLE (n - 1) := leftDerivedMinusObj_isLE _ Y (n - 1)
  exact DerivedCategory.isZero_of_isLE _ (n - 1) n (by omega)

private lemma derivedCoinvariantSpectral_rows
    (X : DerivedCategory.Minus (Rep.{u} k G)) (b : ℤ) [X.obj.IsLE (-b)] :
    HasRowBound (derivedCoinvariantSpectral X) b := by
  intro i j h n hi
  let Y := boundedTruncation X h
  let L := leftDerivedMinus (Rep.coinvariantsFunctor k G)
  change IsZero ((L ⋙ DerivedCategory.homologyFunctor _ n).obj Y)
  have hz : IsZero Y.obj := truncationInterval_isZero_of_start X.obj i j (-b) hi
  exact (L ⋙ DerivedCategory.homologyFunctor _ n).map_isZero
    (IsZero.of_full_of_faithful_of_isZero (boundedAbove (Rep.{u} k G)).ι Y hz)

end DerivedCoinvariants

section QuotientSpectralSequence

open DerivedCategory CategoryTheory.Triangulated HomologicalComplex

variable {G : Type u} [Group G]
  [HasDerivedCategory (Rep.{u} Integers.{u} G)] [HasDerivedCategory (ModuleCat.{u} Integers.{u})]

private noncomputable abbrev reverseDegrees
    (B : ChainComplex (Rep.{u} Integers.{u} G) ℤ) :=
  (ChainComplex.cochainComplexEquivalence (Rep.{u} Integers.{u} G)).functor.obj B

private noncomputable def quotientDerived
    (B : ChainComplex (Rep.{u} Integers.{u} G) ℤ) (b : ℤ)
    (hb : ∀ j < b, IsZero (B.X j)) : DerivedCategory.Minus (Rep.{u} Integers.{u} G) := by
  let K := reverseDegrees B
  letI : K.IsStrictlyLE (-b) := (CochainComplex.isStrictlyLE_iff K (-b)).2
    (fun j hj => hb (-j) (by omega))
  exact ⟨DerivedCategory.Q.obj K, ⟨-b, inferInstance⟩⟩

private noncomputable def spectralSingletonIso
    (B : ChainComplex (Rep.{u} Integers.{u} G) ℤ) (b : ℤ)
    (hb : ∀ j < b, IsZero (B.X j)) (p : ℕ) (q : ℤ) :
    interval (derivedCoinvariantSpectral (quotientDerived B b hb))
      (pageData.deg (p, q)) (pageData.le₁₂ (p, q)) ≅ groupHomology (B.homology q) p := by
  let K := reverseDegrees B
  let X := quotientDerived B b hb
  let Y := boundedTruncation X (pageData.le₁₂ (p, q))
  let F := Rep.coinvariantsFunctor Integers.{u} G
  let A := B.homology q
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} Integers.{u}) (pageData.deg (p, q))
  change J.obj ((leftDerivedMinus F).obj Y) ≅ groupHomology A p
  let eH : (homologyFunctor (Rep.{u} Integers.{u} G) (-q)).obj X.obj ≅ A :=
    (DerivedCategory.homologyFunctorFactors _ (-q)).app K ≪≫
      reverseDegrees_homologyIso B (-q) ≪≫ eqToIso (congrArg (fun j : ℤ => B.homology j) (neg_neg q))
  letI := tensorBarAtAug_quasiIso A (-q)
  let e : DerivedCategory.Q.obj (tensorBarAt A (-q)) ≅ Y.obj :=
    asIso (DerivedCategory.Q.map (tensorBarAtAug A (-q))) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ (-q)).symm.app A ≪≫
    (DerivedCategory.singleFunctor _ (-q)).mapIso eH.symm ≪≫
    (truncationInterval_singleIso X.obj (-q)).symm
  let T := ((F.mapHomologicalComplex (.up ℤ)).obj (tensorBarAt A (-q)))
  have hdeg : pageData.deg (p, q) = -q - (p : ℤ) := by
    change -(p : ℤ) - q = -q - (p : ℤ)
    omega
  exact J.mapIso (leftDerivedCoinvariantsObjIso Y (tensorBarAt A (-q)) (-q)
      (tensorBarAt_acyclic A (-q)) e) ≪≫
    (DerivedCategory.homologyFunctorFactors _ _).app T ≪≫
    eqToIso (congrArg (fun j : ℤ => T.homology j) hdeg) ≪≫ tensorBarAtHomologyIso A (-q) p

private noncomputable def spectralFullIntervalIso
    (B : ChainComplex (Rep.{u} Integers.{u} G) ℤ) (b : ℤ)
    (hb : ∀ j < b, IsZero (B.X j)) (ha : ∀ j, CoinvariantAcyclic (B.X j)) (n : ℤ) :
    interval (derivedCoinvariantSpectral (quotientDerived B b hb)) (-n)
      (bot_le : ⊥ ≤ (⊤ : EInt)) ≅
      (((Rep.coinvariantsFunctor Integers.{u} G).mapHomologicalComplex (.down ℤ)).obj B).homology n := by
  let K := reverseDegrees B
  let X := quotientDerived B b hb
  let Y := boundedTruncation X (bot_le : ⊥ ≤ (⊤ : EInt))
  let F := Rep.coinvariantsFunctor Integers.{u} G
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} Integers.{u}) (-n)
  let B' := ((F.mapHomologicalComplex (.down ℤ)).obj B)
  change J.obj ((leftDerivedMinus F).obj Y) ≅ B'.homology n
  letI : K.IsStrictlyLE (-b) := (CochainComplex.isStrictlyLE_iff K (-b)).2
    (fun j hj => hb (-j) (by omega))
  have hK : ∀ j, CoinvariantAcyclic (K.X j) := fun j => ha (-j)
  let e : DerivedCategory.Q.obj K ≅ Y.obj := Iso.refl _
  exact J.mapIso (leftDerivedCoinvariantsObjIso Y K (-b) hK e) ≪≫
    (DerivedCategory.homologyFunctorFactors _ _).app _ ≪≫
    reverseDegrees_homologyIso B' (-n) ≪≫ eqToIso (congrArg (fun j : ℤ => B'.homology j) (neg_neg n))

end QuotientSpectralSequence

private theorem quotientSpectralSequence
    {G Q : Type u} [Group G] [Group Q] (π : G →* Q) (surj : Function.Surjective π)
    (P : ChainComplex (Rep Integers.{u} G) ℤ) (M : Rep Integers.{u} G)
    (b : ℤ) (hbound : ∀ n < b, IsZero (P.X n)) (hprojective : ∀ n, Projective (P.X n)) :
    ∃ E : HomologicalSpectralSequence.{u},
      (∀ (p : ℕ) (q : ℤ), Nonempty ((E.page 2 (le_refl 2)).X (p, q) ≅
        groupHomology ((quotientComplex π surj P M).homology q) p)) ∧
      ConvergesTo E b (fun n => (coefficientComplex P M).homology n) := by
  letI := HasDerivedCategory.standard (Rep.{u} Integers.{u} Q)
  letI := HasDerivedCategory.standard (ModuleCat.{u} Integers.{u})
  let B := quotientComplex π surj P M
  have hb (n : ℤ) (hn : n < b) : IsZero (B.X n) :=
    quotientComplexIsZero π surj P M n (hbound n hn)
  have ha (n : ℤ) : CoinvariantAcyclic (B.X n) := by
    letI := hprojective n
    exact quotientComplexAcyclic π surj P M n
  let X := quotientDerived B b hb
  letI : X.obj.IsLE (-b) := by
    let K := reverseDegrees B
    letI : K.IsStrictlyLE (-b) := (CochainComplex.isStrictlyLE_iff K (-b)).2
      (fun j hj => hb (-j) (by omega))
    change (DerivedCategory.Q.obj K).IsLE (-b)
    infer_instance
  exact buildFromSpectralObject (derivedCoinvariantSpectral X)
    (derivedCoinvariantSpectral_upper X) b (derivedCoinvariantSpectral_rows X b)
    (fun n => (coefficientComplex P M).homology n) (fun p q => groupHomology (B.homology q) p)
    (fun p q => ⟨spectralSingletonIso B b hb p q⟩)
    (fun n => spectralFullIntervalIso B b hb ha n ≪≫
      HomologicalComplex.homologyMapIso (coefficientComplexIso π surj P M) n)


end OMA.LHS499865

open OMA.LHS499865 in
theorem OMA.solution : type_of% @OMA.S_mo_499865.main := by
  intro N G Q _ _ _ i π hi surj hker P M b hbound hprojective
  exact OMA.LHS499865.quotientSpectralSequence π surj P M b hbound hprojective
