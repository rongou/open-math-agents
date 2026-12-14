import OMAStatements.S_mo_470937
import Mathlib.Topology.Sheaves.MayerVietoris
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/- Crux. For every positive real r and every pair of functions f,g : ℂ × ℂ → ℂ,
if f is analytic at every (z,w) with |z| < r and 0 < |w| < r, and g is analytic
at every (z,w) with 0 < |z| < r and |w| < r, there exist z,w : ℂ with
0 < |z| < r and 0 < |w| < r such that f(z,w) − g(z,w) ≠ z⁻¹ w⁻¹.
The circle integral in w of g vanishes. The integral of f stays bounded as
z tends to zero, whereas the integral of z⁻¹ w⁻¹ has a pole there. -/

open CategoryTheory Category Opposite TopologicalSpace Set Metric Filter Limits Abelian
open scoped Manifold ContDiff Topology Real OnePoint

namespace OMA.HodgeComplement

open S_mo_470937

private theorem noSplitting (r : ℝ) (hr : 0 < r) (f g : ℂ × ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ (ball 0 r \ {0})))
    (hg : AnalyticOnNhd ℂ g ((ball 0 r \ {0}) ×ˢ ball 0 r)) :
    ∃ z ∈ ball (0 : ℂ) r \ {0}, ∃ w ∈ ball (0 : ℂ) r \ {0},
      f (z, w) - g (z, w) ≠ z⁻¹ * w⁻¹ := by
  by_contra! heq
  let s := r / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hw (w : ℂ) (hw : w ∈ sphere (0 : ℂ) s) : w ∈ ball (0 : ℂ) r \ {0} := by
    rw [mem_sphere, dist_zero_right] at hw
    exact ⟨by simpa [mem_ball, dist_zero_right, hw] using hsr,
      fun hz ↦ by rw [mem_singleton_iff.mp hz, norm_zero] at hw; linarith⟩
  let K := closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) s
  have hK : K ⊆ ball 0 r ×ˢ (ball 0 r \ {0}) :=
    fun p hp ↦ ⟨closedBall_subset_ball hsr hp.1, hw p.2 hp.2⟩
  have hcompact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hf.continuousOn.mono hK)
  let L := 2 * Real.pi * s * M
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : 0 < ‖c‖ := by
    apply norm_pos_iff.mpr
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hden : 0 < |L| + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min hs (div_pos hc hden) : 0 < min s (‖c‖ / (|L| + 1)))
  have hts : t < s := lt_of_lt_of_le ht' (min_le_left _ _)
  have htc : t * (|L| + 1) < ‖c‖ :=
    (lt_div_iff₀ hden).mp (lt_of_lt_of_le ht' (min_le_right _ _))
  let z : ℂ := t
  have hz_norm : ‖z‖ = t := by simp [z, abs_of_pos ht]
  have hz : z ∈ ball (0 : ℂ) r \ {0} :=
    ⟨by simpa [mem_ball, dist_zero_right, hz_norm] using hts.trans hsr,
      fun hz ↦ by rw [mem_singleton_iff.mp hz, norm_zero] at hz_norm; linarith⟩
  have hzK : z ∈ closedBall (0 : ℂ) s := by
    simpa [mem_closedBall, dist_zero_right, hz_norm] using hts.le
  have ha : AnalyticOnNhd ℂ (fun w ↦ f (z, w)) (sphere 0 s) := by
    intro w h
    exact (hf _ ⟨hz.1, hw w h⟩).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticOnNhd ℂ (fun w ↦ g (z, w)) (closedBall 0 s) := by
    intro w h
    exact (hg _ ⟨hz, closedBall_subset_ball hsr h⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have hbzero : (∮ w in C(0, s), g (z, w)) = 0 :=
    (hb.differentiableOn.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hs.le
  have hi : (∮ w in C(0, s), f (z, w)) = z⁻¹ * c := by
    calc
      (∮ w in C(0, s), f (z, w)) =
          ∮ w in C(0, s), f (z, w) - g (z, w) := by
        rw [circleIntegral.integral_sub (ha.continuousOn.circleIntegrable hs.le)
          ((hb.continuousOn.mono sphere_subset_closedBall).circleIntegrable hs.le), hbzero, sub_zero]
      _ = ∮ w in C(0, s), z⁻¹ * w⁻¹ :=
        circleIntegral.integral_congr hs.le fun w h ↦ heq z hz w (hw w h)
      _ = z⁻¹ * c := by
        rw [circleIntegral.integral_const_mul]
        congr 1
        simpa [c] using circleIntegral.integral_sub_center_inv (0 : ℂ) hs.ne'
  have hbound : ‖∮ w in C(0, s), f (z, w)‖ ≤ L :=
    circleIntegral.norm_integral_le_of_norm_le_const hs.le fun w h ↦ hM (z, w) ⟨hzK, h⟩
  rw [hi, norm_mul, norm_inv, hz_norm, inv_mul_eq_div, div_le_iff₀ ht] at hbound
  have hL : L ≤ |L| + 1 := by linarith [le_abs_self L]
  exact (not_lt_of_ge (hbound.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hL ht.le))) htc

section

variable {T : Type} [TopologicalSpace T]

private abbrev J (T : Type) [TopologicalSpace T] := Opens.grothendieckTopology T
private abbrev AbSheaf (T : Type) [TopologicalSpace T] := Sheaf (J T) AddCommGrpCat.{0}

variable [HasExt.{0} (AbSheaf T)]

private noncomputable abbrev freeOpen : Opens T ⥤ AbSheaf T :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf _ _

private noncomputable abbrev sectionAdj (T : Type) [TopologicalSpace T] :=
  (AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ).comp (sheafificationAdjunction (J T) AddCommGrpCat)

private noncomputable def sectionEquiv (F : AbSheaf T) (U : Opens T) :
    (freeOpen.obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sectionAdj T).homEquiv _ _).trans yonedaEquiv

private theorem sectionEquiv_apply (F : AbSheaf T) (U : Opens T)
    (f : freeOpen.obj U ⟶ F) :
    sectionEquiv F U f =
      ((sheafificationAdjunction (J T) AddCommGrpCat).homEquiv
        (yoneda.obj U ⋙ AddCommGrpCat.free) F f).app (op U)
        (FreeAbelianGroup.of (𝟙 U)) := by
  simp only [sectionEquiv, Equiv.trans_apply, Adjunction.comp_homEquiv]
  rfl

private theorem sectionEquiv_right (F G : AbSheaf T) (U : Opens T)
    (f : freeOpen.obj U ⟶ F) (g : F ⟶ G) :
    sectionEquiv G U (f ≫ g) = g.hom.app (op U) (sectionEquiv F U f) := by
  simp only [sectionEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right, yonedaEquiv_comp]
  rfl

private theorem sectionEquiv_left (F : AbSheaf T) {U V : Opens T}
    (i : U ⟶ V) (f : freeOpen.obj V ⟶ F) :
    sectionEquiv F U (freeOpen.map i ≫ f) = F.obj.map i.op (sectionEquiv F V f) := by
  simp only [sectionEquiv, Equiv.trans_apply]
  change yonedaEquiv ((sectionAdj T).homEquiv _ _
    ((((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf (J T) _).map (yoneda.map i)) ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_left, ← yonedaEquiv_naturality]
  rfl

private theorem sectionEquiv_sub (F : AbSheaf T) (U : Opens T)
    (f g : freeOpen.obj U ⟶ F) :
    sectionEquiv F U (f - g) = sectionEquiv F U f - sectionEquiv F U g := by
  let e := (sheafificationAdjunction (J T) AddCommGrpCat).homAddEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F
  simp only [sectionEquiv_apply]
  change (e (f - g)).app _ _ = (e f).app _ _ - (e g).app _ _
  rw [map_sub, NatTrans.app_sub]
  rfl

private theorem firstCohomology_locally_zero (F : AbSheaf T) (x : T) (U : Opens T)
    (hx : x ∈ U) (a : F.H' 1 U) :
    ∃ (W : Opens T) (i : W ⟶ U), x ∈ W ∧ (F.cohomologyPresheaf 1).map i.op a = 0 := by
  let S := ShortComplex.cokernelSequence (Injective.ι F)
  letI : Mono S.f := show Mono (Injective.ι F) from inferInstance
  letI : Injective S.X₂ := show Injective (Injective.under F) from inferInstance
  have hS : S.ShortExact := ⟨ShortComplex.cokernelSequence_exact (Injective.ι F)⟩
  have hz : a.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ (freeOpen.obj U) hS a hz (by decide : 0 + 1 = 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (freeOpen.obj U) S.X₃).surjective b
  letI : Epi S.g := hS.epi_g
  letI := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat S.g).mpr (inferInstance : Epi S.g)
  have hL := Presheaf.imageSieve_mem (J T) S.g.hom (sectionEquiv S.X₃ U f)
  obtain ⟨W, i, ⟨s, hs⟩, hW⟩ := (Opens.mem_grothendieckTopology T).mp hL x hx
  let g : freeOpen.obj W ⟶ S.X₂ := (sectionEquiv S.X₂ W).symm s
  have hg : g ≫ S.g = freeOpen.map i ≫ f := by
    apply (sectionEquiv S.X₃ W).injective
    rw [sectionEquiv_right, sectionEquiv_left, Equiv.apply_symm_apply]
    exact hs
  refine ⟨W, i, hW, ?_⟩
  change (Ext.mk₀ (freeOpen.map i)).comp a (zero_add 1) = 0
  rw [← hb]
  calc
    _ = (Ext.mk₀ (freeOpen.map i ≫ f)).comp hS.extClass (zero_add 1) :=
      Ext.mk₀_comp_mk₀_assoc (freeOpen.map i) f hS.extClass
    _ = (Ext.mk₀ g).comp ((Ext.mk₀ S.g).comp hS.extClass (zero_add 1)) (zero_add 1) := by
      rw [← hg]
      exact (Ext.mk₀_comp_mk₀_assoc g S.g hS.extClass).symm
    _ = 0 := by rw [hS.comp_extClass, Ext.comp_zero]

private noncomputable def squareHom (A B A' B' : Opens T) (hA : A' ≤ A) (hB : B' ≤ B) :
    (Opens.mayerVietorisSquare A' B').shortComplex ⟶
      (Opens.mayerVietorisSquare A B).shortComplex where
  τ₁ := freeOpen.map (homOfLE (inf_le_inf hA hB))
  τ₂ := biprod.map (freeOpen.map (homOfLE hA)) (freeOpen.map (homOfLE hB))
  τ₃ := freeOpen.map (homOfLE (sup_le_sup hA hB))
  comm₁₂ := by
    change freeOpen.map (homOfLE (inf_le_inf hA hB)) ≫
        biprod.lift (freeOpen.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
          (-(freeOpen.map (homOfLE (inf_le_right : A ⊓ B ≤ B)))) =
      biprod.lift (freeOpen.map (homOfLE (inf_le_left : A' ⊓ B' ≤ A')))
          (-(freeOpen.map (homOfLE (inf_le_right : A' ⊓ B' ≤ B')))) ≫
        biprod.map (freeOpen.map (homOfLE hA)) (freeOpen.map (homOfLE hB))
    apply biprod.hom_ext
    all_goals
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.map_fst,
        biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, ← Functor.map_comp] <;> congr 1
  comm₂₃ := by
    change biprod.map (freeOpen.map (homOfLE hA)) (freeOpen.map (homOfLE hB)) ≫
        biprod.desc (freeOpen.map (homOfLE (le_sup_left : A ≤ A ⊔ B)))
          (freeOpen.map (homOfLE (le_sup_right : B ≤ A ⊔ B))) =
      biprod.desc (freeOpen.map (homOfLE (le_sup_left : A' ≤ A' ⊔ B')))
          (freeOpen.map (homOfLE (le_sup_right : B' ≤ A' ⊔ B'))) ≫
        freeOpen.map (homOfLE (sup_le_sup hA hB))
    apply biprod.hom_ext'
    all_goals
      simp only [biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc,
        biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, ← Functor.map_comp] <;> congr 1

private theorem boundary_natural (F : AbSheaf T) (A B A' B' : Opens T)
    (hA : A' ≤ A) (hB : B' ≤ B) (a : F.H' 0 (A ⊓ B)) :
    (Opens.mayerVietorisSquare A' B').δ F 0 1 rfl
      ((F.cohomologyPresheaf 0).map (homOfLE (inf_le_inf hA hB)).op a) =
    (F.cohomologyPresheaf 1).map (homOfLE (sup_le_sup hA hB)).op
      ((Opens.mayerVietorisSquare A B).δ F 0 1 rfl a) := by
  let Q := Opens.mayerVietorisSquare A B
  let Q' := Opens.mayerVietorisSquare A' B'
  change Q'.shortComplex_shortExact.extClass.comp
      ((Ext.mk₀ (freeOpen.map (homOfLE (inf_le_inf hA hB)))).comp a (zero_add 0)) (by decide) =
    (Ext.mk₀ (freeOpen.map (homOfLE (sup_le_sup hA hB)))).comp
      (Q.shortComplex_shortExact.extClass.comp a (by decide)) (zero_add 1)
  have hn := Q'.shortComplex_shortExact.extClass_naturality Q.shortComplex_shortExact
    (squareHom A B A' B' hA hB)
  change Q'.shortComplex_shortExact.extClass.comp
      (Ext.mk₀ (freeOpen.map (homOfLE (inf_le_inf hA hB)))) (add_zero 1) =
    (Ext.mk₀ (freeOpen.map (homOfLE (sup_le_sup hA hB)))).comp
      Q.shortComplex_shortExact.extClass (zero_add 1) at hn
  calc
    _ = (Q'.shortComplex_shortExact.extClass.comp
        (Ext.mk₀ (freeOpen.map (homOfLE (inf_le_inf hA hB)))) (add_zero 1)).comp a (add_zero 1) :=
      (Ext.comp_assoc_of_second_deg_zero _ _ _ (add_zero 1)).symm
    _ = _ := by
      rw [hn]
      exact Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1)

private theorem split_of_boundary_zero (F : AbSheaf T) (A B : Opens T)
    (a : F.H' 0 (A ⊓ B)) (h : (Opens.mayerVietorisSquare A B).δ F 0 1 rfl a = 0) :
    ∃ (f : F.obj.obj (op A)) (g : F.obj.obj (op B)),
      F.obj.map (homOfLE inf_le_left : A ⊓ B ⟶ A).op f -
        F.obj.map (homOfLE inf_le_right : A ⊓ B ⟶ B).op g =
        sectionEquiv F (A ⊓ B) (Ext.addEquiv₀ a) := by
  let Q := Opens.mayerVietorisSquare A B
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ Q.shortComplex_shortExact F a
    (by decide : 1 + 0 = 1) h
  let k : freeOpen.obj A ⊞ freeOpen.obj B ⟶ F := Ext.addEquiv₀ b
  have hk : Q.shortComplex.f ≫ k = Ext.addEquiv₀ a := by
    apply (Ext.mk₀_bijective _ F).injective
    let a₀ : Ext Q.shortComplex.X₁ F 0 := a
    let k' : Q.shortComplex.X₂ ⟶ F := k
    change Ext.mk₀ (Q.shortComplex.f ≫ k') = Ext.mk₀ (Ext.addEquiv₀ a₀)
    have hkb : Ext.mk₀ k' = b := Ext.mk₀_addEquiv₀_apply b
    rw [← Ext.mk₀_comp_mk₀ Q.shortComplex.f k', hkb, Ext.mk₀_addEquiv₀_apply]
    exact hb
  refine ⟨sectionEquiv F A (biprod.inl ≫ k), sectionEquiv F B (biprod.inr ≫ k), ?_⟩
  rw [← sectionEquiv_left, ← sectionEquiv_left, ← sectionEquiv_sub, ← hk]
  congr 1
  change _ = biprod.lift (freeOpen.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
    (-(freeOpen.map (homOfLE (inf_le_right : A ⊓ B ≤ B)))) ≫ k
  rw [biprod.lift_eq]
  erw [Preadditive.add_comp]
  simp only [Category.assoc, Preadditive.neg_comp, sub_eq_add_neg]

end

private theorem singleton_analytic {n : ℕ} {T : Type} [TopologicalSpace T] [T1Space T]
    [ChartedSpace (Model n) T] (p : T) : IsAnalyticSubset (n := n) ({p} : Set T) := by
  refine ⟨isClosed_singleton, ?_⟩
  intro x hx
  have e : x = p := hx
  subst x
  let c := chartAt (Model n) p
  refine ⟨c.target, n, fun k z ↦ z k - c p k, c.open_target, c.map_source (mem_chart_source _ _),
    Subset.rfl, ?_, ?_⟩
  · intro k z _
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).analyticAt z |>.sub
      analyticAt_const
  · intro z hz
    change c.symm z = p ↔ ∀ k, z k - c p k = 0
    constructor
    · intro h k
      apply sub_eq_zero.mpr
      simpa [h] using congrArg (fun q : Model n ↦ q k) (c.right_inv hz).symm
    · intro h
      have he : z = c p := funext fun k ↦ sub_eq_zero.mp (h k)
      rw [he, c.left_inv (mem_chart_source _ _)]

private theorem localRing_singleton_dim {n : ℕ} (z : Model n) :
    ringKrullDim (analyticLocalRing {z} z) = 0 := by
  let f : ℂ →+* analyticLocalRing {z} z :=
    { toFun := fun c ↦ ⟨↑(fun _ : Model n ↦ c), ⟨_, analyticAt_const, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have e := congrArg (fun x : analyticLocalRing {z} z ↦
        (x : Germ (𝓝[{z}] z) ℂ)) h
      change ((fun _ : Model n ↦ a) : Germ (𝓝[{z}] z) ℂ) =
        ((fun _ : Model n ↦ b) : Germ (𝓝[{z}] z) ℂ) at e
      rw [Germ.coe_eq, nhdsWithin_singleton] at e
      exact Filter.eventually_pure.mp e
    · rintro ⟨_, g, _, rfl⟩
      refine ⟨g z, Subtype.ext ?_⟩
      change ((fun _ : Model n ↦ g z) : Germ (𝓝[{z}] z) ℂ) = ↑g
      rw [Germ.coe_eq, nhdsWithin_singleton]
      exact Filter.eventually_pure.mpr rfl
  rw [← (RingEquiv.ofBijective f hf).ringKrullDim, ringKrullDim_eq_zero_of_field]

private theorem singleton_codim {T : Type} [TopologicalSpace T] [ChartedSpace (Model 2) T]
    (p : T) : HasCodimension (n := 2) ({p} : Set T) 2 := by
  have h : localDimension (n := 2) ({p} : Set T) p = 0 := by
    let c := chartAt (Model 2) p
    have hSet : c '' ({p} ∩ c.source) = {c p} := by
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr (mem_chart_source _ _)), image_singleton]
    exact (congrArg (fun S ↦ ringKrullDim (analyticLocalRing S (c p))) hSet).trans
      (localRing_singleton_dim _)
  exact ⟨le_rfl, fun x hx ↦ (show x = p from hx).symm ▸ h.le, p, rfl, h⟩

private abbrev P1 := OnePoint ℂ
private abbrev Z := P1 × P1

private noncomputable def flipFun : P1 → P1 :=
  fun p ↦ p.elim ((0 : ℂ) : P1) (fun z ↦ if z = 0 then ∞ else ((z⁻¹ : ℂ) : P1))

private theorem flip_involutive : Function.Involutive flipFun := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp [flipFun]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [flipFun]
    · simp [flipFun, hz]

private theorem flip_continuous : Continuous flipFun := by
  rw [OnePoint.continuous_iff]
  constructor
  · have h := OnePoint.continuous_coe.continuousAt (x := (0 : ℂ))
    have hi : Tendsto (fun z : ℂ ↦ z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    apply (h.tendsto.comp hi).congr'
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    simpa [flipFun, show z ≠ 0 from hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      apply continuousAt_iff_punctured_nhds.mpr
      have h : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      rw [show flipFun ((0 : ℂ) : P1) = OnePoint.infty by simp [flipFun]]
      apply (OnePoint.tendsto_coe_infty.comp h).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa [flipFun, show z ≠ 0 from hz]
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)] with w hw
      simpa [flipFun, show w ≠ 0 from hw]

private noncomputable def flip : P1 ≃ₜ P1 where
  toEquiv := flip_involutive.toPerm flipFun
  continuous_toFun := flip_continuous
  continuous_invFun := flip_continuous

private noncomputable def affine : OpenPartialHomeomorph P1 ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → P1)).symm

private theorem affine_symm (z : ℂ) : affine.symm z = (z : P1) := rfl

private theorem affine_coe (z : ℂ) : affine (z : P1) = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

private theorem affine_source : affine.source = {OnePoint.infty}ᶜ := by
  simp [affine, OnePoint.compl_infty]

private theorem affine_target : affine.target = univ := rfl

private noncomputable def reciprocal : OpenPartialHomeomorph P1 ℂ :=
  flip.toOpenPartialHomeomorph.trans affine

private theorem reciprocal_symm (z : ℂ) : reciprocal.symm z = flipFun z := rfl

private theorem reciprocal_source : reciprocal.source = {((0 : ℂ) : P1)}ᶜ := by
  ext p
  change p ∈ univ ∩ flipFun ⁻¹' affine.source ↔ _
  simp only [univ_inter, mem_preimage, affine_source, mem_compl_iff, mem_singleton_iff]
  rw [← flip_involutive.injective.eq_iff (a := flipFun p) (b := OnePoint.infty), flip_involutive]
  rfl

private theorem reciprocal_target : reciprocal.target = univ := by
  simp [reciprocal, affine_target, OpenPartialHomeomorph.trans_target]

private theorem reciprocal_infty : reciprocal OnePoint.infty = 0 := affine_coe 0

private theorem reciprocal_coe {z : ℂ} (hz : z ≠ 0) : reciprocal (z : P1) = z⁻¹ := by
  change affine (flipFun z) = z⁻¹
  simp [flipFun, hz, affine_coe]

private noncomputable def factorChart (b : Bool) : OpenPartialHomeomorph P1 ℂ :=
  if b then reciprocal else affine

private noncomputable def chartIndex (p : P1) : Bool := by
  classical
  exact if p = OnePoint.infty then true else false

private theorem mem_factorChart (p : P1) : p ∈ (factorChart (chartIndex p)).source := by
  classical
  by_cases hp : p = OnePoint.infty
  · simp [chartIndex, hp, factorChart, reciprocal_source]
  · simp [chartIndex, hp, factorChart, affine_source]

private noncomputable def pairCoords : Model 2 ≃L[ℂ] ℂ × ℂ :=
  ContinuousLinearEquiv.finTwoArrow ℂ ℂ

private noncomputable def pairChart (a b : Bool) : OpenPartialHomeomorph Z (Model 2) :=
  ((factorChart a).prod (factorChart b)).transHomeomorph pairCoords.symm.toHomeomorph

private noncomputable instance : ChartedSpace (Model 2) Z where
  atlas := {e | ∃ a b : Bool, e = pairChart a b}
  chartAt p := pairChart (chartIndex p.1) (chartIndex p.2)
  mem_chart_source p := ⟨mem_factorChart p.1, mem_factorChart p.2⟩
  chart_mem_atlas p := ⟨_, _, rfl⟩

private theorem factor_transition (a b : Bool) (z : ℂ)
    (hz : (factorChart a).symm z ∈ (factorChart b).source) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧
      EqOn (fun w ↦ factorChart b ((factorChart a).symm w)) f
        ((factorChart a).symm ⁻¹' (factorChart b).source) := by
  cases a <;> cases b
  · refine ⟨id, analyticAt_id, fun w _ ↦ ?_⟩
    exact affine_coe w
  · have hz' : z ≠ 0 := by simpa [factorChart, affine_symm, reciprocal_source,
      OnePoint.coe_eq_coe] using hz
    refine ⟨Inv.inv, analyticAt_id.inv hz', fun w hw ↦ reciprocal_coe ?_⟩
    simpa [factorChart, affine_symm, reciprocal_source, OnePoint.coe_eq_coe] using hw
  · have nonzero (w : ℂ) (hw : reciprocal.symm w ∈ affine.source) : w ≠ 0 := by
      rintro rfl
      simpa [reciprocal_symm, flipFun, affine_source] using hw
    refine ⟨Inv.inv, analyticAt_id.inv (nonzero z hz), fun w hw ↦ ?_⟩
    change affine (flipFun w) = w⁻¹
    simp [flipFun, nonzero w hw, affine_coe]
  · refine ⟨id, analyticAt_id, fun w _ ↦ ?_⟩
    exact reciprocal.right_inv (by simp [reciprocal_target])

private theorem pair_transition (a b c d : Bool) (z : Model 2)
    (hz : (pairChart a b).symm z ∈ (pairChart c d).source) :
    AnalyticAt ℂ (fun w ↦ pairChart c d ((pairChart a b).symm w)) z := by
  obtain ⟨f, hf, hfEq⟩ := factor_transition a c (pairCoords z).1 hz.1
  obtain ⟨g, hg, hgEq⟩ := factor_transition b d (pairCoords z).2 hz.2
  have hfst : AnalyticAt ℂ (fun w : Model 2 ↦ (pairCoords w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (pairCoords.toContinuousLinearMap.analyticAt _)
  have hsnd : AnalyticAt ℂ (fun w : Model 2 ↦ (pairCoords w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (pairCoords.toContinuousLinearMap.analyticAt _)
  have hprod : AnalyticAt ℂ (fun w : Model 2 ↦ (f (pairCoords w).1, g (pairCoords w).2)) z :=
    (AnalyticAt.comp (f := fun w : Model 2 ↦ (pairCoords w).1) hf hfst).prod
      (AnalyticAt.comp (f := fun w : Model 2 ↦ (pairCoords w).2) hg hsnd)
  have hcomp : AnalyticAt ℂ
      (fun w : Model 2 ↦ pairCoords.symm (f (pairCoords w).1, g (pairCoords w).2)) z :=
    (pairCoords.symm.toContinuousLinearMap.analyticAt _).comp hprod
  apply hcomp.congr
  have hO : IsOpen ((pairChart a b).target ∩
      (pairChart a b).symm ⁻¹' (pairChart c d).source) :=
    (pairChart a b).symm.isOpen_inter_preimage (pairChart c d).open_source
  have htarget : (pairChart a b).target = univ := by
    cases a <;> cases b <;>
      simp [pairChart, factorChart, affine_target, reciprocal_target,
        OpenPartialHomeomorph.transHomeomorph]
  filter_upwards [hO.mem_nhds (show z ∈ _ from ⟨by simp [htarget], hz⟩)] with w hw
  change pairCoords.symm (f (pairCoords w).1, g (pairCoords w).2) =
    pairCoords.symm (factorChart c ((factorChart a).symm (pairCoords w).1),
      factorChart d ((factorChart b).symm (pairCoords w).2))
  exact congrArg pairCoords.symm (Prod.ext (hfEq hw.2.1).symm (hgEq hw.2.2).symm)

private instance : IsManifold 𝓘(ℂ, Model 2) ω Z := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
  apply AnalyticOnNhd.contDiffOn_of_completeSpace
  intro z hz
  exact pair_transition a b c d z hz.2
private noncomputable def scalarForm : ℂ ≃L[ℂ] Form 2 0 :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Model 2) ℂ (Fin 0)).toContinuousLinearEquiv

private theorem formInChart_zero (p q : Z) (a : Form 2 0) :
    formInChart 0 p q a = a := by
  ext m
  change a (fun k ↦ (mfderiv 𝓘(ℂ, Model 2) 𝓘(ℂ, Model 2)
    (chartAt (Model 2) p).symm (chartAt (Model 2) p q)) (m k)) = a m
  congr 1
  exact Subsingleton.elim _ _

private def U₂ : Opens Z :=
  ⟨Prod.snd ⁻¹' ({(OnePoint.infty : P1)} : Set P1)ᶜ,
    isOpen_compl_singleton.preimage continuous_snd⟩

private def U₃ : Opens Z :=
  ⟨Prod.fst ⁻¹' ({(OnePoint.infty : P1)} : Set P1)ᶜ,
    isOpen_compl_singleton.preimage continuous_fst⟩

private def removed : Z := (OnePoint.infty, OnePoint.infty)

private theorem union_eq_complement :
    (↑(U₂ ⊔ U₃) : Set Z) = ({removed} : Set Z)ᶜ := by
  ext p
  change (p.2 ≠ OnePoint.infty ∨ p.1 ≠ OnePoint.infty) ↔ p ≠ removed
  by_cases h : p.1 = OnePoint.infty <;> simp [removed, Prod.ext_iff, h]

private noncomputable def productSection :
    holomorphicFormSections (n := 2) 0 (U₂ ⊓ U₃) := by
  let f : Model 2 → Form 2 0 :=
    fun w ↦ scalarForm ((pairCoords w).1 * (pairCoords w).2)
  refine ⟨fun p ↦ f (pairChart false false p), ?_⟩
  intro p
  have hp : chartAt (Model 2) p.1 = pairChart false false := by
    have hp₂ : p.1.2 ≠ OnePoint.infty := p.2.1
    have hp₁ : p.1.1 ≠ OnePoint.infty := p.2.2
    change pairChart (chartIndex p.1.1) (chartIndex p.1.2) = _
    simp [chartIndex, hp₁, hp₂]
  refine ⟨U₂ ⊓ U₃, p.2, le_rfl, f, ?_, ?_, ?_⟩
  · rw [hp]
    intro q hq
    change q.1 ∈ affine.source ∧ q.2 ∈ affine.source
    exact ⟨by rw [affine_source]; exact hq.2, by rw [affine_source]; exact hq.1⟩
  · have hfst : AnalyticAt ℂ (fun w : Model 2 ↦ (pairCoords w).1)
        (chartAt (Model 2) p.1 p.1) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (pairCoords.toContinuousLinearMap.analyticAt _)
    have hsnd : AnalyticAt ℂ (fun w : Model 2 ↦ (pairCoords w).2)
        (chartAt (Model 2) p.1 p.1) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (pairCoords.toContinuousLinearMap.analyticAt _)
    exact (scalarForm.toContinuousLinearMap.analyticAt _).comp (hfst.mul hsnd)
  · intro q
    rw [formInChart_zero, hp]

private noncomputable def reciprocalParam (v : ℂ × ℂ) : Z := (flipFun v.1, flipFun v.2)

private theorem reciprocalParam_zero : reciprocalParam (0, 0) = removed := by
  simp [reciprocalParam, removed, flipFun]

private theorem reciprocalParam_continuous : Continuous reciprocalParam :=
  (flip_continuous.comp (OnePoint.continuous_coe.comp continuous_fst)).prodMk
    (flip_continuous.comp (OnePoint.continuous_coe.comp continuous_snd))

private theorem reciprocalParam_chart (v : ℂ × ℂ) :
    reciprocalParam v = (pairChart true true).symm (pairCoords.symm v) := by
  change (flipFun v.1, flipFun v.2) =
    (reciprocal.symm (pairCoords (pairCoords.symm v)).1,
     reciprocal.symm (pairCoords (pairCoords.symm v)).2)
  rw [pairCoords.apply_symm_apply, reciprocal_symm, reciprocal_symm]

private theorem reciprocalParam_U₂ (v : ℂ × ℂ) :
    reciprocalParam v ∈ U₂ ↔ v.2 ≠ 0 := by
  change flipFun (v.2 : P1) ≠ OnePoint.infty ↔ _
  by_cases h : v.2 = 0 <;> simp [flipFun, h]

private theorem reciprocalParam_U₃ (v : ℂ × ℂ) :
    reciprocalParam v ∈ U₃ ↔ v.1 ≠ 0 := by
  change flipFun (v.1 : P1) ≠ OnePoint.infty ↔ _
  by_cases h : v.1 = 0 <;> simp [flipFun, h]

private theorem productSection_apply (v : ℂ × ℂ) (hv : reciprocalParam v ∈ U₂ ⊓ U₃) :
    scalarForm.symm (productSection.val ⟨reciprocalParam v, hv⟩) = v.1⁻¹ * v.2⁻¹ := by
  have h₁ := (reciprocalParam_U₃ v).mp hv.2
  have h₂ := (reciprocalParam_U₂ v).mp hv.1
  change scalarForm.symm (scalarForm (((pairCoords (pairCoords.symm _)).1) *
    ((pairCoords (pairCoords.symm _)).2))) = _
  simp [reciprocalParam, flipFun, h₁, h₂, factorChart, affine_coe]

private noncomputable def sectionInReciprocal (V : Opens Z)
    (s : holomorphicFormSections (n := 2) 0 V) (v : ℂ × ℂ) : ℂ := by
  classical
  exact if h : reciprocalParam v ∈ V then scalarForm.symm (s.val ⟨reciprocalParam v, h⟩) else 0

private theorem sectionInReciprocal_analytic (V : Opens Z)
    (s : holomorphicFormSections (n := 2) 0 V) :
    AnalyticOnNhd ℂ (sectionInReciprocal V s) (reciprocalParam ⁻¹' (V : Set Z)) := by
  intro v hv
  let x := reciprocalParam v
  obtain ⟨W, hx, hWV, g, hchart, hg, hEq⟩ := s.property ⟨x, hv⟩
  let a := chartIndex x.1
  let b := chartIndex x.2
  have hc : chartAt (Model 2) x = pairChart a b := rfl
  have hmem : (pairChart true true).symm (pairCoords.symm v) ∈ (pairChart a b).source := by
    rw [← reciprocalParam_chart, ← hc]
    exact mem_chart_source _ _
  have ht : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ chartAt (Model 2) x (reciprocalParam u)) v := by
    simp only [hc, reciprocalParam_chart]
    exact (pair_transition true true a b (pairCoords.symm v) hmem).comp
      (pairCoords.symm.toContinuousLinearMap.analyticAt _)
  have hgt : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ g (chartAt (Model 2) x (reciprocalParam u))) v :=
    AnalyticAt.comp (f := fun u : ℂ × ℂ ↦ chartAt (Model 2) x (reciprocalParam u)) hg ht
  have hcomp : AnalyticAt ℂ
      (fun u : ℂ × ℂ ↦ scalarForm.symm (g (chartAt (Model 2) x (reciprocalParam u)))) v :=
    (scalarForm.symm.toContinuousLinearMap.analyticAt _).comp hgt
  apply hcomp.congr
  filter_upwards [(W.isOpen.preimage reciprocalParam_continuous).mem_nhds hx] with u hu
  rw [sectionInReciprocal, dif_pos (hWV hu)]
  apply congrArg scalarForm.symm
  simpa only [formInChart_zero] using hEq ⟨reciprocalParam u, hu⟩

private theorem section_does_not_split
    (W : Opens Z) (hW : removed ∈ W)
    (s : holomorphicFormSections (n := 2) 0 (U₂ ⊓ W))
    (t : holomorphicFormSections (n := 2) 0 (U₃ ⊓ W)) :
    ¬ ∀ (p : Z) (hp₂ : p ∈ U₂) (hp₃ : p ∈ U₃) (hpW : p ∈ W),
      s.val ⟨p, ⟨hp₂, hpW⟩⟩ - t.val ⟨p, ⟨hp₃, hpW⟩⟩ =
        productSection.val ⟨p, ⟨hp₂, hp₃⟩⟩ := by
  intro heq
  have hO := W.isOpen.preimage reciprocalParam_continuous
  have h0 : (0 : ℂ × ℂ) ∈ reciprocalParam ⁻¹' (W : Set Z) := by
    change reciprocalParam (0, 0) ∈ W
    rw [reciprocalParam_zero]
    exact hW
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO _ h0
  have hprod : ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r ⊆ reciprocalParam ⁻¹' (W : Set Z) := by
    rw [ball_prod_same]
    exact hsub
  let f := sectionInReciprocal (U₂ ⊓ W) s
  let g := sectionInReciprocal (U₃ ⊓ W) t
  have hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ (ball 0 r \ {0})) :=
    (sectionInReciprocal_analytic _ s).mono fun v hv ↦
      ⟨(reciprocalParam_U₂ v).mpr hv.2.2, hprod ⟨hv.1, hv.2.1⟩⟩
  have hg : AnalyticOnNhd ℂ g ((ball 0 r \ {0}) ×ˢ ball 0 r) :=
    (sectionInReciprocal_analytic _ t).mono fun v hv ↦
      ⟨(reciprocalParam_U₃ v).mpr hv.1.2, hprod ⟨hv.1.1, hv.2⟩⟩
  obtain ⟨z, hz, w, hw, hne⟩ := noSplitting r hr f g hf hg
  have hp₂ : reciprocalParam (z, w) ∈ U₂ := (reciprocalParam_U₂ _).mpr hw.2
  have hp₃ : reciprocalParam (z, w) ∈ U₃ := (reciprocalParam_U₃ _).mpr hz.2
  have hpW : reciprocalParam (z, w) ∈ W := hprod ⟨hz.1, hw.1⟩
  apply hne
  have he := congrArg scalarForm.symm (heq _ hp₂ hp₃ hpW)
  change scalarForm.symm (_ - _) = _ at he
  rw [map_sub] at he
  have hsect := productSection_apply (z, w) ⟨hp₂, hp₃⟩
  rw [hsect] at he
  simpa only [f, g, sectionInReciprocal, dif_pos (show reciprocalParam (z, w) ∈ U₂ ⊓ W from
    ⟨hp₂, hpW⟩), dif_pos (show reciprocalParam (z, w) ∈ U₃ ⊓ W from ⟨hp₃, hpW⟩)] using he

end OMA.HodgeComplement

open OMA.HodgeComplement OMA.S_mo_470937 in
set_option maxHeartbeats 500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470937.main) := by
  intro claim
  letI : HasExt.{0} (AbSheaf Z) :=
    show HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Z)) from inferInstance
  let F : AbSheaf Z := holomorphicForms (n := 2) (X := Z) 0
  have hy := singleton_analytic (n := 2) removed
  have hc := singleton_codim removed
  have hs := (claim (n := 2) (X := Z) {removed} hy 2 1 0 (by decide) hc (by decide)).2
  have hU : (⟨({removed} : Set Z)ᶜ, hy.1.isOpen_compl⟩ : Opens Z) = U₂ ⊔ U₃ :=
    Opens.ext union_eq_complement.symm
  have hsurj : Function.Surjective (hodgeRestriction (n := 2) 1 0 (U₂ ⊔ U₃)) := by
    rw [← hU]
    exact hs
  let a : F.H' 0 (U₂ ⊓ U₃) := Ext.mk₀ ((sectionEquiv F _).symm productSection)
  let c : F.H' 1 (U₂ ⊔ U₃) := (Opens.mayerVietorisSquare U₂ U₃).δ F 0 1 rfl a
  obtain ⟨b, hb⟩ := hsurj c
  obtain ⟨W, i, hW, hWzero⟩ := firstCohomology_locally_zero (T := Z) F removed ⊤ (by simp) b
  let A := U₂ ⊓ W
  let B := U₃ ⊓ W
  let j : A ⊓ B ⟶ U₂ ⊓ U₃ := homOfLE (inf_le_inf inf_le_left inf_le_left)
  let k : A ⊔ B ⟶ U₂ ⊔ U₃ := homOfLE (sup_le_sup inf_le_left inf_le_left)
  let l : A ⊔ B ⟶ W := homOfLE (sup_le inf_le_right inf_le_right)
  let a' : F.H' 0 (A ⊓ B) := (F.cohomologyPresheaf 0).map j.op a
  have hz : (Opens.mayerVietorisSquare A B).δ F 0 1 rfl a' = 0 := by
    change (Opens.mayerVietorisSquare A B).δ F 0 1 rfl
      ((F.cohomologyPresheaf 0).map j.op a) = 0
    rw [boundary_natural F U₂ U₃ A B inf_le_left inf_le_left a]
    change (F.cohomologyPresheaf 1).map k.op c = 0
    rw [← hb]
    change (F.cohomologyPresheaf 1).map k.op
      ((F.cohomologyPresheaf 1).map (homOfLE (le_top : U₂ ⊔ U₃ ≤ ⊤)).op b) = 0
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hh : (homOfLE (le_top : U₂ ⊔ U₃ ≤ ⊤)).op ≫ k.op = i.op ≫ l.op := Subsingleton.elim _ _
    rw [hh, Functor.map_comp, ConcreteCategory.comp_apply, hWzero, map_zero]
  obtain ⟨s, t, heq⟩ := split_of_boundary_zero F A B a' hz
  have ha' : sectionEquiv F (A ⊓ B) (Ext.addEquiv₀ a') = F.obj.map j.op productSection := by
    change sectionEquiv F (A ⊓ B) (Ext.addEquiv₀ ((Ext.mk₀ (freeOpen.map j)).comp
      (Ext.mk₀ ((sectionEquiv F _).symm productSection)) (zero_add 0))) = _
    rw [Ext.mk₀_comp_mk₀]
    change sectionEquiv F (A ⊓ B)
      (Ext.addEquiv₀ (Ext.addEquiv₀.symm (freeOpen.map j ≫ (sectionEquiv F _).symm productSection))) = _
    rw [AddEquiv.apply_symm_apply, sectionEquiv_left]
    exact congrArg (fun q : F.obj.obj (op (U₂ ⊓ U₃)) ↦ F.obj.map j.op q)
      ((sectionEquiv F (U₂ ⊓ U₃)).apply_symm_apply productSection)
  rw [ha'] at heq
  apply section_does_not_split W hW s t
  intro p hp₂ hp₃ hpW
  exact congrArg (fun q : holomorphicFormSections (n := 2) 0 (A ⊓ B) ↦
    q.val ⟨p, ⟨⟨hp₂, hpW⟩, ⟨hp₃, hpW⟩⟩⟩) heq
