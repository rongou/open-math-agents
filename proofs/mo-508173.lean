import OMAStatements.S_mo_508173

/-!
Crux. Let D be the category of diagrams of finite-dimensional F₂-vector spaces
on the integers with a bottom and a top, whose transition maps are eventually
isomorphisms on both tails. There exists a projective object P of D such that,
for every projective object X of D with at least two distinct endomorphisms,
there exist two distinct morphisms X ⟶ P. For every injective object J of D,
there exists an injective object I of D with at least two distinct
endomorphisms such that every pair of morphisms I ⟶ J are equal.

The constant line serves as P. For J, take the left ray ending strictly
before a lower stabilization bound for J.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped ZeroObject

namespace StableDiagrams

noncomputable section

abbrev K := ZMod 2
abbrev V := FGModuleCat.{0} K
abbrev Index := WithTop (WithBot ℤ)
abbrev Diagram := Index ⥤ V

def point (n : ℤ) : Index := ((n : WithBot ℤ) : Index)

lemma point_le_point {a b : ℤ} : point a ≤ point b ↔ a ≤ b := by
  simp [point]

lemma point_lt_point {a b : ℤ} : point a < point b ↔ a < b := by
  simp [point]

def Tail (n : ℕ) (i j : Index) : Prop :=
  j ≤ point (-(n : ℤ)) ∨ point (n : ℤ) ≤ i

lemma tail_mono {m n : ℕ} (h : m ≤ n) {i j : Index} (ht : Tail n i j) : Tail m i j := by
  rcases ht with h₁ | h₂
  · exact Or.inl (h₁.trans (point_le_point.mpr (by omega)))
  · exact Or.inr ((point_le_point.mpr (by omega)).trans h₂)

def stable : ObjectProperty Diagram :=
  fun F => ∃ n : ℕ, ∀ ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso (F.map f)

abbrev C := stable.FullSubcategory

lemma bound_pair {F G : Diagram} (hF : stable F) (hG : stable G) :
    ∃ n : ℕ, ∀ ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j →
      IsIso (F.map f) ∧ IsIso (G.map f) := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨n, hn⟩ := hG
  exact ⟨max m n, fun {_ _} f ht =>
    ⟨hm f (tail_mono (le_max_left _ _) ht), hn f (tail_mono (le_max_right _ _) ht)⟩⟩

lemma stable_limit {J : Type} [SmallCategory J] {F : J ⥤ Diagram}
    {c : Cone F} (hc : IsLimit c) (n : ℕ)
    (hn : ∀ (a : J) ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso ((F.obj a).map f)) :
    stable c.pt := by
  refine ⟨n, fun {i j} f ht => ?_⟩
  let α : F ⋙ (evaluation Index V).obj i ⟶ F ⋙ (evaluation Index V).obj j :=
    whiskerLeft F ((evaluation Index V).map f)
  haveI (a : J) : IsIso (α.app a) := hn a f ht
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let hi := isLimitOfPreserves ((evaluation Index V).obj i) hc
  let hj := isLimitOfPreserves ((evaluation Index V).obj j) hc
  let e := IsLimit.conePointsIsoOfNatIso hi hj (asIso α)
  have h : c.pt.map f = e.hom := by
    apply hj.hom_ext
    intro a
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    exact (c.π.app a).naturality f
  rw [h]
  infer_instance

lemma stable_colimit {J : Type} [SmallCategory J] {F : J ⥤ Diagram}
    {c : Cocone F} (hc : IsColimit c) (n : ℕ)
    (hn : ∀ (a : J) ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso ((F.obj a).map f)) :
    stable c.pt := by
  refine ⟨n, fun {i j} f ht => ?_⟩
  let α : F ⋙ (evaluation Index V).obj i ⟶ F ⋙ (evaluation Index V).obj j :=
    whiskerLeft F ((evaluation Index V).map f)
  haveI (a : J) : IsIso (α.app a) := hn a f ht
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let hi := isColimitOfPreserves ((evaluation Index V).obj i) hc
  let hj := isColimitOfPreserves ((evaluation Index V).obj j) hc
  let e := IsColimit.coconePointsIsoOfNatIso hi hj (asIso α)
  have h : c.pt.map f = e.hom := by
    apply hi.hom_ext
    intro a
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact ((c.ι.app a).naturality f).symm
  rw [h]
  infer_instance

instance : stable.ContainsZero := by
  refine ⟨⟨0, isZero_zero _, ⟨0, fun {i j} f _ => ?_⟩⟩⟩
  exact (((evaluation Index V).obj i).map_isZero (isZero_zero Diagram)).isIso
    (((evaluation Index V).obj j).map_isZero (isZero_zero Diagram)) _

instance : stable.IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hX, hY⟩
    obtain ⟨n, hn⟩ := bound_pair hX hY
    exact stable_limit hc n (by
      intro a i j g ht
      cases a
      · exact (hn g ht).1
      · exact (hn g ht).2)

instance : stable.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hX, hY⟩
    obtain ⟨n, hn⟩ := bound_pair hX hY
    exact stable_colimit hc n (by
      intro a i j g ht
      cases a
      · exact (hn g ht).1
      · exact (hn g ht).2)

lemma finite_bounds {J : Type} [Finite J] (F : J → Diagram) (hF : ∀ j, stable (F j)) :
    ∃ n : ℕ, ∀ (a : J) ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso ((F a).map f) := by
  classical
  haveI := Fintype.ofFinite J
  choose m hm using hF
  exact ⟨Finset.univ.sup m, fun a {_ _} f ht =>
    hm a f (tail_mono (Finset.le_sup (Finset.mem_univ a)) ht)⟩

instance : stable.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro _ ⟨p⟩
    obtain ⟨n, hn⟩ := finite_bounds p.diag.obj p.prop_diag_obj
    exact stable_limit p.isLimit n hn⟩

instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

instance : stable.ι.PreservesEpimorphisms :=
  stable.preservesEpimorphisms_ι_of_isNormalMonoCategory

instance : stable.ι.PreservesMonomorphisms :=
  stable.preservesMonomorphisms_ι_of_isNormalEpiCategory

lemma essSmall : EssentiallySmall.{0} C :=
  essentiallySmall_of_fully_faithful
    (stable.ι ⋙ (whiskeringRight Index V (SmallModel.{0} V)).obj (equivSmallModel V).functor)

lemma index_cases (x : Index) : x = ⊥ ∨ x = ⊤ ∨ ∃ a : ℤ, x = point a := by
  induction x using WithTop.recTopCoe with
  | top => exact Or.inr (Or.inl rfl)
  | coe x =>
    induction x using WithBot.recBotCoe with
    | bot => exact Or.inl rfl
    | coe x => exact Or.inr (Or.inr ⟨x, rfl⟩)

lemma cutoff (a : Index) :
    ∃ n : ℕ, (a = ⊥ ∨ point (-(n : ℤ)) < a) ∧ (a = ⊤ ∨ a < point (n : ℤ)) := by
  rcases index_cases a with rfl | rfl | ⟨a, rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inr
      (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _))⟩
  · exact ⟨1, Or.inr (by simp [point]), Or.inl rfl⟩
  · refine ⟨a.natAbs + 1, Or.inr (point_lt_point.mpr ?_),
      Or.inr (point_lt_point.mpr ?_)⟩ <;> omega

instance (a b : Index) : Finite (a ⟶ b) := Finite.of_subsingleton

abbrev rawLeft (a : Index) := evaluationLeftAdjoint V a
abbrev rawRight (a : Index) := evaluationRightAdjoint V a

lemma rawLeft_iso (a : Index) (W : V) {i j : Index} (f : i ⟶ j)
    (h : a ≤ j → a ≤ i) : IsIso (((rawLeft a).obj W).map f) := by
  let g : ∐ (fun _ : a ⟶ j => W) ⟶ ∐ (fun _ : a ⟶ i => W) :=
    Sigma.desc (f := fun _ : a ⟶ j => W)
      (fun p => Sigma.ι (fun _ : a ⟶ i => W) (homOfLE (h p.le)))
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro p
    simp [rawLeft, evaluationLeftAdjoint, g]
    congr 1
  · apply Sigma.hom_ext
    intro p
    simp [rawLeft, evaluationLeftAdjoint, g]
    congr 1

lemma rawRight_iso (a : Index) (W : V) {i j : Index} (f : i ⟶ j)
    (h : i ≤ a → j ≤ a) : IsIso (((rawRight a).obj W).map f) := by
  let g : ∏ᶜ (fun _ : j ⟶ a => W) ⟶ ∏ᶜ (fun _ : i ⟶ a => W) :=
    Pi.lift (f := fun _ : i ⟶ a => W)
      (fun p => Pi.π (fun _ : j ⟶ a => W) (homOfLE (h p.le)))
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Pi.hom_ext
    intro p
    simp [rawRight, evaluationRightAdjoint, g]
    congr 1
  · apply Pi.hom_ext
    intro p
    simp [rawRight, evaluationRightAdjoint, g]
    congr 1

lemma left_stable (a : Index) (ha : a ≠ ⊤) (W : V) : stable ((rawLeft a).obj W) := by
  obtain ⟨n, hlo, hhi⟩ := cutoff a
  refine ⟨n, fun {i j} f ht => rawLeft_iso a W f fun h => ?_⟩
  rcases ht with h₁ | h₂
  · rcases hlo with rfl | h₀
    · exact bot_le
    · exact (h₀.not_ge (h.trans h₁)).elim
  · rcases hhi with rfl | h₀
    · exact (ha rfl).elim
    · exact h₀.le.trans h₂

lemma right_stable (a : Index) (ha : a ≠ ⊥) (W : V) : stable ((rawRight a).obj W) := by
  obtain ⟨n, hlo, hhi⟩ := cutoff a
  refine ⟨n, fun {i j} f ht => rawRight_iso a W f fun h => ?_⟩
  rcases ht with h₁ | h₂
  · rcases hlo with rfl | h₀
    · exact (ha rfl).elim
    · exact h₁.trans h₀.le
  · rcases hhi with rfl | h₀
    · exact le_top
    · exact (h₀.not_ge (h₂.trans h)).elim

def left (a : Index) (ha : a ≠ ⊤) : V ⥤ C := stable.lift (rawLeft a) (left_stable a ha)
def right (a : Index) (ha : a ≠ ⊥) : V ⥤ C := stable.lift (rawRight a) (right_stable a ha)

abbrev eval (a : Index) : C ⥤ V := stable.ι ⋙ (evaluation Index V).obj a

def leftAdj (a : Index) (ha : a ≠ ⊤) : left a ha ⊣ eval a :=
  (evaluationAdjunctionRight V a).restrictFullyFaithful
    (FullyFaithful.id V) stable.fullyFaithfulι (Iso.refl _) (Iso.refl _)

def rightAdj (a : Index) (ha : a ≠ ⊥) : eval a ⊣ right a ha :=
  (evaluationAdjunctionLeft V a).restrictFullyFaithful
    stable.fullyFaithfulι (FullyFaithful.id V) (Iso.refl _) (Iso.refl _)

lemma v_projective (W : V) : Projective W :=
  Functor.projective_of_map_projective (forget₂ V (ModuleCat K)) (P := W) inferInstance

lemma v_injective (W : V) : Injective W where
  factors g f _ := by
    have hf : Function.Injective f.hom.hom :=
      (ModuleCat.mono_iff_injective ((forget₂ V (ModuleCat K)).map f)).mp inferInstance
    obtain ⟨r, hr⟩ := f.hom.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨FGModuleCat.ofHom (g.hom.hom.comp r), ?_⟩
    apply FGModuleCat.hom_ext
    exact LinearMap.ext fun x => congrArg g.hom.hom (LinearMap.congr_fun hr x)

instance (a : Index) (ha : a ≠ ⊤) (W : V) : Projective ((left a ha).obj W) :=
  (leftAdj a ha).map_projective W (v_projective W)

instance (a : Index) (ha : a ≠ ⊥) (W : V) : Injective ((right a ha).obj W) :=
  (rightAdj a ha).map_injective W (v_injective W)

def inRay {a : Index} (ha : a ≠ ⊤) (X : C) :
    (left a ha).obj (X.obj.obj a) ⟶ X :=
  stable.homMk ((evaluationAdjunctionRight V a).counit.app X.obj)

def outRay {a : Index} (ha : a ≠ ⊥) (X : C) :
    X ⟶ (right a ha).obj (X.obj.obj a) :=
  stable.homMk ((evaluationAdjunctionLeft V a).unit.app X.obj)

lemma inRay_app {a x : Index} (ha : a ≠ ⊤) (X : C) (f : a ⟶ x) :
    Sigma.ι (fun _ : a ⟶ x => X.obj.obj a) f ≫ (inRay ha X).hom.app x = X.obj.map f := by
  change _ ≫ ((evaluationAdjunctionRight V a).counit.app X.obj).app x = _
  rw [evaluationAdjunctionRight_counit_app_app]
  exact Sigma.ι_desc _ _

lemma outRay_app {a x : Index} (ha : a ≠ ⊥) (X : C) (f : x ⟶ a) :
    (outRay ha X).hom.app x ≫ Pi.π (fun _ : x ⟶ a => X.obj.obj a) f = X.obj.map f := by
  change ((evaluationAdjunctionLeft V a).unit.app X.obj).app x ≫ _ = _
  rw [evaluationAdjunctionLeft_unit_app_app]
  exact Pi.lift_π _ _

abbrev Sample (n : ℕ) := Option (Set.Icc (-(n : ℤ)) (n : ℤ))

instance (n : ℕ) : Finite (Sample n) := by
  haveI : Finite (Set.Icc (-(n : ℤ)) (n : ℤ)) := (Set.finite_Icc _ _).to_subtype
  infer_instance

def lowerSample {n : ℕ} : Sample n → Index
  | none => ⊥
  | some x => point x.val

def upperSample {n : ℕ} : Sample n → Index
  | none => ⊤
  | some x => point x.val

lemma lower_ne_top {n : ℕ} (j : Sample n) : lowerSample j ≠ ⊤ := by
  cases j <;> simp [lowerSample, point]

lemma upper_ne_bot {n : ℕ} (j : Sample n) : upperSample j ≠ ⊥ := by
  cases j <;> simp [upperSample, point]

lemma sample_below (n : ℕ) (x : Index) :
    ∃ j : Sample n, ∃ f : lowerSample j ⟶ x, Tail n (lowerSample j) x ∨ lowerSample j = x := by
  by_cases hlo : x ≤ point (-(n : ℤ))
  · exact ⟨none, homOfLE bot_le, Or.inl (Or.inl hlo)⟩
  by_cases hhi : point (n : ℤ) ≤ x
  · let j : Sample n := some ⟨n, by change _ ∧ _; constructor <;> omega⟩
    exact ⟨j, homOfLE hhi, Or.inl (Or.inr le_rfl)⟩
  rcases index_cases x with rfl | rfl | ⟨a, rfl⟩
  · exact (hlo bot_le).elim
  · exact (hhi le_top).elim
  let j : Sample n := some ⟨a, (not_le.mp (mt point_le_point.mpr hlo)).le,
    (not_le.mp (mt point_le_point.mpr hhi)).le⟩
  exact ⟨j, 𝟙 _, Or.inr rfl⟩

lemma sample_above (n : ℕ) (x : Index) :
    ∃ j : Sample n, ∃ f : x ⟶ upperSample j, Tail n x (upperSample j) ∨ x = upperSample j := by
  by_cases hlo : x ≤ point (-(n : ℤ))
  · let j : Sample n := some ⟨-(n : ℤ), by change _ ∧ _; constructor <;> omega⟩
    exact ⟨j, homOfLE hlo, Or.inl (Or.inl le_rfl)⟩
  by_cases hhi : point (n : ℤ) ≤ x
  · exact ⟨none, homOfLE le_top, Or.inl (Or.inr hhi)⟩
  rcases index_cases x with rfl | rfl | ⟨a, rfl⟩
  · exact (hlo bot_le).elim
  · exact (hhi le_top).elim
  let j : Sample n := some ⟨a, (not_le.mp (mt point_le_point.mpr hlo)).le,
    (not_le.mp (mt point_le_point.mpr hhi)).le⟩
  exact ⟨j, 𝟙 _, Or.inr rfl⟩

lemma sample_iso {n : ℕ} {F : Diagram}
    (hn : ∀ ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso (F.map f))
    {i j : Index} (f : i ⟶ j) (h : Tail n i j ∨ i = j) : IsIso (F.map f) := by
  rcases h with h | rfl
  · exact hn f h
  · rw [Subsingleton.elim f (𝟙 i), CategoryTheory.Functor.map_id]
    infer_instance

abbrev projectiveFamily (X : C) (n : ℕ) (j : Sample n) : C :=
  (left (lowerSample j) (lower_ne_top j)).obj (X.obj.obj (lowerSample j))

abbrev injectiveFamily (X : C) (n : ℕ) (j : Sample n) : C :=
  (right (upperSample j) (upper_ne_bot j)).obj (X.obj.obj (upperSample j))

def presentationMap (X : C) (n : ℕ) : (⨁ projectiveFamily X n) ⟶ X :=
  biproduct.desc (fun j => inRay (lower_ne_top j) X)

def copresentationMap (X : C) (n : ℕ) : X ⟶ (⨁ injectiveFamily X n) :=
  biproduct.lift (fun j => outRay (upper_ne_bot j) X)

lemma presentation_epi (X : C) (n : ℕ)
    (hn : ∀ ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso (X.obj.map f)) :
    Epi (presentationMap X n) := by
  apply stable.ι.epi_of_epi_map
  apply (NatTrans.epi_iff_epi_app (presentationMap X n).hom).mpr
  intro x
  obtain ⟨j, f, hf⟩ := sample_below n x
  haveI := sample_iso hn f hf
  let ι : X.obj.obj (lowerSample j) ⟶ (projectiveFamily X n j).obj.obj x :=
    Sigma.ι (fun _ : lowerSample j ⟶ x => X.obj.obj (lowerSample j)) f
  let p := (biproduct.ι (projectiveFamily X n) j).hom.app x
  have h : (ι ≫ p) ≫ (presentationMap X n).hom.app x = X.obj.map f := by
    rw [Category.assoc]
    have he := congrArg (fun g : (projectiveFamily X n j) ⟶ X => g.hom.app x)
      (biproduct.ι_desc (fun j => inRay (lower_ne_top j) X) j)
    change p ≫ (presentationMap X n).hom.app x = (inRay (lower_ne_top j) X).hom.app x at he
    rw [he]
    exact inRay_app (lower_ne_top j) X f
  exact epi_of_epi_fac h

lemma copresentation_mono (X : C) (n : ℕ)
    (hn : ∀ ⦃i j : Index⦄ (f : i ⟶ j), Tail n i j → IsIso (X.obj.map f)) :
    Mono (copresentationMap X n) := by
  apply stable.ι.mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app (copresentationMap X n).hom).mpr
  intro x
  obtain ⟨j, f, hf⟩ := sample_above n x
  haveI := sample_iso hn f hf
  let π : (injectiveFamily X n j).obj.obj x ⟶ X.obj.obj (upperSample j) :=
    Pi.π (fun _ : x ⟶ upperSample j => X.obj.obj (upperSample j)) f
  let p := (biproduct.π (injectiveFamily X n) j).hom.app x
  have h : (copresentationMap X n).hom.app x ≫ (p ≫ π) = X.obj.map f := by
    rw [← Category.assoc]
    have he := congrArg (fun g : X ⟶ injectiveFamily X n j => g.hom.app x)
      (biproduct.lift_π (fun j => outRay (upper_ne_bot j) X) j)
    change (copresentationMap X n).hom.app x ≫ p = (outRay (upper_ne_bot j) X).hom.app x at he
    rw [he]
    exact outRay_app (upper_ne_bot j) X f
  exact mono_of_mono_fac h

instance : EnoughProjectives C where
  presentation X := by
    obtain ⟨n, hn⟩ := X.property
    haveI (j : Sample n) : Projective (projectiveFamily X n j) :=
      (leftAdj _ (lower_ne_top j)).map_projective _ (v_projective _)
    exact ⟨{ p := ⨁ projectiveFamily X n
             projective := inferInstance
             f := presentationMap X n
             epi := presentation_epi X n hn }⟩

instance : EnoughInjectives C where
  presentation X := by
    obtain ⟨n, hn⟩ := X.property
    haveI (j : Sample n) : Injective (injectiveFamily X n j) :=
      (rightAdj _ (upper_ne_bot j)).map_injective _ (v_injective _)
    exact ⟨{ J := ⨁ injectiveFamily X n
             injective := inferInstance
             f := copresentationMap X n
             mono := copresentation_mono X n hn }⟩

lemma finite_v_hom (U W : V) : Finite (U ⟶ W) := by
  haveI : Finite U := Module.finite_of_finite K
  haveI : Finite W := Module.finite_of_finite K
  exact Finite.of_injective (fun f : U ⟶ W => (f.hom.hom : U → W))
    (fun _ _ h => FGModuleCat.hom_ext (LinearMap.ext (congrFun h)))

lemma finite_hom (X Y : C) : Finite (X ⟶ Y) := by
  obtain ⟨n, hn⟩ := bound_pair X.property Y.property
  let evalHom (f : X ⟶ Y) (j : Sample n) := f.hom.app (lowerSample j)
  haveI (j : Sample n) := finite_v_hom (X.obj.obj (lowerSample j)) (Y.obj.obj (lowerSample j))
  refine Finite.of_injective evalHom fun f g h => stable.hom_ext (NatTrans.ext (funext fun x => ?_))
  obtain ⟨j, p, hp⟩ := sample_below n x
  haveI := sample_iso (fun {_ _} q hq => (hn q hq).1) p hp
  apply (cancel_epi (X.obj.map p)).1
  rw [f.hom.naturality, g.hom.naturality]
  exact congrArg (fun z => z ≫ Y.obj.map p) (congrFun h j)

abbrev line : V := FGModuleCat.of K K

lemma line_id_ne_zero : (𝟙 line : line ⟶ line) ≠ 0 := by
  intro h
  have he := congrArg (fun f : line ⟶ line => f.hom.hom (1 : K)) h
  exact one_ne_zero he

lemma left_map_mono (a : Index) (W : V) {i j : Index} (f : i ⟶ j) :
    Mono (((rawLeft a).obj W).map f) := by
  by_cases hi : a ≤ i
  · haveI := rawLeft_iso a W f (fun _ => hi)
    infer_instance
  · have hz : IsZero (∐ (fun _ : a ⟶ i => W)) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Sigma.hom_ext
      intro p
      exact (hi p.le).elim
    exact ⟨fun g g' _ => hz.eq_of_tgt g g'⟩

lemma projective_top (X : C) [Projective X] (hx : (𝟙 X : X ⟶ X) ≠ 0) :
    (𝟙 (X.obj.obj ⊤) : X.obj.obj ⊤ ⟶ X.obj.obj ⊤) ≠ 0 := by
  intro ht
  obtain ⟨n, hn⟩ := X.property
  haveI := presentation_epi X n hn
  let s := Projective.factorThru (𝟙 X) (presentationMap X n)
  have hst : s.hom.app ⊤ = 0 := ((IsZero.iff_id_eq_zero _).mpr ht).eq_of_src _ _
  have hs : s = 0 := by
    apply biproduct.hom_ext
    intro j
    rw [zero_comp]
    apply stable.hom_ext
    apply NatTrans.ext
    funext i
    let t := (s ≫ biproduct.π (projectiveFamily X n) j).hom
    let f : i ⟶ (⊤ : Index) := homOfLE le_top
    haveI : Mono ((projectiveFamily X n j).obj.map f) := left_map_mono _ _ f
    change t.app i = 0
    apply (cancel_mono ((projectiveFamily X n j).obj.map f)).1
    rw [← t.naturality]
    change X.obj.map f ≫ (s.hom.app ⊤ ≫ _) = 0 ≫ _
    rw [hst, zero_comp, comp_zero, zero_comp]
  have hsf : s ≫ presentationMap X n = 𝟙 X := Projective.factorThru_comp _ _
  rw [hs, zero_comp] at hsf
  exact hx hsf.symm

def constant (W : V) : C :=
  ⟨(Functor.const Index).obj W, ⟨0, fun {_ _} _ _ => inferInstanceAs (IsIso (𝟙 W))⟩⟩

def fromConstant {W : V} {X : C} (g : W ⟶ X.obj.obj ⊥) : constant W ⟶ X :=
  stable.homMk
    { app := fun _ => g ≫ X.obj.map (homOfLE bot_le)
      naturality := by
        intro i j f
        change 𝟙 W ≫ (g ≫ X.obj.map _) = (g ≫ X.obj.map _) ≫ X.obj.map f
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
        congr 2 }

def toConstant {W : V} {X : C} (g : X.obj.obj ⊤ ⟶ W) : X ⟶ constant W :=
  stable.homMk
    { app := fun _ => X.obj.map (homOfLE le_top) ≫ g
      naturality := by
        intro i j f
        change X.obj.map f ≫ (X.obj.map _ ≫ g) = (X.obj.map _ ≫ g) ≫ 𝟙 W
        rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
        congr 2 }

instance (W : V) : Projective (constant W) where
  factors {X Y} g f _ := by
    haveI : Epi (stable.ι.map f) := inferInstance
    haveI : Epi (f.hom.app ⊥) := (NatTrans.epi_iff_epi_app f.hom).mp
      (show Epi (stable.ι.map f) by infer_instance) _
    haveI := v_projective W
    let g₀ : W ⟶ Y.obj.obj (⊥ : Index) := g.hom.app ⊥
    obtain ⟨h, hh⟩ := Projective.factors g₀ (f.hom.app ⊥)
    refine ⟨fromConstant h, stable.hom_ext (NatTrans.ext (funext fun i => ?_))⟩
    let p : (⊥ : Index) ⟶ i := homOfLE bot_le
    change (h ≫ X.obj.map p) ≫ f.hom.app i = g.hom.app i
    rw [Category.assoc, f.hom.naturality, ← Category.assoc, hh]
    change g.hom.app ⊥ ≫ Y.obj.map p = _
    rw [← g.hom.naturality]
    exact Category.id_comp _

lemma hom_to_constant (X : C) [Projective X] (hx : (𝟙 X : X ⟶ X) ≠ 0) :
    Nontrivial (X ⟶ constant line) := by
  have h := projective_top X hx
  let W := X.obj.obj (⊤ : Index)
  have hW : ∃ x : W, x ≠ 0 := by
    by_contra! he
    apply h
    apply FGModuleCat.hom_ext
    exact LinearMap.ext fun x => by simpa using he x
  obtain ⟨x, hx⟩ := hW
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hx
  let g : W ⟶ line := FGModuleCat.ofHom φ
  apply nontrivial_of_ne (toConstant g) 0
  intro he
  have hh := NatTrans.congr_app (congrArg (fun m : X ⟶ constant line => m.hom) he) (⊤ : Index)
  change X.obj.map (homOfLE (le_refl (⊤ : Index))) ≫ g = 0 at hh
  rw [Subsingleton.elim (homOfLE (le_refl (⊤ : Index))) (𝟙 _),
    CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact hφ (congrArg (fun f : W ⟶ line => f.hom.hom x) hh)

lemma right_zero (a : Index) (W : V) (x : Index) (h : a < x) :
    IsZero (((rawRight a).obj W).obj x) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Pi.hom_ext
  intro p
  exact (h.not_ge p.le).elim

lemma right_end_ne_zero (a : Index) (ha : a ≠ ⊥) :
    (𝟙 ((right a ha).obj line) : _ ⟶ _) ≠ 0 := by
  intro he
  let R := ((right a ha).obj line).obj
  have hh : 𝟙 (R.obj a) = 0 :=
    NatTrans.congr_app (congrArg (fun f : (right a ha).obj line ⟶ _ => f.hom) he) a
  let p : R.obj a ⟶ line := Pi.π (fun _ : a ⟶ a => line) (𝟙 a)
  let q : line ⟶ R.obj a := Pi.lift (f := fun _ : a ⟶ a => line) (fun _ => 𝟙 line)
  apply line_id_ne_zero
  have hqp : q ≫ p = 𝟙 line := Pi.lift_π _ _
  calc
    𝟙 line = (q ≫ 𝟙 _) ≫ p := by rw [Category.comp_id, hqp]
    _ = 0 := by rw [hh, comp_zero, zero_comp]

lemma injective_misses (J : C) :
    ∃ I : C, Injective I ∧ (𝟙 I : I ⟶ I) ≠ 0 ∧ Subsingleton (I ⟶ J) := by
  obtain ⟨n, hn⟩ := J.property
  let a := point (-(n : ℤ) - 1)
  let y := point (-(n : ℤ))
  have hay : a < y := point_lt_point.mpr (by omega)
  have ha : a ≠ ⊥ := by simp [a, point]
  refine ⟨(right a ha).obj line, inferInstance, right_end_ne_zero a ha, ?_⟩
  suffices h : ∀ f : (right a ha).obj line ⟶ J, f = 0 by
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  intro f
  apply stable.hom_ext
  apply NatTrans.ext
  funext x
  change f.hom.app x = 0
  by_cases hxa : x ≤ a
  · let p : x ⟶ y := homOfLE (hxa.trans hay.le)
    haveI : IsIso (J.obj.map p) := hn p (Or.inl le_rfl)
    have hzero : f.hom.app y = 0 := (right_zero a line y hay).eq_of_src _ _
    apply (cancel_mono (J.obj.map p)).1
    rw [← f.hom.naturality, hzero, comp_zero, zero_comp]
  · exact (right_zero a line x (lt_of_not_ge hxa)).eq_of_src _ _

lemma no_equivalence : ¬ Nonempty ((isProjective C).FullSubcategory ≌
    (isInjective C).FullSubcategory) := by
  rintro ⟨e⟩
  let P : (isProjective C).FullSubcategory := ⟨constant line, inferInstance⟩
  obtain ⟨I, hI, hi, hz⟩ := injective_misses (e.functor.obj P).obj
  let J : (isInjective C).FullSubcategory := ⟨I, hI⟩
  let Q := e.inverse.obj J
  haveI : Nontrivial (J.obj ⟶ J.obj) := nontrivial_of_ne _ _ hi
  let ej : (J ⟶ J) ≃ (J.obj ⟶ J.obj) := (isInjective C).fullyFaithfulι.homEquiv
  haveI : Nontrivial (J ⟶ J) := ej.nontrivial
  haveI : Nontrivial (Q ⟶ Q) := e.fullyFaithfulInverse.homEquiv.symm.nontrivial
  haveI : Nontrivial (Q.obj ⟶ Q.obj) :=
    (isProjective C).fullyFaithfulι.homEquiv.symm.nontrivial
  have hq : (𝟙 Q.obj : Q.obj ⟶ Q.obj) ≠ 0 := by
    intro h
    haveI : Subsingleton (Q.obj ⟶ Q.obj) := ⟨fun f g =>
      ((IsZero.iff_id_eq_zero _).mpr h).eq_of_src f g⟩
    exact false_of_nontrivial_of_subsingleton (Q.obj ⟶ Q.obj)
  haveI : Projective Q.obj := Q.property
  haveI : Nontrivial (Q.obj ⟶ P.obj) := hom_to_constant Q.obj hq
  let eqp : (Q ⟶ P) ≃ (Q.obj ⟶ P.obj) := (isProjective C).fullyFaithfulι.homEquiv
  haveI : Nontrivial (Q ⟶ P) := eqp.nontrivial
  haveI : Nontrivial (e.functor.obj Q ⟶ e.functor.obj P) :=
    e.fullyFaithfulFunctor.homEquiv.symm.nontrivial
  let ec : (J ⟶ e.functor.obj P) ≃ (e.functor.obj Q ⟶ e.functor.obj P) :=
    (Iso.homCongr (e.counitIso.app J) (Iso.refl _)).symm
  haveI : Nontrivial (J ⟶ e.functor.obj P) := ec.nontrivial
  haveI : Subsingleton (J.obj ⟶ (e.functor.obj P).obj) := hz
  let ef : (J ⟶ e.functor.obj P) ≃ (J.obj ⟶ (e.functor.obj P).obj) :=
    (isInjective C).fullyFaithfulι.homEquiv
  haveI : Subsingleton (J ⟶ e.functor.obj P) := ef.subsingleton
  exact false_of_nontrivial_of_subsingleton (J ⟶ e.functor.obj P)

local instance : EssentiallySmall.{0} C := essSmall

abbrev Lifted.{u,v} : Type u := ULiftHom.{v} (ULift.{u} (SmallModel.{0} C))

instance liftedCategory.{u,v} : Category.{v} (Lifted.{u,v}) :=
  letI : Category.{0} (ULift.{u} (SmallModel.{0} C)) := uliftCategory (SmallModel.{0} C)
  inferInstanceAs (Category.{v} (ULiftHom.{v} (ULift.{u} (SmallModel.{0} C))))

def liftedEquiv.{u,v} : Lifted.{u,v} ≌ C :=
  ((equivSmallModel.{0} C).trans
    (ULiftHomULiftCategory.equiv.{v,u} (SmallModel.{0} C))).symm

lemma liftedSmall.{u,v,s} : EssentiallySmall.{s} (Lifted.{u,v}) :=
  EssentiallySmall.mk' (liftedEquiv.trans ((equivSmallModel.{0} C).trans
    (AsSmall.equiv : SmallModel.{0} C ≌ AsSmall.{s} (SmallModel.{0} C))))

abbrev scalar.{w} : ULift.{w} K →+* K :=
  (ULift.ringEquiv : ULift.{w} K ≃+* K).toRingHom

universe u v w

instance : Preadditive (Lifted.{u,v}) :=
  .ofFullyFaithful liftedEquiv.fullyFaithfulFunctor

instance : liftedEquiv.{u,v}.functor.Additive :=
  liftedEquiv.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : HasFiniteProducts (Lifted.{u,v}) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence liftedEquiv.functor

instance : Abelian (Lifted.{u,v}) := abelianOfEquivalence liftedEquiv.functor

instance : EnoughProjectives (Lifted.{u,v}) :=
  liftedEquiv.enoughProjectives_iff.mpr inferInstance

instance : EnoughInjectives (Lifted.{u,v}) :=
  EnoughInjectives.of_equivalence liftedEquiv.functor

def liftedHomModule (X Y : Lifted.{u,v}) : Module (ULift.{w} K) (X ⟶ Y) :=
  letI : Module (ULift.{w} K) (liftedEquiv.functor.obj X ⟶ liftedEquiv.functor.obj Y) :=
    Module.compHom _ scalar
  letI : SMul (ULift.{w} K) (X ⟶ Y) :=
    ⟨fun r f => liftedEquiv.fullyFaithfulFunctor.preimage (scalar r • liftedEquiv.functor.map f)⟩
  Function.Injective.module (ULift.{w} K) liftedEquiv.functor.mapAddHom
    liftedEquiv.functor.map_injective (fun _ _ => liftedEquiv.fullyFaithfulFunctor.map_preimage _)

lemma lifted_map_smul {X Y : Lifted.{u,v}} (r : ULift.{w} K) (f : X ⟶ Y) :
    letI := liftedHomModule X Y
    liftedEquiv.functor.map (r • f) = scalar r • liftedEquiv.functor.map f :=
  liftedEquiv.fullyFaithfulFunctor.map_preimage _

instance : Linear (ULift.{w} K) (Lifted.{u,v}) where
  homModule := liftedHomModule
  smul_comp X Y Z r f g := by
    apply liftedEquiv.functor.map_injective
    simpa only [Functor.map_comp, lifted_map_smul] using
      Linear.smul_comp _ _ _ (scalar r) (liftedEquiv.functor.map f) (liftedEquiv.functor.map g)
  comp_smul X Y Z f r g := by
    apply liftedEquiv.functor.map_injective
    simpa only [Functor.map_comp, lifted_map_smul] using
      Linear.comp_smul _ _ _ (liftedEquiv.functor.map f) (scalar r) (liftedEquiv.functor.map g)

lemma liftedFinite (X Y : Lifted.{u,v}) : FiniteDimensional (ULift.{w} K) (X ⟶ Y) := by
  haveI := finite_hom (liftedEquiv.functor.obj X) (liftedEquiv.functor.obj Y)
  haveI : Finite (X ⟶ Y) := Finite.of_injective liftedEquiv.functor.map
    liftedEquiv.functor.map_injective
  infer_instance

lemma liftedNoEquivalence : ¬ Nonempty ((isProjective (Lifted.{u,v})).FullSubcategory ≌
    (isInjective (Lifted.{u,v})).FullSubcategory) := by
  rintro ⟨e⟩
  haveI : (isProjective C).IsClosedUnderIsomorphisms := ⟨Projective.of_iso⟩
  haveI : (isInjective C).IsClosedUnderIsomorphisms := ⟨Injective.of_iso⟩
  let ep := liftedEquiv.congrFullSubcategory
    (P := isProjective (Lifted.{u,v})) (Q := isProjective C)
    (funext fun X => propext (liftedEquiv.map_projective_iff X))
  let ei := liftedEquiv.congrFullSubcategory
    (P := isInjective (Lifted.{u,v})) (Q := isInjective C)
    (funext fun X => propext (liftedEquiv.map_injective_iff X))
  exact no_equivalence ⟨ep.symm.trans (e.trans ei)⟩

end
end StableDiagrams

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508173.main) := by
  intro h
  exact StableDiagrams.liftedNoEquivalence
    (@h (ULift StableDiagrams.K) inferInstance StableDiagrams.Lifted inferInstance
      StableDiagrams.liftedSmall inferInstance inferInstance inferInstance inferInstance
      StableDiagrams.liftedFinite)
