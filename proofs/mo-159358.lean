import OMAStatements.S_mo_159358

/-
Crux: For every group H : Type with Group H and every h : H, the equivariant
endomorphism of the integral bar resolution that sends each generator
(a, g) with n : ℕ, a : H, and g : Fin n → H to
(a * h⁻¹, fun i => h * g i * h⁻¹) is chain homotopic to the identity.
The augmentation agrees in degree zero, so uniqueness of projective
resolution lifts supplies the homotopy uniformly in all degrees.
-/

open CategoryTheory OMA.S_mo_159358

namespace OMA
namespace Mo159358

noncomputable section

open Rep Finsupp

variable {H : Type} [Group H]

private abbrev conjugate (h : H) : H →* H := (MulAut.conj h).toMonoidHom

private def barConjComponent (h : H) (n : ℕ) :
    Rep.free ℤ H (Fin n → H) ⟶ Rep.free ℤ H (Fin n → H) :=
  Rep.freeLift ℤ H (Rep.free ℤ H (Fin n → H)) fun g => single (conjugate h ∘ g) (MonoidAlgebra.single h⁻¹ 1)

private lemma barConjComponent_apply (h : H) {n : ℕ} (g : Fin n → H) (a : H) (r : ℤ) :
    (barConjComponent h n).hom (single g (MonoidAlgebra.single a r)) =
      single (conjugate h ∘ g) (MonoidAlgebra.single (a * h⁻¹) r) := by
  change (Representation.freeLift (Representation.free ℤ H (Fin n → H))
    (fun x : Fin n → H => single (conjugate h ∘ x) (MonoidAlgebra.single h⁻¹ 1)))
    (single g (MonoidAlgebra.single a r)) = _
  rw [Representation.freeLift_single_single]
  change r • (Representation.free ℤ H (Fin n → H) a
    (single (conjugate h ∘ g) (MonoidAlgebra.single h⁻¹ 1))) = _
  rw [Representation.free_single_single, Finsupp.smul_single, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private lemma barD_apply {n : ℕ} (g : Fin (n + 1) → H) (a : H) :
    (Rep.barComplex.d ℤ H n).hom (single g (MonoidAlgebra.single a 1)) =
      single (fun i => g i.succ) (MonoidAlgebra.single (a * g 0) 1) +
      ∑ j : Fin (n + 1), single (j.contractNth (· * ·) g)
        (MonoidAlgebra.single a ((-1 : ℤ) ^ (j.val + 1))) := by
  have he := Rep.hom_comm_apply (Rep.barComplex.d ℤ H n) a
    (single g (MonoidAlgebra.single 1 1))
  change (Rep.barComplex.d ℤ H n).hom
    (Representation.free ℤ H (Fin (n + 1) → H) a (single g (MonoidAlgebra.single 1 1))) =
    Representation.free ℤ H (Fin n → H) a
      ((Rep.barComplex.d ℤ H n).hom (single g (MonoidAlgebra.single 1 1))) at he
  rw [Rep.barComplex.d_single (k := ℤ) (n := n) g] at he
  simpa only [Representation.free_single_single, mul_one, map_add, map_sum] using he

set_option maxHeartbeats 800000 in
private def barConj (h : H) : Rep.barComplex ℤ H ⟶ Rep.barComplex ℤ H where
  f := barConjComponent h
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Rep.barComplex.d_def]
    apply Rep.free_ext
    intro g
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    rw [barConjComponent_apply h g 1 1, one_mul, barD_apply (conjugate h ∘ g) h⁻¹,
      barD_apply g 1]
    simp only [map_add, map_sum, one_mul]
    have ha : h⁻¹ * conjugate h (g 0) = g 0 * h⁻¹ := by
      change h⁻¹ * (h * g 0 * h⁻¹) = _
      group
    simp only [Function.comp_apply] at ha ⊢
    rw [ha, barConjComponent_apply h (fun i => g i.succ) (g 0) 1]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    rw [barConjComponent_apply h (q.contractNth (· * ·) g) 1 ((-1 : ℤ) ^ (q.val + 1)),
      one_mul, Fin.comp_contractNth _ _ (map_mul (conjugate h))]

set_option maxHeartbeats 600000 in
private lemma barConj_augmentation (h : H) :
    barConj h ≫ (Rep.barResolution ℤ H).π = (Rep.barResolution ℤ H).π := by
  apply HomologicalComplex.to_single_hom_ext
  let A : Rep.free ℤ H (Fin 0 → H) ⟶ trivRep H := (Rep.barResolution ℤ H).π.f 0
  change barConjComponent h 0 ≫ A = A
  apply Rep.free_ext
  intro g
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [barConjComponent_apply h g 1 1, one_mul]
  have hg : conjugate h ∘ g = g := Subsingleton.elim _ _
  rw [hg]
  have he := Rep.hom_comm_apply A h⁻¹ (single g (MonoidAlgebra.single 1 1))
  have hρ : (Rep.free ℤ H (Fin 0 → H)).ρ h⁻¹
      (single g (MonoidAlgebra.single 1 1)) = single g (MonoidAlgebra.single h⁻¹ 1) := by
    change Representation.free ℤ H (Fin 0 → H) h⁻¹
      (single g (MonoidAlgebra.single 1 1)) = _
    rw [Representation.free_single_single, mul_one]
  rw [hρ] at he
  change A.hom (single g (MonoidAlgebra.single h⁻¹ 1)) =
    (trivRep H).ρ h⁻¹ (A.hom (single g (MonoidAlgebra.single 1 1))) at he
  exact he

private def barConjHomotopy (h : H) :
    Homotopy (barConj h) (𝟙 (Rep.barComplex ℤ H)) :=
  ProjectiveResolution.liftHomotopy (𝟙 (trivRep H))
    (P := Rep.barResolution ℤ H) (Q := Rep.barResolution ℤ H)
    (barConj h) (𝟙 _) (by
      have he := (ChainComplex.single₀ (Rep ℤ H)).map_id (trivRep H)
      simpa only [he, Category.comp_id] using! barConj_augmentation h)
    (by simp)


private abbrev barYoneda (H : Type) [Group H] :=
  (linearYoneda ℤ (Rep ℤ H)).obj (trivRep H)

private def cochainConj (h : H) :
    (Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H) ⟶
      (Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H) :=
  (HomologicalComplex.unopFunctor (ModuleCat ℤ) (ComplexShape.down ℕ)).map
    (((barYoneda H).rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map (barConj h)).op

private lemma cochainConj_homology (h : H) (n : ℕ) :
    HomologicalComplex.homologyMap (cochainConj h) n = 𝟙 _ := by
  have ho := ((barYoneda H).rightOp.mapHomotopy (barConjHomotopy h)).unop
  have he := ho.homologyMap_eq n
  let F := (barYoneda H).rightOp.mapHomologicalComplex (ComplexShape.down ℕ)
  let U := HomologicalComplex.unopFunctor (ModuleCat ℤ) (ComplexShape.down ℕ)
  change HomologicalComplex.homologyMap (cochainConj h) n =
    HomologicalComplex.homologyMap (U.map (F.map (𝟙 _)).op) n at he
  rw [F.map_id] at he
  change HomologicalComplex.homologyMap (cochainConj h) n =
    HomologicalComplex.homologyMap (U.map (𝟙 _)) n at he
  rw [U.map_id] at he
  change HomologicalComplex.homologyMap (cochainConj h) n =
    HomologicalComplex.homologyMap (𝟙 ((Rep.barComplex ℤ H).linearYonedaObj ℤ (trivRep H))) n at he
  exact he.trans (HomologicalComplex.homologyMap_id _ _)

set_option maxHeartbeats 800000 in
private lemma cochainConj_compat (h : H) :
    groupCohomology.cochainsMap (conjugate h) (trivResHom (conjugate h)) ≫
        (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom =
      (groupCohomology.inhomogeneousCochainsIso (trivRep H)).hom ≫ cochainConj h := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  ext1 x
  apply Rep.free_ext
  intro g
  change (Rep.freeLift ℤ H (trivRep H) (fun y => x (conjugate h ∘ y))).hom
      (single g (MonoidAlgebra.single 1 1)) =
    (barConjComponent h n ≫ Rep.freeLift ℤ H (trivRep H) x).hom
      (single g (MonoidAlgebra.single 1 1))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [barConjComponent_apply h g 1 1, one_mul]
  change Representation.freeLift (Representation.trivial ℤ H ℤ)
    (fun y => x (conjugate h ∘ y)) (single g (MonoidAlgebra.single 1 1)) =
    Representation.freeLift (Representation.trivial ℤ H ℤ) x
      (single (conjugate h ∘ g) (MonoidAlgebra.single h⁻¹ 1))
  rw [Representation.freeLift_single_single, Representation.freeLift_single_single]
  rfl

set_option maxHeartbeats 600000 in
private theorem inner_on_cohomology (h : H) (n : ℕ) :
    trivCohomMap (conjugate h) n = 𝟙 _ := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n
  let e := groupCohomology.inhomogeneousCochainsIso (trivRep H)
  let a := groupCohomology.cochainsMap (conjugate h) (trivResHom (conjugate h))
  let b := cochainConj h
  change F.map a = 𝟙 _
  apply (cancel_mono (F.mapIso e).hom).1
  change F.map a ≫ F.map e.hom = 𝟙 _ ≫ F.map e.hom
  have hab : a ≫ e.hom = e.hom ≫ b := cochainConj_compat h
  have he : F.map b = 𝟙 _ := cochainConj_homology h n
  have hh := (F.map_comp a e.hom).symm.trans
    ((congrArg (fun f => F.map f) hab).trans (F.map_comp e.hom b))
  exact hh.trans ((congrArg (fun f => F.map e.hom ≫ f) he).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))


private lemma trivMap_id (G : Type) [Group G] (k : ℕ) :
    trivCohomMap (MonoidHom.id G) k = 𝟙 _ := by
  exact groupCohomology.map_id k

private lemma trivMap_comp {A B C : Type} [Group A] [Group B] [Group C]
    (f : B →* C) (g : A →* B) (k : ℕ) :
    trivCohomMap (f.comp g) k = trivCohomMap f k ≫ trivCohomMap g k := by
  exact groupCohomology.map_comp f g (trivResHom f) (trivResHom g) k

variable {G : Type} [Group G]

private abbrev centralizerAt (x : G) := Subgroup.centralizer ({x} : Set G)
private abbrev cohomAt (k : ℕ) (x : G) := groupCohomology (trivRep (centralizerAt x)) k
private abbrev conjugated (h x : G) := h⁻¹ * x * h

private def moveHom (h : G) {x y : G} (e : conjugated h x = y) :
    centralizerAt x →* centralizerAt y :=
  e ▸ conjCentralizerInv G h x

private lemma moveHom_coe (h : G) {x y : G} (e : conjugated h x = y)
    (a : centralizerAt x) : ((moveHom h e a).1 : G) = conjugated h a.1 := by
  cases e
  rfl

private lemma moveHom_comp (h j : G) {x y z : G}
    (e : conjugated h x = y) (d : conjugated j y = z) :
    (moveHom j d).comp (moveHom h e) =
      moveHom (h * j) (x := x) (y := z) (by rw [← d, ← e]; dsimp [conjugated]; group) := by
  ext a
  change ((moveHom j d (moveHom h e a)).1 : G) = (moveHom (h * j) _ a).1
  rw [moveHom_coe, moveHom_coe, moveHom_coe]
  dsimp [conjugated]
  group

private lemma moveHom_stabilizer (h x : G) (e : conjugated h x = x) (k : ℕ) :
    trivCohomMap (moveHom h e) k = 𝟙 _ := by
  have hm : h ∈ centralizerAt x := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have he := congrArg (fun t => h * t) e
    simpa [conjugated, ← mul_assoc] using he.symm
  let h' : centralizerAt x := ⟨h, hm⟩
  have hEq : moveHom h e = conjugate h'⁻¹ := by
    ext a
    rw [moveHom_coe]
    change h⁻¹ * a.1 * h = h⁻¹ * a.1 * (h⁻¹)⁻¹
    rw [inv_inv]
  rw [hEq, inner_on_cohomology]

private lemma invariant_move {k : ℕ} (α : InvCentralizerCohom G k) (h : G)
    {x y : G} (e : conjugated h x = y) :
    trivCohomMap (moveHom h e) k (α.1 y) = α.1 x := by
  cases e
  exact α.2 h x

private lemma invariant_move_nontriv {k : ℕ} (α : InvNonTrivCentralizerCohom G k)
    (h : G) (x y : {x : G // x ≠ 1}) (e : conjugated h x.1 = y.1) :
    trivCohomMap (moveHom h e) k (α.1 y) = α.1 x := by
  obtain ⟨y, hy⟩ := y
  cases e
  exact α.2 h x

private lemma conjugated_eq_one (h x : G) : conjugated h x = 1 ↔ x = 1 := by
  constructor
  · intro he
    have hh := congrArg (fun t => h * t * h⁻¹) he
    simpa [conjugated, mul_assoc] using hh
  · rintro rfl
    simp [conjugated]

private lemma restrict_invariant (k : ℕ) (ξ : groupCohomology (trivRep G) k) :
    resAll G k ξ ∈ InvCentralizerCohom G k := by
  intro h x
  change trivCohomMap (conjCentralizerInv G h x) k
    (trivCohomMap (centralizerAt (conjugated h x)).subtype k ξ) =
    trivCohomMap (centralizerAt x).subtype k ξ
  rw [← ModuleCat.comp_apply, ← trivMap_comp]
  have he : (centralizerAt (conjugated h x)).subtype.comp (conjCentralizerInv G h x) =
      (conjugate h⁻¹).comp (centralizerAt x).subtype := by
    ext a
    change h⁻¹ * a.1 * h = h⁻¹ * a.1 * (h⁻¹)⁻¹
    rw [inv_inv]
  rw [he, trivMap_comp, inner_on_cohomology, Category.id_comp]

private def fromOne (G : Type) [Group G] : G →* centralizerAt (1 : G) where
  toFun a := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr (by simp)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma fromOne_left (G : Type) [Group G] :
    (centralizerAt (1 : G)).subtype.comp (fromOne G) = MonoidHom.id G := rfl

private lemma fromOne_right (G : Type) [Group G] :
    (fromOne G).comp (centralizerAt (1 : G)).subtype = MonoidHom.id _ := by
  ext a
  rfl

private def restriction (G : Type) [Group G] (k : ℕ) :
    groupCohomology (trivRep G) k →+ InvCentralizerCohom G k :=
  (resAll G k).codRestrict _ (restrict_invariant k)

private def atOne (G : Type) [Group G] (k : ℕ) :
    InvCentralizerCohom G k →+ groupCohomology (trivRep G) k where
  toFun α := trivCohomMap (fromOne G) k (α.1 1)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

private lemma atOne_restriction (G : Type) [Group G] (k : ℕ) :
    (atOne G k).comp (restriction G k) = AddMonoidHom.id _ := by
  ext ξ
  change trivCohomMap (fromOne G) k (trivCohomMap (centralizerAt (1 : G)).subtype k ξ) = ξ
  rw [← ModuleCat.comp_apply, ← trivMap_comp, fromOne_left, trivMap_id, ModuleCat.id_apply]

private lemma restriction_atOne_one (k : ℕ) (α : InvCentralizerCohom G k) :
    (restriction G k (atOne G k α)).1 1 = α.1 1 := by
  change trivCohomMap (centralizerAt (1 : G)).subtype k (trivCohomMap (fromOne G) k (α.1 1)) =
    α.1 1
  rw [← ModuleCat.comp_apply, ← trivMap_comp, fromOne_right, trivMap_id, ModuleCat.id_apply]

private def forgetOne (G : Type) [Group G] (k : ℕ) :
    InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k where
  toFun α := ⟨fun x => α.1 x.1, fun h x => α.2 h x.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def fillZero (G : Type) [Group G] (k : ℕ) :
    InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k := by
  classical
  let value (α : InvNonTrivCentralizerCohom G k) (x : G) : cohomAt k x :=
    if hx : x ≠ 1 then α.1 ⟨x, hx⟩ else 0
  have hv (α : InvNonTrivCentralizerCohom G k) : value α ∈ InvCentralizerCohom G k := by
    intro h x
    change trivCohomMap (conjCentralizerInv G h x) k (value α (conjugated h x)) = value α x
    by_cases hx : x = 1
    · have he : conjugated h x = 1 := (conjugated_eq_one h x).2 hx
      simp only [value, dif_neg (not_not_intro hx), dif_neg (not_not_intro he), map_zero]
    · have he : conjugated h x ≠ 1 := fun e => hx ((conjugated_eq_one h x).1 e)
      simpa only [value, dif_pos hx, dif_pos he] using α.2 h ⟨x, hx⟩
  refine { toFun := fun α => ⟨value α, hv α⟩, map_zero' := ?_, map_add' := ?_ }
  · apply Subtype.ext
    funext x
    by_cases hx : x ≠ 1 <;> simp [value, hx]
  · intro α β
    apply Subtype.ext
    funext x
    by_cases hx : x = 1
    · simp [value, hx]
    · simp [value, hx]

private lemma forgetOne_fillZero (G : Type) [Group G] (k : ℕ) :
    (forgetOne G k).comp (fillZero G k) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro α
  apply Subtype.ext
  funext x
  classical
  change (if hx : x.1 ≠ 1 then α.1 ⟨x.1, hx⟩ else 0) = α.1 x
  rw [dif_pos x.2]

private lemma atOne_fillZero (G : Type) [Group G] (k : ℕ)
    (α : InvNonTrivCentralizerCohom G k) : atOne G k (fillZero G k α) = 0 := by
  classical
  change trivCohomMap (fromOne G) k
    (if hx : (1 : G) ≠ 1 then α.1 ⟨1, hx⟩ else 0) = 0
  rw [dif_neg (not_not_intro rfl), map_zero]

private theorem split_result (G : Type) [Group G] (k : ℕ) :
    (∀ ξ : groupCohomology (trivRep G) k, resAll G k ξ ∈ InvCentralizerCohom G k) ∧
      ∃ (Φ : groupCohomology (trivRep G) k →+ InvCentralizerCohom G k)
        (π₁ : InvCentralizerCohom G k →+ groupCohomology (trivRep G) k)
        (Ψ : InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k)
        (σ : InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k),
        (∀ ξ, (Φ ξ).1 = resAll G k ξ) ∧
        π₁.comp Φ = AddMonoidHom.id _ ∧
        Φ.ker = ⊥ ∧
        Ψ.comp σ = AddMonoidHom.id _ ∧
        Function.Surjective Ψ ∧
        Ψ.ker = Φ.range := by
  let Φ := restriction G k
  let π₁ := atOne G k
  let σ := fillZero G k
  let Ψ := (forgetOne G k).comp (AddMonoidHom.id _ - Φ.comp π₁)
  have hπ (ξ : groupCohomology (trivRep G) k) : π₁ (Φ ξ) = ξ :=
    DFunLike.congr_fun (atOne_restriction G k) ξ
  have hΨ (α : InvCentralizerCohom G k) : Ψ α = forgetOne G k (α - Φ (π₁ α)) := rfl
  have hσ : Ψ.comp σ = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro α
    change Ψ (fillZero G k α) = α
    rw [hΨ, show π₁ (fillZero G k α) = 0 from atOne_fillZero G k α, map_zero, sub_zero]
    exact DFunLike.congr_fun (forgetOne_fillZero G k) α
  refine ⟨restrict_invariant k, Φ, π₁, Ψ, σ, fun _ => rfl, atOne_restriction G k,
    Φ.ker_eq_bot (Function.LeftInverse.injective hπ), hσ,
    fun α => ⟨σ α, DFunLike.congr_fun hσ α⟩, ?_⟩
  ext α
  change Ψ α = 0 ↔ ∃ ξ, Φ ξ = α
  constructor
  · intro h
    refine ⟨π₁ α, Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : x = 1
    · subst x
      exact restriction_atOne_one k α
    · have hx' := congrFun (congrArg Subtype.val h) ⟨x, hx⟩
      change α.1 x - (Φ (π₁ α)).1 x = 0 at hx'
      exact (sub_eq_zero.mp hx').symm
  · rintro ⟨ξ, rfl⟩
    rw [hΨ, hπ, sub_self, map_zero]

private lemma mk_conjugated (h x : G) :
    ConjClasses.mk (conjugated h x) = ConjClasses.mk x := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact (isConj_iff.mpr ⟨h⁻¹, by simp [conjugated]⟩).symm

private lemma move_independent (h j : G) {x y : G}
    (e : conjugated h x = y) (d : conjugated j x = y) (k : ℕ) :
    trivCohomMap (moveHom h e) k = trivCohomMap (moveHom j d) k := by
  have ee : conjugated (h⁻¹ * j) y = y := by
    calc
      conjugated (h⁻¹ * j) y = conjugated (h⁻¹ * j) (conjugated h x) := by rw [e]
      _ = conjugated j x := by dsimp [conjugated]; group
      _ = y := d
  have he : moveHom j d = (moveHom (h⁻¹ * j) ee).comp (moveHom h e) := by
    ext a
    change (moveHom j d a).1 = (moveHom (h⁻¹ * j) ee (moveHom h e a)).1
    rw [moveHom_coe, moveHom_coe, moveHom_coe]
    dsimp [conjugated]
    group
  rw [he, trivMap_comp, moveHom_stabilizer, Category.id_comp]

private lemma move_from_class {x y : G} (hc : ConjClasses.mk x = ConjClasses.mk y) :
    ∃ h : G, conjugated h x = y := by
  obtain ⟨h, he⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
  exact ⟨h⁻¹, by simpa [conjugated] using he⟩

private theorem eval_representatives (G : Type) [Group G] (k : ℕ)
    (rep : ConjClasses G → G) (hrep : ∀ c, ConjClasses.mk (rep c) = c) :
    Function.Bijective
      (fun (α : InvCentralizerCohom G k) (c : ConjClasses G) => α.1 (rep c)) := by
  constructor
  · intro α β hαβ
    apply Subtype.ext
    funext x
    obtain ⟨h, he⟩ := move_from_class (hrep (ConjClasses.mk x)).symm
    have hev : α.1 (rep (ConjClasses.mk x)) = β.1 (rep (ConjClasses.mk x)) :=
      congrFun hαβ (ConjClasses.mk x)
    rw [← invariant_move α h he, ← invariant_move β h he, hev]
  · intro β
    have hw (x : G) (c : ConjClasses G) (hc : ConjClasses.mk x = c) :
        ∃ h : G, conjugated h x = rep c := move_from_class (hc.trans (hrep c).symm)
    let b (x : G) (c : ConjClasses G) (hc : ConjClasses.mk x = c) : cohomAt k x :=
      trivCohomMap (moveHom (hw x c hc).choose (hw x c hc).choose_spec) k (β c)
    have hb (x : G) (c : ConjClasses G) (hc : ConjClasses.mk x = c)
        (h : G) (he : conjugated h x = rep c) :
        b x c hc = trivCohomMap (moveHom h he) k (β c) := by
      unfold b
      rw [move_independent _ h _ he k]
    let a (x : G) : cohomAt k x := b x (ConjClasses.mk x) rfl
    have ha (x : G) (c : ConjClasses G) (hc : ConjClasses.mk x = c) : a x = b x c hc := by
      cases hc
      rfl
    have hi : a ∈ InvCentralizerCohom G k := by
      intro h x
      change trivCohomMap (moveHom h (x := x) (y := conjugated h x) rfl) k
        (a (conjugated h x)) = a x
      let c := ConjClasses.mk x
      have hc : ConjClasses.mk (conjugated h x) = c := mk_conjugated h x
      obtain ⟨j, he⟩ := hw (conjugated h x) c hc
      have he' : conjugated (h * j) x = rep c := by
        rw [← he]
        dsimp [conjugated]
        group
      rw [ha (conjugated h x) c hc, hb (conjugated h x) c hc j he, ← ModuleCat.comp_apply,
        ← trivMap_comp, moveHom_comp, ha x c rfl, hb x c rfl (h * j) he']
    refine ⟨⟨a, hi⟩, funext fun c => ?_⟩
    change a (rep c) = β c
    have he : conjugated 1 (rep c) = rep c := by simp [conjugated]
    have hId : moveHom 1 he = MonoidHom.id _ := by
      ext g
      rw [moveHom_coe]
      simp [conjugated]
    rw [ha (rep c) c (hrep c), hb (rep c) c (hrep c) 1 he, hId, trivMap_id, ModuleCat.id_apply]

private theorem eval_nontriv_representatives (G : Type) [Group G] (k : ℕ)
    (rep : ConjClasses G → G) (hrep : ∀ c, ConjClasses.mk (rep c) = c) :
    Function.Bijective
      (fun (α : InvNonTrivCentralizerCohom G k)
        (c : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) =>
        α.1 ⟨rep c.1, fun h => c.2 ((hrep c.1).symm.trans (congrArg ConjClasses.mk h))⟩) := by
  constructor
  · intro α β hαβ
    apply Subtype.ext
    funext x
    have hc : ConjClasses.mk x.1 ≠ ConjClasses.mk 1 := by
      intro he
      exact x.2 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
    let c : {c : ConjClasses G // c ≠ ConjClasses.mk 1} := ⟨ConjClasses.mk x.1, hc⟩
    have hne : rep c.1 ≠ 1 := fun h => c.2 ((hrep c.1).symm.trans (congrArg ConjClasses.mk h))
    let y : {x : G // x ≠ 1} := ⟨rep c.1, hne⟩
    obtain ⟨h, he⟩ := move_from_class (hrep c.1).symm
    have hval : α.1 y = β.1 y := congrFun hαβ c
    exact (invariant_move_nontriv α h x y he).symm.trans
      ((congrArg (fun v => trivCohomMap (moveHom h he) k v) hval).trans
        (invariant_move_nontriv β h x y he))
  · intro β
    classical
    let βall (c : ConjClasses G) : cohomAt k (rep c) :=
      if hc : c ≠ ConjClasses.mk 1 then β ⟨c, hc⟩ else 0
    obtain ⟨α, hα⟩ := (eval_representatives G k rep hrep).surjective βall
    refine ⟨forgetOne G k α, funext fun c => ?_⟩
    change α.1 (rep c.1) = β c
    have he : α.1 (rep c.1) = βall c.1 := congrFun hα c.1
    rw [he]
    exact dif_pos c.2

end

end Mo159358
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_159358.main := by
  refine ⟨fun H _ h k => OMA.Mo159358.inner_on_cohomology h k, ?_, ?_⟩
  · intro G _ _ k
    exact OMA.Mo159358.split_result G k
  · intro G _ _ k rep hrep _
    exact ⟨OMA.Mo159358.eval_representatives G k rep hrep,
      OMA.Mo159358.eval_nontriv_representatives G k rep hrep⟩
