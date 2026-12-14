import OMAStatements.S_mo_271883

open OMA.S_mo_271883
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OMA.P_mo_271883

universe u

lemma isUnit_natCast_padicInt (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : ¬ (p ∣ n)) :
    IsUnit (n : PadicInt p) := by
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    exact hn (dvd_zero p)
  rw [PadicInt.isUnit_iff]
  change ‖(n : Padic p)‖ = 1
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn0)]
  have hval : Padic.valuation (n : Padic p) = 0 := by
    rw [Padic.valuation_natCast n]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hn
  rw [hval]
  simp

lemma isNoetherianRing_integralClosure_padicInt (p : ℕ) [Fact p.Prime]
    (K : Type u) [Field K] [Algebra (Padic p) K] [FiniteDimensional (Padic p) K] :
    letI : Algebra (PadicInt p) K :=
      ((algebraMap (Padic p) K).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
    IsNoetherianRing (integralClosure (PadicInt p) K) := by
  letI : Algebra (PadicInt p) K :=
    ((algebraMap (Padic p) K).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
  haveI : IsScalarTower (PadicInt p) (Padic p) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact integralClosure.isNoetherianRing (A := PadicInt p) (K := Padic p) (L := K)

lemma open_eq_univ_of_closedPoint_mem {R : Type u} [CommRing R] [IsLocalRing R]
    {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (hmem : IsLocalRing.closedPoint R ∈ U) :
    U = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨s, hsU, hxs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem hU
  rcases hsU with ⟨g, rfl⟩
  have hg : g ∉ IsLocalRing.maximalIdeal R := hxs.1
  have hgu : IsUnit g := by
    rwa [← IsLocalRing.notMem_maximalIdeal]
  apply hxs.2
  change g ∉ x.asIdeal
  intro hgx
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hgx hgu)

lemma isUnit_of_sub_mem_sq_zero {A : Type u} [CommRing A] {J : Ideal A}
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {a b : A} (ha : IsUnit a) (hab : b - a ∈ J) :
    IsUnit b := by
  rcases ha with ⟨u, rfl⟩
  refine IsUnit.of_mul_eq_one (↑u⁻¹ - ↑u⁻¹ * ↑u⁻¹ * (b - ↑u)) ?_
  have hsq : (b - ↑u) * (b - ↑u) = 0 := hJ _ hab _ hab
  have hu : (↑u : A) * ↑u⁻¹ = 1 := u.mul_inv
  calc
    b * (↑u⁻¹ - ↑u⁻¹ * ↑u⁻¹ * (b - ↑u))
      = (↑u + (b - ↑u)) * (↑u⁻¹ - ↑u⁻¹ * ↑u⁻¹ * (b - ↑u)) := by ring
    _ = ↑u * ↑u⁻¹ + (b - ↑u) * ↑u⁻¹ - (↑u * ↑u⁻¹) * ↑u⁻¹ * (b - ↑u) -
        ↑u⁻¹ * ↑u⁻¹ * ((b - ↑u) * (b - ↑u)) := by ring
    _ = 1 + (b - ↑u) * ↑u⁻¹ - 1 * ↑u⁻¹ * (b - ↑u) - ↑u⁻¹ * ↑u⁻¹ * 0 := by rw [hu, hsq]
    _ = 1 := by ring

lemma tensor_derivation_mem {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] {J : Ideal A}
    (ψ₁ ψ₂ ε : B →ₐ[R] A)
    (h₁ : ∀ b, ψ₁ b - ε b ∈ J) (h₂ : ∀ b, ψ₂ b - ε b ∈ J) (c : B ⊗[R] B) :
    Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) c -
      Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) c ∈ J := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul b₁ b₂ =>
    simp only [Algebra.TensorProduct.lift_tmul]
    have hsplit : ψ₁ b₁ * ψ₂ b₂ - ε b₁ * ε b₂ =
        (ψ₁ b₁ - ε b₁) * ψ₂ b₂ + ε b₁ * (ψ₂ b₂ - ε b₂) := by ring
    rw [hsplit]
    exact J.add_mem (J.mul_mem_right _ (h₁ b₁)) (J.mul_mem_left _ (h₂ b₂))
  | add x y hx hy =>
    simp only [map_add]
    have hsplit : (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) x +
        Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) y) -
        (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) x +
        Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) y) =
        (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) x -
        Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) x) +
        (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) y -
        Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) y) := by ring
    rw [hsplit]
    exact J.add_mem hx hy

lemma tensor_derivation_add {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] {J : Ideal A}
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (ψ₁ ψ₂ ε : B →ₐ[R] A)
    (h₁ : ∀ b, ψ₁ b - ε b ∈ J) (h₂ : ∀ b, ψ₂ b - ε b ∈ J) (c : B ⊗[R] B) :
    Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _) c -
      Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) c =
    (Algebra.TensorProduct.lift ψ₁ ε (fun _ _ => Commute.all _ _) c -
      Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) c) +
    (Algebra.TensorProduct.lift ε ψ₂ (fun _ _ => Commute.all _ _) c -
      Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) c) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul b₁ b₂ =>
    simp only [Algebra.TensorProduct.lift_tmul]
    have hzero : (ψ₁ b₁ - ε b₁) * (ψ₂ b₂ - ε b₂) = 0 := hJ _ (h₁ b₁) _ (h₂ b₂)
    linear_combination hzero
  | add x y hx hy =>
    simp only [map_add]
    linear_combination hx + hy

lemma localization_derivation_add {C A : Type u} [CommRing C] [CommRing A] (f : C)
    {J : Ideal A} (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (α β γ δ : Localization.Away f →+* A)
    (hα : ∀ c : C, α (algebraMap C _ c) - δ (algebraMap C _ c) ∈ J)
    (hβ : ∀ c : C, β (algebraMap C _ c) - δ (algebraMap C _ c) ∈ J)
    (hγ : ∀ c : C, γ (algebraMap C _ c) - δ (algebraMap C _ c) ∈ J)
    (hadd : ∀ c : C, α (algebraMap C _ c) - δ (algebraMap C _ c) =
      (β (algebraMap C _ c) - δ (algebraMap C _ c)) +
      (γ (algebraMap C _ c) - δ (algebraMap C _ c)))
    (t : Localization.Away f) :
    α t - δ t = (β t - δ t) + (γ t - δ t) := by
  have hmem : ∀ (ρ : Localization.Away f →+* A),
      (∀ c : C, ρ (algebraMap C _ c) - δ (algebraMap C _ c) ∈ J) →
      ∀ z, ρ z - δ z ∈ J := by
    intro ρ hρ z
    have hq : (Ideal.Quotient.mk J).comp ρ = (Ideal.Quotient.mk J).comp δ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext c
      change Ideal.Quotient.mk J (ρ (algebraMap C _ c)) =
        Ideal.Quotient.mk J (δ (algebraMap C _ c))
      rw [Ideal.Quotient.eq]
      exact hρ c
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hq z
  obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) t
  have hu : α t - δ t ∈ J := hmem α hα t
  have hv : β t - δ t ∈ J := hmem β hβ t
  have hw : γ t - δ t ∈ J := hmem γ hγ t
  have hαs : α (algebraMap C _ s.1) - δ (algebraMap C _ s.1) ∈ J := hα s.1
  have hβs : β (algebraMap C _ s.1) - δ (algebraMap C _ s.1) ∈ J := hβ s.1
  have hγs : γ (algebraMap C _ s.1) - δ (algebraMap C _ s.1) ∈ J := hγ s.1
  have h_eq : ∀ (ρ : Localization.Away f →+* A),
      ρ t - δ t ∈ J → ρ (algebraMap C _ s.1) - δ (algebraMap C _ s.1) ∈ J →
      ρ (algebraMap C _ c) - δ (algebraMap C _ c) =
        (ρ t - δ t) * δ (algebraMap C _ s.1) +
        δ t * (ρ (algebraMap C _ s.1) - δ (algebraMap C _ s.1)) := by
    intro ρ h1 h2
    have hmul : ρ (algebraMap C _ c) = ρ t * ρ (algebraMap C _ s.1) := by
      rw [← hs, map_mul]
    have hmulδ : δ (algebraMap C _ c) = δ t * δ (algebraMap C _ s.1) := by
      rw [← hs, map_mul]
    have h0 : (ρ t - δ t) * (ρ (algebraMap C _ s.1) - δ (algebraMap C _ s.1)) = 0 :=
      hJ _ h1 _ h2
    rw [hmul, hmulδ]
    linear_combination h0
  have h1 := h_eq α hu hαs
  have h2 := h_eq β hv hβs
  have h3 := h_eq γ hw hγs
  have hprod : ((α t - δ t) - ((β t - δ t) + (γ t - δ t))) * δ (algebraMap C _ s.1) = 0 := by
    linear_combination (hadd c) - h1 + h2 + h3 - δ t * (hadd s.1)
  have hunit : IsUnit (δ (algebraMap C _ s.1)) :=
    (IsLocalization.map_units (Localization.Away f) s).map δ
  have hsub : (α t - δ t) - ((β t - δ t) + (γ t - δ t)) = 0 :=
    hunit.mul_left_eq_zero.mp hprod
  exact sub_eq_zero.mp hsub

lemma away_lift_tensor {R B Aq : Type u} [CommRing R] [CommRing B] [CommRing Aq]
    [Algebra R B] [Algebra R Aq] (f : B ⊗[R] B) {J : Ideal Aq}
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (ε : B →ₐ[R] R)
    (hf_unit : IsUnit (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) f))
    (g₁ g₂ : B →ₐ[R] Aq)
    (hg₁ : ∀ x, g₁ x - (Algebra.ofId R Aq) (ε x) ∈ J)
    (hg₂ : ∀ x, g₂ x - (Algebra.ofId R Aq) (ε x) ∈ J) :
    ∃ L : Localization.Away f →+* Aq,
      L.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
        (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)).toRingHom := by
  let εA : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp ε
  let G : B ⊗[R] B →+* Aq := (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)).toRingHom
  have hGf_unit : IsUnit (G f) := by
    have hεε_f : Algebra.TensorProduct.lift εA εA (fun _ _ => Commute.all _ _) f =
        algebraMap R Aq (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) f) := by
      have hcomp : Algebra.TensorProduct.lift εA εA (fun _ _ => Commute.all _ _) =
          (Algebra.ofId R Aq).comp (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _)) := by
        apply Algebra.TensorProduct.ext <;> ext x <;> simp [εA]
      exact congrArg (fun h => h f) hcomp
    have hdiff : G f - algebraMap R Aq (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) f) ∈ J := by
      rw [← hεε_f]
      exact tensor_derivation_mem g₁ g₂ εA hg₁ hg₂ f
    exact isUnit_of_sub_mem_sq_zero hJ (hf_unit.map (algebraMap R Aq)) hdiff
  exact ⟨IsLocalization.Away.lift f hGf_unit,
    RingHom.ext fun c => IsLocalization.Away.lift_eq f hGf_unit c⟩

lemma tensor_away_derivation_add {R B Aq : Type u} [CommRing R] [CommRing B] [CommRing Aq]
    [Algebra R B] [Algebra R Aq] (f : B ⊗[R] B) {J : Ideal Aq}
    (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0)
    (ε : B →ₐ[R] R)
    (hf_unit : IsUnit (Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _) f))
    (ψ₁ ψ₂ : B →ₐ[R] Aq)
    (hψ₁ : ∀ x, ψ₁ x - (Algebra.ofId R Aq) (ε x) ∈ J)
    (hψ₂ : ∀ x, ψ₂ x - (Algebra.ofId R Aq) (ε x) ∈ J)
    (t : Localization.Away f) :
    ∃ (α β γ δ : Localization.Away f →+* Aq),
      α.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
        (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)).toRingHom ∧
      β.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
        (Algebra.TensorProduct.lift ψ₁ ((Algebra.ofId R Aq).comp ε) (fun _ _ => Commute.all _ _)).toRingHom ∧
      γ.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
        (Algebra.TensorProduct.lift ((Algebra.ofId R Aq).comp ε) ψ₂ (fun _ _ => Commute.all _ _)).toRingHom ∧
      δ.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
        (Algebra.TensorProduct.lift ((Algebra.ofId R Aq).comp ε) ((Algebra.ofId R Aq).comp ε)
          (fun _ _ => Commute.all _ _)).toRingHom ∧
      α t - δ t = (β t - δ t) + (γ t - δ t) := by
  let εA : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp ε
  have hεA : ∀ x, εA x - (Algebra.ofId R Aq) (ε x) ∈ J := fun _ => by simp [εA]
  obtain ⟨α, hα⟩ := away_lift_tensor f hJ ε hf_unit ψ₁ ψ₂ hψ₁ hψ₂
  obtain ⟨β, hβ⟩ := away_lift_tensor f hJ ε hf_unit ψ₁ εA hψ₁ hεA
  obtain ⟨γ, hγ⟩ := away_lift_tensor f hJ ε hf_unit εA ψ₂ hεA hψ₂
  obtain ⟨δ, hδ⟩ := away_lift_tensor f hJ ε hf_unit εA εA hεA hεA
  refine ⟨α, β, γ, δ, hα, hβ, hγ, hδ, ?_⟩
  exact localization_derivation_add f hJ α β γ δ
    (fun c => by
      change (α.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c ∈ J
      rw [hα, hδ]
      exact tensor_derivation_mem ψ₁ ψ₂ εA hψ₁ hψ₂ c)
    (fun c => by
      change (β.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c ∈ J
      rw [hβ, hδ]
      exact tensor_derivation_mem ψ₁ εA εA hψ₁ hεA c)
    (fun c => by
      change (γ.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c ∈ J
      rw [hγ, hδ]
      exact tensor_derivation_mem εA ψ₂ εA hεA hψ₂ c)
    (fun c => by
      change (α.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c =
        ((β.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c) +
        ((γ.comp (algebraMap _ _)) c - (δ.comp (algebraMap _ _)) c)
      rw [hα, hβ, hγ, hδ]
      exact tensor_derivation_add hJ ψ₁ ψ₂ εA hψ₁ hψ₂ c)
    t

end OMA.P_mo_271883

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_271883.main := by
  intro p hp K hK hAlgK hFinK
  letI : Algebra (PadicInt p) K :=
    ((algebraMap (Padic p) K).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
  intro integers R hLocR S generic
  letI : CartesianMonoidalCategory (Over S) := Over.cartesianMonoidalCategory S
  letI : BraidedCategory (Over S) := Over.braidedCategory S
  intro X hGrpX hCommX A
  intro _hSmooth _hSep _hQC _hProp _hGC _hNeron
  intro n hn
  intro k T special specialFiber reduce point identityComponent
  letI : Group (Over.mk (𝟙 S) ⟶ X) := CategoryTheory.Hom.group
  intro ⟨x, hx_tor, hx_ic⟩ ⟨y, hy_tor, hy_ic⟩ hxy
  have hred : reduce x = reduce y := congrArg Subtype.val hxy
  have hspec_eq : special ≫ x.left = special ≫ y.left := by
    have h1 : (reduce x).left ≫ pullback.fst X.hom special =
        (reduce y).left ≫ pullback.fst X.hom special := by
      rw [hred]
    simpa [reduce, pullback.lift_fst] using h1
  -- Reduce to showing z = x * y⁻¹ equals 1
  let z : Over.mk (𝟙 S) ⟶ X := x * y⁻¹
  suffices hz1 : z = 1 by
    apply Subtype.ext
    exact mul_inv_eq_one.mp hz1
  have hcomm : ∀ a b : Over.mk (𝟙 S) ⟶ X, a * b = b * a := by
    letI hCG : CommGroup (Over.mk (𝟙 S) ⟶ X) := CategoryTheory.Hom.commGroup
    intro a b
    exact @mul_comm _ hCG.toCommMonoid.toCommSemigroup.toCommMagma a b
  have hz_tor : z ^ n = 1 := by
    change (x * y⁻¹) ^ n = 1
    have hcomm_xy : Commute x y⁻¹ := hcomm x y⁻¹
    rw [hcomm_xy.mul_pow, hx_tor, inv_pow, hy_tor, inv_one, mul_one]
  have hz_spec : special ≫ z.left = special ≫ (1 : Over.mk (𝟙 S) ⟶ X).left := by
    let sp : Over.mk special ⟶ Over.mk (𝟙 S) := Over.homMk special (Category.comp_id special)
    letI : Group (Over.mk special ⟶ X) := CategoryTheory.Hom.group
    have hpre_mul : ∀ a b : Over.mk (𝟙 S) ⟶ X, sp ≫ (a * b) = (sp ≫ a) * (sp ≫ b) := by
      intro a b
      change sp ≫ (CartesianMonoidalCategory.lift a b ≫ MonObj.mul) =
        CartesianMonoidalCategory.lift (sp ≫ a) (sp ≫ b) ≫ MonObj.mul
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    have hpre_one : sp ≫ (1 : Over.mk (𝟙 S) ⟶ X) = 1 := by
      change sp ≫ (CartesianMonoidalCategory.toUnit _ ≫ MonObj.one) =
        CartesianMonoidalCategory.toUnit _ ≫ MonObj.one
      rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
    have hsp_eq : sp ≫ x = sp ≫ y := Over.OverMorphism.ext hspec_eq
    have hsp_z : sp ≫ z = 1 := by
      have hmul : (sp ≫ z) * (sp ≫ y) = sp ≫ y := by
        rw [← hpre_mul, show z * y = x by simp [z], hsp_eq]
      exact mul_right_cancel (hmul.trans (one_mul _).symm)
    have hsp_z' : sp ≫ z = sp ≫ (1 : Over.mk (𝟙 S) ⟶ X) := hsp_z.trans hpre_one.symm
    exact congrArg CommaMorphism.left hsp_z'
  -- Now work in an affine open neighborhood U of e(s)
  let e : Over.mk (𝟙 S) ⟶ X := 1
  let s : ↥S := IsLocalRing.closedPoint R
  let e_s : ↥X.left := e.left.base s
  obtain ⟨U, hU, heU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := e_s) (by simp)
  let B : Type _ := Γ(X.left, U)
  have hsp_pt : special.base point = s := by
    apply PrimeSpectrum.ext
    change Ideal.comap (IsLocalRing.residue R) (IsLocalRing.maximalIdeal k) =
      IsLocalRing.maximalIdeal R
    rw [IsLocalRing.maximalIdeal_eq_bot (R := k)]
    exact IsLocalRing.ker_residue
  -- Any section w with special ≫ w.left = special ≫ e.left factors through hU.fromSpec
  have hfactor : ∀ w : Over.mk (𝟙 S) ⟶ X, special ≫ w.left = special ≫ e.left →
      Set.range w.left ⊆ Set.range hU.fromSpec := by
    intro w hw
    rw [hU.range_fromSpec]
    have hws : w.left.base s ∈ U := by
      have h1 : w.left.base s = e_s := by
        have : (special ≫ w.left).base point = (special ≫ e.left).base point := by rw [hw]
        simpa [Scheme.Hom.comp_base, TopCat.coe_comp, hsp_pt, e_s] using this
      exact h1 ▸ heU
    have hpre_univ : w.left.base ⁻¹' (U : Set ↥X.left) = Set.univ :=
      OMA.P_mo_271883.open_eq_univ_of_closedPoint_mem (U.isOpen.preimage w.left.continuous) hws
    rintro _ ⟨t, rfl⟩
    have : t ∈ w.left.base ⁻¹' (U : Set ↥X.left) := by rw [hpre_univ]; trivial
    exact this
  let liftToU : ∀ (w : Over.mk (𝟙 S) ⟶ X), special ≫ w.left = special ≫ e.left →
      (S ⟶ Spec (CommRingCat.of B)) :=
    fun w hw => IsOpenImmersion.lift hU.fromSpec w.left (hfactor w hw)
  have liftToU_fac : ∀ (w : Over.mk (𝟙 S) ⟶ X) (hw : special ≫ w.left = special ≫ e.left),
      liftToU w hw ≫ hU.fromSpec = w.left :=
    fun w hw => IsOpenImmersion.lift_fac hU.fromSpec w.left (hfactor w hw)
  -- R-algebra structure on B from hU.fromSpec ≫ X.hom : Spec B ⟶ Spec R
  let algHomRB : R →+* B := (Spec.preimage (hU.fromSpec ≫ X.hom)).hom
  letI : Algebra R B := algHomRB.toAlgebra
  have halg_spec : Spec.map (CommRingCat.ofHom (algebraMap R B)) = hU.fromSpec ≫ X.hom := by
    change Spec.map (Spec.preimage (hU.fromSpec ≫ X.hom)) = hU.fromSpec ≫ X.hom
    exact Spec.map_preimage _
  -- Associated R-algebra hom B →ₐ[R] R for any section w with special ≫ w.left = special ≫ e.left
  let toAlgHom : ∀ (w : Over.mk (𝟙 S) ⟶ X), special ≫ w.left = special ≫ e.left → (B →ₐ[R] R) :=
    fun w hw =>
      { toRingHom := (Spec.preimage (liftToU w hw)).hom
        commutes' := fun r => by
          have h1 : Spec.map (Spec.preimage (liftToU w hw)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R B)) = 𝟙 S := by
            rw [Spec.map_preimage, halg_spec, ← Category.assoc, liftToU_fac w hw, Over.w w]
            rfl
          rw [← Spec.map_comp] at h1
          have h2 : CommRingCat.ofHom (algebraMap R B) ≫ Spec.preimage (liftToU w hw) =
              𝟙 (CommRingCat.of R) := by
            apply Spec.map_injective
            rw [Spec.map_id]
            exact h1
          exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of R => f.hom r) h2 }
  have toAlgHom_spec : ∀ (w : Over.mk (𝟙 S) ⟶ X) (hw : special ≫ w.left = special ≫ e.left),
      Spec.map (CommRingCat.ofHom (toAlgHom w hw).toRingHom) ≫ hU.fromSpec = w.left := by
    intro w hw
    change Spec.map (Spec.preimage (liftToU w hw)) ≫ hU.fromSpec = w.left
    rw [Spec.map_preimage, liftToU_fac w hw]
  -- Morphism j : Spec (B ⊗[R] B) ⟶ X ⊗ X in Over S
  let p₁ : Spec (CommRingCat.of (B ⊗[R] B)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  let p₂ : Spec (CommRingCat.of (B ⊗[R] B)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := B)).toRingHom)
  have hp₁₂ : p₁ ≫ hU.fromSpec ≫ X.hom = p₂ ≫ hU.fromSpec ≫ X.hom := by
    rw [← halg_spec, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    simp [Algebra.TensorProduct.includeLeftRingHom]
  let BB_over : Over S := Over.mk (p₁ ≫ hU.fromSpec ≫ X.hom)
  let j : BB_over ⟶ MonoidalCategory.tensorObj X X :=
    CartesianMonoidalCategory.lift
      (Over.homMk (p₁ ≫ hU.fromSpec) (by simp [BB_over]))
      (Over.homMk (p₂ ≫ hU.fromSpec) (by simpa [BB_over] using hp₁₂.symm))
  -- For any R-algebra Aq and w₁, w₂, lift (ofId ∘ ψ₁, ofId ∘ ψ₂) composed with j equals algebraMap ∘ lift(w₁, w₂)
  have hj_comp : ∀ {Aq : Type _} [CommRing Aq] [Algebra R Aq]
      (w₁ w₂ : Over.mk (𝟙 S) ⟶ X)
      (hw₁ : special ≫ w₁.left = special ≫ e.left)
      (hw₂ : special ≫ w₂.left = special ≫ e.left),
      let ψ₁ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₁ hw₁)
      let ψ₂ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₂ hw₂)
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)).toRingHom) ≫
        j.left =
        Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ (CartesianMonoidalCategory.lift w₁ w₂).left := by
    intro Aq _ _ w₁ w₂ hw₁ hw₂
    let ψ₁ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₁ hw₁)
    let ψ₂ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₂ hw₂)
    let L : B ⊗[R] B →ₐ[R] Aq := Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)
    have hL_p₁ : Spec.map (CommRingCat.ofHom L.toRingHom) ≫ p₁ =
        Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ Spec.map (CommRingCat.ofHom (toAlgHom w₁ hw₁).toRingHom) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext b
      simp [L, ψ₁, Algebra.TensorProduct.includeLeftRingHom]
    have hL_p₂ : Spec.map (CommRingCat.ofHom L.toRingHom) ≫ p₂ =
        Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ Spec.map (CommRingCat.ofHom (toAlgHom w₂ hw₂).toRingHom) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext b
      simp [L, ψ₂]
    have hbase : Spec.map (CommRingCat.ofHom L.toRingHom) ≫ BB_over.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R Aq)) := by
      change Spec.map (CommRingCat.ofHom L.toRingHom) ≫ p₁ ≫ hU.fromSpec ≫ X.hom = _
      rw [← Category.assoc, hL_p₁, Category.assoc,
        ← Category.assoc (Spec.map (CommRingCat.ofHom (toAlgHom w₁ hw₁).toRingHom)),
        toAlgHom_spec w₁ hw₁, Over.w w₁]
      exact Category.comp_id _
    let mL : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Aq))) ⟶ BB_over :=
      Over.homMk (Spec.map (CommRingCat.ofHom L.toRingHom)) hbase
    let mq : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Aq))) ⟶ Over.mk (𝟙 S) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R Aq))) (Category.comp_id _)
    have hOver : mL ≫ j = mq ≫ CartesianMonoidalCategory.lift w₁ w₂ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [j, Category.assoc, CartesianMonoidalCategory.lift_fst]
        apply Over.OverMorphism.ext
        change Spec.map (CommRingCat.ofHom L.toRingHom) ≫ p₁ ≫ hU.fromSpec =
          Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ w₁.left
        rw [← Category.assoc, hL_p₁, Category.assoc, toAlgHom_spec w₁ hw₁]
      · simp only [j, Category.assoc, CartesianMonoidalCategory.lift_snd]
        apply Over.OverMorphism.ext
        change Spec.map (CommRingCat.ofHom L.toRingHom) ≫ p₂ ≫ hU.fromSpec =
          Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ w₂.left
        rw [← Category.assoc, hL_p₂, Category.assoc, toAlgHom_spec w₂ hw₂]
    exact congrArg CommaMorphism.left hOver
  -- Find f ∈ B ⊗[R] B with (ε ⊗ ε)(f) a unit in R and basicOpen f ⊆ (j.left ≫ μ.left)⁻¹ U
  let ε : B →ₐ[R] R := toAlgHom e rfl
  let εε : B ⊗[R] B →ₐ[R] R := Algebra.TensorProduct.lift ε ε (fun _ _ => Commute.all _ _)
  let μ : MonoidalCategory.tensorObj X X ⟶ X := MonObj.mul
  let V : Set (PrimeSpectrum (B ⊗[R] B)) := (j.left ≫ μ.left).base ⁻¹' (U : Set ↥X.left)
  have hV_open : IsOpen V := U.isOpen.preimage (j.left ≫ μ.left).continuous
  have hpt_mem : PrimeSpectrum.comap εε.toRingHom s ∈ V := by
    change (j.left ≫ μ.left).base ((Spec.map (CommRingCat.ofHom εε.toRingHom)).base s) ∈ U
    have hcomp : Spec.map (CommRingCat.ofHom εε.toRingHom) ≫ j.left ≫ μ.left = e.left := by
      rw [← Category.assoc]
      have h1 := hj_comp (Aq := R) e e rfl rfl
      have h2 : Spec.map (CommRingCat.ofHom εε.toRingHom) ≫ j.left =
          (CartesianMonoidalCategory.lift e e).left := by
        simpa [εε, ε, Spec.map_id] using h1
      rw [h2]
      have h3 : CartesianMonoidalCategory.lift e e ≫ μ = e := by
        change e * e = e
        exact mul_one e
      exact congrArg CommaMorphism.left h3
    have hpt : (Spec.map (CommRingCat.ofHom εε.toRingHom) ≫ j.left ≫ μ.left).base s = e_s := by
      rw [hcomp]
    simpa [Scheme.Hom.comp_base, TopCat.coe_comp] using hpt.symm ▸ heU
  obtain ⟨W, hW_basic, hpt_W, hW_V⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpt_mem hV_open
  rcases hW_basic with ⟨f, rfl⟩
  have hf_unit : IsUnit (εε f) := by
    have h1 : εε f ∉ IsLocalRing.maximalIdeal R := hpt_W
    rwa [← IsLocalRing.notMem_maximalIdeal]
  -- Lift loc ≫ j.left ≫ μ.left through hU.fromSpec to get Δ : B →+* Localization.Away f
  let loc : Spec (CommRingCat.of (Localization.Away f)) ⟶ Spec (CommRingCat.of (B ⊗[R] B)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (B ⊗[R] B) (Localization.Away f)))
  have hloc_range : Set.range (loc ≫ j.left ≫ μ.left) ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    have ht : loc.base t ∈ PrimeSpectrum.basicOpen f := by
      change f ∉ Ideal.comap (algebraMap (B ⊗[R] B) (Localization.Away f)) t.asIdeal
      intro hf_mem
      have hu : IsUnit (algebraMap (B ⊗[R] B) (Localization.Away f) f) :=
        IsLocalization.Away.algebraMap_isUnit f
      exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem t.asIdeal hf_mem hu)
    exact hW_V ht
  let m_loc : Spec (CommRingCat.of (Localization.Away f)) ⟶ Spec (CommRingCat.of B) :=
    IsOpenImmersion.lift hU.fromSpec (loc ≫ j.left ≫ μ.left) hloc_range
  let Δ : B →+* Localization.Away f := (Spec.preimage m_loc).hom
  have hΔ_fac : Spec.map (CommRingCat.ofHom Δ) ≫ hU.fromSpec = loc ≫ j.left ≫ μ.left := by
    change Spec.map (Spec.preimage m_loc) ≫ hU.fromSpec = loc ≫ j.left ≫ μ.left
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac hU.fromSpec (loc ≫ j.left ≫ μ.left) hloc_range
  -- Helper: if w₁, w₂ agree with e on special, so does w₁ * w₂
  have hmul_spec : ∀ w₁ w₂ : Over.mk (𝟙 S) ⟶ X,
      special ≫ w₁.left = special ≫ e.left →
      special ≫ w₂.left = special ≫ e.left →
      special ≫ (w₁ * w₂).left = special ≫ e.left := by
    intro w₁ w₂ hw₁ hw₂
    let sp : Over.mk special ⟶ Over.mk (𝟙 S) := Over.homMk special (Category.comp_id special)
    letI : Group (Over.mk special ⟶ X) := CategoryTheory.Hom.group
    have hpre_mul : ∀ a b : Over.mk (𝟙 S) ⟶ X, sp ≫ (a * b) = (sp ≫ a) * (sp ≫ b) := by
      intro a b
      change sp ≫ (CartesianMonoidalCategory.lift a b ≫ MonObj.mul) =
        CartesianMonoidalCategory.lift (sp ≫ a) (sp ≫ b) ≫ MonObj.mul
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    have hpre_one : sp ≫ e = 1 := by
      change sp ≫ (CartesianMonoidalCategory.toUnit _ ≫ MonObj.one) =
        CartesianMonoidalCategory.toUnit _ ≫ MonObj.one
      rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
    have h1 : sp ≫ w₁ = 1 := (Over.OverMorphism.ext hw₁).trans hpre_one
    have h2 : sp ≫ w₂ = 1 := (Over.OverMorphism.ext hw₂).trans hpre_one
    have h12 : sp ≫ (w₁ * w₂) = sp ≫ e := by
      rw [hpre_mul, h1, h2, mul_one, hpre_one]
    exact congrArg CommaMorphism.left h12
  have hpow_spec : ∀ (m : ℕ), special ≫ (z ^ m).left = special ≫ e.left := by
    intro m
    induction m with
    | zero => simp [e]
    | succ m hm =>
      rw [pow_succ]
      exact hmul_spec (z ^ m) z hm hz_spec
  -- Key ring-level compatibility: algebraMap ∘ ψ_{w₁*w₂} = L ∘ Δ
  have hring_mul : ∀ {Aq : Type _} [CommRing Aq] [Algebra R Aq]
      (w₁ w₂ : Over.mk (𝟙 S) ⟶ X)
      (hw₁ : special ≫ w₁.left = special ≫ e.left)
      (hw₂ : special ≫ w₂.left = special ≫ e.left)
      (L : Localization.Away f →+* Aq),
      (let ψ₁ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₁ hw₁)
       let ψ₂ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₂ hw₂)
       L.comp (algebraMap (B ⊗[R] B) (Localization.Away f)) =
         (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)).toRingHom) →
      ∀ b : B, algebraMap R Aq (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂) b) = L (Δ b) := by
    intro Aq _ _ w₁ w₂ hw₁ hw₂ L hL b
    let ψ₁ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₁ hw₁)
    let ψ₂ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₂ hw₂)
    have hL_loc : Spec.map (CommRingCat.ofHom L) ≫ loc =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)).toRingHom) := by
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hL
    have h1 : Spec.map (CommRingCat.ofHom (L.comp Δ)) ≫ hU.fromSpec =
        Spec.map (CommRingCat.ofHom ((algebraMap R Aq).comp (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)).toRingHom)) ≫
          hU.fromSpec := by
      calc
        Spec.map (CommRingCat.ofHom (L.comp Δ)) ≫ hU.fromSpec
          = Spec.map (CommRingCat.ofHom L) ≫ Spec.map (CommRingCat.ofHom Δ) ≫ hU.fromSpec := by
              rw [← Category.assoc, ← Spec.map_comp]; rfl
        _ = Spec.map (CommRingCat.ofHom L) ≫ loc ≫ j.left ≫ μ.left := by rw [hΔ_fac]
        _ = (Spec.map (CommRingCat.ofHom L) ≫ loc) ≫ j.left ≫ μ.left := by
              simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ => Commute.all _ _)).toRingHom) ≫
              j.left) ≫ μ.left := by rw [hL_loc, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ (CartesianMonoidalCategory.lift w₁ w₂).left ≫ μ.left := by
              rw [hj_comp (Aq := Aq) w₁ w₂ hw₁ hw₂, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫ (w₁ * w₂).left := rfl
        _ = Spec.map (CommRingCat.ofHom (algebraMap R Aq)) ≫
              Spec.map (CommRingCat.ofHom (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)).toRingHom) ≫
                hU.fromSpec := by rw [toAlgHom_spec (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)]
        _ = Spec.map (CommRingCat.ofHom ((algebraMap R Aq).comp (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)).toRingHom)) ≫
              hU.fromSpec := by rw [← Category.assoc, ← Spec.map_comp]; rfl
    have h2 : Spec.map (CommRingCat.ofHom (L.comp Δ)) =
        Spec.map (CommRingCat.ofHom ((algebraMap R Aq).comp (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)).toRingHom)) :=
      (cancel_mono hU.fromSpec).mp h1
    have h3 : CommRingCat.ofHom (L.comp Δ) =
        CommRingCat.ofHom ((algebraMap R Aq).comp (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂)).toRingHom) :=
      Spec.map_injective h2
    exact (congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of Aq => f.hom b) h3).symm
  -- Induction on d : ∀ b, φ b - ε b ∈ (maximalIdeal R) ^ d
  let φ : B →ₐ[R] R := toAlgHom z hz_spec
  have hunit_n : IsUnit (n : R) := by
    have hu : IsUnit (n : PadicInt p) := OMA.P_mo_271883.isUnit_natCast_padicInt p n hn
    have hmap : algebraMap (PadicInt p) R (n : PadicInt p) = (n : R) := map_natCast _ n
    rw [← hmap]
    exact hu.map (algebraMap (PadicInt p) R)
  have hmem_pow : ∀ d : ℕ, ∀ b : B, φ b - ε b ∈ (IsLocalRing.maximalIdeal R) ^ d := by
    intro d
    induction d with
    | zero =>
      intro b
      simp
    | succ d hd =>
      cases d with
      | zero =>
        intro b
        rw [pow_one, ← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero]
        have h1 : special ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec =
            special ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ hU.fromSpec := by
          rw [toAlgHom_spec z hz_spec, toAlgHom_spec e rfl, hz_spec]
        have h2 : special ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
            special ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) :=
          (cancel_mono hU.fromSpec).mp (by simpa only [Category.assoc] using h1)
        rw [← Spec.map_comp, ← Spec.map_comp] at h2
        have h3 := Spec.map_injective h2
        exact congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of k => g.hom b) h3
      | succ d' =>
        let m := d' + 1
        let Im : Ideal R := (IsLocalRing.maximalIdeal R) ^ m
        let Im1 : Ideal R := (IsLocalRing.maximalIdeal R) ^ (m + 1)
        let Aq := R ⧸ Im1
        let q : R →+* Aq := Ideal.Quotient.mk Im1
        let J : Ideal Aq := Im.map q
        have hJ_sq : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := by
          intro x hx y hy
          have hxy : x * y ∈ J * J := Ideal.mul_mem_mul hx hy
          have hJJ : J * J = ⊥ := by
            rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
            change Im * Im ≤ Im1
            rw [← pow_add]
            exact Ideal.pow_le_pow_right (by omega)
          rw [hJJ] at hxy
          exact hxy
        have hadd_step : ∀ (w₁ w₂ : Over.mk (𝟙 S) ⟶ X)
            (hw₁ : special ≫ w₁.left = special ≫ e.left)
            (hw₂ : special ≫ w₂.left = special ≫ e.left),
            (∀ b, toAlgHom w₁ hw₁ b - ε b ∈ Im) →
            (∀ b, toAlgHom w₂ hw₂ b - ε b ∈ Im) →
            ∀ b, q (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂) b) - q (ε b) =
              (q (toAlgHom w₁ hw₁ b) - q (ε b)) + (q (toAlgHom w₂ hw₂ b) - q (ε b)) := by
          intro w₁ w₂ hw₁ hw₂ h1 h2 b
          let ψ₁ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₁ hw₁)
          let ψ₂ : B →ₐ[R] Aq := (Algebra.ofId R Aq).comp (toAlgHom w₂ hw₂)
          have hψ₁ : ∀ x, ψ₁ x - (Algebra.ofId R Aq) (ε x) ∈ J := by
            intro x
            change q (toAlgHom w₁ hw₁ x) - q (ε x) ∈ J
            rw [← map_sub]
            exact Ideal.mem_map_of_mem q (h1 x)
          have hψ₂ : ∀ x, ψ₂ x - (Algebra.ofId R Aq) (ε x) ∈ J := by
            intro x
            change q (toAlgHom w₂ hw₂ x) - q (ε x) ∈ J
            rw [← map_sub]
            exact Ideal.mem_map_of_mem q (h2 x)
          obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hloc_eq⟩ :=
            OMA.P_mo_271883.tensor_away_derivation_add f hJ_sq ε hf_unit ψ₁ ψ₂ hψ₁ hψ₂ (Δ b)
          have hαb : q (toAlgHom (w₁ * w₂) (hmul_spec w₁ w₂ hw₁ hw₂) b) = α (Δ b) :=
            hring_mul (Aq := Aq) w₁ w₂ hw₁ hw₂ α hα b
          have hβb : q (toAlgHom w₁ hw₁ b) = β (Δ b) := by
            have : q (toAlgHom (w₁ * e) (hmul_spec w₁ e hw₁ rfl) b) = β (Δ b) :=
              hring_mul (Aq := Aq) w₁ e hw₁ rfl β hβ b
            simpa [e] using this
          have hγb : q (toAlgHom w₂ hw₂ b) = γ (Δ b) := by
            have : q (toAlgHom (e * w₂) (hmul_spec e w₂ rfl hw₂) b) = γ (Δ b) :=
              hring_mul (Aq := Aq) e w₂ rfl hw₂ γ hγ b
            simpa [e] using this
          have hδb : q (ε b) = δ (Δ b) := by
            have : q (toAlgHom (e * e) (hmul_spec e e rfl rfl) b) = δ (Δ b) :=
              hring_mul (Aq := Aq) e e rfl rfl δ hδ b
            simpa [e, ε] using this
          rw [hαb, hβb, hγb, hδb]
          exact hloc_eq
        -- Prove by induction on k : ℕ that toAlgHom (z^k) b - ε b ∈ Im and q(toAlgHom (z^k) b) - q(ε b) = k * (q(φ b) - q(ε b))
        have hpow_lin : ∀ k : ℕ, (∀ b, toAlgHom (z ^ k) (hpow_spec k) b - ε b ∈ Im) ∧
            (∀ b, q (toAlgHom (z ^ k) (hpow_spec k) b) - q (ε b) = (k : Aq) * (q (φ b) - q (ε b))) := by
          intro k
          induction k with
          | zero =>
            refine ⟨fun b => ?_, fun b => ?_⟩
            · have : toAlgHom (z ^ 0) (hpow_spec 0) b = ε b := by simp [e, ε]
              rw [this, sub_self]
              exact Im.zero_mem
            · have : toAlgHom (z ^ 0) (hpow_spec 0) b = ε b := by simp [e, ε]
              rw [this, sub_self, Nat.cast_zero, zero_mul]
          | succ k hk =>
            have hstep : ∀ b, q (toAlgHom (z ^ (k + 1)) (hpow_spec (k + 1)) b) - q (ε b) =
                ((k + 1 : ℕ) : Aq) * (q (φ b) - q (ε b)) := by
              intro b
              have h1 := hadd_step (z ^ k) z (hpow_spec k) hz_spec hk.1 hd b
              have h2 : toAlgHom (z ^ (k + 1)) (hpow_spec (k + 1)) b =
                  toAlgHom (z ^ k * z) (hmul_spec (z ^ k) z (hpow_spec k) hz_spec) b := by
                congr 1
              rw [h2, h1, hk.2 b]
              push_cast
              ring
            refine ⟨fun b => ?_, hstep⟩
            have hmemA : q (toAlgHom (z ^ (k + 1)) (hpow_spec (k + 1)) b - ε b) ∈ J := by
              rw [map_sub, hstep b]
              have hφJ : q (φ b) - q (ε b) ∈ J := by
                rw [← map_sub]
                exact Ideal.mem_map_of_mem q (hd b)
              exact J.mul_mem_left _ hφJ
            -- Pull back membership in J = Im.map q to Im (since Im1 ≤ Im)
            rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hmemA
            rcases hmemA with ⟨r, hrIm, hrq⟩
            have hdiff : toAlgHom (z ^ (k + 1)) (hpow_spec (k + 1)) b - ε b - r ∈ Im1 := by
              rw [← Ideal.Quotient.eq]
              exact hrq.symm
            have hIm1_le : Im1 ≤ Im := Ideal.pow_le_pow_right (Nat.le_succ m)
            have := Im.add_mem (hIm1_le hdiff) hrIm
            simpa [sub_add_cancel] using this
        intro b
        have hzero : ((n : Aq)) * (q (φ b) - q (ε b)) = 0 := by
          rw [← (hpow_lin n).2 b]
          have hzn : toAlgHom (z ^ n) (hpow_spec n) b = ε b := by
            simp only [ε, e, hz_tor]
          rw [hzn, sub_self]
        have hunit_nA : IsUnit (n : Aq) := by
          have : q (n : R) = (n : Aq) := map_natCast q n
          rw [← this]
          exact hunit_n.map q
        have hq_eq : q (φ b) - q (ε b) = 0 := hunit_nA.mul_right_eq_zero.mp hzero
        rw [← Ideal.Quotient.eq]
        exact sub_eq_zero.mp hq_eq
  -- By Krull's intersection theorem, φ = ε
  have : IsNoetherianRing R := OMA.P_mo_271883.isNoetherianRing_integralClosure_padicInt p K
  have hkrull : (⨅ d : ℕ, (IsLocalRing.maximalIdeal R) ^ d) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R) Ideal.IsPrime.ne_top'
  have hφε : φ = ε := by
    apply AlgHom.ext
    intro b
    have hmem_inf : φ b - ε b ∈ ⨅ d : ℕ, (IsLocalRing.maximalIdeal R) ^ d := by
      rw [Ideal.mem_iInf]
      exact fun d => hmem_pow d b
    rw [hkrull, Ideal.mem_bot] at hmem_inf
    exact sub_eq_zero.mp hmem_inf
  -- Conclude z = e = 1
  apply Over.OverMorphism.ext
  rw [← toAlgHom_spec z hz_spec, ← toAlgHom_spec e rfl]
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec =
    Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ hU.fromSpec
  rw [hφε]
