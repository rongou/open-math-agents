import OMAStatements.S_mo_359256

namespace OMA.S_mo_359256.Proof

noncomputable section

private lemma addForm_bijective {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s₀ : Connection S) :
    Function.Bijective (addForm S s₀) := by
  constructor
  · intro P₁ P₂ h
    ext x
    apply S.ι_injective
    have hx : (addForm S s₀ P₁).1 x = (addForm S s₀ P₂).1 x :=
      congrArg (fun c : Connection S => c.1 x) h
    change s₀.1 x + S.ι (P₁ x) = s₀.1 x + S.ι (P₂ x) at hx
    exact add_left_cancel hx
  · intro s
    have hex : ∀ x : T, ∃ v : V, S.ι v = s.1 x - s₀.1 x := fun x =>
      (S.exact (s.1 x - s₀.1 x)).mp (by rw [map_sub, s.2 x, s₀.2 x, sub_self])
    let f : T → V := fun x => Classical.choose (hex x)
    have hf : ∀ x : T, S.ι (f x) = s.1 x - s₀.1 x := fun x => Classical.choose_spec (hex x)
    let P : T →ₗ[R] V :=
      { toFun := f
        map_add' := fun x y => by
          apply S.ι_injective
          rw [map_add, hf, hf, hf, map_add, map_add]
          abel
        map_smul' := fun r x => by
          apply S.ι_injective
          simp only [RingHom.id_apply, map_smul, hf, smul_sub] }
    refine ⟨P, Subtype.ext ?_⟩
    ext x
    change s₀.1 x + S.ι (f x) = s.1 x
    rw [hf x, add_sub_cancel]

private lemma ι_curvature {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) (x y : T) :
    S.ι (curvature S s x y) = ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ :=
  Classical.choose_spec ((S.exact (⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆)).mp (by
    rw [map_sub, S.π.map_lie, s.2 x, s.2 y, s.2 ⁅x, y⁆, sub_self]))

private lemma ι_covariantDeriv {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) (x : T) (v : V) :
    S.ι (covariantDeriv S s x v) = ⁅s.1 x, S.ι v⁆ :=
  Classical.choose_spec ((S.exact ⁅s.1 x, S.ι v⁆).mp (by
    have h0 : S.π (S.ι v) = 0 := (S.exact (S.ι v)).mpr ⟨v, rfl⟩
    rw [S.π.map_lie, h0, lie_zero]))

private lemma isIntegrable_iff_curvature_zero {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) :
    IsIntegrable S s ↔ ∀ x y : T, curvature S s x y = 0 := by
  constructor
  · intro hs x y
    apply S.ι_injective
    rw [ι_curvature, hs x y, sub_self, map_zero]
  · intro hF x y
    have h0 : ⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆ = 0 := by
      rw [← ι_curvature, hF x y, map_zero]
    exact sub_eq_zero.mp h0

private lemma curvature_addForm {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s₀ : Connection S) (hs₀ : IsIntegrable S s₀)
    (P : T →ₗ[R] V) (x y : T) :
    curvature S (addForm S s₀ P) x y =
      covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ := by
  apply S.ι_injective
  rw [ι_curvature]
  change ⁅s₀.1 x + S.ι (P x), s₀.1 y + S.ι (P y)⁆ - (s₀.1 ⁅x, y⁆ + S.ι (P ⁅x, y⁆)) =
    S.ι (covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆)
  simp only [map_add, map_sub, ι_covariantDeriv, S.ι.map_lie, add_lie, lie_add]
  rw [hs₀ x y, ← lie_skew (S.ι (P x)) (s₀.1 y)]
  abel

private lemma isIntegrable_pullbackConnection {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    {S : AtiyahSequence R T A V} (φ : GaugeAut S) (s : Connection S) :
    IsIntegrable S (pullbackConnection φ s) ↔ IsIntegrable S s := by
  constructor
  · intro h x y
    apply φ.toEquiv.symm.injective
    have hxy := h x y
    change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ = φ.toEquiv.symm (s.1 ⁅x, y⁆) at hxy
    rw [← φ.toEquiv.symm.map_lie] at hxy
    exact hxy
  · intro h x y
    change ⁅φ.toEquiv.symm (s.1 x), φ.toEquiv.symm (s.1 y)⁆ = φ.toEquiv.symm (s.1 ⁅x, y⁆)
    rw [← φ.toEquiv.symm.map_lie, h x y]

private lemma trivial_bundle_classification {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) :
    ∃ e : (T →ₗ[R] V) ≃ Connection (trivialAtiyahSequence D),
      ∀ (P : T →ₗ[R] V),
        (∀ x : T, (e P).1 x = (x, P x)) ∧
        (IsIntegrable (trivialAtiyahSequence D) (e P) ↔
          ∀ x y : T,
            D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0) := by
  let S := trivialAtiyahSequence D
  let s₀ : Connection S :=
    ⟨{ toFun := fun x => (x, (0 : V))
       map_add' := fun x y => Prod.ext rfl (add_zero 0).symm
       map_smul' := fun r x => Prod.ext rfl (smul_zero r).symm }, fun _ => rfl⟩
  have hs₀ : IsIntegrable S s₀ := fun x y => by
    apply Prod.ext
    · rfl
    · change D.act x 0 - D.act y 0 + ⁅(0 : V), 0⁆ = 0
      simp
  have hcov : ∀ (x : T) (v : V), covariantDeriv S s₀ x v = D.act x v := fun x v => by
    apply S.ι_injective
    rw [ι_covariantDeriv]
    apply Prod.ext
    · exact lie_zero x
    · change D.act x v - D.act 0 0 + ⁅(0 : V), v⁆ = D.act x v
      simp
  refine ⟨Equiv.ofBijective (addForm S s₀) (addForm_bijective S s₀), fun P => ?_⟩
  constructor
  · intro x
    change (x, (0 : V)) + ((0 : T), P x) = (x, P x)
    exact Prod.ext (add_zero x) (zero_add (P x))
  · change IsIntegrable S (addForm S s₀ P) ↔ _
    rw [isIntegrable_iff_curvature_zero]
    constructor
    · intro h x y
      have hxy := h x y
      rw [curvature_addForm S s₀ hs₀ P x y, hcov, hcov] at hxy
      exact hxy
    · intro h x y
      rw [curvature_addForm S s₀ hs₀ P x y, hcov, hcov]
      exact h x y

private def holonomyHom {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (P : FlatPrincipalBundle Γ G) (p₀ : P.carrier) : Γ →* G where
  toFun γ := Classical.choose (P.rsmul_free_trans p₀ (P.lsmul γ p₀)).exists
  map_one' := by
    have hspec : P.rsmul p₀ (Classical.choose (P.rsmul_free_trans p₀ (P.lsmul 1 p₀)).exists) =
        P.lsmul 1 p₀ :=
      Classical.choose_spec (P.rsmul_free_trans p₀ (P.lsmul 1 p₀)).exists
    have h1 : P.rsmul p₀ 1 = P.lsmul 1 p₀ := by rw [P.rsmul_one, P.lsmul_one]
    exact (P.rsmul_free_trans p₀ (P.lsmul 1 p₀)).unique hspec h1
  map_mul' γ₁ γ₂ := by
    let g₁ := Classical.choose (P.rsmul_free_trans p₀ (P.lsmul γ₁ p₀)).exists
    let g₂ := Classical.choose (P.rsmul_free_trans p₀ (P.lsmul γ₂ p₀)).exists
    have hg₁ : P.rsmul p₀ g₁ = P.lsmul γ₁ p₀ :=
      Classical.choose_spec (P.rsmul_free_trans p₀ (P.lsmul γ₁ p₀)).exists
    have hg₂ : P.rsmul p₀ g₂ = P.lsmul γ₂ p₀ :=
      Classical.choose_spec (P.rsmul_free_trans p₀ (P.lsmul γ₂ p₀)).exists
    have hg₁₂ : P.rsmul p₀ (Classical.choose (P.rsmul_free_trans p₀ (P.lsmul (γ₁ * γ₂) p₀)).exists) =
        P.lsmul (γ₁ * γ₂) p₀ :=
      Classical.choose_spec (P.rsmul_free_trans p₀ (P.lsmul (γ₁ * γ₂) p₀)).exists
    have hprod : P.rsmul p₀ (g₁ * g₂) = P.lsmul (γ₁ * γ₂) p₀ := by
      rw [← P.rsmul_mul, hg₁, ← P.comm, hg₂, ← P.lsmul_mul]
    exact (P.rsmul_free_trans p₀ (P.lsmul (γ₁ * γ₂) p₀)).unique hg₁₂ hprod

private lemma holonomyHom_spec {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (P : FlatPrincipalBundle Γ G) (p₀ : P.carrier) (γ : Γ) :
    P.rsmul p₀ (holonomyHom P p₀ γ) = P.lsmul γ p₀ :=
  Classical.choose_spec (P.rsmul_free_trans p₀ (P.lsmul γ p₀)).exists

private def associatedBundle {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (ρ : Γ →* G) : FlatPrincipalBundle Γ G where
  carrier := G
  nonempty := ⟨1⟩
  rsmul x g := x * g
  rsmul_one := mul_one
  rsmul_mul := mul_assoc
  rsmul_free_trans x y :=
    ⟨x⁻¹ * y, mul_inv_cancel_left x y, fun g hg => by
      have h : x⁻¹ * (x * g) = x⁻¹ * y := congrArg (x⁻¹ * ·) hg
      simpa [mul_assoc] using h⟩
  lsmul γ x := ρ γ * x
  lsmul_one x := by rw [map_one, one_mul]
  lsmul_mul γ₁ γ₂ x := by rw [map_mul, mul_assoc]
  comm γ x g := (mul_assoc (ρ γ) x g).symm

private lemma holonomy_classification (Γ : Type u) (G : Type v) [Group Γ] [Group G] :
    Nonempty (Quotient (flatBundleSetoid Γ G) ≃ Quotient (conjSetoid Γ G)) := by
  let toConj : FlatPrincipalBundle Γ G → Quotient (conjSetoid Γ G) :=
    fun P => Quotient.mk (conjSetoid Γ G) (holonomyHom P (Classical.choice P.nonempty))
  have hto : ∀ P Q : FlatPrincipalBundle Γ G,
      (flatBundleSetoid Γ G).r P Q → toConj P = toConj Q := by
    intro P Q ⟨e, hr, hl⟩
    apply Quotient.sound
    set p₀ := Classical.choice P.nonempty
    set q₀ := Classical.choice Q.nonempty
    obtain ⟨g, hg, _⟩ := Q.rsmul_free_trans q₀ (e p₀)
    refine ⟨g⁻¹, fun γ => ?_⟩
    have hq_spec : Q.rsmul q₀ (holonomyHom Q q₀ γ) = Q.lsmul γ q₀ := holonomyHom_spec Q q₀ γ
    have hp_spec : P.rsmul p₀ (holonomyHom P p₀ γ) = P.lsmul γ p₀ := holonomyHom_spec P p₀ γ
    have hconj : Q.rsmul q₀ (g * holonomyHom P p₀ γ * g⁻¹) = Q.lsmul γ q₀ := by
      have h1 : Q.rsmul (e p₀) g⁻¹ = q₀ := by
        rw [← hg, Q.rsmul_mul, mul_inv_cancel, Q.rsmul_one]
      calc Q.rsmul q₀ (g * holonomyHom P p₀ γ * g⁻¹)
          = Q.rsmul (Q.rsmul (Q.rsmul q₀ g) (holonomyHom P p₀ γ)) g⁻¹ := by
            rw [Q.rsmul_mul, Q.rsmul_mul, mul_assoc]
        _ = Q.rsmul (Q.rsmul (e p₀) (holonomyHom P p₀ γ)) g⁻¹ := by rw [hg]
        _ = Q.rsmul (e (P.rsmul p₀ (holonomyHom P p₀ γ))) g⁻¹ := by rw [← hr]
        _ = Q.rsmul (e (P.lsmul γ p₀)) g⁻¹ := by rw [hp_spec]
        _ = Q.rsmul (Q.lsmul γ (e p₀)) g⁻¹ := by rw [hl]
        _ = Q.lsmul γ (Q.rsmul (e p₀) g⁻¹) := by rw [Q.comm]
        _ = Q.lsmul γ q₀ := by rw [h1]
    have heq : g * holonomyHom P p₀ γ * g⁻¹ = holonomyHom Q q₀ γ :=
      (Q.rsmul_free_trans q₀ (Q.lsmul γ q₀)).unique hconj hq_spec
    rw [← heq]
    simp [mul_assoc]
  let fromConj : (Γ →* G) → Quotient (flatBundleSetoid Γ G) :=
    fun ρ => Quotient.mk (flatBundleSetoid Γ G) (associatedBundle ρ)
  have hfrom : ∀ ρ₁ ρ₂ : Γ →* G,
      (conjSetoid Γ G).r ρ₁ ρ₂ → fromConj ρ₁ = fromConj ρ₂ := by
    intro ρ₁ ρ₂ ⟨g, hg⟩
    apply Quotient.sound
    refine ⟨({ toFun := fun x : G => g⁻¹ * x
               invFun := fun y : G => g * y
               left_inv := fun x : G => mul_inv_cancel_left g x
               right_inv := fun y : G => inv_mul_cancel_left g y } : G ≃ G), ?_, ?_⟩
    · intro (x : G) h
      exact (mul_assoc g⁻¹ x h).symm
    · intro γ (x : G)
      change g⁻¹ * (ρ₁ γ * x) = ρ₂ γ * (g⁻¹ * x)
      rw [hg γ]
      simp [mul_assoc]
  exact ⟨{
    toFun := Quotient.lift toConj hto
    invFun := Quotient.lift fromConj hfrom
    left_inv := fun q => Quotient.inductionOn q fun P => by
      change Quotient.mk (flatBundleSetoid Γ G)
        (associatedBundle (holonomyHom P (Classical.choice P.nonempty))) =
        Quotient.mk (flatBundleSetoid Γ G) P
      apply Quotient.sound
      let p₀ := Classical.choice P.nonempty
      let invMap : P.carrier → G := fun p =>
        Classical.choose (P.rsmul_free_trans p₀ p).exists
      have hinv : ∀ p, P.rsmul p₀ (invMap p) = p := fun p =>
        Classical.choose_spec (P.rsmul_free_trans p₀ p).exists
      refine ⟨({ toFun := fun g : G => P.rsmul p₀ g
                 invFun := invMap
                 left_inv := fun g : G =>
                   (P.rsmul_free_trans p₀ (P.rsmul p₀ g)).unique (hinv (P.rsmul p₀ g)) rfl
                 right_inv := hinv } : G ≃ P.carrier), ?_, ?_⟩
      · intro (g : G) h
        exact (P.rsmul_mul p₀ g h).symm
      · intro γ (g : G)
        change P.rsmul p₀ (holonomyHom P p₀ γ * g) = P.lsmul γ (P.rsmul p₀ g)
        rw [← P.rsmul_mul, holonomyHom_spec, P.comm]
    right_inv := fun q => Quotient.inductionOn q fun ρ => by
      change Quotient.mk (conjSetoid Γ G)
        (holonomyHom (associatedBundle ρ) (Classical.choice (associatedBundle ρ).nonempty)) =
        Quotient.mk (conjSetoid Γ G) ρ
      apply Quotient.sound
      set x₀ : G := Classical.choice (associatedBundle ρ).nonempty
      refine ⟨x₀⁻¹, fun γ => ?_⟩
      have hspec : x₀ * holonomyHom (associatedBundle ρ) x₀ γ = ρ γ * x₀ :=
        holonomyHom_spec (associatedBundle ρ) x₀ γ
      have h1 : x₀⁻¹ * (x₀ * holonomyHom (associatedBundle ρ) x₀ γ) = x₀⁻¹ * (ρ γ * x₀) :=
        congrArg (x₀⁻¹ * ·) hspec
      change holonomyHom (associatedBundle ρ) x₀ γ = x₀⁻¹ * ρ γ * x₀⁻¹⁻¹
      simpa [mul_assoc] using h1
  }⟩

end

end OMA.S_mo_359256.Proof

open OMA.S_mo_359256 in
theorem OMA.solution : type_of% @OMA.S_mo_359256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R T A V _ _ _ _ _ _ _ S s₀
    exact OMA.S_mo_359256.Proof.addForm_bijective S s₀
  · intro R T A V _ _ _ _ _ _ _ S
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.S_mo_359256.Proof.isIntegrable_iff_curvature_zero S
    · intro s₀ hs₀ P
      refine ⟨OMA.S_mo_359256.Proof.curvature_addForm S s₀ hs₀ P, ?_⟩
      rw [OMA.S_mo_359256.Proof.isIntegrable_iff_curvature_zero]
      constructor
      · intro h x y
        rw [← OMA.S_mo_359256.Proof.curvature_addForm S s₀ hs₀ P x y]
        exact h x y
      · intro h x y
        rw [OMA.S_mo_359256.Proof.curvature_addForm S s₀ hs₀ P x y]
        exact h x y
    · intro φ s
      exact OMA.S_mo_359256.Proof.isIntegrable_pullbackConnection φ s
  · intro R T V _ _ _ _ _ D
    exact OMA.S_mo_359256.Proof.trivial_bundle_classification D
  · intro Γ G _ _
    exact OMA.S_mo_359256.Proof.holonomy_classification Γ G
