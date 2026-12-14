import OMAStatements.S_mo_313369

namespace OMA.S_mo_313369.Proof

open OMA.S_mo_313369

/-! ### Section 1: General Leray `E_2`-Degeneration & Exact `H^1` Splitting -/

section GeneralLeray

variable {k : Type} [Field k] (B : CechBicomplex k)

private def h0Equiv : B.H0Tot ≃ₗ[k] B.E2_00 where
  toFun x :=
    ⟨⟨x.1, by
      have hx : B.totD0 x.1 = 0 := x.2
      exact congrArg Prod.snd hx⟩, by
      apply Subtype.ext
      have hx : B.totD0 x.1 = 0 := x.2
      exact congrArg Prod.fst hx⟩
  invFun y :=
    ⟨y.1.1, by
      change (B.dh0 y.1.1, B.dv0 y.1.1) = (0, 0)
      refine Prod.ext ?_ y.1.2
      exact congrArg Subtype.val y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

private def h2ToE2 : B.H2Tot →ₗ[k] B.E2_11 :=
  Submodule.liftQ (LinearMap.range B.totD1)
    ((Submodule.mkQ (LinearMap.range B.d1_1)).comp (Submodule.mkQ (LinearMap.range B.dv1)))
    (by
      rintro w ⟨⟨y, z⟩, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨Submodule.Quotient.mk (-z), ?_⟩
      change Submodule.Quotient.mk (B.dh1 (-z)) =
        Submodule.Quotient.mk (B.dv1 y - B.dh1 z)
      rw [Submodule.Quotient.eq]
      have h : B.dh1 (-z) - (B.dv1 y - B.dh1 z) = B.dv1 (-y) := by
        simp [map_neg, sub_eq_add_neg, add_comm]
      rw [h]
      exact ⟨-y, rfl⟩)

private def e1ToH2 : B.E1_11 →ₗ[k] B.H2Tot :=
  Submodule.liftQ (LinearMap.range B.dv1) (Submodule.mkQ (LinearMap.range B.totD1))
    (by
      rintro w ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨(y, 0), ?_⟩
      simp [CechBicomplex.totD1])

private def e2ToH2 : B.E2_11 →ₗ[k] B.H2Tot :=
  Submodule.liftQ (LinearMap.range B.d1_1) (e1ToH2 B)
    (by
      rintro q ⟨u, rfl⟩
      refine Submodule.Quotient.induction_on _ u fun z => ?_
      simp only [LinearMap.mem_ker]
      change Submodule.Quotient.mk (B.dh1 z) = (0 : B.H2Tot)
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(0, -z), ?_⟩
      simp [CechBicomplex.totD1])

private def h2Equiv : B.H2Tot ≃ₗ[k] B.E2_11 :=
  LinearEquiv.ofLinearMap (h2ToE2 B) (e2ToH2 B)
    (by
      apply LinearMap.ext
      intro q
      refine Submodule.Quotient.induction_on _ q fun u => ?_
      refine Submodule.Quotient.induction_on _ u fun w => ?_
      rfl)
    (by
      apply LinearMap.ext
      intro q
      refine Submodule.Quotient.induction_on _ q fun w => ?_
      rfl)

private def lerayIotaRaw : B.E1_10 →ₗ[k] B.H1Tot where
  toFun y :=
    Submodule.Quotient.mk ⟨(y.1, 0), by
      change B.dv1 y.1 - B.dh1 0 = 0
      rw [y.2, map_zero, sub_self]⟩
  map_add' y₁ y₂ := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1; apply Subtype.ext; ext <;> simp
  map_smul' c y := by
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext; ext <;> simp

private def lerayIota : B.E2_10 →ₗ[k] B.H1Tot :=
  Submodule.liftQ (LinearMap.range B.d1_0) (lerayIotaRaw B)
    (by
      rintro y ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, lerayIotaRaw, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      refine ⟨x.1, ?_⟩
      change (B.dh0 x.1, B.dv0 x.1) = (B.dh0 x.1, 0)
      rw [x.2])

private def lerayPiRaw : LinearMap.ker B.totD1 →ₗ[k] B.E2_01 where
  toFun yz :=
    ⟨Submodule.Quotient.mk yz.1.2, by
      change Submodule.Quotient.mk (B.dh1 yz.1.2) = (0 : B.E1_11)
      rw [Submodule.Quotient.mk_eq_zero]
      have h : B.dv1 yz.1.1 - B.dh1 yz.1.2 = 0 := yz.2
      exact ⟨yz.1.1, sub_eq_zero.mp h⟩⟩
  map_add' a b := by apply Subtype.ext; rfl
  map_smul' c a := by apply Subtype.ext; rfl

private def lerayPi : B.H1Tot →ₗ[k] B.E2_01 :=
  Submodule.liftQ
    ((LinearMap.range B.totD0).comap (LinearMap.ker B.totD1).subtype)
    (lerayPiRaw B)
    (by
      rintro yz ⟨x, hx⟩
      simp only [LinearMap.mem_ker, lerayPiRaw, LinearMap.coe_mk, AddHom.coe_mk]
      apply Subtype.ext
      change Submodule.Quotient.mk yz.1.2 = (0 : B.E1_01)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, congrArg Prod.snd hx⟩)

private lemma lerayIota_injective : Function.Injective (lerayIota B) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  refine Submodule.Quotient.induction_on _ q (fun y hy => ?_) hq
  simp only [LinearMap.mem_ker, lerayIota, Submodule.liftQ_apply, lerayIotaRaw,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype] at hy
  rcases hy with ⟨x, hx⟩
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨x, congrArg Prod.snd hx⟩, ?_⟩
  apply Subtype.ext
  exact congrArg Prod.fst hx

private lemma lerayPi_surjective : Function.Surjective (lerayPi B) := by
  rintro ⟨q, hq⟩
  refine Submodule.Quotient.induction_on _ q (fun z hz => ?_) hq
  have hmem : B.dh1 z ∈ LinearMap.range B.dv1 := by
    have h0 : Submodule.Quotient.mk (B.dh1 z) = (0 : B.E1_11) := hz
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  rcases hmem with ⟨y, hy⟩
  refine ⟨Submodule.Quotient.mk ⟨(y, z), sub_eq_zero.mpr hy⟩, ?_⟩
  apply Subtype.ext
  rfl

private lemma leray_exact : LinearMap.range (lerayIota B) = LinearMap.ker (lerayPi B) := by
  ext a
  constructor
  · rintro ⟨q, rfl⟩
    refine Submodule.Quotient.induction_on _ q fun y => ?_
    simp only [LinearMap.mem_ker, lerayIota, lerayPi, Submodule.liftQ_apply,
      lerayIotaRaw, lerayPiRaw, LinearMap.coe_mk, AddHom.coe_mk]
    apply Subtype.ext
    rfl
  · intro ha
    refine Submodule.Quotient.induction_on _ a (fun yz hyz => ?_) ha
    simp only [LinearMap.mem_ker, lerayPi, Submodule.liftQ_apply, lerayPiRaw,
      LinearMap.coe_mk, AddHom.coe_mk] at hyz
    have hz0 : Submodule.Quotient.mk yz.1.2 = (0 : B.E1_01) := congrArg Subtype.val hyz
    rcases (Submodule.Quotient.mk_eq_zero _).mp hz0 with ⟨x, hx⟩
    have hy' : B.dv1 (yz.1.1 - B.dh0 x) = 0 := by
      have hcomm := LinearMap.congr_fun B.comm x
      simp only [LinearMap.comp_apply] at hcomm
      have htot : B.dv1 yz.1.1 - B.dh1 yz.1.2 = 0 := yz.2
      rw [map_sub, hcomm, hx]
      exact htot
    refine ⟨Submodule.Quotient.mk ⟨yz.1.1 - B.dh0 x, hy'⟩, ?_⟩
    simp only [lerayIota, Submodule.liftQ_apply, lerayIotaRaw, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    apply Prod.ext
    · change B.dh0 (-x) = (yz.1.1 - B.dh0 x) - yz.1.1
      simp [map_neg]
    · change B.dv0 (-x) = 0 - yz.1.2
      simp [map_neg, hx]

private lemma ses_split {A M C : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup M] [Module k M] [AddCommGroup C] [Module k C]
    (ι : A →ₗ[k] M) (π : M →ₗ[k] C)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π) :
    Nonempty (M ≃ₗ[k] A × C) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker π)
  have eA : A ≃ₗ[k] LinearMap.ker π :=
    (LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hex)
  let πW : W →ₗ[k] C := π.comp W.subtype
  have hπW_inj : Function.Injective πW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, hw⟩ h0
    have hker : w ∈ LinearMap.ker π := h0
    have hbot : w ∈ LinearMap.ker π ⊓ W := ⟨hker, hw⟩
    rw [hW.inf_eq_bot] at hbot
    exact Subtype.ext hbot
  have hπW_surj : Function.Surjective πW := by
    intro c
    rcases hπ c with ⟨m, rfl⟩
    have hmem : m ∈ LinearMap.ker π ⊔ W := by rw [hW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    simp only [πW, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
    have hu0 : π u = 0 := hu
    rw [hu0, zero_add]
  let eW : W ≃ₗ[k] C := LinearEquiv.ofBijective πW ⟨hπW_inj, hπW_surj⟩
  let eProd : (LinearMap.ker π × W) ≃ₗ[k] M := Submodule.prodEquivOfIsCompl _ _ hW
  exact ⟨eProd.symm.trans (eA.symm.prodCongr eW)⟩

private lemma part1 :
    Nonempty (B.H0Tot ≃ₗ[k] B.E2_00) ∧
    Nonempty (B.H2Tot ≃ₗ[k] B.E2_11) ∧
    (∃ (ι : B.E2_10 →ₗ[k] B.H1Tot) (π : B.H1Tot →ₗ[k] B.E2_01),
      Function.Injective ι ∧ Function.Surjective π ∧
      LinearMap.range ι = LinearMap.ker π) ∧
    Nonempty (B.H1Tot ≃ₗ[k] B.E2_10 × B.E2_01) :=
  ⟨⟨h0Equiv B⟩, ⟨h2Equiv B⟩,
   ⟨lerayIota B, lerayPi B, lerayIota_injective B, lerayPi_surjective B, leray_exact B⟩,
   ses_split (lerayIota B) (lerayPi B) (lerayIota_injective B) (lerayPi_surjective B)
     (leray_exact B)⟩

end GeneralLeray

/-! ### Section 2: Direct Sum Compatibility for `E_2^{1,0}` and `E_2^{0,1}` -/

section DirectSum

variable {k : Type} [Field k] (B₁ B₂ : CechBicomplex k)

private def dsE2_10Equiv : (B₁.directSum B₂).E2_10 ≃ₗ[k] B₁.E2_10 × B₂.E2_10 := by
  let fwdRaw : (B₁.directSum B₂).E1_10 →ₗ[k] B₁.E2_10 × B₂.E2_10 :=
    { toFun := fun y =>
        (Submodule.Quotient.mk ⟨y.1.1, congrArg Prod.fst y.2⟩,
         Submodule.Quotient.mk ⟨y.1.2, congrArg Prod.snd y.2⟩)
      map_add' := fun a b => by ext <;> rfl
      map_smul' := fun c a => by ext <;> rfl }
  let fwd : (B₁.directSum B₂).E2_10 →ₗ[k] B₁.E2_10 × B₂.E2_10 :=
    Submodule.liftQ (LinearMap.range (B₁.directSum B₂).d1_0) fwdRaw (by
      rintro y ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, fwdRaw, LinearMap.coe_mk, AddHom.coe_mk]
      apply Prod.ext
      · change Submodule.Quotient.mk (B₁.d1_0 ⟨x.1.1, congrArg Prod.fst x.2⟩) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨_, rfl⟩
      · change Submodule.Quotient.mk (B₂.d1_0 ⟨x.1.2, congrArg Prod.snd x.2⟩) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨_, rfl⟩)
  let bwd1 : B₁.E2_10 →ₗ[k] (B₁.directSum B₂).E2_10 :=
    Submodule.liftQ (LinearMap.range B₁.d1_0)
      { toFun := fun y₁ =>
          Submodule.Quotient.mk ⟨(y₁.1, 0), Prod.ext y₁.2 (map_zero B₂.dv1)⟩
        map_add' := fun a b => by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext
          exact Prod.ext rfl (add_zero (0 : B₂.K10)).symm
        map_smul' := fun c a => by
          change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          exact Prod.ext rfl (smul_zero c).symm }
      (by
        rintro y₁ ⟨x₁, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨(x₁.1, 0), Prod.ext x₁.2 (map_zero B₂.dv0)⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact map_zero B₂.dh0)
  let bwd2 : B₂.E2_10 →ₗ[k] (B₁.directSum B₂).E2_10 :=
    Submodule.liftQ (LinearMap.range B₂.d1_0)
      { toFun := fun y₂ =>
          Submodule.Quotient.mk ⟨(0, y₂.1), Prod.ext (map_zero B₁.dv1) y₂.2⟩
        map_add' := fun a b => by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext
          exact Prod.ext (add_zero (0 : B₁.K10)).symm rfl
        map_smul' := fun c a => by
          change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext
          exact Prod.ext (smul_zero c).symm rfl }
      (by
        rintro y₂ ⟨x₂, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨(0, x₂.1), Prod.ext (map_zero B₁.dv0) x₂.2⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · exact map_zero B₁.dh0
        · rfl)
  let bwd : B₁.E2_10 × B₂.E2_10 →ₗ[k] (B₁.directSum B₂).E2_10 :=
    bwd1.coprod bwd2
  exact LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext
      rintro ⟨q₁, q₂⟩
      refine Submodule.Quotient.induction_on _ q₁ fun y₁ => ?_
      refine Submodule.Quotient.induction_on _ q₂ fun y₂ => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coprod_apply,
        map_add, bwd1, bwd2, fwd, Submodule.liftQ_apply, fwdRaw, LinearMap.coe_mk,
        AddHom.coe_mk]
      apply Prod.ext
      · change Submodule.Quotient.mk ⟨y₁.1, _⟩ + Submodule.Quotient.mk ⟨0, _⟩ =
          Submodule.Quotient.mk y₁
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp
      · change Submodule.Quotient.mk ⟨0, _⟩ + Submodule.Quotient.mk ⟨y₂.1, _⟩ =
          Submodule.Quotient.mk y₂
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp)
    (by
      apply LinearMap.ext
      intro q
      refine Submodule.Quotient.induction_on _ q fun y => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, Submodule.liftQ_apply,
        fwdRaw, LinearMap.coe_mk, AddHom.coe_mk, bwd, LinearMap.coprod_apply, bwd1, bwd2]
      rw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      exact Prod.ext (add_zero y.1.1) (zero_add y.1.2))

private def dsE2_01Equiv : (B₁.directSum B₂).E2_01 ≃ₗ[k] B₁.E2_01 × B₂.E2_01 := by
  let pDS := LinearMap.range (B₁.directSum B₂).dv0
  let mkDS : (B₁.directSum B₂).K01 →ₗ[k] (B₁.directSum B₂).E1_01 := Submodule.mkQ pDS
  let proj1 : (B₁.directSum B₂).E1_01 →ₗ[k] B₁.E1_01 :=
    Submodule.liftQ pDS
      ((Submodule.mkQ (LinearMap.range B₁.dv0)).comp (LinearMap.fst k B₁.K01 B₂.K01))
      (by
        rintro _ ⟨x, rfl⟩
        change Submodule.Quotient.mk (B₁.dv0 x.1) = (0 : B₁.E1_01)
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨x.1, rfl⟩)
  let proj2 : (B₁.directSum B₂).E1_01 →ₗ[k] B₂.E1_01 :=
    Submodule.liftQ pDS
      ((Submodule.mkQ (LinearMap.range B₂.dv0)).comp (LinearMap.snd k B₁.K01 B₂.K01))
      (by
        rintro _ ⟨x, rfl⟩
        change Submodule.Quotient.mk (B₂.dv0 x.2) = (0 : B₂.E1_01)
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨x.2, rfl⟩)
  let fwd : (B₁.directSum B₂).E2_01 →ₗ[k] B₁.E2_01 × B₂.E2_01 :=
    { toFun := fun q =>
        (⟨proj1 q.1, by
            refine Submodule.Quotient.induction_on _ q.1 (fun z hz => ?_) q.2
            have h0 : (B₁.directSum B₂).dh1 z ∈ LinearMap.range (B₁.directSum B₂).dv1 :=
              (Submodule.Quotient.mk_eq_zero _).mp hz
            rcases h0 with ⟨y, hy⟩
            change Submodule.Quotient.mk (B₁.dh1 z.1) = (0 : B₁.E1_11)
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨y.1, congrArg Prod.fst hy⟩⟩,
         ⟨proj2 q.1, by
            refine Submodule.Quotient.induction_on _ q.1 (fun z hz => ?_) q.2
            have h0 : (B₁.directSum B₂).dh1 z ∈ LinearMap.range (B₁.directSum B₂).dv1 :=
              (Submodule.Quotient.mk_eq_zero _).mp hz
            rcases h0 with ⟨y, hy⟩
            change Submodule.Quotient.mk (B₂.dh1 z.2) = (0 : B₂.E1_11)
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨y.2, congrArg Prod.snd hy⟩⟩)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  let inj1 : B₁.E1_01 →ₗ[k] (B₁.directSum B₂).E1_01 :=
    Submodule.liftQ (LinearMap.range B₁.dv0)
      (mkDS.comp (LinearMap.inl k B₁.K01 B₂.K01))
      (by
        rintro _ ⟨x₁, rfl⟩
        let v : (B₁.directSum B₂).K01 := (B₁.dv0 x₁, 0)
        change mkDS v = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(x₁, 0), Prod.ext rfl (map_zero B₂.dv0)⟩)
  let inj2 : B₂.E1_01 →ₗ[k] (B₁.directSum B₂).E1_01 :=
    Submodule.liftQ (LinearMap.range B₂.dv0)
      (mkDS.comp (LinearMap.inr k B₁.K01 B₂.K01))
      (by
        rintro _ ⟨x₂, rfl⟩
        let v : (B₁.directSum B₂).K01 := (0, B₂.dv0 x₂)
        change mkDS v = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(0, x₂), Prod.ext (map_zero B₁.dv0) rfl⟩)
  let bwd : B₁.E2_01 × B₂.E2_01 →ₗ[k] (B₁.directSum B₂).E2_01 :=
    { toFun := fun pq =>
        ⟨inj1 pq.1.1 + inj2 pq.2.1, by
          refine Submodule.Quotient.induction_on _ pq.1.1 (fun z₁ hz₁ => ?_) pq.1.2
          refine Submodule.Quotient.induction_on _ pq.2.1 (fun z₂ hz₂ => ?_) pq.2.2
          have h1 : B₁.dh1 z₁ ∈ LinearMap.range B₁.dv1 := (Submodule.Quotient.mk_eq_zero _).mp hz₁
          have h2 : B₂.dh1 z₂ ∈ LinearMap.range B₂.dv1 := (Submodule.Quotient.mk_eq_zero _).mp hz₂
          rcases h1 with ⟨y₁, hy₁⟩
          rcases h2 with ⟨y₂, hy₂⟩
          let v₁ : (B₁.directSum B₂).K01 := (z₁, 0)
          let v₂ : (B₁.directSum B₂).K01 := (0, z₂)
          let v₁₂ : (B₁.directSum B₂).K01 := (z₁, z₂)
          have hsum : inj1 (Submodule.Quotient.mk z₁) + inj2 (Submodule.Quotient.mk z₂) =
              mkDS v₁₂ := by
            change mkDS v₁ + mkDS v₂ = mkDS v₁₂
            rw [← map_add]
            congr 1
            exact Prod.ext (add_zero z₁) (zero_add z₂)
          change (B₁.directSum B₂).d1_1
            (inj1 (Submodule.Quotient.mk z₁) + inj2 (Submodule.Quotient.mk z₂)) = 0
          rw [hsum]
          let w : (B₁.directSum B₂).K11 := (B₁.dh1 z₁, B₂.dh1 z₂)
          change Submodule.Quotient.mk w = (0 : (B₁.directSum B₂).E1_11)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        abel
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
          smul_add, RingHom.id_apply] }
  exact LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext
      rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
      refine Submodule.Quotient.induction_on _ q₁ (fun z₁ hz₁ => ?_) hq₁
      refine Submodule.Quotient.induction_on _ q₂ (fun z₂ hz₂ => ?_) hq₂
      apply Prod.ext <;> apply Subtype.ext
      · change proj1 (inj1 (Submodule.Quotient.mk z₁) + inj2 (Submodule.Quotient.mk z₂)) =
          Submodule.Quotient.mk z₁
        rw [map_add]
        change Submodule.Quotient.mk z₁ + Submodule.Quotient.mk 0 = Submodule.Quotient.mk z₁
        rw [← Submodule.Quotient.mk_add, add_zero]
      · change proj2 (inj1 (Submodule.Quotient.mk z₁) + inj2 (Submodule.Quotient.mk z₂)) =
          Submodule.Quotient.mk z₂
        rw [map_add]
        change Submodule.Quotient.mk 0 + Submodule.Quotient.mk z₂ = Submodule.Quotient.mk z₂
        rw [← Submodule.Quotient.mk_add, zero_add])
    (by
      apply LinearMap.ext
      rintro ⟨q, hq⟩
      refine Submodule.Quotient.induction_on _ q (fun z hz => ?_) hq
      apply Subtype.ext
      let v₁ : (B₁.directSum B₂).K01 := (z.1, 0)
      let v₂ : (B₁.directSum B₂).K01 := (0, z.2)
      change mkDS v₁ + mkDS v₂ = mkDS z
      rw [← map_add]
      congr 1
      exact Prod.ext (add_zero z.1) (zero_add z.2))

end DirectSum

/-! ### Section 3: Concrete Cohomology of `𝒪(a, b)` on `ℙ¹_k × ℙ¹_k` -/

section P1xP1

variable {k : Type} [Field k]

private lemma laurentSub_apply_eq_zero {P : ℤ × ℤ → Prop} (f : laurentSub k P)
    {m : ℤ × ℤ} (hm : ¬P m) : f.1 m = 0 := by
  by_contra hne
  exact hm (f.2 m (Finsupp.mem_support_iff.mpr hne))

private lemma filter_mem_support {P : ℤ × ℤ → Prop} [DecidablePred P]
    {f : ℤ × ℤ →₀ k} {m : ℤ × ℤ} (hm : m ∈ (f.filter P).support) :
    P m ∧ m ∈ f.support := by
  have hne : (f.filter P) m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [Finsupp.filter_apply] at hne
  by_cases hP : P m
  · rw [if_pos hP] at hne
    exact ⟨hP, Finsupp.mem_support_iff.mpr hne⟩
  · rw [if_neg hP] at hne
    exact absurd rfl hne

private lemma e2_10_subsingleton_of_b_neg2 (a : ℤ) :
    Subsingleton (lineBundleP1xP1 k a (-2)).E2_10 := by
  have hsub : Subsingleton (lineBundleP1xP1 k a (-2)).E1_10 := by
    refine ⟨fun u v => ?_⟩
    apply Subtype.ext
    have hzero : ∀ w : (lineBundleP1xP1 k a (-2)).E1_10, w.1 = 0 := by
      intro w
      have heq : w.1.2.1 = w.1.1.1 := sub_eq_zero.mp w.2
      have h1 : w.1.1.1 = 0 := by
        ext m
        by_contra hne
        have hge : 0 ≤ m.2 := w.1.1.2 m (Finsupp.mem_support_iff.mpr hne)
        have hle : m.2 ≤ -2 := w.1.2.2 m (Finsupp.mem_support_iff.mpr (by rw [heq]; exact hne))
        omega
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (heq.trans h1))
    rw [hzero u, hzero v]
  refine ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ fun u => ?_
  refine Submodule.Quotient.induction_on _ q₂ fun v => ?_
  rw [Subsingleton.elim u v]

private lemma e2_01_subsingleton_of_b_zero (a : ℤ) :
    Subsingleton (lineBundleP1xP1 k a 0).E2_01 := by
  have hsub : Subsingleton (lineBundleP1xP1 k a 0).E1_01 := by
    refine ⟨fun q₁ q₂ => ?_⟩
    refine Submodule.Quotient.induction_on _ q₁ fun t₁ => ?_
    refine Submodule.Quotient.induction_on _ q₂ fun t₂ => ?_
    have hzero : ∀ t : (lineBundleP1xP1 k a 0).K01,
        Submodule.Quotient.mk t = (0 : (lineBundleP1xP1 k a 0).E1_01) := by
      intro t
      rw [Submodule.Quotient.mk_eq_zero]
      let f0 : ℤ × ℤ →₀ k := t.1.1
      let f1 : ℤ × ℤ →₀ k := t.2.1
      let s00 : laurentSub k (fun m => 0 ≤ m.1 ∧ 0 ≤ m.2) :=
        ⟨-(f0.filter (fun m => 0 < m.2)), fun m hm => by
          rw [Finsupp.support_neg] at hm
          rcases filter_mem_support hm with ⟨hgt, hmem⟩
          exact ⟨t.1.2 m hmem, by omega⟩⟩
      let s01 : laurentSub k (fun m => 0 ≤ m.1 ∧ m.2 ≤ 0) :=
        ⟨f0.filter (fun m => m.2 ≤ 0), fun m hm => by
          rcases filter_mem_support hm with ⟨hle, hmem⟩
          exact ⟨t.1.2 m hmem, hle⟩⟩
      let s10 : laurentSub k (fun m => m.1 ≤ a ∧ 0 ≤ m.2) :=
        ⟨-(f1.filter (fun m => 0 < m.2)), fun m hm => by
          rw [Finsupp.support_neg] at hm
          rcases filter_mem_support hm with ⟨hgt, hmem⟩
          exact ⟨t.2.2 m hmem, by omega⟩⟩
      let s11 : laurentSub k (fun m => m.1 ≤ a ∧ m.2 ≤ 0) :=
        ⟨f1.filter (fun m => m.2 ≤ 0), fun m hm => by
          rcases filter_mem_support hm with ⟨hle, hmem⟩
          exact ⟨t.2.2 m hmem, hle⟩⟩
      refine ⟨((s00, s01), (s10, s11)), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> ext m
      · change s01.1 m - s00.1 m = f0 m
        simp only [s00, s01, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
        by_cases h : m.2 ≤ 0
        · rw [if_pos h, if_neg (show ¬(0 < m.2) by omega), add_zero]
        · rw [if_neg h, if_pos (show 0 < m.2 by omega), zero_add]
      · change s11.1 m - s10.1 m = f1 m
        simp only [s10, s11, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
        by_cases h : m.2 ≤ 0
        · rw [if_pos h, if_neg (show ¬(0 < m.2) by omega), add_zero]
        · rw [if_neg h, if_pos (show 0 < m.2 by omega), zero_add]
    rw [hzero t₁, hzero t₂]
  refine ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩

private noncomputable def e2_10_neg2_0_equiv :
    (lineBundleP1xP1 k (-2) 0).E2_10 ≃ₗ[k] k := by
  let E := lineBundleP1xP1 k (-2) 0
  let evRaw : E.E1_10 →ₗ[k] k :=
    { toFun := fun u => u.1.1.1 (-1, 0)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  let ev : E.E2_10 →ₗ[k] k :=
    Submodule.liftQ (LinearMap.range E.d1_0) evRaw (by
      rintro u ⟨s, rfl⟩
      change s.1.2.1.1 (-1, 0) - s.1.1.1.1 (-1, 0) = 0
      have h1 : s.1.2.1.1 (-1, 0) = 0 := laurentSub_apply_eq_zero s.1.2.1 (by omega)
      have h2 : s.1.1.1.1 (-1, 0) = 0 := laurentSub_apply_eq_zero s.1.1.1 (by omega)
      rw [h1, h2, sub_self])
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on _ q (fun u hu => ?_) hq
    let g : ℤ × ℤ →₀ k := u.1.1.1
    have h0 : g (-1, 0) = 0 := hu
    have heq : u.1.2.1 = g := sub_eq_zero.mp u.2
    have hsupp : ∀ m ∈ g.support, m.2 = 0 ∧ (m.1 ≤ -2 ∨ 0 ≤ m.1) := by
      intro m hm
      have hge : 0 ≤ m.2 := u.1.1.2 m hm
      have hle : m.2 ≤ 0 := u.1.2.2 m (by rw [heq]; exact hm)
      have hm2 : m.2 = 0 := by omega
      have hm1 : m.1 ≠ -1 := by
        intro h1
        have hpair : m = (-1, 0) := Prod.ext h1 hm2
        rw [hpair] at hm
        exact Finsupp.mem_support_iff.mp hm h0
      exact ⟨hm2, by omega⟩
    rw [Submodule.Quotient.mk_eq_zero]
    let fNeg : ℤ × ℤ →₀ k := g.filter (fun m => m.1 ≤ -2)
    let fPos : ℤ × ℤ →₀ k := -(g.filter (fun m => 0 ≤ m.1))
    have hNeg : ∀ m ∈ fNeg.support, m.1 ≤ -2 ∧ m.2 = 0 := by
      intro m hm
      rcases filter_mem_support hm with ⟨hle, hmem⟩
      exact ⟨hle, (hsupp m hmem).1⟩
    have hPos : ∀ m ∈ fPos.support, 0 ≤ m.1 ∧ m.2 = 0 := by
      intro m hm
      rw [Finsupp.support_neg] at hm
      rcases filter_mem_support hm with ⟨hge, hmem⟩
      exact ⟨hge, (hsupp m hmem).1⟩
    let s00 : laurentSub k (fun m => 0 ≤ m.1 ∧ 0 ≤ m.2) :=
      ⟨fPos, fun m hm => ⟨(hPos m hm).1, by have := (hPos m hm).2; omega⟩⟩
    let s01 : laurentSub k (fun m => 0 ≤ m.1 ∧ m.2 ≤ 0) :=
      ⟨fPos, fun m hm => ⟨(hPos m hm).1, by have := (hPos m hm).2; omega⟩⟩
    let s10 : laurentSub k (fun m => m.1 ≤ -2 ∧ 0 ≤ m.2) :=
      ⟨fNeg, fun m hm => ⟨(hNeg m hm).1, by have := (hNeg m hm).2; omega⟩⟩
    let s11 : laurentSub k (fun m => m.1 ≤ -2 ∧ m.2 ≤ 0) :=
      ⟨fNeg, fun m hm => ⟨(hNeg m hm).1, by have := (hNeg m hm).2; omega⟩⟩
    have hdv : E.dv0 ((s00, s01), (s10, s11)) = 0 :=
      Prod.ext (Subtype.ext (sub_self fPos)) (Subtype.ext (sub_self fNeg))
    have hdiff : fNeg - fPos = g := by
      ext m
      change fNeg m - fPos m = g m
      simp only [fNeg, fPos, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
      by_cases h1 : m.1 ≤ -2
      · rw [if_pos h1, if_neg (show ¬(0 ≤ m.1) by omega), add_zero]
      · by_cases h2 : 0 ≤ m.1
        · rw [if_neg h1, if_pos h2, zero_add]
        · rw [if_neg h1, if_neg h2, add_zero]
          by_contra hne
          have := (hsupp m (Finsupp.mem_support_iff.mpr (Ne.symm hne))).2
          omega
    refine ⟨⟨((s00, s01), (s10, s11)), hdv⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact hdiff
    · rw [heq]; exact hdiff
  have hsurj : Function.Surjective ev := by
    intro c
    let fc : ℤ × ℤ →₀ k := Finsupp.single (-1, 0) c
    have hfc0 : ∀ m ∈ fc.support, 0 ≤ m.2 := by
      intro m hm
      have h := Finsupp.support_single_subset hm
      simp only [Finset.mem_singleton] at h
      rw [h]
    have hfc1 : ∀ m ∈ fc.support, m.2 ≤ 0 := by
      intro m hm
      have h := Finsupp.support_single_subset hm
      simp only [Finset.mem_singleton] at h
      rw [h]
    let u : E.E1_10 := ⟨(⟨fc, hfc0⟩, ⟨fc, hfc1⟩), by
      change fc - fc = 0; exact sub_self fc⟩
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    change fc (-1, 0) = c
    simp [fc]
  exact LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩

private lemma mem_range_dv0_neg2 (a : ℤ) (t : (lineBundleP1xP1 k a (-2)).K01)
    (ht0 : ∀ i : ℤ, t.1.1 (i, -1) = 0) (ht1 : ∀ i : ℤ, t.2.1 (i, -1) = 0) :
    t ∈ LinearMap.range (lineBundleP1xP1 k a (-2)).dv0 := by
  let f0 : ℤ × ℤ →₀ k := t.1.1
  let f1 : ℤ × ℤ →₀ k := t.2.1
  let s00 : laurentSub k (fun m => 0 ≤ m.1 ∧ 0 ≤ m.2) :=
    ⟨-(f0.filter (fun m => 0 ≤ m.2)), fun m hm => by
      rw [Finsupp.support_neg] at hm
      rcases filter_mem_support hm with ⟨hge, hmem⟩
      exact ⟨t.1.2 m hmem, hge⟩⟩
  let s01 : laurentSub k (fun m => 0 ≤ m.1 ∧ m.2 ≤ -2) :=
    ⟨f0.filter (fun m => m.2 ≤ -2), fun m hm => by
      rcases filter_mem_support hm with ⟨hle, hmem⟩
      exact ⟨t.1.2 m hmem, hle⟩⟩
  let s10 : laurentSub k (fun m => m.1 ≤ a ∧ 0 ≤ m.2) :=
    ⟨-(f1.filter (fun m => 0 ≤ m.2)), fun m hm => by
      rw [Finsupp.support_neg] at hm
      rcases filter_mem_support hm with ⟨hge, hmem⟩
      exact ⟨t.2.2 m hmem, hge⟩⟩
  let s11 : laurentSub k (fun m => m.1 ≤ a ∧ m.2 ≤ -2) :=
    ⟨f1.filter (fun m => m.2 ≤ -2), fun m hm => by
      rcases filter_mem_support hm with ⟨hle, hmem⟩
      exact ⟨t.2.2 m hmem, hle⟩⟩
  refine ⟨((s00, s01), (s10, s11)), ?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> ext m
  · change s01.1 m - s00.1 m = f0 m
    simp only [s00, s01, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
    by_cases h1 : m.2 ≤ -2
    · rw [if_pos h1, if_neg (show ¬(0 ≤ m.2) by omega), add_zero]
    · by_cases h2 : 0 ≤ m.2
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        have hm2 : m.2 = -1 := by omega
        have hpair : m = (m.1, -1) := Prod.ext rfl hm2
        rw [hpair]; exact (ht0 m.1).symm
  · change s11.1 m - s10.1 m = f1 m
    simp only [s10, s11, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
    by_cases h1 : m.2 ≤ -2
    · rw [if_pos h1, if_neg (show ¬(0 ≤ m.2) by omega), add_zero]
    · by_cases h2 : 0 ≤ m.2
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        have hm2 : m.2 = -1 := by omega
        have hpair : m = (m.1, -1) := Prod.ext rfl hm2
        rw [hpair]; exact (ht1 m.1).symm

private lemma e2_01_eq_at_neg1 (a : ℤ) (t : (lineBundleP1xP1 k a (-2)).K01)
    (ht : (lineBundleP1xP1 k a (-2)).d1_1 (Submodule.Quotient.mk t) = 0) (i : ℤ) :
    t.2.1 (i, -1) = t.1.1 (i, -1) := by
  have hmem : (lineBundleP1xP1 k a (-2)).dh1 t ∈
      LinearMap.range (lineBundleP1xP1 k a (-2)).dv1 :=
    (Submodule.Quotient.mk_eq_zero _).mp ht
  rcases hmem with ⟨u, hu⟩
  have hval := congrArg (fun f : ℤ × ℤ →₀ k => f (i, -1)) hu
  change u.2.1 (i, -1) - u.1.1 (i, -1) = t.2.1 (i, -1) - t.1.1 (i, -1) at hval
  have hu1 : u.1.1 (i, -1) = 0 := laurentSub_apply_eq_zero u.1 (by omega)
  have hu2 : u.2.1 (i, -1) = 0 := laurentSub_apply_eq_zero u.2 (by omega)
  rw [hu1, hu2, sub_self] at hval
  exact sub_eq_zero.mp hval.symm

private noncomputable def e2_01_0_neg2_equiv :
    (lineBundleP1xP1 k 0 (-2)).E2_01 ≃ₗ[k] k := by
  let E := lineBundleP1xP1 k 0 (-2)
  let ev1 : E.E1_01 →ₗ[k] k :=
    Submodule.liftQ (LinearMap.range E.dv0)
      { toFun := fun t => t.1.1 (0, -1)
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
      (by
        rintro t ⟨s, rfl⟩
        change s.1.2.1 (0, -1) - s.1.1.1 (0, -1) = 0
        have h1 : s.1.2.1 (0, -1) = 0 := laurentSub_apply_eq_zero s.1.2 (by omega)
        have h2 : s.1.1.1 (0, -1) = 0 := laurentSub_apply_eq_zero s.1.1 (by omega)
        rw [h1, h2, sub_self])
  let ev : E.E2_01 →ₗ[k] k := ev1.comp (LinearMap.ker E.d1_1).subtype
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨q, hq⟩ h0
    apply Subtype.ext
    refine Submodule.Quotient.induction_on _ q (fun t ht h0' => ?_) hq h0
    have heq := e2_01_eq_at_neg1 0 t ht
    have ht0 : ∀ i : ℤ, t.1.1 (i, -1) = 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; exact h0'
      · by_cases hpos : 0 ≤ i
        · rw [← heq i]
          exact laurentSub_apply_eq_zero t.2 (by omega)
        · exact laurentSub_apply_eq_zero t.1 (by omega)
    have ht1 : ∀ i : ℤ, t.2.1 (i, -1) = 0 := fun i => by rw [heq i, ht0 i]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_dv0_neg2 0 t ht0 ht1)
  have hsurj : Function.Surjective ev := by
    intro c
    let fc : ℤ × ℤ →₀ k := Finsupp.single (0, -1) c
    have hfc0 : ∀ m ∈ fc.support, 0 ≤ m.1 := by
      intro m hm
      have h := Finsupp.support_single_subset hm
      simp only [Finset.mem_singleton] at h
      rw [h]
    have hfc1 : ∀ m ∈ fc.support, m.1 ≤ 0 := by
      intro m hm
      have h := Finsupp.support_single_subset hm
      simp only [Finset.mem_singleton] at h
      rw [h]
    let t : E.K01 := (⟨fc, hfc0⟩, ⟨fc, hfc1⟩)
    refine ⟨⟨Submodule.Quotient.mk t, ?_⟩, ?_⟩
    · change Submodule.Quotient.mk (fc - fc) = (0 : E.E1_11)
      rw [sub_self]; rfl
    · change fc (0, -1) = c
      simp [fc]
  exact LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩

private lemma e2_01_neg2_neg2_subsingleton :
    Subsingleton (lineBundleP1xP1 k (-2) (-2)).E2_01 := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ q : (lineBundleP1xP1 k (-2) (-2)).E2_01, q = 0 := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    refine Submodule.Quotient.induction_on _ q (fun t ht => ?_) hq
    have heq := e2_01_eq_at_neg1 (-2) t ht
    have ht0 : ∀ i : ℤ, t.1.1 (i, -1) = 0 := by
      intro i
      by_cases hpos : 0 ≤ i
      · rw [← heq i]
        exact laurentSub_apply_eq_zero t.2 (by omega)
      · exact laurentSub_apply_eq_zero t.1 (by omega)
    have ht1 : ∀ i : ℤ, t.2.1 (i, -1) = 0 := fun i => by rw [heq i, ht0 i]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_dv0_neg2 (-2) t ht0 ht1)
  rw [hzero a, hzero b]

private noncomputable def e2_11_neg2_neg2_equiv :
    (lineBundleP1xP1 k (-2) (-2)).E2_11 ≃ₗ[k] k := by
  let E := lineBundleP1xP1 k (-2) (-2)
  let ev0 : E.K11 →ₗ[k] k :=
    { toFun := fun (f : ℤ × ℤ →₀ k) => f (-1, -1)
      map_add' := fun (a b : ℤ × ℤ →₀ k) => rfl
      map_smul' := fun c (a : ℤ × ℤ →₀ k) => rfl }
  let ev1 : E.E1_11 →ₗ[k] k :=
    Submodule.liftQ (LinearMap.range E.dv1) ev0 (by
      rintro w ⟨u, rfl⟩
      change u.2.1 (-1, -1) - u.1.1 (-1, -1) = 0
      have h1 : u.2.1 (-1, -1) = 0 := laurentSub_apply_eq_zero u.2 (by omega)
      have h2 : u.1.1 (-1, -1) = 0 := laurentSub_apply_eq_zero u.1 (by omega)
      rw [h1, h2, sub_self])
  let ev : E.E2_11 →ₗ[k] k :=
    Submodule.liftQ (LinearMap.range E.d1_1) ev1 (by
      rintro q ⟨u, rfl⟩
      refine Submodule.Quotient.induction_on _ u fun t => ?_
      change t.2.1 (-1, -1) - t.1.1 (-1, -1) = 0
      have h1 : t.2.1 (-1, -1) = 0 := laurentSub_apply_eq_zero t.2 (by omega)
      have h2 : t.1.1 (-1, -1) = 0 := laurentSub_apply_eq_zero t.1 (by omega)
      rw [h1, h2, sub_self])
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on _ q (fun u hu => ?_) hq
    refine Submodule.Quotient.induction_on _ u (fun (f : ℤ × ℤ →₀ k) hf => ?_) hu
    have hf0 : f (-1, -1) = 0 := hf
    rw [Submodule.Quotient.mk_eq_zero]
    let t0 : laurentSub k (fun m => 0 ≤ m.1) :=
      ⟨-(f.filter (fun m => m.2 = -1 ∧ 0 ≤ m.1)), fun m hm => by
        rw [Finsupp.support_neg] at hm
        exact (filter_mem_support hm).1.2⟩
    let t1 : laurentSub k (fun m => m.1 ≤ -2) :=
      ⟨f.filter (fun m => m.2 = -1 ∧ m.1 ≤ -2), fun m hm =>
        (filter_mem_support hm).1.2⟩
    let u0 : laurentSub k (fun m => 0 ≤ m.2) :=
      ⟨-(f.filter (fun m => 0 ≤ m.2)), fun m hm => by
        rw [Finsupp.support_neg] at hm
        exact (filter_mem_support hm).1⟩
    let u1 : laurentSub k (fun m => m.2 ≤ -2) :=
      ⟨f.filter (fun m => m.2 ≤ -2), fun m hm =>
        (filter_mem_support hm).1⟩
    refine ⟨Submodule.Quotient.mk (t0, t1), ?_⟩
    let a : E.K11 := t1.1 - t0.1
    let b : E.K11 := f
    change Submodule.Quotient.mk a = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    refine ⟨(-u0, -u1), ?_⟩
    apply Finsupp.ext
    intro m
    change (-u1.1) m - (-u0.1) m = (t1.1 m - t0.1 m) - f m
    simp only [t0, t1, u0, u1, Finsupp.coe_neg, Pi.neg_apply, sub_neg_eq_add, Finsupp.filter_apply]
    by_cases hle : m.2 ≤ -2
    · rw [if_pos hle,
          if_neg (show ¬(0 ≤ m.2) by omega),
          if_neg (show ¬(m.2 = -1 ∧ m.1 ≤ -2) by omega),
          if_neg (show ¬(m.2 = -1 ∧ 0 ≤ m.1) by omega)]
      ring
    · by_cases hge : 0 ≤ m.2
      · rw [if_neg hle,
            if_pos hge,
            if_neg (show ¬(m.2 = -1 ∧ m.1 ≤ -2) by omega),
            if_neg (show ¬(m.2 = -1 ∧ 0 ≤ m.1) by omega)]
        ring
      · have hm2 : m.2 = -1 := by omega
        rw [if_neg hle, if_neg hge]
        by_cases hx1 : m.1 ≤ -2
        · rw [if_pos ⟨hm2, hx1⟩,
              if_neg (show ¬(m.2 = -1 ∧ 0 ≤ m.1) by omega)]
          ring
        · by_cases hx2 : 0 ≤ m.1
          · rw [if_neg (show ¬(m.2 = -1 ∧ m.1 ≤ -2) by omega),
                if_pos ⟨hm2, hx2⟩]
            ring
          · have hm1 : m.1 = -1 := by omega
            have hpair : m = (-1, -1) := Prod.ext hm1 hm2
            rw [if_neg (show ¬(m.2 = -1 ∧ m.1 ≤ -2) by omega),
                if_neg (show ¬(m.2 = -1 ∧ 0 ≤ m.1) by omega),
                hpair, hf0]
            ring
  have hsurj : Function.Surjective ev := by
    intro c
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single (-1, -1) c)), ?_⟩
    change (Finsupp.single (-1, -1) c) (-1, -1) = c
    simp
  exact LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩

private def prodSubsingletonLeftEquiv {A B : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Subsingleton A] : (A × B) ≃ₗ[k] B where
  toFun p := p.2
  invFun b := (0, b)
  left_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodSubsingletonRightEquiv {A B : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Subsingleton B] : (A × B) ≃ₗ[k] A where
  toFun p := p.1
  invFun a := (a, 0)
  left_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma part2 :
    (let E := lineBundleP1xP1 k (-2) 0
     Nonempty (E.E2_10 ≃ₗ[k] k) ∧ Subsingleton E.E2_01 ∧ Nonempty (E.H1Tot ≃ₗ[k] k)) ∧
    (let E := lineBundleP1xP1 k 0 (-2)
     Subsingleton E.E2_10 ∧ Nonempty (E.E2_01 ≃ₗ[k] k) ∧ Nonempty (E.H1Tot ≃ₗ[k] k)) ∧
    (let E := lineBundleP1xP1 k (-2) (-2)
     Subsingleton E.H1Tot ∧ Nonempty (E.E2_11 ≃ₗ[k] k) ∧ Nonempty (E.H2Tot ≃ₗ[k] k)) ∧
    (let E := CechBicomplex.directSum (lineBundleP1xP1 k (-2) 0) (lineBundleP1xP1 k 0 (-2))
     Nonempty (E.E2_10 ≃ₗ[k] k) ∧ Nonempty (E.E2_01 ≃ₗ[k] k) ∧
     Nonempty (E.H1Tot ≃ₗ[k] k × k)) := by
  have h10_neg2_0 : Nonempty ((lineBundleP1xP1 k (-2) 0).E2_10 ≃ₗ[k] k) := ⟨e2_10_neg2_0_equiv⟩
  have h01_neg2_0 : Subsingleton (lineBundleP1xP1 k (-2) 0).E2_01 := e2_01_subsingleton_of_b_zero (-2)
  have h10_0_neg2 : Subsingleton (lineBundleP1xP1 k 0 (-2)).E2_10 := e2_10_subsingleton_of_b_neg2 0
  have h01_0_neg2 : Nonempty ((lineBundleP1xP1 k 0 (-2)).E2_01 ≃ₗ[k] k) := ⟨e2_01_0_neg2_equiv⟩
  have h10_neg2_neg2 : Subsingleton (lineBundleP1xP1 k (-2) (-2)).E2_10 :=
    e2_10_subsingleton_of_b_neg2 (-2)
  have h01_neg2_neg2 : Subsingleton (lineBundleP1xP1 k (-2) (-2)).E2_01 :=
    e2_01_neg2_neg2_subsingleton
  have h11_neg2_neg2 : Nonempty ((lineBundleP1xP1 k (-2) (-2)).E2_11 ≃ₗ[k] k) :=
    ⟨e2_11_neg2_neg2_equiv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (part1 (lineBundleP1xP1 k (-2) 0)).2.2.2 with ⟨eSplit⟩
    exact ⟨h10_neg2_0, h01_neg2_0,
      ⟨eSplit.trans (prodSubsingletonRightEquiv.trans e2_10_neg2_0_equiv)⟩⟩
  · rcases (part1 (lineBundleP1xP1 k 0 (-2))).2.2.2 with ⟨eSplit⟩
    exact ⟨h10_0_neg2, h01_0_neg2,
      ⟨eSplit.trans (prodSubsingletonLeftEquiv.trans e2_01_0_neg2_equiv)⟩⟩
  · rcases (part1 (lineBundleP1xP1 k (-2) (-2))).2.2.2 with ⟨eSplit⟩
    have hH1sub : Subsingleton (lineBundleP1xP1 k (-2) (-2)).H1Tot :=
      eSplit.toEquiv.subsingleton
    exact ⟨hH1sub, h11_neg2_neg2,
      ⟨(h2Equiv (lineBundleP1xP1 k (-2) (-2))).trans e2_11_neg2_neg2_equiv⟩⟩
  · let E₁ := lineBundleP1xP1 k (-2) 0
    let E₂ := lineBundleP1xP1 k 0 (-2)
    let E := CechBicomplex.directSum E₁ E₂
    let e10 : E.E2_10 ≃ₗ[k] k :=
      (dsE2_10Equiv E₁ E₂).trans (prodSubsingletonRightEquiv.trans e2_10_neg2_0_equiv)
    let e01 : E.E2_01 ≃ₗ[k] k :=
      (dsE2_01Equiv E₁ E₂).trans (prodSubsingletonLeftEquiv.trans e2_01_0_neg2_equiv)
    rcases (part1 E).2.2.2 with ⟨eSplit⟩
    exact ⟨⟨e10⟩, ⟨e01⟩, ⟨eSplit.trans (e10.prodCongr e01)⟩⟩

end P1xP1

end OMA.S_mo_313369.Proof

theorem OMA.solution : type_of% @OMA.S_mo_313369.main :=
  ⟨fun _ _ B => OMA.S_mo_313369.Proof.part1 B,
   fun _ _ => OMA.S_mo_313369.Proof.part2⟩
