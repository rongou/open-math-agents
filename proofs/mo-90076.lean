import OMAStatements.S_mo_90076

namespace OMA.P_mo_90076


namespace Part1

open Finsupp groupHomology
open scoped commutatorElement

section Hopf

/-- Universal central extension of `G` by `M = C₂(G, A) ⧸ B₂(G, A)` via the canonical 2-cocycle. -/
private structure CentExt {G : Type} [Group G] (A : Type) [CommRing A] where
  fst : (G × G →₀ A) ⧸ boundaries₂ (Rep.trivial A G A)
  snd : G

private noncomputable def q0 {G : Type} [Group G] (A : Type) [CommRing A] (g h : G) :
    (G × G →₀ A) ⧸ boundaries₂ (Rep.trivial A G A) :=
  Submodule.Quotient.mk (single (g, h) (1 : A))

private lemma q1 {G : Type} [Group G] (A : Type) [CommRing A] (g h k : G) :
    q0 A h k - q0 A (g * h) k + q0 A g (h * k) - q0 A g h = 0 := by
  unfold q0
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨single (g, h, k) (1 : A), ?_⟩
  change d₃₂ (Rep.trivial A G A) (single (g, h, k) (1 : A)) = _
  rw [d₃₂_single]
  simp

private lemma q2 {G : Type} [Group G] (A : Type) [CommRing A] (g h k : G) :
    q0 A g h + q0 A (g * h) k = q0 A h k + q0 A g (h * k) := by
  have h0 := q1 A g h k
  exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.mpr h0]; abel)

private lemma q3 {G : Type} [Group G] (A : Type) [CommRing A] (g : G) :
    q0 A 1 g = q0 A 1 1 := by
  have h := q2 A 1 1 g
  simp only [one_mul] at h
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)

private lemma q4 {G : Type} [Group G] (A : Type) [CommRing A] (g : G) :
    q0 A g 1 = q0 A 1 1 := by
  have h := q2 A g 1 1
  simp only [mul_one] at h
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)

private lemma q5 {G : Type} [Group G] (A : Type) [CommRing A] (g : G) :
    q0 A g⁻¹ g = q0 A g g⁻¹ := by
  have h := q2 A g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, q3 A g, q4 A g] at h
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)

private noncomputable instance centExtGroup {G : Type} [Group G] (A : Type) [CommRing A] :
    Group (CentExt (G := G) A) where
  mul x y := ⟨x.1 + y.1 + q0 A x.2 y.2, x.2 * y.2⟩
  one := ⟨-q0 A 1 1, 1⟩
  inv x := ⟨-x.1 - q0 A x.2 x.2⁻¹ - q0 A 1 1, x.2⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk m₁ g₁ =>
    cases y with | mk m₂ g₂ =>
    cases z with | mk m₃ g₃ =>
    change CentExt.mk ((m₁ + m₂ + q0 A g₁ g₂) + m₃ + q0 A (g₁ * g₂) g₃)
        ((g₁ * g₂) * g₃) =
      CentExt.mk (m₁ + (m₂ + m₃ + q0 A g₂ g₃) + q0 A g₁ (g₂ * g₃))
        (g₁ * (g₂ * g₃))
    rw [mul_assoc]
    congr 1
    have h := q2 A g₁ g₂ g₃
    calc (m₁ + m₂ + q0 A g₁ g₂) + m₃ + q0 A (g₁ * g₂) g₃
        = (m₁ + m₂ + m₃) + (q0 A g₁ g₂ + q0 A (g₁ * g₂) g₃) := by abel
      _ = (m₁ + m₂ + m₃) + (q0 A g₂ g₃ + q0 A g₁ (g₂ * g₃)) := by rw [h]
      _ = m₁ + (m₂ + m₃ + q0 A g₂ g₃) + q0 A g₁ (g₂ * g₃) := by abel
  one_mul x := by
    cases x with | mk m g =>
    change CentExt.mk (-q0 A 1 1 + m + q0 A 1 g) (1 * g) = CentExt.mk m g
    rw [one_mul, q3 A g]; congr 1; abel
  mul_one x := by
    cases x with | mk m g =>
    change CentExt.mk (m + -q0 A 1 1 + q0 A g 1) (g * 1) = CentExt.mk m g
    rw [mul_one, q4 A g]; congr 1; abel
  inv_mul_cancel x := by
    cases x with | mk m g =>
    change CentExt.mk ((-m - q0 A g g⁻¹ - q0 A 1 1) + m + q0 A g⁻¹ g)
        (g⁻¹ * g) = CentExt.mk (-q0 A 1 1) 1
    rw [inv_mul_cancel, q5 A g]; congr 1; abel

private lemma q6 {G : Type} [Group G] (A : Type) [CommRing A]
    (m : (G × G →₀ A) ⧸ boundaries₂ (Rep.trivial A G A)) (x : CentExt (G := G) A) :
    x * ⟨m, 1⟩ = ⟨m, 1⟩ * x := by
  cases x with | mk m' g =>
  change CentExt.mk (m' + m + q0 A g 1) (g * 1) =
    CentExt.mk (m + m' + q0 A 1 g) (1 * g)
  rw [mul_one, one_mul, q3 A g, q4 A g, add_comm m' m]

/-- Descended boundary `d₂₁ : C₂ ⧸ B₂ →ₗ[A] C₁`. -/
private noncomputable def q7 {G : Type} [Group G] (A : Type) [CommRing A] :
    ((G × G →₀ A) ⧸ boundaries₂ (Rep.trivial A G A)) →ₗ[A] (G →₀ A) :=
  Submodule.liftQ (boundaries₂ (Rep.trivial A G A)) (d₂₁ (Rep.trivial A G A)).hom (by
    intro x hx
    exact LinearMap.mem_ker.mpr (mem_cycles₂_of_mem_boundaries₂ x hx))

private lemma q8 {G : Type} [Group G] (A : Type) [CommRing A] (g h : G) :
    q7 A (q0 A g h) = single h (1 : A) - single (g * h) 1 + single g 1 := by
  unfold q7 q0
  rw [Submodule.liftQ_apply]
  change d₂₁ (Rep.trivial A G A) (single (g, h) (1 : A)) = _
  rw [d₂₁_single]
  simp

/-- The group homomorphism `δ : CentExt A →* Multiplicative (G →₀ A)`. -/
private noncomputable def q9 {G : Type} [Group G] (A : Type) [CommRing A] :
    CentExt (G := G) A →* Multiplicative (G →₀ A) where
  toFun x := Multiplicative.ofAdd (q7 A x.1 + single x.2 (1 : A))
  map_one' := by
    change Multiplicative.ofAdd (q7 A (-q0 A 1 1) + single 1 (1 : A)) =
      Multiplicative.ofAdd 0
    congr 1
    rw [map_neg, q8]
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd (q7 A (x.1 + y.1 + q0 A x.2 y.2) +
      single (x.2 * y.2) (1 : A)) =
      Multiplicative.ofAdd ((q7 A x.1 + single x.2 (1 : A)) +
      (q7 A y.1 + single y.2 (1 : A)))
    congr 1
    rw [map_add, map_add, q8]
    abel

/-- Canonical isomorphism `H₂(G, A) ≃ₗ[A] ker(q7 A)`. -/
private noncomputable def q10 {G : Type} [Group G] (A : Type) [CommRing A] :
    groupHomology (Rep.trivial A G A) 2 ≃ₗ[A] LinearMap.ker (q7 (G := G) A) := by
  let B := boundaries₂ (Rep.trivial A G A)
  let Z := cycles₂ (Rep.trivial A G A)
  let qZ : Z →ₗ[A] LinearMap.ker (q7 (G := G) A) :=
    LinearMap.codRestrict (LinearMap.ker (q7 (G := G) A))
      ((Submodule.mkQ B).comp Z.subtype) (fun z => by
        rw [LinearMap.mem_ker]
        exact z.2)
  have hker_qZ : LinearMap.ker qZ = LinearMap.ker (H2π (Rep.trivial A G A)).hom := by
    ext z
    simp only [LinearMap.mem_ker, qZ, LinearMap.codRestrict_apply, Subtype.ext_iff,
      ZeroMemClass.coe_zero, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change z.1 ∈ B ↔ H2π (Rep.trivial A G A) z = 0
    exact (H2π_eq_zero_iff (A := Rep.trivial A G A) z).symm
  have hsurj_qZ : Function.Surjective qZ := by
    rintro ⟨m, hm⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B m
    have hx : x ∈ Z := by
      rw [LinearMap.mem_ker] at hm
      exact hm
    exact ⟨⟨x, hx⟩, rfl⟩
  have hsurj_H2π : Function.Surjective (H2π (Rep.trivial A G A)).hom := by
    intro y
    refine H2_induction_on y (fun z => ⟨z, rfl⟩)
  let e1 := (H2π (Rep.trivial A G A)).hom.quotKerEquivOfSurjective hsurj_H2π
  let e2 := qZ.quotKerEquivOfSurjective hsurj_qZ
  exact e1.symm.trans ((Submodule.quotEquivOfEq _ _ hker_qZ.symm).trans e2)

private lemma q11 {G : Type*} [Group G] (R : Subgroup G) [hR : R.Normal] :
    ⁅(⊤ : Subgroup G), R⁆ ≤ R := by
  rw [Subgroup.commutator_le]
  intro x _ r hr
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _ (hR.conj_mem r hr x) (Subgroup.inv_mem _ hr)

private lemma q12 {G : Type*} [Group G] (R K : Subgroup G) [hK : K.Normal]
    (hcomm : ⁅(⊤ : Subgroup G), R⁆ ≤ K) (x : G) {r : G} (hr : r ∈ R) :
    (QuotientGroup.mk' K) x * (QuotientGroup.mk' K) r =
      (QuotientGroup.mk' K) r * (QuotientGroup.mk' K) x := by
  rw [← map_mul, ← map_mul]
  apply QuotientGroup.eq.mpr
  have hc : ⁅x, r⁆ ∈ K := hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hr)
  have heq : (x * r)⁻¹ * (r * x) = (x * r)⁻¹ * ⁅x, r⁆⁻¹ * (x * r) := by
    simp [commutatorElement_def]; group
  rw [heq]
  exact hK.conj_mem' _ (Subgroup.inv_mem _ hc) _

private lemma q13 {G : Type*} [Group G] (R K H : Subgroup G) [K.Normal]
    (hcomm : ⁅(⊤ : Subgroup G), R⁆ ≤ K) (hHR : H ≤ R)
    (a b : H ⧸ K.subgroupOf H) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  apply QuotientGroup.eq.mpr
  change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ K
  have h := q12 R K hcomm a.1 (hHR b.2)
  rw [← map_mul, ← map_mul] at h
  exact QuotientGroup.eq.mp h

/-- Diamond-free wrapper giving an `AddCommGroup` structure on a commutative group quotient. -/
private structure AbQuot (Q : Type*) where
  val : Q

private def q14 {Q : Type*} [Group Q] (hcomm : ∀ a b : Q, a * b = b * a) :
    AddCommGroup (AbQuot Q) where
  add x y := ⟨x.1 * y.1⟩
  zero := ⟨1⟩
  neg x := ⟨x.1⁻¹⟩
  nsmul n x := ⟨x.1 ^ n⟩
  zsmul z x := ⟨x.1 ^ z⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congr_arg AbQuot.mk (mul_assoc _ _ _)
  zero_add a := by cases a; exact congr_arg AbQuot.mk (one_mul _)
  add_zero a := by cases a; exact congr_arg AbQuot.mk (mul_one _)
  nsmul_zero a := by cases a; exact congr_arg AbQuot.mk (pow_zero _)
  nsmul_succ n a := by cases a; exact congr_arg AbQuot.mk (pow_succ _ _)
  zsmul_zero' a := by cases a; exact congr_arg AbQuot.mk (zpow_zero _)
  zsmul_succ' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot.mk
    change q ^ (Int.ofNat (n + 1)) = q ^ (Int.ofNat n) * q
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, pow_succ]
  zsmul_neg' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot.mk
    change q ^ (Int.negSucc n) = (q ^ (Int.ofNat (n + 1)))⁻¹
    rw [zpow_negSucc, Int.ofNat_eq_natCast, zpow_natCast]
  neg_add_cancel a := by cases a; exact congr_arg AbQuot.mk (inv_mul_cancel _)
  add_comm a b := by cases a; cases b; exact congr_arg AbQuot.mk (hcomm _ _)

/-- Upgrade an `AddMonoidHom` to an `A`-linear map when `ℤ → A` is surjective. -/
private def q15 {A M₁ M₂ : Type*} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (hsurj : Function.Surjective ((↑) : ℤ → A)) (f : M₁ →+ M₂) : M₁ →ₗ[A] M₂ where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    obtain ⟨z, rfl⟩ := hsurj a
    change f ((z : A) • x) = (z : A) • f x
    simp only [Int.cast_smul_eq_zsmul, map_zsmul]

/-- Unified Hopf's formula over a ring `A` with surjective `ℤ → A`. Returns an `AddEquiv`
`H₂(F ⧸ R; A) ≃+ AbQuot (H ⧸ K.subgroupOf H)`. -/
private theorem q16 {ι A : Type} [CommRing A]
    (hA_surj : Function.Surjective ((↑) : ℤ → A))
    (R K H : Subgroup (FreeGroup ι)) [R.Normal] [K.Normal]
    (hcommK : ⁅(⊤ : Subgroup (FreeGroup ι)), R⁆ ≤ K)
    (hKH : K ≤ H) (hHR : H ≤ R)
    (hA_mod : @Module A (AbQuot (R ⧸ K.subgroupOf R)) _
      (q14 (q13 R K R hcommK le_rfl)).toAddCommMonoid)
    (hK_ann : ∀ (f : FreeGroup ι →* CentExt (G := FreeGroup ι ⧸ R) A),
      (∀ x, (f x).2 = QuotientGroup.mk' R x) →
      ∀ r : R, r.1 ∈ K → f r.1 = 1)
    (hH_delta : ∀ (f : FreeGroup ι →* Multiplicative ((FreeGroup ι ⧸ R) →₀ A)),
      ∀ h ∈ H, f h = 1)
    (hH_eta : ∀ (f : FreeGroup ι →* (R ⧸ K.subgroupOf R)),
      ∀ h ∈ H, f h = 1)
    (hΦ_in_H : ∀ (s : (FreeGroup ι ⧸ R) → FreeGroup ι)
      (hπs : ∀ g, QuotientGroup.mk' R (s g) = g)
      (x : (FreeGroup ι ⧸ R) × (FreeGroup ι ⧸ R) →₀ A),
      d₂₁ (Rep.trivial A (FreeGroup ι ⧸ R) A) x = 0 →
      letI : AddCommGroup (AbQuot (R ⧸ K.subgroupOf R)) :=
        q14 (q13 R K R hcommK le_rfl)
      letI : Module A (AbQuot (R ⧸ K.subgroupOf R)) := hA_mod
      let f : (FreeGroup ι ⧸ R) × (FreeGroup ι ⧸ R) → R := fun p =>
        ⟨s p.1 * s p.2 * (s (p.1 * p.2))⁻¹, by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' R (s p.1 * s p.2 * (s (p.1 * p.2))⁻¹) = 1
          rw [map_mul, map_mul, map_inv, hπs, hπs, hπs, mul_inv_cancel]⟩
      let Φ0 : ((FreeGroup ι ⧸ R) × (FreeGroup ι ⧸ R) →₀ A) →ₗ[A]
          AbQuot (R ⧸ K.subgroupOf R) :=
        Finsupp.lsum A fun p =>
          (LinearMap.id (R := A)).smulRight ⟨QuotientGroup.mk' (K.subgroupOf R) (f p)⟩
      ∃ y : H ⧸ K.subgroupOf H,
        QuotientGroup.lift (K.subgroupOf H)
          ((QuotientGroup.mk' (K.subgroupOf R)).comp (Subgroup.inclusion hHR))
          (fun r hr => (QuotientGroup.eq_one_iff _).mpr hr) y = (Φ0 x).1) :
    letI : AddCommGroup (AbQuot (H ⧸ K.subgroupOf H)) :=
      q14 (q13 R K H hcommK hHR)
    Nonempty (groupHomology (Rep.trivial A (FreeGroup ι ⧸ R) A) 2 ≃+
      AbQuot (H ⧸ K.subgroupOf H)) := by
  classical
  let : AddCommGroup (AbQuot (R ⧸ K.subgroupOf R)) :=
    q14 (q13 R K R hcommK le_rfl)
  let : Module A (AbQuot (R ⧸ K.subgroupOf R)) := hA_mod
  let : AddCommGroup (AbQuot (H ⧸ K.subgroupOf H)) :=
    q14 (q13 R K H hcommK hHR)
  let F := FreeGroup ι
  let G := F ⧸ R
  let π : F →* G := QuotientGroup.mk' R
  let qK : F →* F ⧸ K := QuotientGroup.mk' K
  let mkRK : R →* R ⧸ K.subgroupOf R := QuotientGroup.mk' (K.subgroupOf R)
  have hKR : K ≤ R := le_trans hKH hHR
  let s0 : G → F := Function.surjInv QuotientGroup.mk_surjective
  let s : G → F := fun g => if g = 1 then 1 else s0 g
  have hs1 : s 1 = 1 := if_pos rfl
  have hπs : ∀ g : G, π (s g) = g := by
    intro g
    by_cases hg : g = 1
    · subst hg; simp [s]
    · simp only [s, if_neg hg]; exact Function.surjInv_eq QuotientGroup.mk_surjective g
  let f : G × G → R := fun p =>
    ⟨s p.1 * s p.2 * (s (p.1 * p.2))⁻¹, by
      rw [← QuotientGroup.eq_one_iff]
      change π (s p.1 * s p.2 * (s (p.1 * p.2))⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hπs, hπs, hπs, mul_inv_cancel]⟩
  let Φ0 : (G × G →₀ A) →ₗ[A] AbQuot (R ⧸ K.subgroupOf R) :=
    Finsupp.lsum A fun p => (LinearMap.id (R := A)).smulRight ⟨mkRK (f p)⟩
  have hf_cocycle : ∀ g h k : G,
      mkRK (f (h, k)) * (mkRK (f (g * h, k)))⁻¹ * mkRK (f (g, h * k)) * (mkRK (f (g, h)))⁻¹ = 1 := by
    intro g h k
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    rw [show mkRK _ = QuotientGroup.mk _ from rfl, QuotientGroup.eq_one_iff]
    change (f (h, k)).1 * (f (g * h, k)).1⁻¹ * (f (g, h * k)).1 * (f (g, h)).1⁻¹ ∈ K
    rw [← QuotientGroup.eq_one_iff]
    change qK ((f (h, k)).1 * (f (g * h, k)).1⁻¹ * (f (g, h * k)).1 * (f (g, h)).1⁻¹) = 1
    have hfg : ∀ a b : G, qK (s a) * qK (s b) = qK (f (a, b)).1 * qK (s (a * b)) := by
      intro a b; rw [← map_mul, ← map_mul]; congr 1; exact (inv_mul_cancel_right (s a * s b) (s (a * b))).symm
    have hcent := q12 R K hcommK
    have hassoc : qK (f (g, h)).1 * qK (f (g * h, k)).1 * qK (s (g * h * k)) =
        qK (f (h, k)).1 * qK (f (g, h * k)).1 * qK (s (g * (h * k))) := by
      calc qK (f (g, h)).1 * qK (f (g * h, k)).1 * qK (s (g * h * k))
          = qK (f (g, h)).1 * (qK (s (g * h)) * qK (s k)) := by rw [mul_assoc, ← hfg]
        _ = (qK (s g) * qK (s h)) * qK (s k) := by rw [← mul_assoc, ← hfg]
        _ = qK (s g) * (qK (s h) * qK (s k)) := by rw [mul_assoc]
        _ = qK (s g) * (qK (f (h, k)).1 * qK (s (h * k))) := by rw [hfg]
        _ = qK (f (h, k)).1 * (qK (s g) * qK (s (h * k))) := by
            rw [← mul_assoc, hcent (s g) (f (h, k)).2, mul_assoc]
        _ = qK (f (h, k)).1 * qK (f (g, h * k)).1 * qK (s (g * (h * k))) := by
            rw [hfg, ← mul_assoc]
    rw [mul_assoc g h k] at hassoc
    have heq := mul_right_cancel hassoc
    have hcomm1 := hcent (f (g, h)).1 (f (g * h, k)).2
    have hc1 := hcent (f (g * h, k)).1 (f (g, h * k)).2
    have heq2 : qK (f (h, k)).1 * qK (f (g, h * k)).1 = qK (f (g * h, k)).1 * qK (f (g, h)).1 := by
      rw [← heq, hcomm1]
    simp only [map_mul, map_inv]
    have hswap : (qK (f (g * h, k)).1)⁻¹ * qK (f (g, h * k)).1 =
        qK (f (g, h * k)).1 * (qK (f (g * h, k)).1)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc1, mul_assoc, mul_inv_cancel, mul_one]
    calc qK (f (h, k)).1 * (qK (f (g * h, k)).1)⁻¹ * qK (f (g, h * k)).1 * (qK (f (g, h)).1)⁻¹
        = qK (f (h, k)).1 * ((qK (f (g * h, k)).1)⁻¹ * qK (f (g, h * k)).1) * (qK (f (g, h)).1)⁻¹ := by
            simp only [mul_assoc]
      _ = qK (f (h, k)).1 * (qK (f (g, h * k)).1 * (qK (f (g * h, k)).1)⁻¹) * (qK (f (g, h)).1)⁻¹ := by
            rw [hswap]
      _ = (qK (f (h, k)).1 * qK (f (g, h * k)).1) * (qK (f (g * h, k)).1)⁻¹ * (qK (f (g, h)).1)⁻¹ := by
            simp only [mul_assoc]
      _ = (qK (f (g * h, k)).1 * qK (f (g, h)).1) * (qK (f (g * h, k)).1)⁻¹ * (qK (f (g, h)).1)⁻¹ := by
            rw [heq2]
      _ = (qK (f (g, h)).1 * qK (f (g * h, k)).1) * (qK (f (g * h, k)).1)⁻¹ * (qK (f (g, h)).1)⁻¹ := by
            rw [hcomm1]
      _ = 1 := by
            rw [mul_inv_cancel_right, mul_inv_cancel]
  have hΦ0_B2 : boundaries₂ (Rep.trivial A G A) ≤ LinearMap.ker Φ0 := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    induction x using Finsupp.induction with
    | zero => simp
    | single_add t a x _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      change Φ0 (d₃₂ (Rep.trivial A G A) (single t a)) = 0
      rw [d₃₂_single]
      simp only [Representation.trivial_apply, LinearMap.id_apply,
        map_sub, map_add, Φ0, lsum_single, LinearMap.smulRight_apply]
      rw [← smul_sub, ← smul_add, ← smul_sub]
      suffices (⟨mkRK (f (t.2.1, t.2.2))⟩ : AbQuot (R ⧸ K.subgroupOf R)) -
          ⟨mkRK (f (t.1 * t.2.1, t.2.2))⟩ +
          ⟨mkRK (f (t.1, t.2.1 * t.2.2))⟩ -
          ⟨mkRK (f (t.1, t.2.1))⟩ = 0 by rw [this, smul_zero]
      apply congr_arg AbQuot.mk
      exact hf_cocycle t.1 t.2.1 t.2.2
  let M := (G × G →₀ A) ⧸ boundaries₂ (Rep.trivial A G A)
  let Φbar : M →ₗ[A] AbQuot (R ⧸ K.subgroupOf R) :=
    Submodule.liftQ (boundaries₂ (Rep.trivial A G A)) Φ0 hΦ0_B2
  let πtilde : F →* CentExt (G := G) A :=
    FreeGroup.lift (fun i => ⟨0, π (FreeGroup.of i)⟩)
  have hπtilde_snd : ∀ x : F, (πtilde x).2 = π x := by
    intro x
    have hhom : MonoidHom.comp
        { toFun := CentExt.snd
          map_one' := rfl
          map_mul' := fun _ _ => rfl } πtilde = π := by
      apply FreeGroup.ext_hom
      intro i
      simp [πtilde]
    exact DFunLike.congr_fun hhom x
  let ψ : R →* Multiplicative M :=
    { toFun := fun r => Multiplicative.ofAdd ((πtilde r.1).1 + q0 A 1 1)
      map_one' := by
        change Multiplicative.ofAdd ((-q0 A 1 1) + q0 A 1 1) =
          Multiplicative.ofAdd 0
        congr 1; abel
      map_mul' := fun r₁ r₂ => by
        rw [Subgroup.coe_mul, map_mul]
        change Multiplicative.ofAdd
          ((πtilde r₁.1).1 + (πtilde r₂.1).1 + q0 A (πtilde r₁.1).2 (πtilde r₂.1).2 +
            q0 A 1 1) =
          Multiplicative.ofAdd (((πtilde r₁.1).1 + q0 A 1 1) +
            ((πtilde r₂.1).1 + q0 A 1 1))
        congr 1
        have h1 : (πtilde r₁.1).2 = 1 := by rw [hπtilde_snd]; exact (QuotientGroup.eq_one_iff _).mpr r₁.2
        have h2 : (πtilde r₂.1).2 = 1 := by rw [hπtilde_snd]; exact (QuotientGroup.eq_one_iff _).mpr r₂.2
        rw [h1, h2]; abel }
  have hψ_K : ∀ r : R, r.1 ∈ K → ψ r = 1 := by
    intro r hr
    have h := hK_ann πtilde hπtilde_snd r hr
    change Multiplicative.ofAdd ((πtilde r.1).1 + q0 A 1 1) = Multiplicative.ofAdd 0
    rw [h]; change Multiplicative.ofAdd ((-q0 A 1 1) + q0 A 1 1) = _
    congr 1; abel
  have hψ_ker : ∀ r : H, q7 A (Multiplicative.toAdd (ψ ⟨r.1, hHR r.2⟩)) = 0 := by
    intro r
    have hcomp : (q9 (G := G) A).comp πtilde r.1 = 1 :=
      hH_delta ((q9 (G := G) A).comp πtilde) r.1 r.2
    have hr2 : (πtilde r.1).2 = 1 := by rw [hπtilde_snd]; exact (QuotientGroup.eq_one_iff _).mpr (hHR r.2)
    change Multiplicative.ofAdd (q7 A (πtilde r.1).1 + single (πtilde r.1).2 (1 : A)) =
      Multiplicative.ofAdd 0 at hcomp
    have h0 : q7 A (πtilde r.1).1 + single 1 (1 : A) = 0 := by
      rw [hr2] at hcomp; exact Multiplicative.ofAdd.injective hcomp
    change q7 A ((πtilde r.1).1 + q0 A 1 1) = 0
    rw [map_add, q8]
    simp only [mul_one, sub_self, zero_add]
    exact h0
  let ψH : H →* Multiplicative (LinearMap.ker (q7 (G := G) A)) :=
    { toFun := fun r => Multiplicative.ofAdd ⟨Multiplicative.toAdd (ψ ⟨r.1, hHR r.2⟩), hψ_ker r⟩
      map_one' := by
        apply Multiplicative.toAdd.injective; ext
        change Multiplicative.toAdd (ψ 1) = 0; rw [map_one]; rfl
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective; ext
        change Multiplicative.toAdd (ψ (⟨a.1, hHR a.2⟩ * ⟨b.1, hHR b.2⟩)) = _
        rw [map_mul]; rfl }
  let Ψ_mul : (H ⧸ K.subgroupOf H) →* Multiplicative (LinearMap.ker (q7 (G := G) A)) :=
    QuotientGroup.lift (K.subgroupOf H) ψH (fun r hr => by
      apply Multiplicative.toAdd.injective; ext
      change Multiplicative.toAdd (ψ ⟨r.1, hHR r.2⟩) = 0
      rw [hψ_K ⟨r.1, hHR r.2⟩ hr]; rfl)
  let inclH : (H ⧸ K.subgroupOf H) →* (R ⧸ K.subgroupOf R) :=
    QuotientGroup.lift (K.subgroupOf H) (mkRK.comp (Subgroup.inclusion hHR))
      (fun r hr => (QuotientGroup.eq_one_iff _).mpr hr)
  have hinclH_inj : Function.Injective inclH := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H r =>
    change (QuotientGroup.mk r : H ⧸ K.subgroupOf H) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (QuotientGroup.eq_one_iff (⟨r.1, hHR r.2⟩ : R)).mp hx
  let inclRK : (R ⧸ K.subgroupOf R) →* F ⧸ K :=
    QuotientGroup.lift (K.subgroupOf R) (qK.comp R.subtype)
      (fun a ha => (QuotientGroup.eq_one_iff _).mpr ha)
  have hinclRK_inj : Function.Injective inclRK := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H r =>
    change (QuotientGroup.mk r : R ⧸ K.subgroupOf R) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (QuotientGroup.eq_one_iff r.1).mp hx
  have hinclRK_central : ∀ (y : R ⧸ K.subgroupOf R) (z : F ⧸ K), z * inclRK y = inclRK y * z := by
    intro y z
    induction y using QuotientGroup.induction_on with | H r =>
    induction z using QuotientGroup.induction_on with | H x =>
    exact q12 R K hcommK x r.2
  have h11 : Φbar (q0 A 1 1) = 0 := by
    change Φ0 (single (1, 1) (1 : A)) = 0
    simp only [Φ0, lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    apply congr_arg AbQuot.mk
    change mkRK (f (1, 1)) = 1
    have hf11 : f (1, 1) = 1 := by ext; simp [f, hs1]
    rw [hf11, map_one]
  let σ : CentExt (G := G) A →* F ⧸ K :=
    { toFun := fun p => inclRK (Φbar p.1).1 * qK (s p.2)
      map_one' := by
        change inclRK (Φbar (-q0 A 1 1)).1 * qK (s 1) = 1
        rw [map_neg, h11, neg_zero, hs1, map_one, mul_one]; exact map_one inclRK
      map_mul' := fun p₁ p₂ => by
        change inclRK (Φbar (p₁.1 + p₂.1 + q0 A p₁.2 p₂.2)).1 * qK (s (p₁.2 * p₂.2)) =
          (inclRK (Φbar p₁.1).1 * qK (s p₁.2)) * (inclRK (Φbar p₂.1).1 * qK (s p₂.2))
        rw [map_add, map_add]
        have hcc : inclRK (Φbar (q0 A p₁.2 p₂.2)).1 = qK (f (p₁.2, p₂.2)).1 := by
          change inclRK (Φ0 (single (p₁.2, p₂.2) (1 : A))).1 = _
          simp only [Φ0, lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
          rfl
        change inclRK ((Φbar p₁.1).1 * (Φbar p₂.1).1 * (Φbar (q0 A p₁.2 p₂.2)).1) *
            qK (s (p₁.2 * p₂.2)) = _
        rw [map_mul, map_mul, hcc]
        have hf_eq : qK (f (p₁.2, p₂.2)).1 * qK (s (p₁.2 * p₂.2)) = qK (s p₁.2) * qK (s p₂.2) := by
          rw [← map_mul, ← map_mul]; congr 1; exact inv_mul_cancel_right (s p₁.2 * s p₂.2) (s (p₁.2 * p₂.2))
        rw [mul_assoc, mul_assoc, hf_eq, ← mul_assoc (inclRK (Φbar p₂.1).1),
          ← hinclRK_central (Φbar p₂.1).1 (qK (s p₁.2))]
        simp only [mul_assoc] }
  have hΦΨ : ∀ y : H ⧸ K.subgroupOf H,
      (Φbar (Multiplicative.toAdd (Ψ_mul y)).1).1 = inclH y := by
    intro y
    induction y using QuotientGroup.induction_on with | H r =>
    apply hinclRK_inj
    have hη_mem : ∀ x : F, qK x * (σ (πtilde x))⁻¹ ∈ inclRK.range := by
      intro x
      have hproj : QuotientGroup.map K R (MonoidHom.id F) hKR
          (qK x * (σ (πtilde x))⁻¹) = 1 := by
        rw [map_mul, map_inv]
        have h1 : QuotientGroup.map K R (MonoidHom.id F) hKR (qK x) = π x := rfl
        have h2 : QuotientGroup.map K R (MonoidHom.id F) hKR (σ (πtilde x)) = π x := by
          change QuotientGroup.map K R (MonoidHom.id F) hKR
            (inclRK (Φbar (πtilde x).1).1 * qK (s (πtilde x).2)) = π x
          rw [map_mul]
          have h2a : QuotientGroup.map K R (MonoidHom.id F) hKR
              (inclRK (Φbar (πtilde x).1).1) = 1 := by
            obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (Φbar (πtilde x).1).1
            rw [← ht]
            exact (QuotientGroup.eq_one_iff _).mpr t.2
          rw [h2a, one_mul]
          change π (s (πtilde x).2) = π x
          rw [hπs, hπtilde_snd]
        rw [h1, h2, mul_inv_cancel]
      obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (qK x * (σ (πtilde x))⁻¹)
      rw [← hw] at hproj ⊢
      have hwR : w ∈ R := (QuotientGroup.eq_one_iff _).mp hproj
      exact ⟨mkRK ⟨w, hwR⟩, rfl⟩
    let η : F →* (R ⧸ K.subgroupOf R) :=
      { toFun := fun x => (hη_mem x).choose
        map_one' := hinclRK_inj (by
          rw [(hη_mem 1).choose_spec, map_one, map_one, map_one, map_one, inv_one, mul_one])
        map_mul' := fun a b => hinclRK_inj (by
          have ha := (hη_mem a).choose_spec
          have hb := (hη_mem b).choose_spec
          have hab := (hη_mem (a * b)).choose_spec
          have hcb := hinclRK_central (hη_mem b).choose (σ (πtilde a))
          rw [hb] at hcb
          have hcb' : (σ (πtilde a))⁻¹ * (qK b * (σ (πtilde b))⁻¹) =
              (qK b * (σ (πtilde b))⁻¹) * (σ (πtilde a))⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hcb, mul_assoc, mul_inv_cancel, mul_one]
          calc inclRK (hη_mem (a * b)).choose
              = qK (a * b) * (σ (πtilde (a * b)))⁻¹ := hab
            _ = qK a * qK b * ((σ (πtilde b))⁻¹ * (σ (πtilde a))⁻¹) := by
                rw [map_mul, map_mul, map_mul, mul_inv_rev]
            _ = qK a * ((qK b * (σ (πtilde b))⁻¹) * (σ (πtilde a))⁻¹) := by group
            _ = qK a * ((σ (πtilde a))⁻¹ * (qK b * (σ (πtilde b))⁻¹)) := by rw [← hcb']
            _ = (qK a * (σ (πtilde a))⁻¹) * (qK b * (σ (πtilde b))⁻¹) := by group
            _ = inclRK (hη_mem a).choose * inclRK (hη_mem b).choose := by rw [ha, hb]
            _ = inclRK ((hη_mem a).choose * (hη_mem b).choose) := (map_mul inclRK _ _).symm) }
    have hη_H : η r.1 = 1 := hH_eta η r.1 r.2
    have hq_eq : qK r.1 = σ (πtilde r.1) := by
      have hspec := (hη_mem r.1).choose_spec
      change inclRK (η r.1) = qK r.1 * (σ (πtilde r.1))⁻¹ at hspec
      rw [hη_H, map_one] at hspec
      exact eq_of_mul_inv_eq_one hspec.symm
    have hr2 : (πtilde r.1).2 = 1 := by rw [hπtilde_snd]; exact (QuotientGroup.eq_one_iff _).mpr (hHR r.2)
    change inclRK (Φbar ((πtilde r.1).1 + q0 A 1 1)).1 = qK r.1
    rw [map_add, h11, add_zero, hq_eq]
    change _ = inclRK (Φbar (πtilde r.1).1).1 * qK (s (πtilde r.1).2)
    rw [hr2, hs1, map_one, mul_one]
  have hΨ_surj : Function.Surjective Ψ_mul := by
    intro m0
    let m : LinearMap.ker (q7 (G := G) A) := Multiplicative.toAdd m0
    obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective (boundaries₂ (Rep.trivial A G A)) m.1
    have hx_cyc : d₂₁ (Rep.trivial A G A) x = 0 := by
      have hm := m.2
      rw [← hx_eq] at hm
      exact hm
    obtain ⟨y, hy⟩ := hΦ_in_H s hπs x hx_cyc
    refine ⟨y, ?_⟩
    apply Multiplicative.toAdd.injective
    ext
    let u : G → M := fun g => (πtilde (s g)).1
    have hψ_f : ∀ p : G × G,
        Multiplicative.toAdd (ψ (f p)) =
          q0 A p.1 p.2 + u p.1 + u p.2 - u (p.1 * p.2) := by
      intro p
      have heq : πtilde (s p.1) * πtilde (s p.2) = πtilde (f p).1 * πtilde (s (p.1 * p.2)) := by
        rw [← map_mul, ← map_mul]; congr 1; exact (inv_mul_cancel_right (s p.1 * s p.2) (s (p.1 * p.2))).symm
      have h1 := congr_arg CentExt.fst heq
      change u p.1 + u p.2 + q0 A (πtilde (s p.1)).2 (πtilde (s p.2)).2 =
        (πtilde (f p).1).1 + u (p.1 * p.2) +
          q0 A (πtilde (f p).1).2 (πtilde (s (p.1 * p.2))).2 at h1
      have hf1 : π (f p).1 = 1 := (QuotientGroup.eq_one_iff _).mpr (f p).2
      rw [hπtilde_snd, hπtilde_snd, hπtilde_snd, hπtilde_snd, hπs, hπs, hπs, hf1,
        q3] at h1
      change (πtilde (f p).1).1 + q0 A 1 1 = _
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h1.symm]; abel)
    let ψRK_add : AbQuot (R ⧸ K.subgroupOf R) →+ M :=
      { toFun := fun q => Multiplicative.toAdd (QuotientGroup.lift (K.subgroupOf R) ψ hψ_K q.1)
        map_zero' := by change Multiplicative.toAdd (QuotientGroup.lift _ ψ hψ_K 1) = 0; rw [map_one]; rfl
        map_add' := fun a b => by
          change Multiplicative.toAdd (QuotientGroup.lift _ ψ hψ_K (a.1 * b.1)) = _
          rw [map_mul]; rfl }
    let ψRK_lin : AbQuot (R ⧸ K.subgroupOf R) →ₗ[A] M := q15 hA_surj ψRK_add
    have hval : (Multiplicative.toAdd (Ψ_mul y)).1 = ψRK_lin (Φ0 x) := by
      have h1 : ψRK_lin ⟨inclH y⟩ = (Multiplicative.toAdd (Ψ_mul y)).1 := by
        induction y using QuotientGroup.induction_on with | H r => rfl
      rw [← h1, hy]
    rw [hval]
    change ψRK_lin (Φ0 x) = m.1
    rw [← hx_eq]
    let uMap : (G →₀ A) →ₗ[A] M :=
      Finsupp.lsum A fun g => (LinearMap.id (R := A)).smulRight (u g)
    have hcomp : ψRK_lin.comp Φ0 = Submodule.mkQ (boundaries₂ (Rep.trivial A G A)) +
        uMap.comp (d₂₁ (Rep.trivial A G A)).hom := by
      ext p
      simp only [LinearMap.comp_apply, LinearMap.add_apply, lsingle_apply, Φ0, uMap, lsum_single,
        LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, Submodule.mkQ_apply]
      have hd : (d₂₁ (Rep.trivial A G A)).hom (single p (1 : A)) =
          single p.2 1 - single (p.1 * p.2) 1 + single p.1 1 := by
        change d₂₁ (Rep.trivial A G A) (single p (1 : A)) = _
        rw [d₂₁_single]; simp
      rw [hd, map_add, map_sub]
      simp only [lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
      change Multiplicative.toAdd (ψ (f p)) = q0 A p.1 p.2 + (u p.2 - u (p.1 * p.2) + u p.1)
      rw [hψ_f p]; abel
    have hres := LinearMap.congr_fun hcomp x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply] at hres
    rw [hres, show (d₂₁ (Rep.trivial A G A)).hom x = 0 from hx_cyc, map_zero, add_zero]
  have hΨ_inj : Function.Injective Ψ_mul := by
    intro y₁ y₂ h
    apply hinclH_inj
    rw [← hΦΨ y₁, ← hΦΨ y₂, h]
  let Ψ_add : AbQuot (H ⧸ K.subgroupOf H) →+ LinearMap.ker (q7 (G := G) A) :=
    { toFun := fun q => Multiplicative.toAdd (Ψ_mul q.1)
      map_zero' := by change Multiplicative.toAdd (Ψ_mul 1) = 0; rw [map_one]; rfl
      map_add' := fun a b => by change Multiplicative.toAdd (Ψ_mul (a.1 * b.1)) = _; rw [map_mul]; rfl }
  have hΨ_add_bij : Function.Bijective Ψ_add := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h; congr 1; exact hΨ_inj (Multiplicative.toAdd.injective h)
    · intro m; obtain ⟨y, hy⟩ := hΨ_surj (Multiplicative.ofAdd m)
      exact ⟨⟨y⟩, by change Multiplicative.toAdd (Ψ_mul y) = m; rw [hy]; rfl⟩
  let eΨ : AbQuot (H ⧸ K.subgroupOf H) ≃+ LinearMap.ker (q7 (G := G) A) :=
    AddEquiv.ofBijective Ψ_add hΨ_add_bij
  exact ⟨(q10 (G := G) A).toAddEquiv.trans eΨ.symm⟩

/-- Hopf's formula over `ℤ`: `H₂(F ⧸ R; ℤ) ≃+ AbQuot ((R ⊓ [F, F]) ⧸ [F, R])`. -/
theorem q17 {ι : Type} (R : Subgroup (FreeGroup ι)) [R.Normal] :
    let F := FreeGroup ι
    let K : Subgroup F := ⁅(⊤ : Subgroup F), R⁆
    let H : Subgroup F := R ⊓ commutator F
    letI : AddCommGroup (AbQuot (H ⧸ K.subgroupOf H)) :=
      q14 (q13 R K H le_rfl inf_le_left)
    Nonempty (groupHomology (Rep.trivial ℤ (F ⧸ R) ℤ) 2 ≃+
      AbQuot (H ⧸ K.subgroupOf H)) := by
  intro F K H
  have hKH : K ≤ H := le_inf (q11 R) (Subgroup.commutator_mono le_top le_top)
  let : AddCommGroup (AbQuot (R ⧸ K.subgroupOf R)) :=
    q14 (q13 R K R le_rfl le_rfl)
  exact q16 (A := ℤ) (fun z => ⟨z, rfl⟩) R K H le_rfl hKH inf_le_left
    inferInstance
    (fun f hf r hr => by
      have hle : K ≤ f.ker := by
        rw [Subgroup.commutator_le]
        intro x _ y hy
        rw [MonoidHom.mem_ker, map_commutatorElement]
        have hy2 : (f y).2 = 1 := by rw [hf]; exact (QuotientGroup.eq_one_iff _).mpr hy
        have hcy : f y = ⟨(f y).1, 1⟩ := by cases h : f y; simp_all
        rw [commutatorElement_def, hcy, q6, mul_assoc (⟨(f y).1, 1⟩ : CentExt ℤ),
          mul_inv_cancel, mul_one, mul_inv_cancel]
      exact hle hr)
    (fun f h hh => by
      have hle : commutator F ≤ f.ker := by
        change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ ≤ f.ker
        rw [Subgroup.commutator_le]
        intro a _ b _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
          mul_comm (f a) (f b), mul_inv_cancel_right, mul_inv_cancel]
      exact hle hh.2)
    (fun f h hh => by
      have hle : commutator F ≤ f.ker := by
        change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ ≤ f.ker
        rw [Subgroup.commutator_le]
        intro a _ b _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
          q13 R K R le_rfl le_rfl (f a) (f b), mul_inv_cancel_right, mul_inv_cancel]
      exact hle hh.2)
    (fun s hπs x hx => by
      dsimp only
      let mkRK : R →* R ⧸ K.subgroupOf R := QuotientGroup.mk' (K.subgroupOf R)
      let f : (F ⧸ R) × (F ⧸ R) → R := fun p =>
        ⟨s p.1 * s p.2 * (s (p.1 * p.2))⁻¹, by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' R (s p.1 * s p.2 * (s (p.1 * p.2))⁻¹) = 1
          rw [map_mul, map_mul, map_inv, hπs, hπs, hπs, mul_inv_cancel]⟩
      let Φ0 : ((F ⧸ R) × (F ⧸ R) →₀ ℤ) →ₗ[ℤ] AbQuot (R ⧸ K.subgroupOf R) :=
        Finsupp.lsum ℤ fun p => (LinearMap.id (R := ℤ)).smulRight ⟨mkRK (f p)⟩
      obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (Φ0 x).1
      let ab : F →* F ⧸ commutator F := QuotientGroup.mk' (commutator F)
      have hab_comm : ∀ a b : F ⧸ commutator F, a * b = b * a := by
        intro a b
        induction a using QuotientGroup.induction_on with | H a =>
        induction b using QuotientGroup.induction_on with | H b =>
        apply QuotientGroup.eq.mpr
        have heq : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
          rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]
        rw [heq]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      let : AddCommGroup (AbQuot (F ⧸ commutator F)) := q14 hab_comm
      let abRK : (R ⧸ K.subgroupOf R) →* (F ⧸ commutator F) :=
        QuotientGroup.lift (K.subgroupOf R) (ab.comp R.subtype) (fun a ha => by
          change (QuotientGroup.mk a.1 : F ⧸ commutator F) = 1
          rw [QuotientGroup.eq_one_iff]
          exact (hKH ha).2)
      have hr_comm : r.1 ∈ commutator F := by
        rw [← QuotientGroup.eq_one_iff]
        change abRK (mkRK r) = 1
        rw [show mkRK r = (Φ0 x).1 from hr]
        let abAdd : AbQuot (R ⧸ K.subgroupOf R) →ₗ[ℤ] AbQuot (F ⧸ commutator F) :=
          AddMonoidHom.toIntLinearMap
            { toFun := fun q => ⟨abRK q.1⟩
              map_zero' := congr_arg AbQuot.mk (map_one abRK)
              map_add' := fun a b => congr_arg AbQuot.mk (map_mul abRK a.1 b.1) }
        suffices abAdd (Φ0 x) = 0 by exact congr_arg AbQuot.val this
        let sAb : (F ⧸ R →₀ ℤ) →ₗ[ℤ] AbQuot (F ⧸ commutator F) :=
          Finsupp.lsum ℤ fun g => (LinearMap.id (R := ℤ)).smulRight ⟨ab (s g)⟩
        have heq : abAdd.comp Φ0 = sAb.comp (d₂₁ (Rep.trivial ℤ (F ⧸ R) ℤ)).hom := by
          ext p
          simp only [LinearMap.comp_apply, lsingle_apply, Φ0, sAb, lsum_single,
            LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
          have hd : (d₂₁ (Rep.trivial ℤ (F ⧸ R) ℤ)).hom (single p (1 : ℤ)) =
              single p.2 1 - single (p.1 * p.2) 1 + single p.1 1 := by
            change d₂₁ (Rep.trivial ℤ (F ⧸ R) ℤ) (single p (1 : ℤ)) = _
            rw [d₂₁_single]; simp
          rw [hd, map_add, map_sub]
          simp only [lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
          change (⟨ab (s p.1 * s p.2 * (s (p.1 * p.2))⁻¹)⟩ : AbQuot (F ⧸ commutator F)) =
            ⟨ab (s p.2)⟩ - ⟨ab (s (p.1 * p.2))⟩ + ⟨ab (s p.1)⟩
          rw [map_mul, map_mul, map_inv]
          change (⟨ab (s p.1)⟩ : AbQuot (F ⧸ commutator F)) + ⟨ab (s p.2)⟩ - ⟨ab (s (p.1 * p.2))⟩ = _
          abel
        have h1 : abAdd (Φ0 x) = sAb (d₂₁ (Rep.trivial ℤ (F ⧸ R) ℤ) x) :=
          LinearMap.congr_fun heq x
        rw [h1, hx, map_zero]
      exact ⟨QuotientGroup.mk ⟨r.1, r.2, hr_comm⟩, hr⟩)

/-- Subgroup generated by `p`-th powers. -/
private def q18 {G : Type*} [Group G] (H : Subgroup G) (p : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | ∃ x ∈ H, x ^ p = g}

private instance sPow_normal {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal] (p : ℕ) :
    (q18 H p).Normal := by
  refine ⟨fun g hg h => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨x, hx, rfl⟩
    refine Subgroup.subset_closure ⟨h * x * h⁻¹, hH.conj_mem x hx h, by rw [conj_pow]⟩
  | one => simp
  | mul x y _ _ hx hy =>
    rw [show h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) by group]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    rw [show h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ hx

/-- Hopf's formula over `ZMod p` when `R ≤ F^p [F, F]`:
`H₂(F ⧸ R; ZMod p) ≃+ AbQuot (R ⧸ (R^p [F, R]))`. -/
theorem q19 {ι : Type} (p : ℕ) [NeZero p] (R : Subgroup (FreeGroup ι)) [R.Normal]
    (hR : R ≤ q18 (⊤ : Subgroup (FreeGroup ι)) p ⊔ commutator (FreeGroup ι)) :
    let F := FreeGroup ι
    let K : Subgroup F := q18 R p ⊔ ⁅(⊤ : Subgroup F), R⁆
    letI : AddCommGroup (AbQuot (R ⧸ K.subgroupOf R)) :=
      q14 (q13 R K R le_sup_right le_rfl)
    Nonempty (groupHomology (Rep.trivial (ZMod p) (F ⧸ R) (ZMod p)) 2 ≃+
      AbQuot (R ⧸ K.subgroupOf R)) := by
  intro F K
  have hcommK : ⁅(⊤ : Subgroup F), R⁆ ≤ K := le_sup_right
  have hKR : K ≤ R := sup_le
    ((Subgroup.closure_le R).mpr fun _ ⟨x, hx, hxp⟩ => hxp ▸ Subgroup.pow_mem R hx p)
    (q11 R)
  let : AddCommGroup (AbQuot (R ⧸ K.subgroupOf R)) :=
    q14 (q13 R K R hcommK le_rfl)
  have hpow_p : ∀ a : AbQuot (R ⧸ K.subgroupOf R), p • a = 0 := by
    rintro ⟨a⟩
    induction a using QuotientGroup.induction_on with | H r =>
    apply congr_arg AbQuot.mk
    change ((QuotientGroup.mk' (K.subgroupOf R)) r) ^ p = 1
    rw [← map_pow (QuotientGroup.mk' (K.subgroupOf R))]
    change (QuotientGroup.mk (r ^ p) : R ⧸ K.subgroupOf R) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (le_sup_left : q18 R p ≤ K) (Subgroup.subset_closure ⟨r.1, r.2, rfl⟩)
  let modRK : Module (ZMod p) (AbQuot (R ⧸ K.subgroupOf R)) :=
    AddCommGroup.zmodModule hpow_p
  exact q16 (A := ZMod p) ZMod.intCast_surjective R K R hcommK hKR le_rfl modRK
    (fun f hf r hr => by
      have hle : K ≤ f.ker := by
        refine sup_le ?_ ?_
        · rw [q18, Subgroup.closure_le]
          rintro _ ⟨x, hx, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          have hx2 : (f x).2 = 1 := by rw [hf]; exact (QuotientGroup.eq_one_iff _).mpr hx
          have hcx : f x = ⟨(f x).1, 1⟩ := by cases h : f x; simp_all
          have hpow_ext : ∀ n : ℕ, (⟨(f x).1, (1 : F ⧸ R)⟩ : CentExt (ZMod p)) ^ n =
              ⟨n • ((f x).1 + q0 (ZMod p) 1 1) - q0 (ZMod p) 1 1, 1⟩ := by
            intro n
            induction n with
            | zero =>
              change CentExt.mk (-q0 (ZMod p) 1 1) 1 = _
              simp
            | succ n ih =>
              rw [pow_succ, ih]
              change CentExt.mk ((n • ((f x).1 + q0 (ZMod p) 1 1) - q0 (ZMod p) 1 1) +
                  (f x).1 + q0 (ZMod p) 1 1) (1 * 1) = _
              rw [mul_one, succ_nsmul]
              congr 1; abel
          rw [hcx, hpow_ext p]
          have hpm : p • ((f x).1 + q0 (ZMod p) 1 1) = 0 := by
            rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
          rw [hpm, zero_sub]
          rfl
        · rw [Subgroup.commutator_le]
          intro x _ y hy
          rw [MonoidHom.mem_ker, map_commutatorElement]
          have hy2 : (f y).2 = 1 := by rw [hf]; exact (QuotientGroup.eq_one_iff _).mpr hy
          have hcy : f y = ⟨(f y).1, 1⟩ := by cases h : f y; simp_all
          rw [commutatorElement_def, hcy, q6, mul_assoc (⟨(f y).1, 1⟩ : CentExt (ZMod p)),
            mul_inv_cancel, mul_one, mul_inv_cancel]
      exact hle hr)
    (fun f h hh => by
      have hle : q18 (⊤ : Subgroup F) p ⊔ commutator F ≤ f.ker := by
        refine sup_le ?_ ?_
        · rw [q18, Subgroup.closure_le]
          rintro _ ⟨x, _, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          change Multiplicative.ofAdd (p • Multiplicative.toAdd (f x)) = Multiplicative.ofAdd 0
          congr 1
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
        · change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ ≤ f.ker
          rw [Subgroup.commutator_le]
          intro a _ b _
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
            mul_comm (f a) (f b), mul_inv_cancel_right, mul_inv_cancel]
      exact hle (hR hh))
    (fun f h hh => by
      have hle : q18 (⊤ : Subgroup F) p ⊔ commutator F ≤ f.ker := by
        refine sup_le ?_ ?_
        · rw [q18, Subgroup.closure_le]
          rintro _ ⟨x, _, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          exact congr_arg AbQuot.val (hpow_p ⟨f x⟩)
        · change ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ ≤ f.ker
          rw [Subgroup.commutator_le]
          intro a _ b _
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
            q13 R K R hcommK le_rfl (f a) (f b), mul_inv_cancel_right, mul_inv_cancel]
      exact hle (hR hh))
    (fun s hπs x _ => by
      dsimp only
      have hid : QuotientGroup.lift (K.subgroupOf R)
          ((QuotientGroup.mk' (K.subgroupOf R)).comp (Subgroup.inclusion le_rfl))
          (fun r hr => (QuotientGroup.eq_one_iff _).mpr hr) = MonoidHom.id _ := by
        ext r; rfl
      rw [hid]
      exact ⟨_, rfl⟩)

end Hopf

end Part1


namespace Part2

open ArithmeticFunction

section Lyndon

/-- A nonempty word `w` is Lyndon if it is strictly lexicographically smaller than every
proper nonempty suffix of `w`. -/
def q20 {n : ℕ} (w : List (Fin n)) : Prop :=
  w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v

private lemma q21 {α : Type*} [LinearOrder α] {a b : List α} :
    a < b ↔ List.Lex (· < ·) a b := Iff.rfl

private lemma q22 {α : Type*} [LinearOrder α] (u a b : List α) :
    u ++ a < u ++ b ↔ a < b := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, q21]
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl x)
      | cons h' => exact ih.mp h'
    · intro h
      exact List.Lex.cons (ih.mpr h)

private lemma q23 {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) :
    a₁ ++ b₁ < a₂ ++ b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, q21]
      constructor
      · intro h
        cases h with
        | rel hlt => exact Or.inl (List.Lex.rel hlt)
        | cons h' =>
          rcases (ih hlen).mp h' with hlt | ⟨rfl, hb⟩
          · exact Or.inl (List.Lex.cons hlt)
          · exact Or.inr ⟨rfl, hb⟩
      · rintro (h | ⟨heq, hb⟩)
        · cases h with
          | rel hlt => exact List.Lex.rel hlt
          | cons h' => exact List.Lex.cons ((ih hlen).mpr (Or.inl h'))
        · cases heq
          exact List.Lex.cons ((ih hlen).mpr (Or.inr ⟨rfl, hb⟩))

private lemma q24 {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ ++ b₁ ≤ a₂ ++ b₂ := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rcases eq_or_lt_of_le hb with rfl | hblt
    · exact le_rfl
    · exact le_of_lt ((q22 a₁ b₁ b₂).mpr hblt)
  · exact le_of_lt ((q23 hlen).mpr (Or.inl hlt))

private lemma q25 {α : Type*} [LinearOrder α]
    {a b : List α} (hlt : a < b) (hnp : ¬ a <+: b) (c d : List α) :
    a ++ c < b ++ d := by
  induction a generalizing b with
  | nil => exact absurd (List.nil_prefix) hnp
  | cons x xs ih =>
    cases b with
    | nil => exact absurd hlt (by simp [q21])
    | cons y ys =>
      simp only [List.cons_append, q21] at hlt ⊢
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons h' =>
        apply List.Lex.cons
        apply ih h'
        intro hp
        exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

private lemma q26 {α : Type*} [LinearOrder α] (a b : List α) :
    a ≤ a ++ b := by
  induction a with
  | nil =>
    cases b with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt List.Lex.nil
  | cons x xs ih =>
    rcases eq_or_lt_of_le ih with heq | hlt
    · rw [List.cons_append, ← heq]
    · exact le_of_lt (List.Lex.cons hlt)

private lemma q27 {α : Type*} [LinearOrder α] (a : List α) {b : List α} (hb : b ≠ []) :
    a < a ++ b := by
  rcases eq_or_lt_of_le (q26 a b) with heq | hlt
  · exfalso
    have hlen := congr_arg List.length heq
    rw [List.length_append] at hlen
    have : b.length = 0 := by omega
    exact hb (List.length_eq_zero_iff.mp this)
  · exact hlt

private lemma q28 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) :
    q20 w ↔ ∀ i, 0 < i → i < w.length → w < w.rotate i := by
  constructor
  · rintro ⟨_, hL⟩ i hi hlt
    have htake : w.take i ≠ [] := by
      intro h; have := congr_arg List.length h; simp [le_of_lt hlt] at this; omega
    have hdrop : w.drop i ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    have hsplit : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
    have hlt_v : w < w.drop i := hL (w.take i) (w.drop i) htake hdrop hsplit
    have hnp : ¬ w <+: w.drop i := by
      intro hp
      have hle := hp.length_le
      simp at hle
      omega
    have hrot : w.rotate i = w.drop i ++ w.take i := by
      rw [List.rotate_eq_drop_append_take (le_of_lt hlt)]
    rw [hrot]
    simpa using q25 hlt_v hnp [] (w.take i)
  · intro hrot
    refine ⟨hw, fun u v hu hv huv => ?_⟩
    by_contra hle
    push Not at hle
    have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
    have hvlen : 0 < v.length := List.length_pos_of_ne_nil hv
    have hwlen : w.length = u.length + v.length := by rw [huv, List.length_append]
    have hj_lt : u.length < w.length := by omega
    have hrot_u : w.rotate u.length = v ++ u := by
      rw [List.rotate_eq_drop_append_take (le_of_lt hj_lt), huv,
        List.drop_left, List.take_left]
    have hlt_vu : w < v ++ u := by rw [← hrot_u]; exact hrot u.length hulen hj_lt
    -- Must have v <+: w
    have hpref : v <+: w := by
      by_contra hnp
      rcases eq_or_lt_of_le hle with rfl | hvlt
      · omega
      · have := q25 hvlt hnp u []
        simp only [List.append_nil] at this
        exact absurd (lt_trans hlt_vu this) (lt_irrefl w)
    -- Periodicity of w with period j = u.length using getElem?
    let j := u.length
    have hper : ∀ t, t + j < w.length → w[t]? = w[t + j]? := by
      intro t ht
      have ht_v : t < v.length := by omega
      have hv_eq : v = w.drop j := by rw [huv, List.drop_left]
      obtain ⟨s, hs⟩ := hpref
      have h1 : w[t]? = v[t]? := by
        rw [← hs, List.getElem?_append_left ht_v]
      have h2 : v[t]? = w[t + j]? := by
        rw [hv_eq, List.getElem?_drop, Nat.add_comm j t]
      exact h1.trans h2
    have hper_mul : ∀ m t, t + m * j < w.length → w[t]? = w[t + m * j]? := by
      intro m
      induction m with
      | zero => intro t _; simp
      | succ m ih =>
        intro t ht
        have hm1 : (m + 1) * j = m * j + j := Nat.succ_mul m j
        have h1 : t + m * j < w.length := by rw [hm1] at ht; omega
        have h2 : (t + m * j) + j < w.length := by rw [hm1] at ht; omega
        rw [ih t h1, hper (t + m * j) h2]
        congr 1; rw [hm1]; omega
    let q := w.length / j
    let r := w.length % j
    have hqr : q * j + r = w.length := by
      have := Nat.div_add_mod w.length j
      rw [mul_comm] at this
      exact this
    have hq_pos : 0 < q := Nat.div_pos (le_of_lt hj_lt) hulen
    by_cases hr0 : r = 0
    · have hrot_eq : w.rotate j = w := by
        rw [List.rotate_eq_drop_append_take (le_of_lt hj_lt)]
        apply List.ext_getElem?
        intro i
        by_cases hi : i < w.length
        · by_cases h1 : i < w.length - j
          · rw [List.getElem?_append_left (by simp; exact h1), List.getElem?_drop, Nat.add_comm]
            exact (hper i (by omega)).symm
          · rw [List.getElem?_append_right (by simp; omega)]
            rw [List.length_drop, List.getElem?_take_of_lt (show i - (w.length - u.length) < u.length by omega)]
            have hqj : q * j = w.length := by omega
            have hmul : (q - 1) * j + j = q * j := by
              cases hq : q with
              | zero => omega
              | succ q' => simp [Nat.succ_mul]
            have hidx : i - (w.length - j) + (q - 1) * j = i := by omega
            have hlt_m : i - (w.length - j) + (q - 1) * j < w.length := by omega
            have := hper_mul (q - 1) (i - (w.length - j)) hlt_m
            rw [hidx] at this
            exact this
        · have hlen_rot : (w.drop u.length ++ w.take u.length).length = w.length := by
            simp [le_of_lt hj_lt]
          have h1 : (w.drop u.length ++ w.take u.length)[i]? = none :=
            List.getElem?_eq_none (by omega)
          have h2 : w[i]? = none := List.getElem?_eq_none (by omega)
          rw [h1, h2]
      exact absurd (hrot j hulen hj_lt) (by rw [hrot_eq]; exact lt_irrefl w)
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_lt_j : r < j := Nat.mod_lt w.length hulen
      have hr_lt : r < w.length := lt_trans hr_lt_j hj_lt
      have hqj_pos : 0 < q * j := Nat.mul_pos hq_pos hulen
      have hqj_lt : q * j < w.length := by omega
      have hdrop_eq_take : w.drop (q * j) = w.take r := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < r
        · rw [List.getElem?_drop, List.getElem?_take_of_lt hi, Nat.add_comm]
          exact (hper_mul q i (by omega)).symm
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      have hlt1 : w < w.rotate (q * j) := hrot (q * j) hqj_pos hqj_lt
      rw [List.rotate_eq_drop_append_take (le_of_lt hqj_lt), hdrop_eq_take] at hlt1
      have hlt1' : w.take r ++ w.drop r < w.take r ++ w.take (q * j) := by
        rwa [List.take_append_drop]
      have hlt2 : w.drop r < w.take (q * j) := (q22 (w.take r) _ _).mp hlt1'
      have hsame : (w.drop r).length = (w.take (q * j)).length := by
        simp [le_of_lt hqj_lt]; omega
      have hlt3 : w.drop r ++ w.take r < w.take (q * j) ++ w.take r :=
        (q23 hsame).mpr (Or.inl hlt2)
      have hrot_r : w.rotate r = w.drop r ++ w.take r := List.rotate_eq_drop_append_take (le_of_lt hr_lt)
      have hw_r : w.take (q * j) ++ w.take r = w := by
        rw [← hdrop_eq_take, List.take_append_drop]
      rw [← hrot_r, hw_r] at hlt3
      exact absurd (lt_trans (hrot r hr_pos hr_lt) hlt3) (lt_irrefl w)

private lemma q29 {n : ℕ} {u v : List (Fin n)}
    (hu : q20 u) (hv : q20 v) (huv : u < v) :
    q20 (u ++ v) := by
  refine ⟨by simp [hu.1], fun a b ha hb hab => ?_⟩
  by_cases h1 : a.length < u.length
  · have hb_split : b = u.drop a.length ++ v := by
      have := congr_arg (List.drop a.length) hab
      rw [List.drop_left, List.drop_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have ha_eq : a = u.take a.length := by
      have := congr_arg (List.take a.length) hab
      rw [List.take_left, List.take_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have hdrop_ne : u.drop a.length ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    have hlt_u : u < u.drop a.length := hu.2 (u.take a.length) (u.drop a.length)
      (by rwa [← ha_eq]) hdrop_ne (List.take_append_drop _ _).symm
    have hnp : ¬ u <+: u.drop a.length := by
      intro hp; have := hp.length_le; simp at this
      have := List.length_pos_of_ne_nil ha; omega
    rw [hb_split]
    exact q25 hlt_u hnp v v
  · by_cases h2 : a.length = u.length
    · have hb_eq : b = v := by
        have := congr_arg (List.drop a.length) hab
        rw [List.drop_left, h2, List.drop_left] at this
        exact this.symm
      rw [hb_eq]
      by_cases hpu : u <+: v
      · obtain ⟨t, ht⟩ := hpu
        have ht_ne : t ≠ [] := by
          intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
        have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
        calc u ++ v < u ++ t := (q22 u v t).mpr hlt_t
          _ = v := ht
      · simpa using q25 huv hpu v []
    · have hlt_ua : u.length < a.length := by omega
      let c := a.drop u.length
      have hc_ne : c ≠ [] := by
        intro h; have := congr_arg List.length h; simp [c] at this; omega
      have hv_split : v = c ++ b := by
        have := congr_arg (List.drop u.length) hab
        rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt_ua)] at this
        exact this
      have hvb : v < b := hv.2 c b hc_ne hb hv_split
      have huv_lt_v : u ++ v < v := by
        by_cases hpu : u <+: v
        · obtain ⟨t, ht⟩ := hpu
          have ht_ne : t ≠ [] := by
            intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
          have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
          calc u ++ v < u ++ t := (q22 u v t).mpr hlt_t
            _ = v := ht
        · simpa using q25 huv hpu v []
      exact lt_trans huv_lt_v hvb

/-- The Witt rank `ℓ_n(m) = (1/m) ∑_{d ∣ m} μ(m/d) n^d`. -/
def wittRank (n m : ℕ) : ℕ :=
  Int.toNat ((∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (n : ℤ) ^ d) / (m : ℤ))

/-- Minimal positive period of a nonempty word `w`: smallest `d ≥ 1` with `w.rotate d = w`. -/
private noncomputable def q31 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) : ℕ :=
  Nat.find (⟨w.length, List.length_pos_of_ne_nil hw, List.rotate_length w⟩ :
    ∃ d, 0 < d ∧ w.rotate d = w)

private lemma q32 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) : 0 < q31 w hw :=
  (Nat.find_spec (⟨w.length, List.length_pos_of_ne_nil hw, List.rotate_length w⟩ :
    ∃ d, 0 < d ∧ w.rotate d = w)).1

private lemma q33 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) :
    w.rotate (q31 w hw) = w :=
  (Nat.find_spec (⟨w.length, List.length_pos_of_ne_nil hw, List.rotate_length w⟩ :
    ∃ d, 0 < d ∧ w.rotate d = w)).2

private lemma q34 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) {d : ℕ}
    (hd : 0 < d) (hrot : w.rotate d = w) : q31 w hw ≤ d :=
  Nat.find_min' _ ⟨hd, hrot⟩

private lemma q35 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) {k : ℕ}
    (hrot : w.rotate k = w) : q31 w hw ∣ k := by
  let d := q31 w hw
  have hd : 0 < d := q32 w hw
  have hrot_d : w.rotate d = w := q33 w hw
  have hrot_mul : ∀ q, w.rotate (q * d) = w := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← List.rotate_rotate, ih, hrot_d]
  have hrem : w.rotate (k % d) = w := by
    have hdiv : k = k / d * d + k % d := (Nat.div_add_mod' k d).symm
    have h1 : w.rotate (k / d * d + k % d) = w := by rw [← hdiv]; exact hrot
    rw [← List.rotate_rotate, hrot_mul (k / d)] at h1
    exact h1
  by_contra hndvd
  have hmod_pos : 0 < k % d := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : k % d < d := Nat.mod_lt k hd
  exact absurd (q34 w hw hmod_pos hrem) (not_le_of_gt hmod_lt)

private lemma q36 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) :
    q31 w hw ∣ w.length :=
  q35 w hw (List.rotate_length w)

private lemma q37 {α : Type*} (u : List α) (k : ℕ) :
    u.rotate (k % u.length) = u.rotate k := by
  by_cases hu : u.length = 0
  · rw [List.length_eq_zero_iff.mp hu]; simp
  · have hq : ∀ q, u.rotate (q * u.length) = u := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← List.rotate_rotate, ih, List.rotate_length]
    conv_rhs => rw [← Nat.div_add_mod' k u.length, ← List.rotate_rotate, hq]

private lemma q38 {n : ℕ} (u : List (Fin n)) (hu : u ≠ [])
    (hprim : q31 u hu = u.length) {i j : ℕ} (hi : i < u.length) (hj : j < u.length)
    (heq : u.rotate i = u.rotate j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (le_of_not_ge hij)).symm
  have hdiff : u.rotate (j - i) = u := by
    have h1 : (u.rotate i).rotate (j - i) = u.rotate j := by
      rw [List.rotate_rotate, Nat.add_sub_cancel' hij]
    rw [← heq] at h1
    have h2 : ((u.rotate i).rotate (j - i)).rotate (u.length - i) =
        (u.rotate i).rotate (u.length - i) := by rw [h1]
    rw [List.rotate_rotate, List.rotate_rotate, List.rotate_rotate,
      Nat.add_sub_cancel' (le_of_lt hi), List.rotate_length] at h2
    rw [show i + ((j - i) + (u.length - i)) = u.length + (j - i) by omega,
      ← List.rotate_rotate, List.rotate_length] at h2
    exact h2
  have hdvd : u.length ∣ j - i := by rw [← hprim]; exact q35 u hu hdiff
  have hlt : j - i < u.length := by omega
  have hz : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

private lemma q39 {n : ℕ} {w : List (Fin n)} (hw : q20 w) :
    q31 w hw.1 = w.length := by
  have hle : q31 w hw.1 ≤ w.length :=
    q34 w hw.1 (List.length_pos_of_ne_nil hw.1) (List.rotate_length w)
  by_contra hne
  have hlt : q31 w hw.1 < w.length := lt_of_le_of_ne hle hne
  have := (q28 w hw.1).mp hw (q31 w hw.1) (q32 w hw.1) hlt
  rw [q33] at this
  exact lt_irrefl w this

/-- Repeating a list `k` times. -/
private def q40 {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ q40 u k

private lemma q41 {α : Type*} (u : List α) (k : ℕ) :
    (q40 u k).length = k * u.length := by
  induction k with
  | zero => simp [q40]
  | succ k ih => simp [q40, ih, Nat.succ_mul, add_comm]

private lemma q42? {α : Type*} (u : List α) (_hu : 0 < u.length) (k : ℕ)
    (i : ℕ) (hi : i < k * u.length) :
    (q40 u k)[i]? = u[i % u.length]? := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [q40]
    by_cases h : i < u.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right (le_of_not_gt h)]
      rw [Nat.succ_mul] at hi
      rw [ih (i - u.length) (by omega)]
      congr 1
      have : i = (i - u.length) + u.length := by omega
      conv_rhs => rw [this, Nat.add_mod_right]

private lemma q43 {n : ℕ} (w : List (Fin n)) (hw : w ≠ []) :
    let d := q31 w hw
    w = q40 (w.take d) (w.length / d) := by
  intro d
  have hd_pos : 0 < d := q32 w hw
  have hd_dvd : d ∣ w.length := q36 w hw
  have hd_le : d ≤ w.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hw) hd_dvd
  have htake_len : (w.take d).length = d := List.length_take_of_le hd_le
  have hrot_d : w.rotate d = w := q33 w hw
  have hstep : ∀ i, i + d < w.length → w[i]? = w[i + d]? := by
    intro i hi
    have h1 := congr_arg (fun l => l[i]?) hrot_d
    rw [List.rotate_eq_drop_append_take hd_le] at h1
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, Nat.add_comm] at h1
    exact h1.symm
  have hmod : ∀ i, i < w.length → w[i]? = w[i % d]? := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases h : i < d
      · rw [Nat.mod_eq_of_lt h]
      · have h1 := hstep (i - d) (by omega)
        have h2 := ih (i - d) (by omega) (by omega)
        have h3 : (i - d) % d = i % d := by
          conv_rhs => rw [show i = (i - d) + d by omega, Nat.add_mod_right]
        have h4 : i - d + d = i := by omega
        calc w[i]? = w[i - d + d]? := by rw [h4]
          _ = w[i - d]? := h1.symm
          _ = w[(i - d) % d]? := h2
          _ = w[i % d]? := by rw [h3]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hi' : i < w.length / d * (w.take d).length := by
      rw [htake_len, Nat.div_mul_cancel hd_dvd]; exact hi
    rw [q42? (w.take d) (by omega) (w.length / d) i hi', htake_len,
      List.getElem?_take_of_lt (Nat.mod_lt i hd_pos)]
    exact hmod i hi
  · have hlen : (q40 (w.take d) (w.length / d)).length = w.length := by
      rw [q41, htake_len, Nat.div_mul_cancel hd_dvd]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private lemma q44 {α : Type*} (u : List α) (k : ℕ) (r : ℕ) :
    (q40 u k).rotate r = q40 (u.rotate r) k := by
  by_cases hu : u = []
  · subst hu
    have h0 : ∀ m, q40 ([] : List α) m = [] := fun m => by
      induction m with | zero => rfl | succ m ih => simp [q40, ih]
    simp [h0]
  · have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k * u.length
    · have hk_pos : 0 < k := by
        cases k with | zero => simp at hi | succ _ => exact Nat.succ_pos _
      have hi1 : i < ((q40 u k).rotate r).length := by
        rw [List.length_rotate, q41]; exact hi
      have hi2 : i < (q40 (u.rotate r) k).length := by
        rw [q41, List.length_rotate]; exact hi
      have hr1 : ((q40 u k).rotate r)[i]? = (q40 u k)[(i + r) % (k * u.length)]? := by
        have hlen_rep : (q40 u k).length = k * u.length := q41 u k
        rw [List.getElem?_eq_getElem hi1, List.getElem_rotate,
          List.getElem?_eq_getElem (by rw [hlen_rep]; exact Nat.mod_lt _ (Nat.mul_pos hk_pos hulen))]
        congr 1
        simp only [hlen_rep]
      have hr2 : (q40 (u.rotate r) k)[i]? = (u.rotate r)[i % u.length]? := by
        have := q42? (u.rotate r) (by simp [hulen]) k i (by simp [hi])
        simpa [List.length_rotate] using this
      have hr3 : (u.rotate r)[i % u.length]? = u[(i % u.length + r) % u.length]? := by
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; exact Nat.mod_lt _ hulen),
          List.getElem_rotate,
          List.getElem?_eq_getElem (Nat.mod_lt _ hulen)]
      rw [hr1, hr2, hr3, q42? u hulen k _ (Nat.mod_lt _ (Nat.mul_pos hk_pos hulen))]
      congr 1
      have hdvd : u.length ∣ k * u.length := dvd_mul_left u.length k
      rw [Nat.mod_mod_of_dvd _ hdvd]
      conv_lhs => rw [Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    · rw [List.getElem?_eq_none (by rw [List.length_rotate, q41]; omega),
        List.getElem?_eq_none (by rw [q41, List.length_rotate]; omega)]

/-- Words of length `m` on `Fin n`, as a `Fintype` via `List.ofFn`. -/
private def q45 (n m : ℕ) : (Fin m → Fin n) ≃ {w : List (Fin n) // w.length = m} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv f := by ext i; simp
  right_inv w := by
    ext : 1
    apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2; simp

private noncomputable instance wordFintype (n m : ℕ) : Fintype {w : List (Fin n) // w.length = m} :=
  Fintype.ofEquiv (Fin m → Fin n) (q45 n m)

private lemma q46 (n m : ℕ) :
    Fintype.card {w : List (Fin n) // w.length = m} = n ^ m := by
  rw [← Fintype.card_of_bijective (q45 n m).bijective]
  simp

/-- Counting Lyndon words of length `m` on `Fin n` equals `wittRank n m`. -/
theorem q47 (n m : ℕ) (hm : 0 < m) :
    @Fintype.card {w : {w : List (Fin n) // w.length = m} // q20 w.1}
      (by classical exact inferInstance) = wittRank n m := by
  classical
  let L : ℕ → ℕ := fun d => Fintype.card {w : {w : List (Fin n) // w.length = d} // q20 w.1}
  have hsum_all : ∀ k : ℕ, 0 < k → ∑ d ∈ k.divisors, d * L d = n ^ k := by
    intro k hk
    let Dom := Σ d : k.divisors, {w : {w : List (Fin n) // w.length = d.1} // q20 w.1} × Fin d.1
    let toWord : Dom → {w : List (Fin n) // w.length = k} := fun ⟨⟨d, hd⟩, ⟨⟨⟨u, hu_len⟩, hu⟩, r⟩⟩ =>
      ⟨q40 (u.rotate r.1) (k / d), by
        rw [q41, List.length_rotate, hu_len,
          Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]⟩
    have hmp_rep : ∀ (d : ℕ) (hd : d ∈ k.divisors) (u : List (Fin n)) (hu_len : u.length = d)
        (hu : q20 u) (r : Fin d),
        q31 (q40 (u.rotate r.1) (k / d)) (by
          intro h; have := congr_arg List.length h
          rw [q41, List.length_rotate, hu_len,
            Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at this; simp at this; omega) = d := by
      intro d hd u hu_len hu r
      set w := q40 (u.rotate r.1) (k / d) with hw_def
      have hw_ne : w ≠ [] := by
        intro h; have := congr_arg List.length h
        rw [hw_def, q41, List.length_rotate, hu_len,
          Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)] at this; simp at this; omega
      have hrot_d : w.rotate d = w := by
        rw [hw_def, q44, List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
        have hu_d : u.rotate d = u := by rw [← hu_len]; exact List.rotate_length u
        rw [hu_d]
      have hle : q31 w hw_ne ≤ d :=
        q34 w hw_ne (Nat.pos_of_mem_divisors hd) hrot_d
      have hrot_m : (q40 (u.rotate r.1) (k / d)).rotate (q31 w hw_ne) =
          q40 (u.rotate r.1) (k / d) := q33 w hw_ne
      rw [q44] at hrot_m
      have hq_pos : 0 < k / d :=
        Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
      have htk : ∀ l : List (Fin n), l.length = d → (q40 l (k / d)).take d = l := by
        intro l hl
        cases hq : k / d with
        | zero => omega
        | succ q' => simp [q40, ← hl]
      have hu_rot_eq : (u.rotate r.1).rotate (q31 w hw_ne) = u.rotate r.1 := by
        have := congr_arg (List.take d) hrot_m
        rw [htk _ (by simp [hu_len]), htk _ (by simp [hu_len])] at this
        exact this
      have hu_eq : u.rotate (q31 w hw_ne) = u := by
        have h1 : ((u.rotate r.1).rotate (q31 w hw_ne)).rotate (d - r.1) =
            (u.rotate r.1).rotate (d - r.1) := by rw [hu_rot_eq]
        have hu_d : u.rotate d = u := by rw [← hu_len]; exact List.rotate_length u
        rw [List.rotate_rotate, List.rotate_rotate, List.rotate_rotate,
          Nat.add_sub_cancel' (le_of_lt r.2), hu_d] at h1
        rw [show r.1 + (q31 w hw_ne + (d - r.1)) = d + q31 w hw_ne by omega,
          ← List.rotate_rotate, hu_d] at h1
        exact h1
      have hge : d ≤ q31 w hw_ne := by
        rw [← hu_len, ← q39 hu]
        exact q34 u hu.1 (q32 w hw_ne) hu_eq
      exact le_antisymm hle hge
    have hbij : Function.Bijective toWord := by
      constructor
      · rintro ⟨⟨d₁, hd₁⟩, ⟨⟨⟨u₁, hu₁_len⟩, hu₁⟩, r₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨⟨⟨u₂, hu₂_len⟩, hu₂⟩, r₂⟩⟩ heq
        have hlist : q40 (u₁.rotate r₁.1) (k / d₁) =
            q40 (u₂.rotate r₂.1) (k / d₂) := congr_arg Subtype.val heq
        have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
        have hd_eq : d₁ = d₂ := by
          have h1 := hmp_rep d₁ hd₁ u₁ hu₁_len hu₁ r₁
          have h2 := hmp_rep d₂ hd₂ u₂ hu₂_len hu₂ r₂
          rw [← h1, ← h2]
          congr 1
        subst hd_eq
        have hq_pos : 0 < k / d₁ :=
          Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd₁)) hd₁_pos
        have htk : ∀ l : List (Fin n), l.length = d₁ → (q40 l (k / d₁)).take d₁ = l := by
          intro l hl
          cases hq : k / d₁ with
          | zero => omega
          | succ q' => simp [q40, ← hl]
        have hrot_eq : u₁.rotate r₁.1 = u₂.rotate r₂.1 := by
          have := congr_arg (List.take d₁) hlist
          rw [htk _ (by simp [hu₁_len]), htk _ (by simp [hu₂_len])] at this
          exact this
        have hu₁_l : u₁.length = d₁ := hu₁_len
        have hu₂_l : u₂.length = d₁ := hu₂_len
        have hu_eq : u₁ = u₂ := by
          have h2_in_orb : ∃ t < d₁, u₂ = u₁.rotate t := by
            refine ⟨(r₁.1 + (d₁ - r₂.1)) % d₁, Nat.mod_lt _ hd₁_pos, ?_⟩
            have h1 : (u₁.rotate r₁.1).rotate (d₁ - r₂.1) = (u₂.rotate r₂.1).rotate (d₁ - r₂.1) := by
              rw [hrot_eq]
            have hu₂_d : u₂.rotate d₁ = u₂ := by rw [← hu₂_l]; exact List.rotate_length u₂
            rw [List.rotate_rotate, List.rotate_rotate, Nat.add_sub_cancel' (le_of_lt r₂.2),
              hu₂_d] at h1
            have hmod : u₁.rotate ((r₁.1 + (d₁ - r₂.1)) % d₁) = u₁.rotate (r₁.1 + (d₁ - r₂.1)) := by
              simpa [hu₁_l] using q37 u₁ (r₁.1 + (d₁ - r₂.1))
            rw [hmod, h1]
          obtain ⟨t, ht, h2eq⟩ := h2_in_orb
          have ht0 : t = 0 := by
            by_contra htne
            have htpos : 0 < t := Nat.pos_of_ne_zero htne
            have hlt1 : u₁ < u₂ := by
              rw [h2eq]
              exact (q28 u₁ hu₁.1).mp hu₁ t htpos (by omega)
            have hlt2 : u₂ < u₁ := by
              have hu₁_d : u₁.rotate d₁ = u₁ := by rw [← hu₁_l]; exact List.rotate_length u₁
              have hback : u₁ = u₂.rotate (d₁ - t) := by
                rw [h2eq, List.rotate_rotate, Nat.add_sub_cancel' (le_of_lt ht), hu₁_d]
              rw [hback]
              exact (q28 u₂ hu₂.1).mp hu₂ (d₁ - t) (by omega) (by rw [hu₂_l]; omega)
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
          subst ht0
          simpa using h2eq.symm
        subst hu_eq
        have hr_eq : r₁ = r₂ := by
          apply Fin.ext
          exact q38 u₁ hu₁.1 (q39 hu₁)
            (by omega) (by omega) hrot_eq
        subst hr_eq
        rfl
      · rintro ⟨w, hw_len⟩
        have hw_ne : w ≠ [] := by intro h; subst h; simp at hw_len; omega
        let d := q31 w hw_ne
        have hd_pos : 0 < d := q32 w hw_ne
        have hd_dvd : d ∣ k := by rw [← hw_len]; exact q36 w hw_ne
        have hd_mem : d ∈ k.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, Nat.ne_of_gt hk⟩
        have hd_le : d ≤ k := Nat.le_of_dvd hk hd_dvd
        let v : List (Fin n) := w.take d
        have hv_len : v.length = d := List.length_take_of_le (by omega)
        have hv_ne : v ≠ [] := by intro h; rw [h] at hv_len; simp at hv_len; omega
        have hw_rep : w = q40 v (k / d) := by
          rw [← hw_len]; exact q43 w hw_ne
        have hv_prim : q31 v hv_ne = d := by
          have hle : q31 v hv_ne ≤ d :=
            q34 v hv_ne hd_pos (by rw [← hv_len, List.rotate_length])
          have hrot_w : w.rotate (q31 v hv_ne) = w := by
            rw [hw_rep, q44, q33]
          have hge : d ≤ q31 v hv_ne :=
            q34 w hw_ne (q32 v hv_ne) hrot_w
          exact le_antisymm hle hge
        have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
        obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin d => v.rotate i.1)
          Finset.univ_nonempty
        let u : List (Fin n) := v.rotate i₀.1
        have hu_len : u.length = d := by simp [u, hv_len]
        have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len; omega
        have hu_lyndon : q20 u := by
          rw [q28 u hu_ne]
          intro j hj hj_lt
          rw [hu_len] at hj_lt
          let idx : Fin d := ⟨(i₀.1 + j) % d, Nat.mod_lt _ hd_pos⟩
          have hrot_idx : u.rotate j = v.rotate idx.1 := by
            simp only [u, idx, List.rotate_rotate]
            have hmod : v.rotate ((i₀.1 + j) % d) = v.rotate (i₀.1 + j) := by
              simpa [hv_len] using q37 v (i₀.1 + j)
            exact hmod.symm
          rw [hrot_idx]
          have hle : u ≤ v.rotate idx.1 := hi₀_min idx (Finset.mem_univ idx)
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hidx_eq : i₀.1 = idx.1 :=
            q38 v hv_ne (by rw [hv_len, hv_prim]) (by omega) (by omega) heq
          have hj0 : j % d = 0 := by
            have h1 : (i₀.1 + j) % d = i₀.1 % d := by
              change idx.1 = i₀.1 % d
              rw [← hidx_eq, Nat.mod_eq_of_lt i₀.2]
            have hcong : i₀.1 + j ≡ i₀.1 + 0 [MOD d] := by
              change (i₀.1 + j) % d = (i₀.1 + 0) % d
              simpa using h1
            have hj_cong : j ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' i₀.1 hcong
            exact hj_cong
          rw [Nat.mod_eq_of_lt hj_lt] at hj0
          omega
        let r : Fin d := ⟨(d - i₀.1) % d, Nat.mod_lt _ hd_pos⟩
        refine ⟨⟨⟨d, hd_mem⟩, ⟨⟨⟨u, hu_len⟩, hu_lyndon⟩, r⟩⟩, ?_⟩
        ext : 1
        change q40 (u.rotate r.1) (k / d) = w
        rw [hw_rep]
        congr 1
        simp only [u, r, List.rotate_rotate]
        rw [← q37 v, hv_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_sub_cancel' (le_of_lt i₀.2), Nat.mod_self, List.rotate_zero]
    have hcard := Fintype.card_of_bijective hbij
    rw [q46] at hcard
    simp only [Dom, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at hcard
    rw [Finset.sum_coe_sort k.divisors (fun d => L d * d)] at hcard
    calc ∑ d ∈ k.divisors, d * L d
        = ∑ d ∈ k.divisors, L d * d := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = n ^ k := hcard
  have hsum_int : ∀ k : ℕ, 0 < k → ∑ d ∈ k.divisors, (d * L d : ℤ) = (n : ℤ) ^ k := by
    intro k hk
    have := congr_arg (Nat.cast (R := ℤ)) (hsum_all k hk)
    push_cast at this
    exact this
  have hinv : ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (n : ℤ) ^ x.2 =
      (m : ℤ) * (L m : ℤ) := by
    have h1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
      (f := fun d => (d * L d : ℤ)) (g := fun k => (n : ℤ) ^ k)
      (s := {k : ℕ | 0 < k}) (fun _ _ hab hb => Nat.pos_of_dvd_of_pos hab hb)).mp
      (fun k _ hk => hsum_int k hk) m hm hm
    simpa [mul_comm] using h1
  have hcomm : ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (n : ℤ) ^ d =
      (m : ℤ) * (L m : ℤ) := by
    rw [← hinv, Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * (n : ℤ) ^ b)]
  unfold wittRank
  rw [hcomm, Int.mul_ediv_cancel_left _ (by positivity)]
  simp [L]

end Lyndon

end Part2


namespace Part3

section LyndonBasis

/-- A nonempty word `w` is Lyndon if it is strictly lexicographically smaller than every
proper nonempty suffix of `w`. -/
def q20 {n : ℕ} (w : List (Fin n)) : Prop :=
  w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v

private lemma q21 {α : Type*} [LinearOrder α] {a b : List α} :
    a < b ↔ List.Lex (· < ·) a b := Iff.rfl

private lemma q22 {α : Type*} [LinearOrder α] (u a b : List α) :
    u ++ a < u ++ b ↔ a < b := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, q21]
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl x)
      | cons h' => exact ih.mp h'
    · intro h
      exact List.Lex.cons (ih.mpr h)

private lemma q23 {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) :
    a₁ ++ b₁ < a₂ ++ b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, q21]
      constructor
      · intro h
        cases h with
        | rel hlt => exact Or.inl (List.Lex.rel hlt)
        | cons h' =>
          rcases (ih hlen).mp h' with hlt | ⟨rfl, hb⟩
          · exact Or.inl (List.Lex.cons hlt)
          · exact Or.inr ⟨rfl, hb⟩
      · rintro (h | ⟨heq, hb⟩)
        · cases h with
          | rel hlt => exact List.Lex.rel hlt
          | cons h' => exact List.Lex.cons ((ih hlen).mpr (Or.inl h'))
        · cases heq
          exact List.Lex.cons ((ih hlen).mpr (Or.inr ⟨rfl, hb⟩))

private lemma q24 {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ ++ b₁ ≤ a₂ ++ b₂ := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rcases eq_or_lt_of_le hb with rfl | hblt
    · exact le_rfl
    · exact le_of_lt ((q22 a₁ b₁ b₂).mpr hblt)
  · exact le_of_lt ((q23 hlen).mpr (Or.inl hlt))

private lemma q25 {α : Type*} [LinearOrder α]
    {a b : List α} (hlt : a < b) (hnp : ¬ a <+: b) (c d : List α) :
    a ++ c < b ++ d := by
  induction a generalizing b with
  | nil => exact absurd List.nil_prefix hnp
  | cons x xs ih =>
    cases b with
    | nil => exact absurd hlt (by simp [q21])
    | cons y ys =>
      simp only [List.cons_append, q21] at hlt ⊢
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons h' =>
        apply List.Lex.cons
        apply ih h'
        intro hp
        exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

private lemma q26 {α : Type*} [LinearOrder α] (a b : List α) :
    a ≤ a ++ b := by
  induction a with
  | nil =>
    cases b with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt List.Lex.nil
  | cons x xs ih =>
    rcases eq_or_lt_of_le ih with heq | hlt
    · rw [List.cons_append, ← heq]
    · exact le_of_lt (List.Lex.cons hlt)

private lemma q27 {α : Type*} [LinearOrder α] (a : List α) {b : List α} (hb : b ≠ []) :
    a < a ++ b := by
  rcases eq_or_lt_of_le (q26 a b) with heq | hlt
  · exfalso
    have hlen := congr_arg List.length heq
    rw [List.length_append] at hlen
    have : b.length = 0 := by omega
    exact hb (List.length_eq_zero_iff.mp this)
  · exact hlt

private lemma q48 {n : ℕ} (a : Fin n) : q20 [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u v hu hv hab => ?_⟩
  have hlen := congr_arg List.length hab
  simp only [List.length_singleton, List.length_append] at hlen
  have := List.length_pos_of_ne_nil hu
  have := List.length_pos_of_ne_nil hv
  omega

private lemma q29 {n : ℕ} {u v : List (Fin n)}
    (hu : q20 u) (hv : q20 v) (huv : u < v) :
    q20 (u ++ v) := by
  refine ⟨by simp [hu.1], fun a b ha hb hab => ?_⟩
  by_cases h1 : a.length < u.length
  · have hb_split : b = u.drop a.length ++ v := by
      have := congr_arg (List.drop a.length) hab
      rw [List.drop_left, List.drop_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have ha_eq : a = u.take a.length := by
      have := congr_arg (List.take a.length) hab
      rw [List.take_left, List.take_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have hdrop_ne : u.drop a.length ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    have hlt_u : u < u.drop a.length := hu.2 (u.take a.length) (u.drop a.length)
      (by rwa [← ha_eq]) hdrop_ne (List.take_append_drop _ _).symm
    have hnp : ¬ u <+: u.drop a.length := by
      intro hp; have := hp.length_le; simp at this
      have := List.length_pos_of_ne_nil ha; omega
    rw [hb_split]
    exact q25 hlt_u hnp v v
  · by_cases h2 : a.length = u.length
    · have hb_eq : b = v := by
        have := congr_arg (List.drop a.length) hab
        rw [List.drop_left, h2, List.drop_left] at this
        exact this.symm
      rw [hb_eq]
      by_cases hpu : u <+: v
      · obtain ⟨t, ht⟩ := hpu
        have ht_ne : t ≠ [] := by
          intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
        have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
        calc u ++ v < u ++ t := (q22 u v t).mpr hlt_t
          _ = v := ht
      · simpa using q25 huv hpu v []
    · have hlt_ua : u.length < a.length := by omega
      let c := a.drop u.length
      have hc_ne : c ≠ [] := by
        intro h; have := congr_arg List.length h; simp [c] at this; omega
      have hv_split : v = c ++ b := by
        have := congr_arg (List.drop u.length) hab
        rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt_ua)] at this
        exact this
      have hvb : v < b := hv.2 c b hc_ne hb hv_split
      have huv_lt_v : u ++ v < v := by
        by_cases hpu : u <+: v
        · obtain ⟨t, ht⟩ := hpu
          have ht_ne : t ≠ [] := by
            intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
          have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
          calc u ++ v < u ++ t := (q22 u v t).mpr hlt_t
            _ = v := ht
        · simpa using q25 huv hpu v []
      exact lt_trans huv_lt_v hvb

private noncomputable def q49 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : ℕ :=
  let S : Finset ℕ := Finset.Ico 1 w.length
  have hS : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  (Finset.exists_min_image S (fun i => w.drop i) hS).choose

private lemma q50 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    1 ≤ q49 w hlen ∧ q49 w hlen < w.length := by
  have h := (Finset.exists_min_image (Finset.Ico 1 w.length) (fun i => w.drop i)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩).choose_spec.1
  exact Finset.mem_Ico.mp h

private lemma q51 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < w.length) :
    w.drop (q49 w hlen) ≤ w.drop j :=
  (Finset.exists_min_image (Finset.Ico 1 w.length) (fun i => w.drop i)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩).choose_spec.2 j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)

private noncomputable def q52 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : List (Fin n) :=
  w.take (q49 w hlen)

private noncomputable def q53 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : List (Fin n) :=
  w.drop (q49 w hlen)

private lemma q54 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    q52 w hlen ++ q53 w hlen = w :=
  List.take_append_drop _ _

private lemma q55 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    q52 w hlen ≠ [] := by
  have ⟨h1, h2⟩ := q50 w hlen
  intro h; have := congr_arg List.length h; simp [q52, le_of_lt h2] at this; omega

private lemma q56 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    q53 w hlen ≠ [] := by
  have ⟨_, h2⟩ := q50 w hlen
  intro h; have := congr_arg List.length h; simp [q53] at this; omega

private lemma q57 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    (q52 w hlen).length < w.length := by
  have ⟨_, h2⟩ := q50 w hlen
  simp [q52, le_of_lt h2]; exact h2

private lemma q58 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    (q53 w hlen).length < w.length := by
  have ⟨h1, _⟩ := q50 w hlen
  simp [q53]; omega

private lemma q59 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length)
    {a b : List (Fin n)} (ha : a ≠ []) (hb : b ≠ []) (hab : w = a ++ b) :
    q53 w hlen ≤ b := by
  have h1 : 1 ≤ a.length := List.length_pos_of_ne_nil ha
  have h2 : a.length < w.length := by
    rw [hab, List.length_append]; have := List.length_pos_of_ne_nil hb; omega
  have hdrop : w.drop a.length = b := by rw [hab, List.drop_left]
  rw [← hdrop]
  exact q51 w hlen h1 h2

private lemma q60 {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    q20 (q53 w hlen) := by
  refine ⟨q56 w hlen, fun a b ha hb hab => ?_⟩
  have hle : q53 w hlen ≤ b := q59 w hlen
    (a := q52 w hlen ++ a) (b := b)
    (by simp [q55 w hlen]) hb
    (by rw [List.append_assoc, ← hab, q54 w hlen])
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlen_eq := congr_arg List.length hab
  rw [← heq, List.length_append] at hlen_eq
  have := List.length_pos_of_ne_nil ha
  omega

private lemma q61 {n : ℕ} (w : List (Fin n)) (hw : q20 w) (hlen : 2 ≤ w.length) :
    q52 w hlen < q53 w hlen := by
  have h1 : q52 w hlen < w := by
    have hlt := q27 (q52 w hlen) (q56 w hlen)
    rwa [q54 w hlen] at hlt
  have h2 : w < q53 w hlen :=
    hw.2 (q52 w hlen) (q53 w hlen) (q55 w hlen) (q56 w hlen)
      (q54 w hlen).symm
  exact lt_trans h1 h2

private lemma q62 {n : ℕ} (w : List (Fin n)) (hw : q20 w) (hlen : 2 ≤ w.length) :
    q20 (q52 w hlen) := by
  refine ⟨q55 w hlen, fun r s hr hs hrs => ?_⟩
  set u := q52 w hlen
  set v := q53 w hlen
  have huv : w = u ++ v := (q54 w hlen).symm
  by_contra hle
  push Not at hle
  have hlt_sv : w < s ++ v :=
    hw.2 r (s ++ v) hr (by simp [hs]) (by rw [huv, hrs, List.append_assoc])
  by_cases hps : s <+: u
  · obtain ⟨t, ht⟩ := hps
    have ht_ne : t ≠ [] := by
      intro h; subst h; simp at ht
      have hlen_u : u.length = r.length + s.length := by rw [hrs, List.length_append]
      have hlen_s : s.length = u.length := congr_arg List.length ht
      have := List.length_pos_of_ne_nil hr
      omega
    have hw_eq : w = s ++ (t ++ v) := by rw [huv, ← ht, List.append_assoc]
    have hlt_w_sv : s ++ (t ++ v) < s ++ v := by rwa [← hw_eq]
    have htv_lt_v : t ++ v < v := (q22 s (t ++ v) v).mp hlt_w_sv
    have hv_le_tv : v ≤ t ++ v := q59 w hlen hs (by simp [ht_ne]) hw_eq
    exact absurd (lt_of_lt_of_le htv_lt_v hv_le_tv) (lt_irrefl _)
  · rcases eq_or_lt_of_le hle with rfl | hlt_su
    · exact hps (List.prefix_refl _)
    · have hsv_lt_w : s ++ v < u ++ v := q25 hlt_su hps v v
      rw [← huv] at hsv_lt_w
      exact absurd (lt_trans hlt_sv hsv_lt_w) (lt_irrefl _)

private lemma q63 {n : ℕ} {u v : List (Fin n)}
    (hu : q20 u) (hv : q20 v) (huv : u < v) :
    let hlen : 2 ≤ (u ++ v).length := by
      rw [List.length_append]
      have := List.length_pos_of_ne_nil hu.1
      have := List.length_pos_of_ne_nil hv.1; omega
    (q52 (u ++ v) hlen = u ∧ q53 (u ++ v) hlen = v) ↔
      (u.length = 1 ∨ ∃ h2 : 2 ≤ u.length, v ≤ q53 u h2) := by
  intro hlen
  have hlen_u_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu.1
  have hlen_v_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv.1
  constructor
  · rintro ⟨_, hr⟩
    by_cases hu1 : u.length = 1
    · exact Or.inl hu1
    · right
      have h2 : 2 ≤ u.length := by omega
      refine ⟨h2, ?_⟩
      have hv_le : v ≤ q53 u h2 ++ v := by
        have h := q59 (u ++ v) hlen (a := q52 u h2) (b := q53 u h2 ++ v)
          (q55 u h2) (by simp [q56 u h2])
          (by rw [← List.append_assoc, q54 u h2])
        rwa [hr] at h
      by_contra hlt
      push Not at hlt
      by_cases hp : q53 u h2 <+: v
      · obtain ⟨t, ht⟩ := hp
        have ht_ne : t ≠ [] := by
          intro h; subst h; simp at ht; rw [ht] at hlt; exact lt_irrefl _ hlt
        have hlt_vt : v < t := hv.2 (q53 u h2) t (q56 u h2) ht_ne ht.symm
        have h1 : q53 u h2 ++ t ≤ q53 u h2 ++ v := by rwa [ht]
        have h2' : t ≤ v := by
          by_contra hgt; push Not at hgt
          exact absurd ((q22 (q53 u h2) v t).mpr hgt) (not_lt_of_ge h1)
        exact absurd (lt_of_lt_of_le hlt_vt h2') (lt_irrefl _)
      · have h1 := q25 hlt hp v []
        simp only [List.append_nil] at h1
        exact absurd (lt_of_lt_of_le h1 hv_le) (lt_irrefl _)
  · intro hcond
    have hmin_v : ∀ a b : List (Fin n), a ≠ [] → b ≠ [] → u ++ v = a ++ b → v ≤ b := by
      intro a b ha hb hab
      by_cases h1 : a.length < u.length
      · have hb_eq : b = u.drop a.length ++ v := by
          have := congr_arg (List.drop a.length) hab
          rw [List.drop_left, List.drop_append_of_le_length (le_of_lt h1)] at this
          exact this.symm
        have ha_len : 1 ≤ a.length := List.length_pos_of_ne_nil ha
        have h2 : 2 ≤ u.length := by omega
        rcases hcond with hu1 | ⟨_, hv_le_u2⟩
        · omega
        · have hu2_le : q53 u h2 ≤ u.drop a.length :=
            q51 u h2 ha_len h1
          rw [hb_eq]
          exact le_trans hv_le_u2 (le_trans hu2_le (q26 _ _))
      · by_cases h2 : a.length = u.length
        · have hb_eq : b = v := by
            have := congr_arg (List.drop a.length) hab
            rw [List.drop_left, h2, List.drop_left] at this
            exact this.symm
          rw [hb_eq]
        · have hlt_ua : u.length < a.length := by omega
          let c := a.drop u.length
          have hc_ne : c ≠ [] := by
            intro h; have := congr_arg List.length h; simp [c] at this; omega
          have hv_eq : v = c ++ b := by
            have := congr_arg (List.drop u.length) hab
            rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt_ua)] at this
            exact this
          exact le_of_lt (hv.2 c b hc_ne hb hv_eq)
    have hle1 : q53 (u ++ v) hlen ≤ v :=
      q59 (u ++ v) hlen hu.1 hv.1 rfl
    have hle2 : v ≤ q53 (u ++ v) hlen :=
      hmin_v (q52 (u ++ v) hlen) (q53 (u ++ v) hlen)
        (q55 _ _) (q56 _ _) (q54 _ _).symm
    have hreq : q53 (u ++ v) hlen = v := le_antisymm hle1 hle2
    have hleq : q52 (u ++ v) hlen = u := by
      have h := q54 (u ++ v) hlen
      rw [hreq] at h
      exact List.append_cancel_right h
    exact ⟨hleq, hreq⟩

/-- The free associative algebra on `Fin n` over `ℤ`. -/
abbrev q64 (n : ℕ) : Type := MonoidAlgebra ℤ (FreeMonoid (Fin n))

private noncomputable local instance (priority := 100) wordAlgLieRing (n : ℕ) : LieRing (q64 n) :=
  LieRing.ofAssociativeRing

/-- The canonical Lie algebra homomorphism `FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ q64 n`. -/
noncomputable def q65 (n : ℕ) : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ q64 n :=
  FreeLieAlgebra.lift ℤ (fun i : Fin n => (MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) : q64 n))

/-- Standard Lyndon bracketing `b(w) ∈ FreeLieAlgebra ℤ (Fin n)`. -/
noncomputable def q66 {n : ℕ} (w : List (Fin n)) (hw : q20 w) :
    FreeLieAlgebra ℤ (Fin n) :=
  if h : 2 ≤ w.length then
    have : (q52 w h).length < w.length := q57 w h
    have : (q53 w h).length < w.length := q58 w h
    ⁅q66 (q52 w h) (q62 w hw h),
     q66 (q53 w h) (q60 w h)⁆
  else
    match w, hw.1 with
    | [a], _ => FreeLieAlgebra.of ℤ a
    | [], h0 => absurd rfl h0
    | _ :: _ :: _, _ => absurd (by simp : 2 ≤ (_ :: _ :: _).length) h
termination_by w.length

private lemma q67 {n : ℕ} (a : Fin n) :
    q66 [a] (q48 a) = FreeLieAlgebra.of ℤ a := by
  rw [q66]; simp

private lemma q68 {n : ℕ} (w : List (Fin n)) (hw : q20 w) (h : 2 ≤ w.length) :
    q66 w hw =
      ⁅q66 (q52 w h) (q62 w hw h),
       q66 (q53 w h) (q60 w h)⁆ := by
  rw [q66, dif_pos h]

private lemma q69 {n : ℕ} {w₁ w₂ : List (Fin n)} (h : w₁ = w₂)
    (hw₁ : q20 w₁) (hw₂ : q20 w₂) :
    q66 w₁ hw₁ = q66 w₂ hw₂ := by
  subst h; rfl

/-- Image of `q66 w hw` in `q64 n`. -/
noncomputable def q70 {n : ℕ} (w : List (Fin n)) (hw : q20 w) : q64 n :=
  q65 n (q66 w hw)

theorem q71 {n : ℕ} (w : List (Fin n)) (hw : q20 w) :
    (∀ v : List (Fin n), (q70 w hw).coeff (FreeMonoid.toList.symm v) ≠ 0 →
      v.length = w.length ∧ w ≤ v) ∧
    (q70 w hw).coeff (FreeMonoid.toList.symm w) = 1 := by
  classical
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind m ih =>
    by_cases h2 : 2 ≤ w.length
    · set u := q52 w h2
      set v := q53 w h2
      have huL : q20 u := q62 w hw h2
      have hvL : q20 v := q60 w h2
      have huv : u ++ v = w := q54 w h2
      have hu_lt : u.length < m := by rw [← hn]; exact q57 w h2
      have hv_lt : v.length < m := by rw [← hn]; exact q58 w h2
      obtain ⟨hu_supp, hu_one⟩ := ih u.length hu_lt u huL rfl
      obtain ⟨hv_supp, hv_one⟩ := ih v.length hv_lt v hvL rfl
      have hB : q70 w hw = q70 u huL * q70 v hvL -
          q70 v hvL * q70 u huL := by
        unfold q70
        rw [q68 w hw h2, LieHom.map_lie]
        rfl
      have hmul_apply : ∀ (A B : q64 n) (z : List (Fin n)),
          (A * B).coeff (FreeMonoid.toList.symm z) =
            A.coeff.sum fun x a => B.coeff.sum fun y b =>
              if FreeMonoid.toList x ++ FreeMonoid.toList y = z then a * b else 0 := by
        intro A B z
        rw [MonoidAlgebra.mul_def]
        simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hiff : x * y = FreeMonoid.toList.symm z ↔
            FreeMonoid.toList x ++ FreeMonoid.toList y = z := by
          constructor
          · intro h; rw [← FreeMonoid.toList_mul, h]; simp
          · intro h; apply FreeMonoid.toList.injective; rw [FreeMonoid.toList_mul, h]; simp
        by_cases h1 : x * y = FreeMonoid.toList.symm z
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
      have hvu_gt : w < v ++ u := by
        have hlt_v : w < v := hw.2 u v huL.1 hvL.1 huv.symm
        have hnp : ¬ w <+: v := by
          intro hp; have := hp.length_le; rw [← huv, List.length_append] at this
          have := List.length_pos_of_ne_nil huL.1; omega
        simpa using q25 hlt_v hnp [] u
      have hBA_gt : ∀ z : List (Fin n),
          (q70 v hvL * q70 u huL).coeff (FreeMonoid.toList.symm z) ≠ 0 →
          z.length = w.length ∧ w < z := by
        intro z hz
        rw [hmul_apply] at hz
        by_contra hnot
        apply hz
        unfold Finsupp.sum
        apply Finset.sum_eq_zero
        intro y hy
        apply Finset.sum_eq_zero
        intro x hx
        dsimp only
        split_ifs with hxy
        · exfalso
          have hy' := hv_supp (FreeMonoid.toList y) (by simpa using Finsupp.mem_support_iff.mp hy)
          have hx' := hu_supp (FreeMonoid.toList x) (by simpa using Finsupp.mem_support_iff.mp hx)
          have hlen_z : z.length = w.length := by
            rw [← hxy, ← huv, List.length_append, List.length_append, hy'.1, hx'.1, add_comm]
          have hle_vu : v ++ u ≤ z := by
            rw [← hxy]
            exact q24 hy'.1.symm hy'.2 hx'.2
          exact hnot ⟨hlen_z, lt_of_lt_of_le hvu_gt hle_vu⟩
        · rfl
      have hAB_ge : ∀ z : List (Fin n),
          (q70 u huL * q70 v hvL).coeff (FreeMonoid.toList.symm z) ≠ 0 →
          z.length = w.length ∧ w ≤ z := by
        intro z hz
        rw [hmul_apply] at hz
        by_contra hnot
        apply hz
        unfold Finsupp.sum
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        dsimp only
        split_ifs with hxy
        · exfalso
          have hx' := hu_supp (FreeMonoid.toList x) (by simpa using Finsupp.mem_support_iff.mp hx)
          have hy' := hv_supp (FreeMonoid.toList y) (by simpa using Finsupp.mem_support_iff.mp hy)
          have hlen_z : z.length = w.length := by
            rw [← hxy, ← huv, List.length_append, List.length_append, hx'.1, hy'.1]
          have hle_uv : w ≤ z := by
            rw [← huv, ← hxy]
            exact q24 hx'.1.symm hx'.2 hy'.2
          exact hnot ⟨hlen_z, hle_uv⟩
        · rfl
      constructor
      · intro z hz
        rw [hB, MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hz
        by_cases h1 : (q70 u huL * q70 v hvL).coeff (FreeMonoid.toList.symm z) ≠ 0
        · rw [← hn]; exact hAB_ge z h1
        · push Not at h1
          rw [h1, zero_sub, neg_ne_zero] at hz
          have ⟨hl, hlt⟩ := hBA_gt z hz
          exact ⟨hl.trans hn, le_of_lt hlt⟩
      · rw [hB, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        have hBA_zero : (q70 v hvL * q70 u huL).coeff (FreeMonoid.toList.symm w) = 0 := by
          by_contra hne
          exact absurd (hBA_gt w hne).2 (lt_irrefl w)
        rw [hBA_zero, sub_zero, hmul_apply]
        rw [Finsupp.sum_eq_single (FreeMonoid.toList.symm u)]
        · rw [Finsupp.sum_eq_single (FreeMonoid.toList.symm v)]
          · rw [if_pos (by simp [huv]), hu_one, hv_one, mul_one]
          · intro y _ hy_ne
            split_ifs with hxy
            · exfalso
              have hxy' : u ++ FreeMonoid.toList y = u ++ v := by simpa [huv] using hxy
              have hy_eq : FreeMonoid.toList y = v := List.append_cancel_left hxy'
              exact hy_ne (FreeMonoid.toList.injective (by simpa using hy_eq))
            · rfl
          · intro _; simp
        · intro x hx hx_ne
          unfold Finsupp.sum
          apply Finset.sum_eq_zero
          intro y _
          dsimp only
          split_ifs with hxy
          · exfalso
            have hx' := hu_supp (FreeMonoid.toList x) (by simpa using hx)
            have hxy' : FreeMonoid.toList x ++ FreeMonoid.toList y = u ++ v := by rwa [huv]
            have hx_eq : FreeMonoid.toList x = u := by
              have := congr_arg (List.take u.length) hxy'
              rw [List.take_left' hx'.1, List.take_left] at this
              exact this
            exact hx_ne (FreeMonoid.toList.injective (by simpa using hx_eq))
          · rfl
        · intro _; simp
    · match w, hw.1 with
      | [a], _ =>
        have hB : q70 [a] hw = MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ) := by
          unfold q70 q65
          rw [q67]
          exact FreeLieAlgebra.lift_of_apply _ _
        rw [hB]
        constructor
        · intro v hv
          rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
          split_ifs at hv with heq
          · have hv_eq : v = [a] := by
              have := congr_arg FreeMonoid.toList heq
              simpa using this.symm
            subst hv_eq
            exact ⟨hn, le_rfl⟩
          · exact absurd rfl hv
        · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
            if_pos (show FreeMonoid.of a = FreeMonoid.toList.symm [a] by
              apply FreeMonoid.toList.injective; simp)]
      | [], h0 => exact absurd rfl h0
      | _ :: _ :: _, _ => exact absurd (by simp : 2 ≤ (_ :: _ :: _).length) h2

private lemma q72 {n : ℕ} {u₁ u₂ v z : List (Fin n)}
    (hu₁ : u₁ ≠ []) (hu₂ : q20 u₂) (h12 : u₁ < u₂) :
    u₁ ++ u₂ ++ v < u₂ ++ z := by
  by_cases hp : u₁ <+: u₂
  · obtain ⟨t, ht⟩ := hp
    have ht_ne : t ≠ [] := by
      intro h; subst h; simp at ht; rw [ht] at h12; exact lt_irrefl _ h12
    have hlt_u2t : u₂ < t := hu₂.2 u₁ t hu₁ ht_ne ht.symm
    have hnp : ¬ u₂ <+: t := by
      intro hp2; have := hp2.length_le; rw [← ht, List.length_append] at this
      have := List.length_pos_of_ne_nil hu₁; omega
    calc u₁ ++ u₂ ++ v = u₁ ++ (u₂ ++ v) := List.append_assoc _ _ _
      _ < u₁ ++ (t ++ z) := (q22 u₁ _ _).mpr (q25 hlt_u2t hnp v z)
      _ = u₂ ++ z := by rw [← List.append_assoc, ht]
  · rw [List.append_assoc]
    exact q25 h12 hp (u₂ ++ v) z

private lemma q73 {n : ℕ} {u₁ u₂ v z : List (Fin n)}
    (hu₂ : q20 u₂) (hv : q20 v) (h2v : u₂ < v)
    (hz_len : z.length = u₁.length + v.length) (hz : u₁ ++ v ≤ z) :
    u₁ ++ u₂ ++ v < z ++ u₂ := by
  have h2vL : q20 (u₂ ++ v) := q29 hu₂ hv h2v
  have hlt_v : u₂ ++ v < v := h2vL.2 u₂ v hu₂.1 hv.1 rfl
  have hnp : ¬ (u₂ ++ v) <+: v := by
    intro hp; have := hp.length_le; rw [List.length_append] at this
    have := List.length_pos_of_ne_nil hu₂.1; omega
  have h2vu : u₂ ++ v < v ++ u₂ := by simpa using q25 hlt_v hnp [] u₂
  have h1 : u₁ ++ u₂ ++ v < u₁ ++ v ++ u₂ := by
    rw [List.append_assoc, List.append_assoc]
    exact (q22 u₁ _ _).mpr h2vu
  have h2 : u₁ ++ v ++ u₂ ≤ z ++ u₂ :=
    q24 (by rw [List.length_append, hz_len]) hz le_rfl
  exact lt_of_lt_of_le h1 h2

/-- Words of length `m` on `Fin n` as a `Fintype`. -/
private def q74 (n m : ℕ) : (Fin m → Fin n) ≃ {w : List (Fin n) // w.length = m} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv f := by ext i; simp
  right_inv w := by
    ext : 1; apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2; simp

private noncomputable instance wordFintype3 (n m : ℕ) : Fintype {w : List (Fin n) // w.length = m} :=
  Fintype.ofEquiv (Fin m → Fin n) (q74 n m)

/-- Number of words of length `m` strictly greater than `w`. -/
private noncomputable def q75 {n : ℕ} (m : ℕ) (w : List (Fin n)) : ℕ :=
  letI := Classical.decPred (fun x : {x : List (Fin n) // x.length = m} => w < x.1)
  (Finset.univ.filter (fun x : {x : List (Fin n) // x.length = m} => w < x.1)).card

private lemma q76 {n : ℕ} {m : ℕ} {w₁ w₂ : List (Fin n)}
    (hw₂ : w₂.length = m) (hlt : w₁ < w₂) :
    q75 m w₂ < q75 m w₁ := by
  classical
  unfold q75
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hlt hx
  · have hmem := congr_arg (fun s => (⟨w₂, hw₂⟩ : {x : List (Fin n) // x.length = m}) ∈ s) heq
    simp [hlt] at hmem

/-- The `ℤ`-span of Lyndon bracketings of length `m` with word `≥ bound`. -/
private noncomputable def q77 (n m : ℕ) (bound : List (Fin n)) :
    Submodule ℤ (FreeLieAlgebra ℤ (Fin n)) :=
  Submodule.span ℤ {x | ∃ (w : List (Fin n)) (hw : q20 w),
    w.length = m ∧ bound ≤ w ∧ x = q66 w hw}

private lemma q78 {n m : ℕ} {b₁ b₂ : List (Fin n)} (h : b₁ ≤ b₂) :
    q77 n m b₂ ≤ q77 n m b₁ := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, hl, hb, rfl⟩
  exact ⟨w, hw, hl, le_trans h hb, rfl⟩

/-- Key spanning theorem: for Lyndon words `u < v` of total length `m`,
`⁅q66 u, q66 v⁆ ∈ q77 n m (u ++ v)`. -/
theorem q79 {n : ℕ} (m : ℕ) :
    ∀ (u v : List (Fin n)) (hu : q20 u) (hv : q20 v),
      u.length + v.length = m → u < v →
      ⁅q66 u hu, q66 v hv⁆ ∈ q77 n m (u ++ v) := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    -- Middle induction on q75 m (u ++ v)
    suffices hmid : ∀ (c : ℕ) (u v : List (Fin n)) (hu : q20 u) (hv : q20 v),
        u.length + v.length = m → u < v → q75 m (u ++ v) = c →
        ⁅q66 u hu, q66 v hv⁆ ∈ q77 n m (u ++ v) by
      intro u v hu hv hlen huv
      exact hmid (q75 m (u ++ v)) u v hu hv hlen huv rfl
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
      -- Inner induction on u.length
      suffices hinner : ∀ (lu : ℕ) (u v : List (Fin n)) (hu : q20 u) (hv : q20 v),
          u.length + v.length = m → u < v → q75 m (u ++ v) = c → u.length = lu →
          ⁅q66 u hu, q66 v hv⁆ ∈ q77 n m (u ++ v) by
        intro u v hu hv hlen huv hc
        exact hinner u.length u v hu hv hlen huv hc rfl
      intro lu
      induction lu using Nat.strongRecOn with
      | ind lu ihu =>
        intro u v hu hv hlen huv hc hlu
        have hlen_uv : (u ++ v).length = m := by rw [List.length_append, hlen]
        have huvL : q20 (u ++ v) := q29 hu hv huv
        have h2uv : 2 ≤ (u ++ v).length := by
          rw [List.length_append]
          have := List.length_pos_of_ne_nil hu.1
          have := List.length_pos_of_ne_nil hv.1; omega
        -- Check whether (u, v) is the standard factorization of u ++ v
        by_cases hstd : u.length = 1 ∨ ∃ h2 : 2 ≤ u.length, v ≤ q53 u h2
        · have ⟨hL, hR⟩ := (q63 hu hv huv).mpr hstd
          have heq : ⁅q66 u hu, q66 v hv⁆ = q66 (u ++ v) huvL := by
            rw [q68 (u ++ v) huvL h2uv]
            congr 1
            · exact q69 hL.symm _ _
            · exact q69 hR.symm _ _
          rw [heq]
          exact Submodule.subset_span ⟨u ++ v, huvL, hlen_uv, le_rfl, rfl⟩
        · push Not at hstd
          have h2u : 2 ≤ u.length := by
            have := List.length_pos_of_ne_nil hu.1; omega
          have hu2_lt_v : q53 u h2u < v := hstd.2 h2u
          set u₁ := q52 u h2u
          set u₂ := q53 u h2u
          have hu₁L : q20 u₁ := q62 u hu h2u
          have hu₂L : q20 u₂ := q60 u h2u
          have hu_eq : u₁ ++ u₂ = u := q54 u h2u
          have hu1_lt_u2 : u₁ < u₂ := q61 u hu h2u
          have hu1_lt_v : u₁ < v := lt_trans hu1_lt_u2 hu2_lt_v
          have hbu : q66 u hu = ⁅q66 u₁ hu₁L, q66 u₂ hu₂L⁆ :=
            q68 u hu h2u
          -- Jacobi: ⁅⁅u₁, u₂⁆, v⁆ = ⁅u₁, ⁅u₂, v⁆⁆ - ⁅u₂, ⁅u₁, v⁆⁆
          have hjac : ⁅q66 u hu, q66 v hv⁆ =
              ⁅q66 u₁ hu₁L, ⁅q66 u₂ hu₂L, q66 v hv⁆⁆ -
              ⁅q66 u₂ hu₂L, ⁅q66 u₁ hu₁L, q66 v hv⁆⁆ := by
            rw [hbu]
            have := leibniz_lie (q66 u₁ hu₁L) (q66 u₂ hu₂L) (q66 v hv)
            exact eq_sub_of_add_eq this.symm
          rw [hjac]
          refine Submodule.sub_mem _ ?_ ?_
          · -- First term: ⁅b(u₁), ⁅b(u₂), b(v)⁆⁆
            have hm2v : u₂.length + v.length < m := by
              have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
              have := List.length_pos_of_ne_nil hu₁L.1; omega
            have hmem2v : ⁅q66 u₂ hu₂L, q66 v hv⁆ ∈
                q77 n (u₂.length + v.length) (u₂ ++ v) :=
              ihm (u₂.length + v.length) hm2v u₂ v hu₂L hv rfl hu2_lt_v
            -- Linear map y ↦ ⁅b(u₁), y⁆ maps each generator b(w) into q77 n m (u ++ v)
            let ad1 : FreeLieAlgebra ℤ (Fin n) →ₗ[ℤ] FreeLieAlgebra ℤ (Fin n) :=
              LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) (q66 u₁ hu₁L)
            change ad1 ⁅q66 u₂ hu₂L, q66 v hv⁆ ∈ q77 n m (u ++ v)
            have hmap : Submodule.map ad1 (q77 n (u₂.length + v.length) (u₂ ++ v)) ≤
                q77 n m (u ++ v) := by
              rw [q77, Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨w, hw, hw_len, hw_ge, rfl⟩, rfl⟩
              change ⁅q66 u₁ hu₁L, q66 w hw⁆ ∈ q77 n m (u ++ v)
              have hu1_lt_w : u₁ < w := lt_of_lt_of_le (lt_trans hu1_lt_u2 (q27 u₂ hv.1)) hw_ge
              have hlen1w : u₁.length + w.length = m := by
                have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
                omega
              have hle_uw : u ++ v ≤ u₁ ++ w := by
                rw [← hu_eq, List.append_assoc]
                rcases eq_or_lt_of_le hw_ge with heq | hlt
                · rw [heq]
                · exact le_of_lt ((q22 u₁ _ _).mpr hlt)
              rcases eq_or_lt_of_le hle_uw with heq | hlt
              · have hu1_lt_lu : u₁.length < lu := by rw [← hlu]; exact q57 u h2u
                have hc' : q75 m (u₁ ++ w) = c := by rw [← heq, hc]
                have hres := ihu u₁.length hu1_lt_lu u₁ w hu₁L hw hlen1w hu1_lt_w hc' rfl
                rwa [← heq] at hres
              · have hc_lt : q75 m (u₁ ++ w) < c := by
                  rw [← hc]
                  exact q76 (by rw [List.length_append, hlen1w]) hlt
                exact q78 (le_of_lt hlt)
                  (ihc (q75 m (u₁ ++ w)) hc_lt u₁ w hu₁L hw hlen1w hu1_lt_w rfl)
            exact hmap (Submodule.mem_map_of_mem hmem2v)
          · -- Second term: ⁅b(u₂), ⁅b(u₁), b(v)⁆⁆
            have hm1v : u₁.length + v.length < m := by
              have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
              have := List.length_pos_of_ne_nil hu₂L.1; omega
            have hmem1v : ⁅q66 u₁ hu₁L, q66 v hv⁆ ∈
                q77 n (u₁.length + v.length) (u₁ ++ v) :=
              ihm (u₁.length + v.length) hm1v u₁ v hu₁L hv rfl hu1_lt_v
            let ad2 : FreeLieAlgebra ℤ (Fin n) →ₗ[ℤ] FreeLieAlgebra ℤ (Fin n) :=
              LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) (q66 u₂ hu₂L)
            change ad2 ⁅q66 u₁ hu₁L, q66 v hv⁆ ∈ q77 n m (u ++ v)
            have hmap : Submodule.map ad2 (q77 n (u₁.length + v.length) (u₁ ++ v)) ≤
                q77 n m (u ++ v) := by
              rw [q77, Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨z, hz, hz_len, hz_ge, rfl⟩, rfl⟩
              change ⁅q66 u₂ hu₂L, q66 z hz⁆ ∈ q77 n m (u ++ v)
              have hlen2z : u₂.length + z.length = m := by
                have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
                omega
              rcases lt_trichotomy u₂ z with h2z | rfl | hz2
              · have hlt_uv : u ++ v < u₂ ++ z := by
                  rw [← hu_eq]; exact q72 hu₁L.1 hu₂L hu1_lt_u2
                have hc_lt : q75 m (u₂ ++ z) < c := by
                  rw [← hc]
                  exact q76 (by rw [List.length_append, hlen2z]) hlt_uv
                exact q78 (le_of_lt hlt_uv)
                  (ihc (q75 m (u₂ ++ z)) hc_lt u₂ z hu₂L hz hlen2z h2z rfl)
              · rw [lie_self]; exact Submodule.zero_mem _
              · rw [← lie_skew]
                apply Submodule.neg_mem
                have hlt_uv : u ++ v < z ++ u₂ := by
                  rw [← hu_eq]; exact q73 hu₂L hv hu2_lt_v hz_len hz_ge
                have hlenz2 : z.length + u₂.length = m := by omega
                have hc_lt : q75 m (z ++ u₂) < c := by
                  rw [← hc]
                  exact q76 (by rw [List.length_append, hlenz2]) hlt_uv
                exact q78 (le_of_lt hlt_uv)
                  (ihc (q75 m (z ++ u₂)) hc_lt z u₂ hz hu₂L hlenz2 hz2 rfl)
            exact hmap (Submodule.mem_map_of_mem hmem1v)

/-- The Lyndon bracketings span all of `FreeLieAlgebra ℤ (Fin n)` over `ℤ`. -/
theorem q80 (n : ℕ) :
    Submodule.span ℤ {x : FreeLieAlgebra ℤ (Fin n) | ∃ (w : List (Fin n)) (hw : q20 w),
      x = q66 w hw} = ⊤ := by
  let S : Submodule ℤ (FreeLieAlgebra ℤ (Fin n)) :=
    Submodule.span ℤ {x | ∃ (w : List (Fin n)) (hw : q20 w), x = q66 w hw}
  -- Show S is a LieSubalgebra (closed under bracket)!
  have hlie_mem : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨v, hv, rfl⟩
        rcases lt_trichotomy u v with huv | rfl | hvu
        · have h := q79 (u.length + v.length) u v hu hv rfl huv
          have hle : q77 n (u.length + v.length) (u ++ v) ≤ S := by
            apply Submodule.span_mono
            rintro _ ⟨w, hw, _, _, rfl⟩; exact ⟨w, hw, rfl⟩
          exact hle h
        · rw [lie_self]; exact Submodule.zero_mem S
        · rw [← lie_skew]; apply Submodule.neg_mem
          have h := q79 (v.length + u.length) v u hv hu rfl hvu
          have hle : q77 n (v.length + u.length) (v ++ u) ≤ S := by
            apply Submodule.span_mono
            rintro _ ⟨w, hw, _, _, rfl⟩; exact ⟨w, hw, rfl⟩
          exact hle h
      · rw [lie_zero]; exact Submodule.zero_mem S
      · intro a b _ _ ha hb; rw [lie_add]; exact Submodule.add_mem S ha hb
      · intro r a _ ha; rw [lie_smul]; exact Submodule.smul_mem S r ha
    · intro y _; rw [zero_lie]; exact Submodule.zero_mem S
    · intro a b _ _ ha hb y hy; rw [add_lie]; exact Submodule.add_mem S (ha y hy) (hb y hy)
    · intro r a _ ha y hy; rw [smul_lie]; exact Submodule.smul_mem S r (ha y hy)
  let L : LieSubalgebra ℤ (FreeLieAlgebra ℤ (Fin n)) :=
    { S with lie_mem' := fun hx hy => hlie_mem _ hx _ hy }
  have htop : L = ⊤ := by
    let f : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ L :=
      FreeLieAlgebra.lift ℤ fun a =>
        ⟨FreeLieAlgebra.of ℤ a, by
          change FreeLieAlgebra.of ℤ a ∈ S
          rw [← q67 a]
          exact Submodule.subset_span ⟨[a], q48 a, rfl⟩⟩
    have hcomp : L.incl.comp f = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro a
      change L.incl (f (FreeLieAlgebra.of ℤ a)) = FreeLieAlgebra.of ℤ a
      have hfa : f (FreeLieAlgebra.of ℤ a) = ⟨FreeLieAlgebra.of ℤ a, by
          change FreeLieAlgebra.of ℤ a ∈ S
          rw [← q67 a]
          exact Submodule.subset_span ⟨[a], q48 a, rfl⟩⟩ :=
        FreeLieAlgebra.lift_of_apply _ _
      rw [hfa]; rfl
    rw [eq_top_iff]
    intro x _
    have hx : (L.incl.comp f) x = x := by rw [hcomp]; rfl
    rw [← hx]
    exact (f x).2
  exact congr_arg LieSubalgebra.toSubmodule htop

/-- Linear independence and unimodularity of `{q70 w}` inside `q64 n`! -/
theorem q81 (n : ℕ) :
    LinearIndependent ℤ (fun w : {w : List (Fin n) // q20 w} => q70 w.1 w.2) := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let T : Finset {w : List (Fin n) // q20 w} := s.filter (fun w => g w ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨w, hws, hgw⟩ := hne
    exact ⟨w, Finset.mem_filter.mpr ⟨hws, hgw⟩⟩
  obtain ⟨w₀, hw₀T, hw₀_min⟩ := Finset.exists_min_image T (fun w => w.1) hT
  have hw₀s : w₀ ∈ s := (Finset.mem_filter.mp hw₀T).1
  have hgw₀ : g w₀ ≠ 0 := (Finset.mem_filter.mp hw₀T).2
  -- Evaluate hsum at w₀!
  have heval := congr_arg (fun f : q64 n => f.coeff (FreeMonoid.toList.symm w₀.1)) hsum
  simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at heval
  rw [Finset.sum_eq_single w₀] at heval
  · rw [(q71 w₀.1 w₀.2).2, mul_one] at heval
    exact hgw₀ heval
  · intro w hws hw_ne
    by_cases hgw : g w = 0
    · rw [hgw, zero_mul]
    · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hws, hgw⟩
      have hle : w₀.1 ≤ w.1 := hw₀_min w hwT
      have hlt : w₀.1 < w.1 := lt_of_le_of_ne hle (fun h => hw_ne (Subtype.ext h.symm))
      have h0 : (q70 w.1 w.2).coeff (FreeMonoid.toList.symm w₀.1) = 0 := by
        by_contra hnz
        have hge := ((q71 w.1 w.2).1 w₀.1 hnz).2
        exact absurd (lt_of_lt_of_le hlt hge) (lt_irrefl _)
      rw [h0, mul_zero]
  · intro hnot; exact absurd hw₀s hnot

/-- `q65 n : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ q64 n` is injective! -/
theorem q82 (n : ℕ) : Function.Injective (q65 n) := by
  let b : {w : List (Fin n) // q20 w} → FreeLieAlgebra ℤ (Fin n) :=
    fun w => q66 w.1 w.2
  have hspan : Submodule.span ℤ (Set.range b) = ⊤ := by
    convert q80 n using 1
    congr 1; ext x
    exact ⟨fun ⟨⟨a, h⟩, hx⟩ => ⟨a, h, hx.symm⟩, fun ⟨w, hw, hx⟩ => ⟨⟨w, hw⟩, hx.symm⟩⟩
  have hli : LinearIndependent ℤ (fun w => q65 n (b w)) := q81 n
  change Function.Injective (q65 n).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx_span : x ∈ Submodule.span ℤ (Set.range b) := by rw [hspan]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_span
  obtain ⟨c, rfl⟩ := hx_span
  have hsum0 : Finsupp.linearCombination ℤ (fun w => q65 n (b w)) c = 0 := by
    rw [Finsupp.linearCombination_apply]
    have hmap : (q65 n).toLinearMap (Finsupp.linearCombination ℤ b c) = 0 := hx
    rw [Finsupp.linearCombination_apply, map_finsuppSum] at hmap
    simpa [LinearMap.map_smul] using hmap
  have hc0 : c = 0 := linearIndependent_iff.mp hli c hsum0
  rw [hc0]; simp

/-- Degree-`m` homogeneous Lie submodule inside `q64 n`. -/
noncomputable def q83 (n m : ℕ) : Submodule ℤ (q64 n) :=
  Submodule.span ℤ {x : q64 n | ∃ (w : List (Fin n)) (hw : q20 w),
    w.length = m ∧ x = q70 w hw}

/-- Unimodularity: if `x ∈ q83 n m` has all word coefficients divisible by `d : ℤ`,
then `x = d • y` for some `y ∈ q83 n m`. -/
theorem q84 {n m : ℕ} {x : q64 n} (hx : x ∈ q83 n m)
    {d : ℤ} (hd : ∀ w : FreeMonoid (Fin n), d ∣ x.coeff w) :
    ∃ y ∈ q83 n m, x = d • y := by
  let I := {w : {w : List (Fin n) // w.length = m} // q20 w.1}
  let f : I → q64 n := fun i => q70 i.1.1 i.2
  have hset_eq : Set.range f = {x : q64 n | ∃ (w : List (Fin n)) (hw : q20 w),
      w.length = m ∧ x = q70 w hw} := by
    ext z
    exact ⟨fun ⟨⟨⟨w, hlen⟩, hw⟩, h⟩ => ⟨w, hw, hlen, h.symm⟩,
           fun ⟨w, hw, hlen, h⟩ => ⟨⟨⟨w, hlen⟩, hw⟩, h.symm⟩⟩
  have hx_range : x ∈ Submodule.span ℤ (Set.range f) := by
    rwa [hset_eq]
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_range
  obtain ⟨c, rfl⟩ := hx_range
  have hd_c : ∀ i : I, d ∣ c i := by
    by_contra hnot
    push Not at hnot
    let T : Finset I := c.support.filter (fun i => ¬ d ∣ c i)
    have hT : T.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      have hci : c i ≠ 0 := fun h0 => hi (by rw [h0]; exact dvd_zero d)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hci, hi⟩⟩
    obtain ⟨i₀, hi₀T, hi₀_min⟩ := Finset.exists_min_image T (fun i => i.1.1) hT
    have hndvd : ¬ d ∣ c i₀ := (Finset.mem_filter.mp hi₀T).2
    have hval := hd (FreeMonoid.toList.symm i₀.1.1)
    rw [Finsupp.sum] at hval
    simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hval
    have hi₀_supp : i₀ ∈ c.support := (Finset.mem_filter.mp hi₀T).1
    rw [← Finset.add_sum_erase _ _ hi₀_supp] at hval
    rw [(q71 i₀.1.1 i₀.2).2, mul_one] at hval
    have hrest : d ∣ ∑ j ∈ c.support.erase i₀, c j * (f j).coeff (FreeMonoid.toList.symm i₀.1.1) := by
      apply Finset.dvd_sum
      intro j hj
      have hj_supp : j ∈ c.support := Finset.mem_of_mem_erase hj
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      by_cases hdj : d ∣ c j
      · exact dvd_mul_of_dvd_left hdj _
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj_supp, hdj⟩
        have hle : i₀.1.1 ≤ j.1.1 := hi₀_min j hjT
        have hlt : i₀.1.1 < j.1.1 := lt_of_le_of_ne hle (fun h => hj_ne (Subtype.ext (Subtype.ext h.symm)))
        have h0 : (f j).coeff (FreeMonoid.toList.symm i₀.1.1) = 0 := by
          by_contra hnz
          have hge := ((q71 j.1.1 j.2).1 i₀.1.1 hnz).2
          exact absurd (lt_of_lt_of_le hlt hge) (lt_irrefl _)
        rw [h0, mul_zero]; exact dvd_zero d
    have := (dvd_add_left hrest).mp hval
    exact hndvd this
  -- Construct y = ∑ (c i / d) • f i
  let c' : I →₀ ℤ := c.mapRange (fun z => z / d) (by simp)
  refine ⟨Finsupp.linearCombination ℤ f c', ?_, ?_⟩
  · have hmem : Finsupp.linearCombination ℤ f c' ∈ Submodule.span ℤ (Set.range f) :=
      Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c', rfl⟩
    rwa [hset_eq] at hmem
  · rw [← map_smul]
    congr 1
    ext i
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, c', Finsupp.mapRange_apply]
    exact (Int.mul_ediv_cancel' (hd_c i)).symm

end LyndonBasis

end Part3


namespace Part4

open scoped commutatorElement

/-! ### Part 4A: Truncated Magnus Algebra `TruncAlg n d` -/

/-- The truncated free associative algebra `ℤ⟨X₀, ..., X_{n-1}⟩ / I^{d+1}`,
represented directly as functions on words of length `≤ d`. -/
structure TruncAlg (n d : ℕ) : Type where
  val : {w : List (Fin n) // w.length ≤ d} → ℤ

namespace TruncAlg

instance (n d : ℕ) : CoeFun (TruncAlg n d) (fun _ => {w : List (Fin n) // w.length ≤ d} → ℤ) :=
  ⟨TruncAlg.val⟩

lemma ext {n d : ℕ} {a b : TruncAlg n d} (h : ∀ w, a w = b w) : a = b := by
  cases a; cases b; congr; funext w; exact h w

instance (n d : ℕ) : Add (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w + b w⟩⟩
instance (n d : ℕ) : Zero (TruncAlg n d) := ⟨⟨fun _ => 0⟩⟩
instance (n d : ℕ) : Neg (TruncAlg n d) := ⟨fun a => ⟨fun w => -a w⟩⟩
instance (n d : ℕ) : Sub (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w - b w⟩⟩

instance (n d : ℕ) : AddCommGroup (TruncAlg n d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _

/-- Multiplication by Cauchy convolution over splits of a word. -/
def mul {n d : ℕ} (a b : TruncAlg n d) : TruncAlg n d :=
  ⟨fun w => ∑ j : Fin (w.1.length + 1),
    a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
    b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩⟩

/-- Multiplicative identity: `1` on the empty word `[]`, `0` elsewhere. -/
def one (n d : ℕ) : TruncAlg n d :=
  ⟨fun w => if w.1 = [] then 1 else 0⟩

instance (n d : ℕ) : One (TruncAlg n d) := ⟨one n d⟩
instance (n d : ℕ) : Mul (TruncAlg n d) := ⟨mul⟩

@[simp] lemma zero_apply {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (0 : TruncAlg n d) w = 0 := rfl

@[simp] lemma add_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a + b) w = a w + b w := rfl

@[simp] lemma sub_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a - b) w = a w - b w := rfl

@[simp] lemma neg_apply {n d : ℕ} (a : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (-a) w = -a w := rfl

lemma q88 {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (1 : TruncAlg n d) w = if w.1 = [] then 1 else 0 := rfl

lemma q89 {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a * b) w = ∑ j : Fin (w.1.length + 1),
      a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ := rfl

private lemma q90 {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    (l.drop i).take (j - i) = (l.take j).drop i := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < j - i
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
  · have h1 : ((l.drop i).take (j - i))[k]? = none :=
      List.getElem?_eq_none (le_trans (List.length_take_le _ _) (le_of_not_gt hk))
    have h2 : ((l.take j).drop i)[k]? = none := by
      rw [List.getElem?_drop]
      exact List.getElem?_eq_none (le_trans (List.length_take_le _ _) (by omega))
    rw [h1, h2]

private lemma q91 {n d : ℕ} (a b c : TruncAlg n d) :
    a * b * c = a * (b * c) := by
  apply ext; intro w
  rw [q89, q89]
  let L := w.1.length
  let F : Fin (L + 1) → Fin (L + 1) → ℤ := fun i j =>
    if i.1 ≤ j.1 then
      a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨(w.1.take j.1).drop i.1, le_trans (by simp) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩
    else 0
  have hL : ∑ j : Fin (L + 1), (a * b) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ = ∑ j : Fin (L + 1), ∑ i : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [q89, Finset.sum_mul]
    have hlen_j : (w.1.take j.1).length = j.1 := List.length_take_of_le (by omega)
    rw [← Finset.sum_filter (p := fun i : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by have hi := i.2; dsimp only at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := i.2; dsimp only at hi; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by dsimp only; omega⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      have hi : i.1 ≤ j.1 := by have h := i.2; dsimp only at h; omega
      congr 2; congr 1
      apply Subtype.ext; simp [List.take_take, Nat.min_eq_left hi]
  have hR : ∑ i : Fin (L + 1), a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      (b * c) ⟨w.1.drop i.1, le_trans (by simp) w.2⟩ = ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [q89, Finset.mul_sum]
    have hlen_i : (w.1.drop i.1).length = L - i.1 := by simp [L]
    rw [← Finset.sum_filter (p := fun j : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun k _ => ⟨i.1 + k.1, by have hk := k.2; dsimp only at hk; omega⟩) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h
      have := Fin.mk.inj h; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - i.1, by dsimp only; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      rw [← mul_assoc]
      congr 1
      · congr 1; congr 1; apply Subtype.ext
        have := q90 w.1 (i := i.1) (j := i.1 + k.1) (by omega)
        simpa [Nat.add_sub_cancel_left] using this
      · congr 1; apply Subtype.ext; simp [List.drop_drop]
  rw [hL, hR, Finset.sum_comm]

instance (n d : ℕ) : Ring (TruncAlg n d) where
  mul_assoc := q91
  one_mul a := by
    apply ext; intro w
    rw [q89, Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · simp [q88]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      have hne : w.1.take j.1 ≠ [] := by
        intro h; have := congr_arg List.length h
        have hlt := Nat.le_of_lt_succ j.2
        rw [List.length_take_of_le hlt, List.length_nil] at this; omega
      simp [q88, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    apply ext; intro w
    rw [q89, Finset.sum_eq_single (⟨w.1.length, Nat.lt_succ_self _⟩ : Fin (w.1.length + 1))]
    · simp [q88]
    · intro j _ hj
      have hj_ne : j.1 ≠ w.1.length := fun h => hj (Fin.ext h)
      have hj_lt : j.1 < w.1.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hj_ne
      have hne : w.1.drop j.1 ≠ [] := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp [q88, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib a b c := by
    apply ext; intro w; simp only [q89, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply ext; intro w; simp only [q89, add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul a := by apply ext; intro w; simp [q89]
  mul_zero a := by apply ext; intro w; simp [q89]

/-- `a ∈ I^m` means `a w = 0` for all words `w` of length `< m`. -/
def q92 {n d : ℕ} (m : ℕ) (a : TruncAlg n d) : Prop :=
  ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length < m → a w = 0

lemma q93 {n d : ℕ} (a : TruncAlg n d) : q92 0 a :=
  fun _ h => absurd h (Nat.not_lt_zero _)

lemma q94 {n d : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {a : TruncAlg n d}
    (ha : q92 m₂ a) : q92 m₁ a :=
  fun w hw => ha w (lt_of_lt_of_le hw h)

lemma q95 {n d m : ℕ} {a b : TruncAlg n d}
    (ha : q92 m a) (hb : q92 m b) : q92 m (a + b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma q96 {n d m : ℕ} {a b : TruncAlg n d}
    (ha : q92 m a) (hb : q92 m b) : q92 m (a - b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma q97 {n d m : ℕ} {a : TruncAlg n d}
    (ha : q92 m a) : q92 m (-a) :=
  fun w hw => by simp [ha w hw]

lemma q98 {n d p q : ℕ} {a b : TruncAlg n d}
    (ha : q92 p a) (hb : q92 q b) : q92 (p + q) (a * b) := by
  intro w hw
  rw [q89]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.1 < p
  · rw [ha ⟨w.1.take j.1, _⟩ (by rw [List.length_take_of_le (Nat.le_of_lt_succ j.2)]; exact hj), zero_mul]
  · rw [hb ⟨w.1.drop j.1, _⟩ (by simp; omega), mul_zero]

lemma q99 {n d m : ℕ} {a : TruncAlg n d} (ha : q92 m a) (r : ℕ) :
    q92 (r * m) (a ^ r) := by
  induction r with
  | zero => simpa using q93 (1 : TruncAlg n d)
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact q98 ih ha

lemma q100 {n d : ℕ} {a : TruncAlg n d} (ha : q92 (d + 1) a) : a = 0 := by
  apply ext; intro w
  exact ha w (Nat.lt_succ_of_le w.2)

/-- Any element `1 + a` with `a ∈ I^1` is a unit in `TruncAlg n d`. -/
def q101 {n d : ℕ} (a : TruncAlg n d) (ha : q92 1 a) : (TruncAlg n d)ˣ where
  val := 1 + a
  inv := ∑ j ∈ Finset.range (d + 1), (-a) ^ j
  val_inv := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply q100
      simpa using q99 (q97 ha) (d + 1)
    have hgeom : ∀ k : ℕ, (1 - (-a)) * ∑ j ∈ Finset.range k, (-a) ^ j = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h
  inv_val := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply q100
      simpa using q99 (q97 ha) (d + 1)
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, (-a) ^ j) * (1 - (-a)) = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h

/-- Generator `X_i ∈ TruncAlg n d`. -/
def q102 {n d : ℕ} (i : Fin n) : TruncAlg n d :=
  ⟨fun w => if w.1 = [i] then 1 else 0⟩

lemma q103 {n d : ℕ} (i : Fin n) : q92 1 (q102 (d := d) i) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  change (if w.1 = [i] then (1 : ℤ) else 0) = 0
  simp [hnil]

/-- The truncated Magnus homomorphism `F_n →* (TruncAlg n d)ˣ`, sending `x_i ↦ 1 + X_i`. -/
def q104 (n d : ℕ) : FreeGroup (Fin n) →* (TruncAlg n d)ˣ :=
  FreeGroup.lift fun i => q101 (q102 i) (q103 i)

/-- Restriction ring homomorphism `TruncAlg n d₂ →+* TruncAlg n d₁` for `d₁ ≤ d₂`. -/
def q105 {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : TruncAlg n d₂ →+* TruncAlg n d₁ where
  toFun a := ⟨fun w => a ⟨w.1, le_trans w.2 h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma q106 {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (g : FreeGroup (Fin n))
    (w : {w : List (Fin n) // w.length ≤ d₁}) :
    ((q104 n d₁ g : TruncAlg n d₁) w) = (q104 n d₂ g : TruncAlg n d₂) ⟨w.1, le_trans w.2 h⟩ := by
  have hhom : (Units.map (q105 h).toMonoidHom).comp (q104 n d₂) = q104 n d₁ := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    apply ext; intro w'
    simp [q104, q101, q105, q102, q88]; rfl
  have h1 := congr_arg (fun f => ((f g : (TruncAlg n d₁)ˣ) : TruncAlg n d₁) w) hhom
  exact h1.symm

lemma q107 {n d : ℕ} (u : (TruncAlg n d)ˣ)
    (hu : q92 1 ((u : TruncAlg n d) - 1)) :
    q92 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  have h1 := congr_arg (fun a : TruncAlg n d => a w) (Units.mul_inv u)
  rw [q89] at h1
  have hsum : ∑ j : Fin (w.1.length + 1),
      (u : TruncAlg n d) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ =
      (u : TruncAlg n d) w * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) w := by
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · congr 1
      congr 1; apply Subtype.ext; simp [hnil]
    · intro j _ hj; exfalso; apply hj; apply Fin.ext
      have := j.2; simp [hnil] at this; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, q88, if_pos hnil] at h1
  have hu1 : (u : TruncAlg n d) w = 1 := by
    have := hu w hw; simp [q88, hnil] at this; linarith
  rw [hu1, one_mul] at h1
  simp [q88, hnil, h1]

lemma q108 (n d : ℕ) (g : FreeGroup (Fin n)) :
    q92 1 ((q104 n d g : TruncAlg n d) - 1) := by
  let S : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | q92 1 ((q104 n d x : TruncAlg n d) - 1)}
      one_mem' := by simp [q92]
      mul_mem' := fun {a b} ha hb => by
        change q92 1 ((q104 n d (a * b) : TruncAlg n d) - 1)
        have h : (q104 n d (a * b) : TruncAlg n d) - 1 =
            ((q104 n d a : TruncAlg n d) - 1) + ((q104 n d b : TruncAlg n d) - 1) +
            ((q104 n d a : TruncAlg n d) - 1) * ((q104 n d b : TruncAlg n d) - 1) := by
          rw [map_mul, Units.val_mul]; noncomm_ring
        rw [h]
        exact q95 (q95 ha hb) (q94 (by omega) (q98 ha hb))
      inv_mem' := fun {a} ha => by
        change q92 1 ((q104 n d a⁻¹ : TruncAlg n d) - 1)
        rw [map_inv]; exact q107 (q104 n d a) ha }
  have hof : ∀ i : Fin n, FreeGroup.of i ∈ S := fun i => by
    change q92 1 ((q104 n d (FreeGroup.of i) : TruncAlg n d) - 1)
    have hval : (q104 n d (FreeGroup.of i) : TruncAlg n d) = 1 + q102 i := by
      simp [q104, q101]
    rw [hval, add_sub_cancel_left]
    exact q103 i
  have htop : S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of i => exact hof i
    | inv_of i => exact S.inv_mem (hof i)
    | mul x y hx hy => exact S.mul_mem hx hy
  have : g ∈ S := by rw [htop]; trivial
  exact this

lemma q109 {n d m : ℕ} (hm : 1 ≤ m) {u v : (TruncAlg n d)ˣ}
    (hu : q92 m ((u : TruncAlg n d) - 1))
    (hv : q92 m ((v : TruncAlg n d) - 1)) :
    q92 m (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        ((u : TruncAlg n d) - 1) w + ((v : TruncAlg n d) - 1) w := by
  have hid : ((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      ((u : TruncAlg n d) - 1) + ((v : TruncAlg n d) - 1) +
      ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) := by
    rw [Units.val_mul]; noncomm_ring
  have hprod : q92 (m + m) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1)) :=
    q98 hu hv
  constructor
  · rw [hid]
    exact q95 (q95 hu hv) (q94 (by omega) hprod)
  · intro w hw
    rw [hid, add_apply, add_apply, hprod w (by omega), add_zero]

lemma q110 {n d m : ℕ} (hm : 1 ≤ m) {u : (TruncAlg n d)ˣ}
    (hu : q92 m ((u : TruncAlg n d) - 1)) :
    q92 m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w = -((u : TruncAlg n d) - 1) w := by
  have haug : q92 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    q107 u (q94 hm hu)
  have hid : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -(((u : TruncAlg n d) - 1) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [sub_mul, one_mul, Units.mul_inv]; abel
  have h1 : q92 m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hid]
    apply q97
    simpa using q98 hu (q93 _)
  have hid2 : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -((u : TruncAlg n d) - 1) -
      ((u : TruncAlg n d) - 1) * (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Units.mul_inv]; abel
  refine ⟨h1, fun w hw => ?_⟩
  rw [hid2, sub_apply, neg_apply, q98 hu haug w (by omega), sub_zero]

lemma q111 {n d a b : ℕ} (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b)
    {u v : (TruncAlg n d)ˣ}
    (hu : q92 a ((u : TruncAlg n d) - 1))
    (hv : q92 b ((v : TruncAlg n d) - 1)) :
    q92 (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = a + b →
      (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
         ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) w := by
  have hcomm_id : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [commutatorElement_def]
    simp only [Units.val_mul]
    have hvu : (v : TruncAlg n d) * (u : TruncAlg n d) *
        (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) = 1 := by
      calc (v : TruncAlg n d) * (u : TruncAlg n d) *
              (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d))
          = (v : TruncAlg n d) * ((u : TruncAlg n d) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) *
              ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by noncomm_ring
        _ = (v : TruncAlg n d) * 1 * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by rw [Units.mul_inv]
        _ = 1 := by rw [mul_one, Units.mul_inv]
    have hbr_eq : ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
        ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1) =
        (u : TruncAlg n d) * (v : TruncAlg n d) - (v : TruncAlg n d) * (u : TruncAlg n d) := by
      noncomm_ring
    rw [hbr_eq, sub_mul, hvu]
    noncomm_ring
  have hbr : q92 (a + b) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
      ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) := by
    refine q96 (q98 hu hv) ?_
    rw [add_comm]
    exact q98 hv hu
  have h1 : q92 (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]
    simpa using q98 hbr (q93 _)
  have huinv := (q110 ha_pos hu).1
  have hvinv := (q110 hb_pos hv).1
  have huvinv : q92 1 (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    (q109 (m := 1) le_rfl (q94 ha_pos huinv) (q94 hb_pos hvinv)).1
  have hcomm_id2 : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) +
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]; noncomm_ring
  refine ⟨h1, fun w hw => ?_⟩
  rw [hcomm_id2, add_apply, q98 hbr huvinv w (by omega), add_zero]

end TruncAlg

/-! ### Part 4B: 1-based Lower Central Series and Uniform Associated Graded Lie Ring -/

/-- 1-based lower central series: `q112 G 0 = ⊤`, `q112 G 1 = ⊤`, `q112 G (m + 1) = ⁅q112 G m, ⊤⁆` for `m ≥ 1`. -/
def q112 (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | m + 1 => (⊤ : Subgroup G).lowerCentralSeries m

lemma q113 (G : Type*) [Group G] : q112 G 0 = ⊤ := rfl
lemma q114 (G : Type*) [Group G] : q112 G 1 = ⊤ := rfl
lemma q115 (G : Type*) [Group G] : q112 G 2 = commutator G := Subgroup.top_lowerCentralSeries_one
lemma q116 {G : Type*} [Group G] (m : ℕ) (hm : 1 ≤ m) :
    q112 G (m + 1) = ⁅q112 G m, (⊤ : Subgroup G)⁆ := by
  cases m with
  | zero => omega
  | succ m' => rfl

instance gamma_normal (G : Type*) [Group G] (m : ℕ) : (q112 G m).Normal := by
  cases m with
  | zero => change (⊤ : Subgroup G).Normal; infer_instance
  | succ m' => change ((⊤ : Subgroup G).lowerCentralSeries m').Normal; infer_instance

lemma q117 (G : Type*) [Group G] : Antitone (q112 G) := by
  intro a b hab
  cases a with
  | zero => exact le_top
  | succ a' =>
    cases b with
    | zero => exact absurd hab (Nat.not_succ_le_zero a')
    | succ b' => exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.succ_le_succ_iff.mp hab)

private lemma q118 {G : Type*} [Group G] {A B C N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) :
    ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hq : ∀ H : Subgroup G, H ≤ N ↔ H.map q = ⊥ := by
    intro H
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [hq, Subgroup.map_commutator, Subgroup.map_commutator] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

lemma q119 {G : Type*} [Group G] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⁅q112 G a, q112 G b⁆ ≤ q112 G (a + b) := by
  induction b generalizing a with
  | zero => omega
  | succ b' ih =>
    by_cases hb0 : b' = 0
    · subst hb0
      rw [q114, q116 a ha]
    · have hb' : 1 ≤ b' := by omega
      rw [q116 b' hb']
      rw [Subgroup.commutator_comm (q112 G a)]
      apply q118
      · rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← q116 a ha]
        calc ⁅q112 G (a + 1), q112 G b'⁆ ≤ q112 G ((a + 1) + b') := ih (by omega) hb'
          _ = q112 G (a + (b' + 1)) := by congr 1; omega
      · rw [← add_assoc, q116 (a + b') (by omega)]
        exact Subgroup.commutator_mono (ih ha hb') le_rfl

/-- Uniform version valid for ALL `a, b : ℕ`! -/
lemma q120 {G : Type*} [Group G] (a b : ℕ) :
    ⁅q112 G a, q112 G b⁆ ≤ q112 G (a + b) := by
  cases a with
  | zero =>
    rw [zero_add, q113]
    exact Subgroup.commutator_le_right ⊤ (q112 G b)
  | succ a' =>
    cases b with
    | zero =>
      rw [add_zero, q113]
      exact Subgroup.commutator_le_left (q112 G (a' + 1)) ⊤
    | succ b' => exact q119 (Nat.succ_pos _) (Nat.succ_pos _)

lemma q121 {G : Type*} [Group G] (a b : ℕ) :
    ⁅q112 G (a + 1), q112 G b⁆ ≤ q112 G (a + b + 1) := by
  cases b with
  | zero =>
    rw [add_zero, q113, ← q116 (a + 1) (Nat.succ_pos _)]
    exact q117 G (by omega)
  | succ b' =>
    have := q119 (G := G) (a := a + 1) (b := b' + 1) (Nat.succ_pos _) (Nat.succ_pos _)
    exact le_trans this (q117 G (by omega))

lemma q122 {G : Type*} [Group G] (a b : ℕ) :
    ⁅q112 G a, q112 G (b + 1)⁆ ≤ q112 G (a + b + 1) := by
  rw [Subgroup.commutator_comm, add_comm a b]
  exact q121 b a

lemma q123 (n d : ℕ) : ∀ m ≥ 1, ∀ g ∈ q112 (FreeGroup (Fin n)) m,
    TruncAlg.q92 m ((TruncAlg.q104 n d g : TruncAlg n d) - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0; intro g _; exact TruncAlg.q108 n d g
    · have hm' : 1 ≤ m' := by omega
      intro g hg
      rw [q116 m' hm'] at hg
      have hle : ⁅q112 (FreeGroup (Fin n)) m', (⊤ : Subgroup (FreeGroup (Fin n)))⁆ ≤
          { carrier := {x | TruncAlg.q92 (m' + 1) ((TruncAlg.q104 n d x : TruncAlg n d) - 1)}
            one_mem' := by simp [TruncAlg.q92]
            mul_mem' := fun {a b} ha hb => by
              have := (TruncAlg.q109 (by omega) ha hb).1
              rwa [← map_mul] at this
            inv_mem' := fun {a} ha => by
              have := (TruncAlg.q110 (by omega) ha).1
              rwa [← map_inv] at this : Subgroup (FreeGroup (Fin n)) } := by
        rw [Subgroup.commutator_le]
        intro a ha b _
        have h1 := ih hm' a ha
        have h2 := TruncAlg.q108 n d b
        have h3 := (TruncAlg.q111 hm' le_rfl h1 h2).1
        rwa [← map_commutatorElement] at h3
      exact hle hg

/-- Diamond-free additive quotient wrapper. -/
private structure AbQuot4 (Q : Type*) where
  val : Q

private def q124 {Q : Type*} [Group Q] (hcomm : ∀ a b : Q, a * b = b * a) :
    AddCommGroup (AbQuot4 Q) where
  add x y := ⟨x.1 * y.1⟩
  zero := ⟨1⟩
  neg x := ⟨x.1⁻¹⟩
  nsmul n x := ⟨x.1 ^ n⟩
  zsmul z x := ⟨x.1 ^ z⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congr_arg AbQuot4.mk (mul_assoc _ _ _)
  zero_add a := by cases a; exact congr_arg AbQuot4.mk (one_mul _)
  add_zero a := by cases a; exact congr_arg AbQuot4.mk (mul_one _)
  nsmul_zero a := by cases a; exact congr_arg AbQuot4.mk (pow_zero _)
  nsmul_succ n a := by cases a; exact congr_arg AbQuot4.mk (pow_succ _ _)
  zsmul_zero' a := by cases a; exact congr_arg AbQuot4.mk (zpow_zero _)
  zsmul_succ' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot4.mk
    change q ^ (Int.ofNat (n + 1)) = q ^ (Int.ofNat n) * q
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, pow_succ]
  zsmul_neg' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot4.mk
    change q ^ (Int.negSucc n) = (q ^ (Int.ofNat (n + 1)))⁻¹
    rw [zpow_negSucc, Int.ofNat_eq_natCast, zpow_natCast]
  neg_add_cancel a := by cases a; exact congr_arg AbQuot4.mk (inv_mul_cancel _)
  add_comm a b := by cases a; cases b; exact congr_arg AbQuot4.mk (hcomm _ _)

/-- Uniform graded piece `γ_m(G) / γ_{m+1}(G)` for ALL `m : ℕ` (trivial for `m = 0` since `γ_0 = γ_1 = ⊤`). -/
def q125 (G : Type*) [Group G] (m : ℕ) : Type _ :=
  AbQuot4 (q112 G m ⧸ (q112 G (m + 1)).subgroupOf (q112 G m))

private lemma q126 {G : Type*} [Group G] (m : ℕ)
    (a b : q112 G m ⧸ (q112 G (m + 1)).subgroupOf (q112 G m)) :
    a * b = b * a := by
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  apply QuotientGroup.eq.mpr
  change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ q112 G (m + 1)
  have heq : (a.1 * b.1)⁻¹ * (b.1 * a.1) = ⁅b.1⁻¹, a.1⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]
  rw [heq]
  cases m with
  | zero => rw [q114]; trivial
  | succ m' =>
    exact q117 G (by omega)
      (q119 (Nat.succ_pos _) (Nat.succ_pos _)
        (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ b.2) (Subgroup.inv_mem _ a.2)))

instance grPieceAddCommGroup (G : Type*) [Group G] (m : ℕ) : AddCommGroup (q125 G m) :=
  q124 (q126 m)

/-- Associated graded Lie ring `q127 G = ⨁_{m : ℕ} γ_m(G) / γ_{m+1}(G)`. -/
abbrev q127 (G : Type*) [Group G] : Type _ :=
  DirectSum ℕ (q125 G)

def q128 {G : Type*} [Group G] (m : ℕ) (x : q112 G m) : q125 G m :=
  ⟨QuotientGroup.mk x⟩

private lemma q129 {G : Type*} [Group G] (m : ℕ) (x y : q112 G m) :
    q128 m x = q128 m y ↔ x.1⁻¹ * y.1 ∈ q112 G (m + 1) := by
  constructor
  · intro h
    unfold q128 at h
    exact (@QuotientGroup.eq (q112 G m) _ ((q112 G (m + 1)).subgroupOf (q112 G m)) x y).mp
      (AbQuot4.mk.inj h)
  · intro h
    exact congr_arg AbQuot4.mk
      ((@QuotientGroup.eq (q112 G m) _ ((q112 G (m + 1)).subgroupOf (q112 G m)) x y).mpr h)

private lemma q130 {G : Type*} [Group G] (m : ℕ) (x y : q112 G m) :
    q128 m (x * y) = q128 m x + q128 m y := rfl

private lemma q131 {G : Type*} [Group G] (m : ℕ) :
    q128 m (1 : q112 G m) = 0 := rfl

private lemma q132 {G : Type*} [Group G] (x : q125 G 0) : x = 0 := by
  rcases x with ⟨q⟩
  induction q using QuotientGroup.induction_on with | H g =>
  change q128 0 g = q128 0 1
  rw [q129, q114]; trivial

private lemma q133 {G : Type*} [Group G] {m : ℕ}
    {c : G} (hc : c ∈ q112 G m) (g : G) :
    (g * c * g⁻¹)⁻¹ * c ∈ q112 G (m + 1) := by
  have heq : (g * c * g⁻¹)⁻¹ * c = ⁅g, c⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv]; group
  rw [heq]
  cases m with
  | zero => rw [q114]; trivial
  | succ m' =>
    rw [q116 (m' + 1) (Nat.succ_pos _), Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.inv_mem _ hc)

private lemma q134 {G : Type*} [Group G] {a b : ℕ}
    (x₁ x₂ : q112 G a) (y : q112 G b) :
    (⁅x₁.1 * x₂.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆) ∈ q112 G (a + b + 1) := by
  have hid : ⁅x₁.1 * x₂.1, y.1⁆ = (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) * ⁅x₁.1, y.1⁆ := by
    simp only [commutatorElement_def]; group
  have hc₁ : ⁅x₁.1, y.1⁆ ∈ q112 G (a + b) :=
    q120 a b (Subgroup.commutator_mem_commutator x₁.2 y.2)
  have hc₂ : ⁅x₂.1, y.1⁆ ∈ q112 G (a + b) :=
    q120 a b (Subgroup.commutator_mem_commutator x₂.2 y.2)
  let N := q112 G (a + b + 1)
  let q := QuotientGroup.mk' N
  rw [← QuotientGroup.eq]
  change q ⁅x₁.1 * x₂.1, y.1⁆ = q (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆)
  rw [hid, map_mul (f := q) (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) ⁅x₁.1, y.1⁆,
    map_mul (f := q) ⁅x₁.1, y.1⁆ ⁅x₂.1, y.1⁆]
  have hconj : q (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) = q ⁅x₂.1, y.1⁆ :=
    QuotientGroup.eq.mpr (q133 hc₂ x₁.1)
  have hcomm : q ⁅x₂.1, y.1⁆ * q ⁅x₁.1, y.1⁆ = q ⁅x₁.1, y.1⁆ * q ⁅x₂.1, y.1⁆ := by
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    have heq : (⁅x₂.1, y.1⁆ * ⁅x₁.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆) = ⁅⁅x₁.1, y.1⁆⁻¹, ⁅x₂.1, y.1⁆⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [heq]
    change _ ∈ q112 G (a + b + 1)
    cases h : a + b with
    | zero => rw [q114]; trivial
    | succ k =>
      have hc₁' : ⁅x₁.1, y.1⁆ ∈ q112 G (k + 1) := h ▸ hc₁
      have hc₂' : ⁅x₂.1, y.1⁆ ∈ q112 G (k + 1) := h ▸ hc₂
      exact q117 G (by omega)
        (q119 (Nat.succ_pos _) (Nat.succ_pos _)
          (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hc₁') (Subgroup.inv_mem _ hc₂')))
  rw [hconj, hcomm]

private lemma q135 {G : Type*} [Group G] {a b : ℕ}
    (x : q112 G a) (y₁ y₂ : q112 G b) :
    (⁅x.1, y₁.1 * y₂.1⁆)⁻¹ * (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆) ∈ q112 G (a + b + 1) := by
  have hid : ⁅x.1, y₁.1 * y₂.1⁆ = ⁅x.1, y₁.1⁆ * (y₁.1 * ⁅x.1, y₂.1⁆ * y₁.1⁻¹) := by
    simp only [commutatorElement_def]; group
  have hc₂ : ⁅x.1, y₂.1⁆ ∈ q112 G (a + b) :=
    q120 a b (Subgroup.commutator_mem_commutator x.2 y₂.2)
  let N := q112 G (a + b + 1)
  let q := QuotientGroup.mk' N
  rw [← QuotientGroup.eq]
  change q ⁅x.1, y₁.1 * y₂.1⁆ = q (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆)
  rw [hid, map_mul (f := q) ⁅x.1, y₁.1⁆ (y₁.1 * ⁅x.1, y₂.1⁆ * y₁.1⁻¹),
    map_mul (f := q) ⁅x.1, y₁.1⁆ ⁅x.1, y₂.1⁆]
  congr 1
  exact QuotientGroup.eq.mpr (q133 hc₂ y₁.1)

/-- Uniform bilinear graded bracket `q125 G a →+ q125 G b →+ q125 G (a + b)` with zero casts! -/
private def q136 {G : Type*} [Group G] (a b : ℕ) :
    q125 G a →+ q125 G b →+ q125 G (a + b) :=
  let f_raw : q112 G a → q112 G b → q125 G (a + b) :=
    fun x y => q128 (a + b) ⟨⁅x.1, y.1⁆, q120 a b (Subgroup.commutator_mem_commutator x.2 y.2)⟩
  have hf_right_mul : ∀ x y₁ y₂, f_raw x (y₁ * y₂) = f_raw x y₁ + f_raw x y₂ := fun x y₁ y₂ => by
    symm; rw [← q130, q129]
    have hinv := Subgroup.inv_mem _ (q135 x y₁ y₂)
    rwa [show ((⁅x.1, y₁.1 * y₂.1⁆)⁻¹ * (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆))⁻¹ =
        (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆)⁻¹ * ⁅x.1, y₁.1 * y₂.1⁆ by group] at hinv
  have hf_right_ker : ∀ x (y : q112 G b), y.1 ∈ q112 G (b + 1) → f_raw x y = 0 := fun x y hy => by
    rw [← q131, q129]
    simp only [OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
    exact q122 a b (Subgroup.commutator_mem_commutator x.2 hy)
  let g_right : q112 G a → q125 G b →+ q125 G (a + b) := fun x =>
    let hom : (q112 G b ⧸ (q112 G (b + 1)).subgroupOf (q112 G b)) →*
        Multiplicative (q125 G (a + b)) :=
      QuotientGroup.lift ((q112 G (b + 1)).subgroupOf (q112 G b))
        { toFun := fun y => Multiplicative.ofAdd (f_raw x y)
          map_one' := by
            change Multiplicative.ofAdd (f_raw x 1) = Multiplicative.ofAdd 0
            congr 1; exact hf_right_ker x 1 (Subgroup.one_mem _)
          map_mul' := fun y₁ y₂ => by
            change Multiplicative.ofAdd (f_raw x (y₁ * y₂)) =
              Multiplicative.ofAdd (f_raw x y₁ + f_raw x y₂)
            congr 1; exact hf_right_mul x y₁ y₂ }
        (fun y hy => by
          change Multiplicative.ofAdd (f_raw x y) = Multiplicative.ofAdd 0
          congr 1; exact hf_right_ker x y hy)
    { toFun := fun q => Multiplicative.toAdd (hom q.1)
      map_zero' := by change Multiplicative.toAdd (hom 1) = 0; rw [map_one]; rfl
      map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (hom (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }
  have hg_left_mul : ∀ x₁ x₂, g_right (x₁ * x₂) = g_right x₁ + g_right x₂ := by
    intro x₁ x₂; ext ⟨q⟩
    induction q using QuotientGroup.induction_on with | H y =>
    change f_raw (x₁ * x₂) y = f_raw x₁ y + f_raw x₂ y
    symm; rw [← q130, q129]
    have hinv := Subgroup.inv_mem _ (q134 x₁ x₂ y)
    rwa [show ((⁅x₁.1 * x₂.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆))⁻¹ =
        (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆)⁻¹ * ⁅x₁.1 * x₂.1, y.1⁆ by group] at hinv
  have hg_left_ker : ∀ (x : q112 G a), x.1 ∈ q112 G (a + 1) → g_right x = 0 := by
    intro x hx; ext ⟨q⟩
    induction q using QuotientGroup.induction_on with | H y =>
    change f_raw x y = 0
    rw [← q131, q129]
    simp only [OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
    exact q121 a b (Subgroup.commutator_mem_commutator hx y.2)
  let homL : (q112 G a ⧸ (q112 G (a + 1)).subgroupOf (q112 G a)) →*
      Multiplicative (q125 G b →+ q125 G (a + b)) :=
    QuotientGroup.lift ((q112 G (a + 1)).subgroupOf (q112 G a))
      { toFun := fun x => Multiplicative.ofAdd (g_right x)
        map_one' := by
          change Multiplicative.ofAdd (g_right 1) = Multiplicative.ofAdd 0
          congr 1; exact hg_left_ker 1 (Subgroup.one_mem _)
        map_mul' := fun x₁ x₂ => by
          change Multiplicative.ofAdd (g_right (x₁ * x₂)) =
            Multiplicative.ofAdd (g_right x₁ + g_right x₂)
          congr 1; exact hg_left_mul x₁ x₂ }
      (fun x hx => by
        change Multiplicative.ofAdd (g_right x) = Multiplicative.ofAdd 0
        congr 1; exact hg_left_ker x hx)
  { toFun := fun q => Multiplicative.toAdd (homL q.1)
    map_zero' := by change Multiplicative.toAdd (homL 1) = 0; rw [map_one]; rfl
    map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (homL (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }

private lemma q137 {G : Type*} [Group G] (a b : ℕ)
    (x : q112 G a) (y : q112 G b) :
    q136 a b (q128 a x) (q128 b y) =
      q128 (a + b) ⟨⁅x.1, y.1⁆, q120 a b (Subgroup.commutator_mem_commutator x.2 y.2)⟩ :=
  rfl

/-- Lie bracket on `q127 G = DirectSum ℕ (q125 G)`. -/
private def q138 {G : Type*} [Group G] : q127 G →+ q127 G →+ q127 G :=
  DirectSum.toAddMonoid fun a =>
    AddMonoidHom.flip <| DirectSum.toAddMonoid fun b =>
      AddMonoidHom.flip <|
        (DirectSum.of (q125 G) (a + b)).compHom.comp (q136 a b)

private instance grLieBracketInst (G : Type*) [Group G] : Bracket (q127 G) (q127 G) :=
  ⟨fun x y => q138 x y⟩

private lemma q139 {G : Type*} [Group G] (a b : ℕ)
    (x : q125 G a) (y : q125 G b) :
    ⁅(DirectSum.of (q125 G) a x : q127 G), DirectSum.of (q125 G) b y⁆ =
      DirectSum.of (q125 G) (a + b) (q136 a b x y) := by
  change q138 (DirectSum.of (q125 G) a x) (DirectSum.of (q125 G) b y) = _
  simp [q138]

private lemma q140 {G : Type*} [Group G] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (z : q125 G k₁) :
    DirectSum.of (q125 G) k₁ z = DirectSum.of (q125 G) k₂ (hk ▸ z) := by
  subst hk; rfl

private lemma q141 {G : Type*} [Group G] {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : q112 G m₁) :
    hm ▸ q128 m₁ z = q128 m₂ ⟨z.1, hm ▸ z.2⟩ := by
  subst hm; rfl

/-- `q127 G` is a `LieRing` (Jacobi identity via Hall-Witt)! -/
instance grLieRing (G : Type*) [Group G] : LieRing (q127 G) where
  add_lie x y z := congr_arg (fun f => f z) (map_add q138 x y)
  lie_add x y z := map_add (q138 x) y z
  lie_self x := by
    have haddL : ∀ p q r : q127 G, ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ :=
      fun p q r => congr_arg (fun f => f r) (map_add q138 p q)
    have haddR : ∀ p q r : q127 G, ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ :=
      fun p q r => map_add (q138 p) q r
    have hskew : ∀ u v : q127 G, ⁅u, v⁆ + ⁅v, u⁆ = 0 := by
      intro u v
      induction u using DirectSum.induction_on with
      | zero =>
        change q138 0 v + q138 v 0 = 0
        rw [map_zero, map_zero]; simp
      | of a u₁ =>
        induction v using DirectSum.induction_on with
        | zero =>
          change q138 _ 0 + q138 0 _ = 0
          rw [map_zero, map_zero]; simp
        | of b v₁ =>
          rw [q139, q139]
          rcases u₁ with ⟨u₁⟩; rcases v₁ with ⟨v₁⟩
          induction u₁ using QuotientGroup.induction_on with | H g₁ =>
          induction v₁ using QuotientGroup.induction_on with | H g₂ =>
          change DirectSum.of (q125 G) (a + b) (q136 a b (q128 a g₁) (q128 b g₂)) +
            DirectSum.of (q125 G) (b + a) (q136 b a (q128 b g₂) (q128 a g₁)) = 0
          rw [q137, q137,
            q140 (add_comm b a), q141 (add_comm b a), ← map_add, ← q130]
          have h0 : q128 (a + b) (⟨⁅g₁.1, g₂.1⁆, q120 a b (Subgroup.commutator_mem_commutator g₁.2 g₂.2)⟩ *
              ⟨⁅g₂.1, g₁.1⁆, (add_comm b a) ▸ q120 b a (Subgroup.commutator_mem_commutator g₂.2 g₁.2)⟩) = 0 := by
            rw [← q131, q129]
            simp only [Subgroup.coe_mul, OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
            rw [← commutatorElement_inv g₁.1 g₂.1, mul_inv_cancel]
            exact Subgroup.one_mem _
          rw [h0, map_zero]
        | add v₁ v₂ hv₁ hv₂ =>
          rw [haddR, haddL]
          calc _ = (⁅DirectSum.of (q125 G) a u₁, v₁⁆ + ⁅v₁, DirectSum.of (q125 G) a u₁⁆) +
                   (⁅DirectSum.of (q125 G) a u₁, v₂⁆ + ⁅v₂, DirectSum.of (q125 G) a u₁⁆) := by abel
            _ = 0 := by rw [hv₁, hv₂, add_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [haddL, haddR]
        calc _ = (⁅u₁, v⁆ + ⁅v, u₁⁆) + (⁅u₂, v⁆ + ⁅v, u₂⁆) := by abel
          _ = 0 := by rw [hu₁, hu₂, add_zero]
    induction x using DirectSum.induction_on with
    | zero => exact map_zero (q138 0)
    | of a u =>
      rw [q139]
      rcases u with ⟨u⟩
      induction u using QuotientGroup.induction_on with | H g =>
      change DirectSum.of (q125 G) (a + a) (q136 a a (q128 a g) (q128 a g)) = 0
      rw [q137]
      have h0 : q128 (a + a) ⟨⁅g.1, g.1⁆,
          q120 a a (Subgroup.commutator_mem_commutator g.2 g.2)⟩ = 0 := by
        rw [← q131, q129]; simp [commutatorElement_self]
      rw [h0, map_zero]
    | add x y hx hy =>
      calc ⁅x + y, x + y⁆ = ⁅x, x⁆ + (⁅x, y⁆ + ⁅y, x⁆) + ⁅y, y⁆ := by rw [haddL, haddR, haddR]; abel
        _ = 0 := by rw [hx, hy, hskew x y, add_zero, zero_add]
  leibniz_lie x y z := by
    have haddL : ∀ p q r : q127 G, ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ :=
      fun p q r => congr_arg (fun f => f r) (map_add q138 p q)
    have haddR : ∀ p q r : q127 G, ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ :=
      fun p q r => map_add (q138 p) q r
    induction x using DirectSum.induction_on with
    | zero =>
      change q138 0 _ = q138 (q138 0 y) z + q138 y (q138 0 z)
      simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [haddL, haddL, haddL, haddL, haddR, hx₁, hx₂]; abel
    | of a u =>
      induction y using DirectSum.induction_on with
      | zero =>
        change q138 _ (q138 0 z) = q138 (q138 _ 0) z + q138 0 _
        simp
      | add y₁ y₂ hy₁ hy₂ =>
        rw [haddL, haddR, haddR, haddL, haddL, hy₁, hy₂]; abel
      | of b v =>
        induction z using DirectSum.induction_on with
        | zero =>
          change q138 _ (q138 _ 0) = q138 _ 0 + q138 _ (q138 _ 0)
          simp
        | add z₁ z₂ hz₁ hz₂ =>
          rw [haddR, haddR, haddR, haddR, haddR, hz₁, hz₂]; abel
        | of c w =>
          have hzeroL : ∀ p : q127 G, ⁅(0 : q127 G), p⁆ = 0 :=
            fun p => congr_arg (fun f => f p) (map_zero q138)
          have hzeroR : ∀ p : q127 G, ⁅p, (0 : q127 G)⁆ = 0 :=
            fun p => map_zero (q138 p)
          by_cases ha0 : a = 0
          · subst ha0
            rw [q132 u, map_zero, hzeroL, hzeroL, hzeroL, hzeroR, add_zero]
          by_cases hb0 : b = 0
          · subst hb0
            rw [q132 v, map_zero, hzeroL, hzeroR, hzeroL, hzeroL, add_zero]
          by_cases hc0 : c = 0
          · subst hc0
            rw [q132 w, map_zero, hzeroR, hzeroR, hzeroR, hzeroR, add_zero]
          rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases w with ⟨w⟩
          induction u using QuotientGroup.induction_on with | H g₁ =>
          induction v using QuotientGroup.induction_on with | H g₂ =>
          induction w using QuotientGroup.induction_on with | H g₃ =>
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
          have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
          -- Hall-Witt modulo N = q112 G (a + b + c + 1)
          have hwitt := commutatorElement_commutatorElement_conj_mul g₁.1 g₂.1 g₃.1
          let M := a + b + c
          let N := q112 G (M + 1)
          let q := QuotientGroup.mk' N
          have hconj_eq : ∀ {i j k : ℕ} (hi : i + j + k = M) (p : q112 G i) (r : q112 G j) (s : q112 G k),
              1 ≤ i → 1 ≤ j → 1 ≤ k →
              q ⁅⁅p.1, r.1⁆, r.1 * s.1 * r.1⁻¹⁆ = q ⁅⁅p.1, r.1⁆, s.1⁆ := by
            intro i j k hi p r s hi1 hj1 hk1
            have hpr : ⁅p.1, r.1⁆ ∈ q112 G (i + j) :=
              q119 hi1 hj1 (Subgroup.commutator_mem_commutator p.2 r.2)
            have hrs : s.1⁻¹ * (r.1 * s.1 * r.1⁻¹) ∈ q112 G (k + 1) := by
              have hinv := Subgroup.inv_mem _ (q133 s.2 r.1)
              rwa [show ((r.1 * s.1 * r.1⁻¹)⁻¹ * s.1)⁻¹ = s.1⁻¹ * (r.1 * s.1 * r.1⁻¹) by group] at hinv
            let d := s.1⁻¹ * (r.1 * s.1 * r.1⁻¹)
            have heq : r.1 * s.1 * r.1⁻¹ = s.1 * d := by simp [d]
            rw [heq]
            have hid : ⁅⁅p.1, r.1⁆, s.1 * d⁆ = ⁅⁅p.1, r.1⁆, s.1⁆ * (s.1 * ⁅⁅p.1, r.1⁆, d⁆ * s.1⁻¹) := by
              simp only [commutatorElement_def]; group
            rw [hid, map_mul]
            have hd0 : q (s.1 * ⁅⁅p.1, r.1⁆, d⁆ * s.1⁻¹) = 1 := by
              change (QuotientGroup.mk _ : G ⧸ N) = 1
              rw [QuotientGroup.eq_one_iff]
              have hcomm_d : ⁅⁅p.1, r.1⁆, d⁆ ∈ q112 G ((i + j) + (k + 1)) :=
                q119 (by omega) (by omega) (Subgroup.commutator_mem_commutator hpr hrs)
              have hcomm_N : ⁅⁅p.1, r.1⁆, d⁆ ∈ N := by
                simpa only [N, show M + 1 = (i + j) + (k + 1) by omega] using hcomm_d
              exact Subgroup.Normal.conj_mem (gamma_normal G (M + 1)) _ hcomm_N _
            rw [hd0, mul_one]
          have hq_witt : q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅⁅g₃.1, g₁.1⁆, g₂.1⁆ = 1 := by
            rw [← hconj_eq (by omega) g₁ g₂ g₃ ha1 hb1 hc1,
              ← hconj_eq (by omega) g₂ g₃ g₁ hb1 hc1 ha1,
              ← hconj_eq (by omega) g₃ g₁ g₂ hc1 ha1 hb1,
              ← map_mul, ← map_mul, hwitt, map_one]
          have hq_comm : ∀ x y : G, x ∈ q112 G M → y ∈ q112 G M → q x * q y = q y * q x := by
            intro x y hx hy
            rw [← map_mul, ← map_mul]
            apply QuotientGroup.eq.mpr
            have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
              rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]
            rw [heq]
            exact q117 G (by omega) (q119 (by omega) (by omega)
              (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hy) (Subgroup.inv_mem _ hx)))
          have hq_inv : ∀ x y : G, q ⁅x, y⁆ = (q ⁅y, x⁆)⁻¹ := by
            intro x y; rw [← map_inv, commutatorElement_inv]
          have hq_leibniz : q ⁅g₁.1, ⁅g₂.1, g₃.1⁆⁆ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
            have h31 : ⁅g₃.1, g₁.1⁆ = ⁅g₁.1, g₃.1⁆⁻¹ := (commutatorElement_inv _ _).symm
            have hinv2 : q ⁅⁅g₃.1, g₁.1⁆, g₂.1⁆ = q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
              rw [hq_inv, h31]
              have h13 : ⁅g₁.1, g₃.1⁆ ∈ q112 G (a + c) :=
                q119 ha1 hc1 (Subgroup.commutator_mem_commutator g₁.2 g₃.2)
              have h2 : q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁻¹⁆ = (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆)⁻¹ := by
                have hleft : ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁻¹⁆ =
                    ⁅g₁.1, g₃.1⁆⁻¹ * ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ * (⁅g₁.1, g₃.1⁆⁻¹)⁻¹ := by
                  simp only [commutatorElement_def]; group
                have hright : (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆)⁻¹ = q ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ := by
                  rw [← map_inv, commutatorElement_inv]
                rw [hleft, hright]
                apply QuotientGroup.eq.mpr
                have hmem : ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ ∈ q112 G M := by
                  have := q119 (by omega) hb1
                    (Subgroup.commutator_mem_commutator h13 g₂.2)
                  simpa only [show M = a + c + b by omega] using this
                exact q133 hmem ⁅g₁.1, g₃.1⁆⁻¹
              rw [h2, inv_inv]
            rw [hinv2] at hq_witt
            rw [hq_inv g₁.1 ⁅g₂.1, g₃.1⁆]
            have hB : ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ ∈ q112 G M := by
              have := q119 (by omega) ha1
                (Subgroup.commutator_mem_commutator
                  (q119 hb1 hc1 (Subgroup.commutator_mem_commutator g₂.2 g₃.2)) g₁.2)
              simpa only [show M = b + c + a by omega] using this
            have hC : ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ ∈ q112 G M := by
              have := q119 hb1 (by omega)
                (Subgroup.commutator_mem_commutator g₂.2
                  (q119 ha1 hc1 (Subgroup.commutator_mem_commutator g₁.2 g₃.2)))
              simpa only [show M = b + (a + c) by omega] using this
            have hBC := hq_comm _ _ hB hC
            calc (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹
                = (q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by rw [hq_witt, one_mul]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by simp only [mul_assoc]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by rw [hBC]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
                  rw [mul_assoc, mul_inv_cancel_right]
          change ⁅DirectSum.of (q125 G) a (q128 a g₁),
              ⁅DirectSum.of (q125 G) b (q128 b g₂),
               DirectSum.of (q125 G) c (q128 c g₃)⁆⁆ =
            ⁅⁅DirectSum.of (q125 G) a (q128 a g₁),
              DirectSum.of (q125 G) b (q128 b g₂)⁆,
              DirectSum.of (q125 G) c (q128 c g₃)⁆ +
            ⁅DirectSum.of (q125 G) b (q128 b g₂),
              ⁅DirectSum.of (q125 G) a (q128 a g₁),
               DirectSum.of (q125 G) c (q128 c g₃)⁆⁆
          simp only [q139, q137]
          rw [q140 (show a + (b + c) = M by omega),
            q140 (show b + (a + c) = M by omega), ← map_add]
          congr 1
          rw [q141 (show a + (b + c) = M by omega),
            q141 (show b + (a + c) = M by omega),
            ← q130, q129]
          rw [← map_mul (f := q)] at hq_leibniz
          exact QuotientGroup.eq.mp hq_leibniz

/-! ### Part 4C: Graded Magnus Homomorphism `q148 : q127 F_n →ₗ⁅ℤ⁆ q64 n` -/

abbrev q142 (n : ℕ) : Type := MonoidAlgebra ℤ (FreeMonoid (Fin n))

private noncomputable local instance (priority := 100) wordAlg4LieRing (n : ℕ) :
    LieRing (q142 n) := LieRing.ofAssociativeRing

private def q143 (n m : ℕ) : (Fin m → Fin n) ≃ {w : List (Fin n) // w.length = m} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv f := by ext i; simp
  right_inv w := by
    ext : 1; apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2; simp

private noncomputable instance wordFintype4 (n m : ℕ) :
    Fintype {w : List (Fin n) // w.length = m} :=
  Fintype.ofEquiv (Fin m → Fin n) (q143 n m)

/-- Degree-`m` homogeneous projection of `q104 n m g - 1` into `q142 n`. -/
noncomputable def q144 (n m : ℕ) (g : FreeGroup (Fin n)) : q142 n :=
  if m = 0 then 0
  else ∑ w : {w : List (Fin n) // w.length = m},
    MonoidAlgebra.single (FreeMonoid.toList.symm w.1)
      (((TruncAlg.q104 n m g : TruncAlg n m) - 1) ⟨w.1, le_of_eq w.2⟩)

lemma q145 {n m : ℕ} (hm : 1 ≤ m) (g : FreeGroup (Fin n)) (w : List (Fin n)) :
    (q144 n m g).coeff (FreeMonoid.toList.symm w) =
      if hw : w.length = m then ((TruncAlg.q104 n m g : TruncAlg n m) - 1) ⟨w, le_of_eq hw⟩
      else 0 := by
  classical
  unfold q144
  rw [if_neg (by omega), MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hw : w.length = m
  · rw [dif_pos hw, Finset.sum_eq_single (⟨w, hw⟩ : {w : List (Fin n) // w.length = m})]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
    · intro u _ hu
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro h; apply hu; apply Subtype.ext; exact FreeMonoid.toList.symm.injective h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hw]
    apply Finset.sum_eq_zero
    intro u _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h; have := FreeMonoid.toList.symm.injective h; rw [← this] at hw; exact hw u.2

/-- Degree-`m` graded Magnus homomorphism `q125 (FreeGroup (Fin n)) m →+ q142 n`. -/
noncomputable def q146 (n m : ℕ) : q125 (FreeGroup (Fin n)) m →+ q142 n :=
  if hm : m = 0 then 0
  else
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    let F := FreeGroup (Fin n)
    let hom : (q112 F m ⧸ (q112 F (m + 1)).subgroupOf (q112 F m)) →* Multiplicative (q142 n) :=
      QuotientGroup.lift ((q112 F (m + 1)).subgroupOf (q112 F m))
        { toFun := fun g => Multiplicative.ofAdd (q144 n m g.1)
          map_one' := by
            change Multiplicative.ofAdd (q144 n m 1) = Multiplicative.ofAdd 0
            refine congr_arg Multiplicative.ofAdd ?_
            apply MonoidAlgebra.ext; ext x
            rw [← FreeMonoid.toList.symm_apply_apply x, q145 hm1]
            simp
          map_mul' := fun g₁ g₂ => by
            change Multiplicative.ofAdd (q144 n m (g₁.1 * g₂.1)) =
              Multiplicative.ofAdd (q144 n m g₁.1 + q144 n m g₂.1)
            refine congr_arg Multiplicative.ofAdd ?_
            apply MonoidAlgebra.ext; ext x
            rw [← FreeMonoid.toList.symm_apply_apply x, MonoidAlgebra.coeff_add, Finsupp.add_apply,
              q145 hm1, q145 hm1, q145 hm1]
            split_ifs with hw
            · have h1 := q123 n m m hm1 g₁.1 g₁.2
              have h2 := q123 n m m hm1 g₂.1 g₂.2
              have h3 := (TruncAlg.q109 hm1 h1 h2).2 ⟨_, le_of_eq hw⟩ hw
              rwa [← map_mul] at h3
            · simp }
        (fun g hg => by
          change Multiplicative.ofAdd (q144 n m g.1) = Multiplicative.ofAdd 0
          refine congr_arg Multiplicative.ofAdd ?_
          apply MonoidAlgebra.ext; ext x
          rw [← FreeMonoid.toList.symm_apply_apply x, q145 hm1]
          split_ifs with hw
          · have h1 := q123 n m (m + 1) (by omega) g.1 hg
            exact h1 ⟨_, le_of_eq hw⟩ (by dsimp only; omega)
          · simp)
    { toFun := fun q => Multiplicative.toAdd (hom q.1)
      map_zero' := by change Multiplicative.toAdd (hom 1) = 0; rw [map_one]; rfl
      map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (hom (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }

lemma q147 {n m : ℕ} (hm : 1 ≤ m) (g : q112 (FreeGroup (Fin n)) m) :
    q146 n m (q128 m g) = q144 n m g.1 := by
  unfold q146
  rw [dif_neg (by omega)]
  rfl

/-- Total graded Magnus Lie homomorphism `q127 (FreeGroup (Fin n)) →ₗ⁅ℤ⁆ q142 n`. -/
noncomputable def q148 (n : ℕ) : q127 (FreeGroup (Fin n)) →ₗ⁅ℤ⁆ q142 n :=
  let toAdd : q127 (FreeGroup (Fin n)) →+ q142 n :=
    DirectSum.toAddMonoid (q146 n)
  { toAdd.toIntLinearMap with
    map_lie' := fun {x y} => by
      change toAdd ⁅x, y⁆ = toAdd x * toAdd y - toAdd y * toAdd x
      induction x using DirectSum.induction_on with
      | zero => simp [toAdd]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_lie, map_add, map_add, hx₁, hx₂]; noncomm_ring
      | of a u =>
        induction y using DirectSum.induction_on with
        | zero => simp [toAdd]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [lie_add, map_add, map_add, hy₁, hy₂]; noncomm_ring
        | of b v =>
          by_cases ha0 : a = 0
          · subst ha0
            rw [q132 u, map_zero, zero_lie, map_zero, zero_mul, mul_zero, sub_self]
          by_cases hb0 : b = 0
          · subst hb0
            rw [q132 v, map_zero, lie_zero, map_zero, mul_zero, zero_mul, sub_self]
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
          rw [q139]
          rcases u with ⟨u⟩; rcases v with ⟨v⟩
          induction u using QuotientGroup.induction_on with | H g₁ =>
          induction v using QuotientGroup.induction_on with | H g₂ =>
          change toAdd (DirectSum.of (q125 _) (a + b) (q136 a b (q128 a g₁) (q128 b g₂))) =
            toAdd (DirectSum.of (q125 _) a (q128 a g₁)) *
              toAdd (DirectSum.of (q125 _) b (q128 b g₂)) -
            toAdd (DirectSum.of (q125 _) b (q128 b g₂)) *
              toAdd (DirectSum.of (q125 _) a (q128 a g₁))
          rw [q137]
          simp only [toAdd, DirectSum.toAddMonoid_of, q147 ha1, q147 hb1,
            q147 (show 1 ≤ a + b by omega)]
          -- Compare coefficients on every word w : FreeMonoid (Fin n)!
          apply MonoidAlgebra.ext; ext w0
          rw [← FreeMonoid.toList.symm_apply_apply w0]
          set w := FreeMonoid.toList w0
          rw [q145 (by omega), MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
          -- Helper: coefficient of product of q144 p x₁ and q144 q x₂
          have hmul_raw : ∀ (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : p + q ≤ d)
              (x₁ : q112 (FreeGroup (Fin n)) p) (x₂ : q112 (FreeGroup (Fin n)) q),
              (q144 n p x₁.1 * q144 n q x₂.1).coeff (FreeMonoid.toList.symm w) =
                if hw : w.length = p + q then
                  (((TruncAlg.q104 n d x₁.1 : TruncAlg n d) - 1) *
                   ((TruncAlg.q104 n d x₂.1 : TruncAlg n d) - 1)) ⟨w, by omega⟩
                else 0 := by
            intro d p q hp hq hd x₁ x₂
            classical
            rw [MonoidAlgebra.mul_def]
            simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
              Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
            by_cases hw : w.length = p + q
            · rw [dif_pos hw]
              -- LHS: only x = w.take p and y = w.drop p contribute!
              let wp : FreeMonoid (Fin n) := FreeMonoid.toList.symm (w.take p)
              let wq : FreeMonoid (Fin n) := FreeMonoid.toList.symm (w.drop p)
              have hwp_len : (w.take p).length = p := List.length_take_of_le (by omega)
              have hwq_len : (w.drop p).length = q := by simp; omega
              have hprod_eq : wp * wq = FreeMonoid.toList.symm w := by
                apply FreeMonoid.toList.injective
                simp [wp, wq, List.take_append_drop]
              have hLHS : ∑ x ∈ (q144 n p x₁.1).coeff.support,
                  ∑ y ∈ (q144 n q x₂.1).coeff.support,
                    (if x * y = FreeMonoid.toList.symm w then
                      (q144 n p x₁.1).coeff x * (q144 n q x₂.1).coeff y else 0) =
                  (q144 n p x₁.1).coeff wp * (q144 n q x₂.1).coeff wq := by
                have hinner : ∀ x ∈ (q144 n p x₁.1).coeff.support,
                    ∑ y ∈ (q144 n q x₂.1).coeff.support,
                      (if x * y = FreeMonoid.toList.symm w then
                        (q144 n p x₁.1).coeff x * (q144 n q x₂.1).coeff y else 0) =
                    if x = wp then (q144 n p x₁.1).coeff wp * (q144 n q x₂.1).coeff wq else 0 := by
                  intro x hx
                  have hx_len : (FreeMonoid.toList x).length = p := by
                    have hnz := Finsupp.mem_support_iff.mp hx
                    rw [← FreeMonoid.toList.symm_apply_apply x, q145 hp] at hnz
                    split_ifs at hnz with hl
                    · exact hl
                    · exact absurd rfl hnz
                  by_cases hxw : x = wp
                  · subst hxw; rw [if_pos rfl]
                    by_cases hwq_supp : wq ∈ (q144 n q x₂.1).coeff.support
                    · rw [Finset.sum_eq_single wq]
                      · rw [if_pos hprod_eq]
                      · intro y _ hy
                        rw [if_neg]; intro hmul; apply hy
                        have := congr_arg FreeMonoid.toList hmul
                        simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, wp] at this
                        have := List.append_cancel_left (by rwa [List.take_append_drop] :
                          w.take p ++ FreeMonoid.toList y = w.take p ++ w.drop p)
                        exact FreeMonoid.toList.injective (by simpa [wq] using this)
                      · intro h; exact absurd hwq_supp h
                    · rw [Finsupp.notMem_support_iff.mp hwq_supp, mul_zero]
                      apply Finset.sum_eq_zero; intro y hy
                      rw [if_neg]; intro hmul
                      have := congr_arg FreeMonoid.toList hmul
                      simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, wp] at this
                      have hy_eq : FreeMonoid.toList y = w.drop p :=
                        List.append_cancel_left (by rwa [List.take_append_drop] :
                          w.take p ++ FreeMonoid.toList y = w.take p ++ w.drop p)
                      exact hwq_supp (by rwa [show wq = y from FreeMonoid.toList.injective (by simpa [wq] using hy_eq.symm)])
                  · rw [if_neg hxw]
                    apply Finset.sum_eq_zero; intro y _
                    rw [if_neg]; intro hmul; apply hxw
                    have := congr_arg (fun l => (FreeMonoid.toList l).take p) hmul
                    simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, List.take_left' hx_len] at this
                    exact FreeMonoid.toList.injective (by simpa [wp] using this)
                rw [Finset.sum_congr rfl hinner]
                by_cases hwp_supp : wp ∈ (q144 n p x₁.1).coeff.support
                · rw [Finset.sum_eq_single wp (fun _ _ h => if_neg h) (fun h => absurd hwp_supp h), if_pos rfl]
                · rw [Finsupp.notMem_support_iff.mp hwp_supp, zero_mul]
                  apply Finset.sum_eq_zero; intro x hx
                  rw [if_neg]; rintro rfl; exact hwp_supp hx
              rw [hLHS, TruncAlg.q89]
              -- RHS: only j = p contributes because x₁ ∈ I^p and x₂ ∈ I^q!
              have hx₁_I := q123 n d p hp x₁.1 x₁.2
              have hx₂_I := q123 n d q hq x₂.1 x₂.2
              rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (w.length + 1))]
              · simp only [wp, wq, q145 hp, q145 hq, dif_pos hwp_len, dif_pos hwq_len]
                congr 1
                · simp only [TruncAlg.sub_apply, TruncAlg.q88,
                    TruncAlg.q106 (show p ≤ d by omega)]
                · simp only [TruncAlg.sub_apply, TruncAlg.q88,
                    TruncAlg.q106 (show q ≤ d by omega)]
              · intro j _ hj
                have hj_ne : j.1 ≠ p := fun h => hj (Fin.ext h)
                by_cases hlt : j.1 < p
                · rw [hx₁_I ⟨w.take j.1, _⟩ (by rw [List.length_take_of_le (Nat.le_of_lt_succ j.2)]; exact hlt), zero_mul]
                · rw [hx₂_I ⟨w.drop j.1, _⟩ (by simp; omega), mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dif_neg hw]
              apply Finset.sum_eq_zero; intro x hx
              apply Finset.sum_eq_zero; intro y hy
              rw [if_neg]; intro hmul
              have hx_len : (FreeMonoid.toList x).length = p := by
                have hnz := Finsupp.mem_support_iff.mp hx
                rw [← FreeMonoid.toList.symm_apply_apply x, q145 hp] at hnz
                split_ifs at hnz with hl; exact hl; exact absurd rfl hnz
              have hy_len : (FreeMonoid.toList y).length = q := by
                have hnz := Finsupp.mem_support_iff.mp hy
                rw [← FreeMonoid.toList.symm_apply_apply y, q145 hq] at hnz
                split_ifs at hnz with hl; exact hl; exact absurd rfl hnz
              have hlen := congr_arg (fun l => (FreeMonoid.toList l).length) hmul
              simp only [FreeMonoid.toList_mul, List.length_append, Equiv.apply_symm_apply, hx_len, hy_len] at hlen
              exact hw hlen.symm
          rw [hmul_raw (a + b) a b ha1 hb1 le_rfl g₁ g₂, hmul_raw (a + b) b a hb1 ha1 (by omega) g₂ g₁]
          by_cases hw : w.length = a + b
          · have hw' : w.length = b + a := by omega
            rw [dif_pos hw, dif_pos hw, dif_pos hw']
            have h1 := q123 n (a + b) a ha1 g₁.1 g₁.2
            have h2 := q123 n (a + b) b hb1 g₂.1 g₂.2
            have hcomm := (TruncAlg.q111 ha1 hb1 h1 h2).2 ⟨w, le_of_eq hw⟩ hw
            rw [← map_commutatorElement] at hcomm
            rw [hcomm, TruncAlg.sub_apply]
          · have hw' : w.length ≠ b + a := by omega
            rw [dif_neg hw, dif_neg hw, dif_neg hw', sub_self] }

/-- Canonical Lie algebra homomorphism `α : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ q127 (FreeGroup (Fin n))`. -/
noncomputable def q149 (n : ℕ) :
    FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ q127 (FreeGroup (Fin n)) :=
  FreeLieAlgebra.lift ℤ fun i =>
    DirectSum.of (q125 (FreeGroup (Fin n))) 1 (q128 1 ⟨FreeGroup.of i, trivial⟩)

/-- `q149 n` is surjective onto `q127 (FreeGroup (Fin n))`! -/
theorem q150 (n : ℕ) : Function.Surjective (q149 n) := by
  let F := FreeGroup (Fin n)
  let R : LieSubalgebra ℤ (q127 F) := (q149 n).range
  have hof_deg1 : ∀ g : F, DirectSum.of (q125 F) 1 (q128 1 ⟨g, trivial⟩) ∈ R := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      change DirectSum.of (q125 F) 1 (q128 1 1) ∈ R
      rw [q131, map_zero]; exact R.zero_mem
    | of i =>
      exact ⟨FreeLieAlgebra.of ℤ i, FreeLieAlgebra.lift_of_apply _ _⟩
    | inv_of i =>
      have hmem : DirectSum.of (q125 F) 1 (q128 1 ⟨FreeGroup.of i, trivial⟩) ∈ R :=
        ⟨FreeLieAlgebra.of ℤ i, FreeLieAlgebra.lift_of_apply _ _⟩
      have hneg : DirectSum.of (q125 F) 1 (q128 1 ⟨(FreeGroup.of i)⁻¹, trivial⟩) =
          -(DirectSum.of (q125 F) 1 (q128 1 ⟨FreeGroup.of i, trivial⟩)) := by
        rw [← map_neg]; rfl
      rw [hneg]; exact R.neg_mem hmem
    | mul a b ha hb =>
      have hmul : DirectSum.of (q125 F) 1 (q128 1 ⟨a * b, trivial⟩) =
          DirectSum.of (q125 F) 1 (q128 1 ⟨a, trivial⟩) +
          DirectSum.of (q125 F) 1 (q128 1 ⟨b, trivial⟩) := by
        rw [← map_add]; rfl
      rw [hmul]; exact R.add_mem ha hb
  have hof_mem : ∀ m : ℕ, ∀ x : q125 F m, DirectSum.of (q125 F) m x ∈ R := by
    intro m
    induction m with
    | zero =>
      intro x; rw [q132 x, map_zero]; exact R.zero_mem
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        intro x; rcases x with ⟨q⟩
        induction q using QuotientGroup.induction_on with | H g =>
        exact hof_deg1 g.1
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        intro x; rcases x with ⟨q⟩
        induction q using QuotientGroup.induction_on with | H g =>
        change DirectSum.of (q125 F) (m + 1) (q128 (m + 1) g) ∈ R
        rcases g with ⟨g, hg⟩
        -- Induction on closure of commutators [q112 m, ⊤]!
        have hmem_succ : ∀ y ∈ Subgroup.closure {g : F | ∃ g₁ ∈ q112 F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g},
            ∀ hy : y ∈ q112 F (m + 1), DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨y, hy⟩) ∈ R := by
          intro y hy_cl
          induction hy_cl using Subgroup.closure_induction with
          | mem y hy =>
            intro hy'
            rcases hy with ⟨a, ha, b, _, rfl⟩
            have h1 : DirectSum.of (q125 F) m (q128 m ⟨a, ha⟩) ∈ R := ih (q128 m ⟨a, ha⟩)
            have h2 : DirectSum.of (q125 F) 1 (q128 1 ⟨b, trivial⟩) ∈ R := hof_deg1 b
            have hbr := R.lie_mem h1 h2
            rw [q139, q137] at hbr
            exact hbr
          | one =>
            intro _
            change DirectSum.of (q125 F) (m + 1) (q128 (m + 1) 1) ∈ R
            rw [q131, map_zero]; exact R.zero_mem
          | mul a b ha hb iha ihb =>
            intro hab'
            have ha' : a ∈ q112 F (m + 1) := by rw [q116 m hm1]; exact ha
            have hb' : b ∈ q112 F (m + 1) := by rw [q116 m hm1]; exact hb
            have hmul : DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨a * b, hab'⟩) =
                DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨a, ha'⟩) +
                DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨b, hb'⟩) := by
              rw [← map_add]; rfl
            rw [hmul]; exact R.add_mem (iha ha') (ihb hb')
          | inv a ha iha =>
            intro ha_inv'
            have ha' : a ∈ q112 F (m + 1) := by rw [q116 m hm1]; exact ha
            have hneg : DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨a⁻¹, ha_inv'⟩) =
                -(DirectSum.of (q125 F) (m + 1) (q128 (m + 1) ⟨a, ha'⟩)) := by
              rw [← map_neg]; rfl
            rw [hneg]; exact R.neg_mem (iha ha')
        have hg_cl : g ∈ Subgroup.closure {g : F | ∃ g₁ ∈ q112 F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g} := by
          have := hg; rwa [q116 m hm1] at this
        exact hmem_succ g hg_cl hg
  intro y
  have hy : y ∈ R := by
    induction y using DirectSum.induction_on with
    | zero => exact R.zero_mem
    | of m x => exact hof_mem m x
    | add y₁ y₂ h₁ h₂ => exact R.add_mem h₁ h₂
  exact hy

end Part4

namespace Part5

open scoped commutatorElement
open OMA.S_mo_90076

private noncomputable local instance (priority := 100) wordAlg5LieRing (n : ℕ) :
    LieRing (Part3.q64 n) := LieRing.ofAssociativeRing

/-! ### Part 5A: Magnus-Witt Isomorphism between `q127 F_n` and `q83` -/

lemma q151 (n : ℕ) :
    (Part4.q148 n).comp (Part4.q149 n) = Part3.q65 n := by
  classical
  apply FreeLieAlgebra.hom_ext
  intro i
  change Part4.q148 n (Part4.q149 n (FreeLieAlgebra.of ℤ i)) =
    Part3.q65 n (FreeLieAlgebra.of ℤ i)
  have h1 : Part4.q149 n (FreeLieAlgebra.of ℤ i) =
      DirectSum.of (Part4.q125 (FreeGroup (Fin n))) 1
        (Part4.q128 1 ⟨FreeGroup.of i, trivial⟩) :=
    FreeLieAlgebra.lift_of_apply _ i
  have h2 : Part3.q65 n (FreeLieAlgebra.of ℤ i) =
      MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) :=
    FreeLieAlgebra.lift_of_apply _ i
  rw [h1, h2]
  change DirectSum.toAddMonoid (Part4.q146 n)
      (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) 1
        (Part4.q128 1 ⟨FreeGroup.of i, trivial⟩)) =
    MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
  rw [DirectSum.toAddMonoid_of, Part4.q147 le_rfl]
  apply MonoidAlgebra.ext; ext x
  rw [← FreeMonoid.toList.symm_apply_apply x, Part4.q145 le_rfl]
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : FreeMonoid.of i = FreeMonoid.toList.symm (FreeMonoid.toList x)
  · have hlist : FreeMonoid.toList x = [i] := by
      have h := congr_arg FreeMonoid.toList hx
      simpa using h.symm
    have hlen : (FreeMonoid.toList x).length = 1 := by simp [hlist]
    rw [dif_pos hlen, if_pos hx]
    have hval : (Part4.TruncAlg.q104 n 1 (FreeGroup.of i) : Part4.TruncAlg n 1) =
        1 + Part4.TruncAlg.q102 i := by
      simp [Part4.TruncAlg.q104, Part4.TruncAlg.q101]
    rw [hval, add_sub_cancel_left]
    change (if FreeMonoid.toList x = [i] then (1 : ℤ) else 0) = 1
    rw [if_pos hlist]
  · rw [if_neg hx]
    split_ifs with hlen
    · have hval : (Part4.TruncAlg.q104 n 1 (FreeGroup.of i) : Part4.TruncAlg n 1) =
          1 + Part4.TruncAlg.q102 i := by
        simp [Part4.TruncAlg.q104, Part4.TruncAlg.q101]
      rw [hval, add_sub_cancel_left]
      change (if FreeMonoid.toList x = [i] then (1 : ℤ) else 0) = 0
      rw [if_neg]
      intro hlist
      apply hx
      apply FreeMonoid.toList.injective
      simp [hlist]
    · rfl

theorem q152 (n : ℕ) : Function.Injective (Part4.q148 n) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Part4.q150 n x
  obtain ⟨b, rfl⟩ := Part4.q150 n y
  have h1 : Part3.q65 n a = Part3.q65 n b := by
    rw [← q151 n]; exact hxy
  rw [Part3.q82 n h1]

lemma q153 {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.q112 (FreeGroup (Fin n)) m) :
    Part4.q144 n m g = 0 ↔ g ∈ Part4.q112 (FreeGroup (Fin n)) (m + 1) := by
  constructor
  · intro h0
    have hgm : Part4.q148 n (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m
        (Part4.q128 m ⟨g, hg⟩)) = Part4.q148 n 0 := by
      rw [map_zero]
      change DirectSum.toAddMonoid (Part4.q146 n)
        (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m (Part4.q128 m ⟨g, hg⟩)) = 0
      rw [DirectSum.toAddMonoid_of, Part4.q147 hm]
      exact h0
    have hof0 := q152 n hgm
    have hmk0 : Part4.q128 m ⟨g, hg⟩ = 0 :=
      DirectSum.of_injective m (by simpa [map_zero] using hof0)
    rw [← Part4.q131, Part4.q129] at hmk0
    simpa [Subgroup.inv_mem_iff] using hmk0
  · intro hmem
    have hmk0 : Part4.q128 m ⟨g, hg⟩ = 0 := by
      rw [← Part4.q131, Part4.q129]
      simpa [Subgroup.inv_mem_iff] using hmem
    rw [← Part4.q147 hm ⟨g, hg⟩, hmk0, map_zero]

lemma q154 {n m : ℕ} (hm : 1 ≤ m) :
    Part4.q144 n m (1 : FreeGroup (Fin n)) = 0 := by
  change Part4.q144 n m (1 : Part4.q112 (FreeGroup (Fin n)) m).1 = 0
  rw [← Part4.q147 hm 1, Part4.q131, map_zero]

lemma q155 {n m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : FreeGroup (Fin n)}
    (h₁ : g₁ ∈ Part4.q112 (FreeGroup (Fin n)) m)
    (h₂ : g₂ ∈ Part4.q112 (FreeGroup (Fin n)) m) :
    Part4.q144 n m (g₁ * g₂) = Part4.q144 n m g₁ + Part4.q144 n m g₂ := by
  have h := map_add (Part4.q146 n m) (Part4.q128 m ⟨g₁, h₁⟩) (Part4.q128 m ⟨g₂, h₂⟩)
  rw [← Part4.q130] at h
  simpa [Part4.q147 hm] using h

lemma q156 {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.q112 (FreeGroup (Fin n)) m) :
    Part4.q144 n m g⁻¹ = -Part4.q144 n m g := by
  have h := q155 hm (Subgroup.inv_mem _ hg) hg
  rw [inv_mul_cancel, q154 hm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma q157 {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.q112 (FreeGroup (Fin n)) m) (N : ℕ) :
    Part4.q144 n m (g ^ N) = (N : ℤ) • Part4.q144 n m g := by
  induction N with
  | zero => simp [q154 hm]
  | succ N ih =>
    rw [pow_succ, q155 hm (Subgroup.pow_mem _ hg N) hg, ih]
    push_cast; rw [add_smul, one_smul]

lemma q158 {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.q112 (FreeGroup (Fin n)) m) (z : ℤ) :
    Part4.q144 n m (g ^ z) = z • Part4.q144 n m g := by
  cases z with
  | ofNat N =>
    simpa [Int.ofNat_eq_natCast] using q157 hm hg N
  | negSucc N =>
    rw [zpow_negSucc, q156 hm (Subgroup.pow_mem _ hg (N + 1)), q157 hm hg (N + 1)]
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl

lemma q159 {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {g₁ g₂ : FreeGroup (Fin n)}
    (h₁ : g₁ ∈ Part4.q112 (FreeGroup (Fin n)) a)
    (h₂ : g₂ ∈ Part4.q112 (FreeGroup (Fin n)) b) :
    Part4.q144 n (a + b) ⁅g₁, g₂⁆ =
      ⁅Part4.q144 n a g₁, Part4.q144 n b g₂⁆ := by
  have hlie := (Part4.q148 n).map_lie
    (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) a (Part4.q128 a ⟨g₁, h₁⟩))
    (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) b (Part4.q128 b ⟨g₂, h₂⟩))
  rw [Part4.q139, Part4.q137] at hlie
  have heval : ∀ (m : ℕ) (hm : 1 ≤ m) (x : Part4.q112 (FreeGroup (Fin n)) m),
      Part4.q148 n (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m (Part4.q128 m x)) =
      Part4.q144 n m x.1 := fun m hm x => by
    change DirectSum.toAddMonoid (Part4.q146 n)
      (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m (Part4.q128 m x)) = _
    rw [DirectSum.toAddMonoid_of, Part4.q147 hm]
  rw [heval (a + b) (by omega), heval a ha, heval b hb] at hlie
  exact hlie

lemma q160 {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.q112 (FreeGroup (Fin n)) m) :
    Part4.q144 n m g ∈ Part3.q83 n m := by
  classical
  obtain ⟨L, hL⟩ := Part4.q150 n
    (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m (Part4.q128 m ⟨g, hg⟩))
  have heval : Part4.q144 n m g = Part3.q65 n L := by
    rw [← q151 n, LieHom.comp_apply, hL]
    change _ = DirectSum.toAddMonoid (Part4.q146 n)
      (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) m (Part4.q128 m ⟨g, hg⟩))
    rw [DirectSum.toAddMonoid_of, Part4.q147 hm]
  let b : {w : List (Fin n) // Part3.q20 w} → FreeLieAlgebra ℤ (Fin n) :=
    fun w => Part3.q66 w.1 w.2
  have hspan : Submodule.span ℤ (Set.range b) = ⊤ := by
    convert Part3.q80 n using 1
    congr 1; ext x
    exact ⟨fun ⟨⟨a, h⟩, hx⟩ => ⟨a, h, hx.symm⟩, fun ⟨w, hw, hx⟩ => ⟨⟨w, hw⟩, hx.symm⟩⟩
  have hLmem : L ∈ Submodule.span ℤ (Set.range b) := by rw [hspan]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hLmem
  obtain ⟨c, rfl⟩ := hLmem
  have hsum : Part4.q144 n m g =
      ∑ w ∈ c.support, c w • Part3.q70 w.1 w.2 := by
    rw [heval]
    change (Part3.q65 n).toLinearMap (c.sum fun w a => a • b w) = _
    rw [map_finsuppSum, Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [LinearMap.map_smul]; rfl
  have hfilt : Part4.q144 n m g =
      ∑ w ∈ c.support.filter (fun w => w.1.length = m), c w • Part3.q70 w.1 w.2 := by
    apply MonoidAlgebra.ext; ext x
    rw [← FreeMonoid.toList.symm_apply_apply x]
    set l := FreeMonoid.toList x
    by_cases hl : l.length = m
    · rw [hsum]
      simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hnot
      have hne : w.1.length ≠ m := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
      have h0 : (Part3.q70 w.1 w.2).coeff (FreeMonoid.toList.symm l) = 0 := by
        by_contra hnz
        have hlen := ((Part3.q71 w.1 w.2).1 l hnz).1
        exact hne (by omega)
      rw [h0, mul_zero]
    · rw [Part4.q145 hm, dif_neg hl]
      simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      symm
      apply Finset.sum_eq_zero
      intro w hw
      have hwm : w.1.length = m := (Finset.mem_filter.mp hw).2
      have h0 : (Part3.q70 w.1 w.2).coeff (FreeMonoid.toList.symm l) = 0 := by
        by_contra hnz
        have hlen := ((Part3.q71 w.1 w.2).1 l hnz).1
        exact hl (by omega)
      rw [h0, mul_zero]
  rw [hfilt]
  apply Submodule.sum_mem
  intro w hw
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨w.1, w.2, (Finset.mem_filter.mp hw).2, rfl⟩

lemma q161 {n : ℕ} :
    ∀ (m : ℕ) (w : List (Fin n)) (hw : Part3.q20 w), w.length = m →
      ∃ g ∈ Part4.q112 (FreeGroup (Fin n)) m, Part4.q144 n m g = Part3.q70 w hw := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hw hlen
    by_cases h2 : 2 ≤ w.length
    · set u := Part3.q52 w h2
      set v := Part3.q53 w h2
      have huL : Part3.q20 u := Part3.q62 w hw h2
      have hvL : Part3.q20 v := Part3.q60 w h2
      have hu_lt : u.length < m := by rw [← hlen]; exact Part3.q57 w h2
      have hv_lt : v.length < m := by rw [← hlen]; exact Part3.q58 w h2
      have huv_len : u.length + v.length = m := by
        have := congr_arg List.length (Part3.q54 w h2)
        simpa [List.length_append, hlen] using this
      have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr huL.1
      have hv1 : 1 ≤ v.length := List.length_pos_iff.mpr hvL.1
      obtain ⟨g₁, hg₁, hmg₁⟩ := ih u.length hu_lt u huL rfl
      obtain ⟨g₂, hg₂, hmg₂⟩ := ih v.length hv_lt v hvL rfl
      refine ⟨⁅g₁, g₂⁆, ?_, ?_⟩
      · rw [← huv_len]
        exact Part4.q120 u.length v.length (Subgroup.commutator_mem_commutator hg₁ hg₂)
      · rw [← huv_len, q159 hu1 hv1 hg₁ hg₂, hmg₁, hmg₂]
        unfold Part3.q70
        rw [Part3.q68 w hw h2, LieHom.map_lie]
    · have hw1 : w.length = 1 := by
        have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hw.1
        omega
      match w with
      | [] => exact absurd rfl hw.1
      | [a] =>
        have hm1 : m = 1 := by simpa using hlen.symm
        subst hm1
        refine ⟨FreeGroup.of a, trivial, ?_⟩
        unfold Part3.q70
        rw [Part3.q69 rfl hw (Part3.q48 a),
          Part3.q67]
        have hcomp := congr_arg (fun f => f (FreeLieAlgebra.of ℤ a)) (q151 n)
        change Part4.q148 n (Part4.q149 n (FreeLieAlgebra.of ℤ a)) =
          Part3.q65 n (FreeLieAlgebra.of ℤ a) at hcomp
        have h1 : Part4.q149 n (FreeLieAlgebra.of ℤ a) =
            DirectSum.of (Part4.q125 (FreeGroup (Fin n))) 1
              (Part4.q128 1 ⟨FreeGroup.of a, trivial⟩) :=
          FreeLieAlgebra.lift_of_apply _ a
        rw [h1] at hcomp
        have heval : Part4.q148 n (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) 1
            (Part4.q128 1 ⟨FreeGroup.of a, trivial⟩)) = Part4.q144 n 1 (FreeGroup.of a) := by
          change DirectSum.toAddMonoid (Part4.q146 n)
            (DirectSum.of (Part4.q125 (FreeGroup (Fin n))) 1 (Part4.q128 1 ⟨FreeGroup.of a, trivial⟩)) = _
          rw [DirectSum.toAddMonoid_of, Part4.q147 le_rfl]
        rw [← heval, hcomp]
      | _ :: _ :: _ => exact absurd (by simp : 2 ≤ (_ :: _ :: _).length) h2

lemma q162 {n m : ℕ} (hm : 1 ≤ m) {v : Part3.q64 n}
    (hv : v ∈ Part3.q83 n m) :
    ∃ g ∈ Part4.q112 (FreeGroup (Fin n)) m, Part4.q144 n m g = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, hw, hlen, rfl⟩
    exact q161 m w hw hlen
  | zero => exact ⟨1, Subgroup.one_mem _, q154 hm⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨g₁, hg₁, hm₁⟩ := ihx
    obtain ⟨g₂, hg₂, hm₂⟩ := ihy
    exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, by rw [q155 hm hg₁ hg₂, hm₁, hm₂]⟩
  | smul c x _ ihx =>
    obtain ⟨g, hg, hmg⟩ := ihx
    exact ⟨g ^ c, Subgroup.zpow_mem _ hg c, by rw [q158 hm hg c, hmg]⟩

/-- For `h ∈ γ_{m+1}(F_n)` (`m ≥ 1`) and `N : ℕ`, there is `z ∈ [F_n, (γ_m(F_n))^N] ∩ γ_{m+1}(F_n)`
whose degree-`(m+1)` Magnus image is `N • q144 n (m + 1) h`. -/
lemma q163 {n m : ℕ} (hm : 1 ≤ m) (N : ℕ) {h : FreeGroup (Fin n)}
    (hh : h ∈ Part4.q112 (FreeGroup (Fin n)) (m + 1)) :
    ∃ z ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))),
      subgroupPow (Part4.q112 (FreeGroup (Fin n)) m) N⁆ ⊓
        Part4.q112 (FreeGroup (Fin n)) (m + 1),
      Part4.q144 n (m + 1) z = (N : ℤ) • Part4.q144 n (m + 1) h := by
  let F := FreeGroup (Fin n)
  let T : Subgroup F := ⁅(⊤ : Subgroup F), subgroupPow (Part4.q112 F m) N⁆ ⊓ Part4.q112 F (m + 1)
  have hcl : h ∈ Subgroup.closure {g : F | ∃ g₁ ∈ Part4.q112 F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g} := by
    have := hh; rwa [Part4.q116 m hm] at this
  suffices ∀ y ∈ Subgroup.closure {g : F | ∃ g₁ ∈ Part4.q112 F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g},
      ∀ hy : y ∈ Part4.q112 F (m + 1),
      ∃ z ∈ T, Part4.q144 n (m + 1) z = (N : ℤ) • Part4.q144 n (m + 1) y by
    exact this h hcl hh
  intro y hy_cl
  induction hy_cl using Subgroup.closure_induction with
  | mem y hy =>
    intro hy'
    rcases hy with ⟨a, ha, b, _, rfl⟩
    have haN_pow : a ^ N ∈ subgroupPow (Part4.q112 F m) N :=
      Subgroup.subset_closure ⟨a, ha, rfl⟩
    have haN_gam : a ^ N ∈ Part4.q112 F m := Subgroup.pow_mem _ ha N
    refine ⟨⁅a ^ N, b⁆, ⟨?_, ?_⟩, ?_⟩
    · have hcomm : ⁅b, a ^ N⁆ ∈ ⁅(⊤ : Subgroup F), subgroupPow (Part4.q112 F m) N⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top b) haN_pow
      rw [← commutatorElement_inv b (a ^ N)]
      exact Subgroup.inv_mem _ hcomm
    · exact Part4.q120 m 1 (Subgroup.commutator_mem_commutator haN_gam trivial)
    · rw [q159 hm le_rfl haN_gam trivial,
        q159 hm le_rfl ha trivial,
        q157 hm ha N, smul_lie]
  | one =>
    intro _
    exact ⟨1, Subgroup.one_mem T, by simp [q154 (by omega : 1 ≤ m + 1)]⟩
  | mul a b ha hb iha ihb =>
    intro _
    have ha' : a ∈ Part4.q112 F (m + 1) := by rw [Part4.q116 m hm]; exact ha
    have hb' : b ∈ Part4.q112 F (m + 1) := by rw [Part4.q116 m hm]; exact hb
    obtain ⟨z₁, hz₁, hmz₁⟩ := iha ha'
    obtain ⟨z₂, hz₂, hmz₂⟩ := ihb hb'
    refine ⟨z₁ * z₂, Subgroup.mul_mem T hz₁ hz₂, ?_⟩
    rw [q155 (by omega) hz₁.2 hz₂.2, q155 (by omega) ha' hb',
      hmz₁, hmz₂, smul_add]
  | inv a ha iha =>
    intro _
    have ha' : a ∈ Part4.q112 F (m + 1) := by rw [Part4.q116 m hm]; exact ha
    obtain ⟨z, hz, hmz⟩ := iha ha'
    refine ⟨z⁻¹, Subgroup.inv_mem T hz, ?_⟩
    rw [q156 (by omega) hz.2, q156 (by omega) ha', hmz, smul_neg]

/-! ### Part 5B: Mod-`p` Lower Central Series & Magnus Ideal `J_r` -/

lemma q164 {G : Type*} [Group G] (p : ℕ) :
    Antitone (modPLowerCentralSeries (G := G) p) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have : (modPLowerCentralSeries (G := G) p r).Normal := modPLowerCentralSeries_normal p r
  refine sup_le ?_ (Subgroup.commutator_le_right ⊤ _)
  rw [subgroupPow, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.pow_mem _ hx p

lemma q165 {G : Type*} [Group G] (p : ℕ) :
    ∀ r : ℕ, Part4.q112 G (r + 1) ≤ modPLowerCentralSeries (G := G) p r
  | 0 => le_top
  | r + 1 => by
    rw [Part4.q116 (r + 1) (Nat.succ_pos _), Subgroup.commutator_comm]
    exact le_trans (Subgroup.commutator_mono le_rfl (q165 p r)) le_sup_right

lemma q166 {G : Type*} [Group G] (p : ℕ) :
    ∀ (r i : ℕ), 1 ≤ i → i ≤ r + 1 →
      subgroupPow (Part4.q112 G i) (p ^ (r + 1 - i)) ≤ modPLowerCentralSeries (G := G) p r := by
  intro r
  induction r with
  | zero =>
    intro i hi1 hir
    exact le_top
  | succ r ih =>
    intro i hi1 hir
    by_cases heq : i = r + 2
    · subst heq
      rw [Nat.sub_self, pow_zero]
      rw [subgroupPow, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [pow_one]
      exact q165 p (r + 1) hx
    · have hir' : i ≤ r + 1 := by omega
      have hexp : r + 2 - i = (r + 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      rw [subgroupPow, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [pow_mul]
      have hx1 : x ^ (p ^ (r + 1 - i)) ∈ modPLowerCentralSeries (G := G) p r :=
        ih i hi1 hir' (Subgroup.subset_closure ⟨x, hx, rfl⟩)
      exact (le_sup_left : subgroupPow (modPLowerCentralSeries (G := G) p r) p ≤
        modPLowerCentralSeries (G := G) p (r + 1))
        (Subgroup.subset_closure ⟨x ^ (p ^ (r + 1 - i)), hx1, rfl⟩)

/-- The mod-`p` Zassenhaus/Stallings ideal `J_r` in `TruncAlg n d`:
`a [] = 0` and for `1 ≤ |w| ≤ r + 1`, `p^(r + 1 - |w|) ∣ a w`. -/
def q167 {n d : ℕ} (p r : ℕ) (a : Part4.TruncAlg n d) : Prop :=
  a ⟨[], Nat.zero_le _⟩ = 0 ∧
  ∀ w : {w : List (Fin n) // w.length ≤ d}, 1 ≤ w.1.length → w.1.length ≤ r + 1 →
    ((p : ℤ) ^ (r + 1 - w.1.length)) ∣ a w

lemma q168 {n d p r : ℕ} {a : Part4.TruncAlg n d}
    (ha : q167 p r a) : Part4.TruncAlg.q92 1 a := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  have heq : w = ⟨[], Nat.zero_le _⟩ := Subtype.ext hnil
  rw [heq]; exact ha.1

lemma q169 {n d p r : ℕ} : q167 p r (0 : Part4.TruncAlg n d) :=
  ⟨rfl, fun _ _ _ => dvd_zero _⟩

lemma q170 {n d p r : ℕ} {a b : Part4.TruncAlg n d}
    (ha : q167 p r a) (hb : q167 p r b) : q167 p r (a + b) :=
  ⟨by simp [ha.1, hb.1], fun w h1 h2 => dvd_add (ha.2 w h1 h2) (hb.2 w h1 h2)⟩

lemma q171 {n d p r : ℕ} {a b : Part4.TruncAlg n d}
    (ha : q167 p r a) (hb : q167 p r b) : q167 p r (a - b) :=
  ⟨by simp [ha.1, hb.1], fun w h1 h2 => dvd_sub (ha.2 w h1 h2) (hb.2 w h1 h2)⟩

lemma q172 {n d p r : ℕ} {a : Part4.TruncAlg n d}
    (ha : q167 p r a) : q167 p r (-a) :=
  ⟨by simp [ha.1], fun w h1 h2 => dvd_neg.mpr (ha.2 w h1 h2)⟩

lemma q173 {n d p r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {a : Part4.TruncAlg n d}
    (ha : q167 p r₂ a) : q167 p r₁ a :=
  ⟨ha.1, fun w h1 h2 => dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (ha.2 w h1 (by omega))⟩

lemma q174 {n d p : ℕ} {a : Part4.TruncAlg n d}
    (ha : Part4.TruncAlg.q92 1 a) : q167 p 0 a :=
  ⟨ha ⟨[], Nat.zero_le _⟩ (by simp), fun w h1 h2 => by
    have : 0 + 1 - w.1.length = 0 := by omega
    rw [this, pow_zero]; exact one_dvd _⟩

lemma q175 {n d p r : ℕ} {a b : Part4.TruncAlg n d}
    (ha : Part4.TruncAlg.q92 1 a) (hb : q167 p r b) :
    q167 p (r + 1) (a * b) := by
  constructor
  · rw [Part4.TruncAlg.q89]
    apply Finset.sum_eq_zero; intro j _
    rw [ha ⟨[].take j.1, _⟩ (by simp), zero_mul]
  · intro w h1 h2
    rw [Part4.TruncAlg.q89]
    apply Finset.dvd_sum; intro j _
    by_cases hj0 : j.1 = 0
    · rw [ha ⟨w.1.take j.1, _⟩ (by simp [hj0]), zero_mul]; exact dvd_zero _
    · by_cases hjL : j.1 = w.1.length
      · rw [q168 hb ⟨w.1.drop j.1, _⟩ (by simp [hjL]), mul_zero]; exact dvd_zero _
      · have hlen2 : (w.1.drop j.1).length = w.1.length - j.1 := by simp
        have hdrop1 : 1 ≤ (w.1.drop j.1).length := by omega
        have hdrop2 : (w.1.drop j.1).length ≤ r + 1 := by omega
        have hdvd := hb.2 ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ hdrop1 hdrop2
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only at *; omega)) hdvd) _

lemma q176 {n d p r : ℕ} {a b : Part4.TruncAlg n d}
    (ha : q167 p r a) (hb : Part4.TruncAlg.q92 1 b) :
    q167 p (r + 1) (a * b) := by
  constructor
  · rw [Part4.TruncAlg.q89]
    apply Finset.sum_eq_zero; intro j _
    rw [q168 ha ⟨[].take j.1, _⟩ (by simp), zero_mul]
  · intro w h1 h2
    rw [Part4.TruncAlg.q89]
    apply Finset.dvd_sum; intro j _
    by_cases hj0 : j.1 = 0
    · rw [q168 ha ⟨w.1.take j.1, _⟩ (by simp [hj0]), zero_mul]; exact dvd_zero _
    · by_cases hjL : j.1 = w.1.length
      · rw [hb ⟨w.1.drop j.1, _⟩ (by simp [hjL]), mul_zero]; exact dvd_zero _
      · have hlen1 : (w.1.take j.1).length = j.1 := List.length_take_of_le (Nat.le_of_lt_succ j.2)
        have htake1 : 1 ≤ (w.1.take j.1).length := by omega
        have htake2 : (w.1.take j.1).length ≤ r + 1 := by omega
        have hdvd := ha.2 ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ htake1 htake2
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only at *; omega)) hdvd) _

lemma q177 {n d p r : ℕ} {a : Part4.TruncAlg n d}
    (ha : q167 p r a) (c : ℕ) (hc : p ∣ c) :
    q167 p (r + 1) (c • a) := by
  have hnsmul : ∀ (k : ℕ) (x : Part4.TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}),
      (k • x) w = (k : ℤ) * x w := by
    intro k x w
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, Part4.TruncAlg.add_apply, ih]; push_cast; ring
  constructor
  · rw [hnsmul, ha.1, mul_zero]
  · intro w h1 h2
    rw [hnsmul]
    by_cases hle : w.1.length ≤ r + 1
    · have hexp : r + 1 + 1 - w.1.length = (r + 1 - w.1.length) + 1 := by omega
      rw [hexp, pow_succ']
      exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hc) (ha.2 w h1 hle)
    · have hexp : r + 1 + 1 - w.1.length = 0 := by omega
      rw [hexp, pow_zero]; exact one_dvd _

lemma q178 {n d p r : ℕ} {a : Part4.TruncAlg n d}
    (ha : q167 p r a) : ∀ j : ℕ, 1 ≤ j → q167 p r (a ^ j)
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using ha
  | j + 2, _ => by
    rw [pow_succ]
    exact q173 (Nat.le_succ r)
      (q176 (q178 ha (j + 1) (by omega)) (q168 ha))

lemma q179 {n d p r : ℕ} (hp : Nat.Prime p)
    {u : (Part4.TruncAlg n d)ˣ} (hu : q167 p r ((u : Part4.TruncAlg n d) - 1)) :
    q167 p (r + 1) (((u ^ p : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) := by
  set a : Part4.TruncAlg n d := (u : Part4.TruncAlg n d) - 1
  have hu_eq : (u : Part4.TruncAlg n d) = a + 1 := by simp [a]
  have hpow : ((u ^ p : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1 =
      ∑ j ∈ Finset.Icc 1 p, (Nat.choose p j) • a ^ j := by
    rw [Units.val_pow_eq_pow_val, hu_eq, (Commute.one_right a).add_pow p]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
    rw [show Finset.Ico 1 (p + 1) = Finset.Icc 1 p from rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]
    exact (Nat.cast_commute (p.choose j) (a ^ j)).symm
  rw [hpow]
  have hsum_mem : ∀ (s : Finset ℕ), (∀ j ∈ s, q167 p (r + 1) ((Nat.choose p j) • a ^ j)) →
      q167 p (r + 1) (∑ j ∈ s, (Nat.choose p j) • a ^ j) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using q169
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact q170 (hs j (Finset.mem_insert_self j s))
        (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  apply hsum_mem
  intro j hj
  rw [Finset.mem_Icc] at hj
  by_cases hjp : j = p
  · rw [hjp, Nat.choose_self, one_smul]
    have hp2 : 2 ≤ p := hp.two_le
    have hpow_split : a ^ p = a ^ (p - 1) * a := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow_split]
    have hI : Part4.TruncAlg.q92 1 (a ^ (p - 1)) :=
      Part4.TruncAlg.q94 (by omega : 1 ≤ (p - 1) * 1)
        (Part4.TruncAlg.q99 (q168 hu) (p - 1))
    exact q175 hI hu
  · have hjlt : j < p := lt_of_le_of_ne hj.2 hjp
    exact q177 (q178 hu j hj.1) _
      (hp.dvd_choose_self (by omega) hjlt)

lemma q180 {n d p r : ℕ} {u : (Part4.TruncAlg n d)ˣ}
    (hu : q167 p r ((u : Part4.TruncAlg n d) - 1)) :
    q167 p r (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) := by
  have haug : Part4.TruncAlg.q92 1 (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) :=
    Part4.TruncAlg.q107 u (q168 hu)
  have hid : ((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1 =
      -((u : Part4.TruncAlg n d) - 1) -
      ((u : Part4.TruncAlg n d) - 1) * (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Units.mul_inv]; abel
  rw [hid]
  exact q171 (q172 hu)
    (q173 (Nat.le_succ r) (q176 hu haug))

lemma q181 {n d p r : ℕ} {u v : (Part4.TruncAlg n d)ˣ}
    (hu : Part4.TruncAlg.q92 1 ((u : Part4.TruncAlg n d) - 1))
    (hv : q167 p r ((v : Part4.TruncAlg n d) - 1)) :
    q167 p (r + 1) (((⁅u, v⁆ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) := by
  have hbr : q167 p (r + 1) (((u : Part4.TruncAlg n d) - 1) * ((v : Part4.TruncAlg n d) - 1) -
      ((v : Part4.TruncAlg n d) - 1) * ((u : Part4.TruncAlg n d) - 1)) :=
    q171 (q175 hu hv) (q176 hv hu)
  have huinv := Part4.TruncAlg.q107 u hu
  have hvinv := Part4.TruncAlg.q107 v (q168 hv)
  have huvinv : Part4.TruncAlg.q92 1 (((u⁻¹ * v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) :=
    (Part4.TruncAlg.q109 (m := 1) le_rfl huinv hvinv).1
  have hcomm_id : ((⁅u, v⁆ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1 =
      (((u : Part4.TruncAlg n d) - 1) * ((v : Part4.TruncAlg n d) - 1) -
       ((v : Part4.TruncAlg n d) - 1) * ((u : Part4.TruncAlg n d) - 1)) +
      (((u : Part4.TruncAlg n d) - 1) * ((v : Part4.TruncAlg n d) - 1) -
       ((v : Part4.TruncAlg n d) - 1) * ((u : Part4.TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1) := by
    rw [commutatorElement_def]
    simp only [Units.val_mul]
    have hvu : (v : Part4.TruncAlg n d) * (u : Part4.TruncAlg n d) *
        (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) *
         ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d)) = 1 := by
      calc (v : Part4.TruncAlg n d) * (u : Part4.TruncAlg n d) *
              (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) *
               ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d))
          = (v : Part4.TruncAlg n d) *
              ((u : Part4.TruncAlg n d) * ((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d)) *
              ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) := by noncomm_ring
        _ = (v : Part4.TruncAlg n d) * 1 * ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) := by
              rw [Units.mul_inv]
        _ = 1 := by rw [mul_one, Units.mul_inv]
    have hbr_eq : ((u : Part4.TruncAlg n d) - 1) * ((v : Part4.TruncAlg n d) - 1) -
        ((v : Part4.TruncAlg n d) - 1) * ((u : Part4.TruncAlg n d) - 1) =
        (u : Part4.TruncAlg n d) * (v : Part4.TruncAlg n d) -
        (v : Part4.TruncAlg n d) * (u : Part4.TruncAlg n d) := by noncomm_ring
    calc (u : Part4.TruncAlg n d) * (v : Part4.TruncAlg n d) *
            ((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) *
            ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) - 1
        = ((u : Part4.TruncAlg n d) * (v : Part4.TruncAlg n d) -
            (v : Part4.TruncAlg n d) * (u : Part4.TruncAlg n d)) *
            (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) *
             ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d)) := by
          rw [sub_mul, hvu]; noncomm_ring
      _ = (((u : Part4.TruncAlg n d) - 1) * ((v : Part4.TruncAlg n d) - 1) -
            ((v : Part4.TruncAlg n d) - 1) * ((u : Part4.TruncAlg n d) - 1)) *
            (((u⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d) *
             ((v⁻¹ : (Part4.TruncAlg n d)ˣ) : Part4.TruncAlg n d)) := by rw [hbr_eq]
      _ = _ := by noncomm_ring
  rw [hcomm_id]
  exact q170 hbr (q173 (Nat.le_succ (r + 1)) (q176 hbr huvinv))

/-- Preimage of `1 + J_r` under the truncated Magnus homomorphism. -/
def q182 (n d p r : ℕ) : Subgroup (FreeGroup (Fin n)) where
  carrier := {g | q167 p r ((Part4.TruncAlg.q104 n d g : Part4.TruncAlg n d) - 1)}
  one_mem' := by simpa using (q169 (n := n) (d := d) (p := p) (r := r))
  mul_mem' := fun {a b} ha hb => by
    change q167 p r ((Part4.TruncAlg.q104 n d (a * b) : Part4.TruncAlg n d) - 1)
    have h : (Part4.TruncAlg.q104 n d (a * b) : Part4.TruncAlg n d) - 1 =
        ((Part4.TruncAlg.q104 n d a : Part4.TruncAlg n d) - 1) +
        ((Part4.TruncAlg.q104 n d b : Part4.TruncAlg n d) - 1) +
        ((Part4.TruncAlg.q104 n d a : Part4.TruncAlg n d) - 1) *
        ((Part4.TruncAlg.q104 n d b : Part4.TruncAlg n d) - 1) := by
      rw [map_mul, Units.val_mul]; noncomm_ring
    rw [h]
    exact q170 (q170 ha hb)
      (q173 (Nat.le_succ r) (q176 ha (q168 hb)))
  inv_mem' := fun {a} ha => by
    change q167 p r ((Part4.TruncAlg.q104 n d a⁻¹ : Part4.TruncAlg n d) - 1)
    rw [map_inv]
    exact q180 ha

lemma q183 {n d p : ℕ} (hp : Nat.Prime p) :
    ∀ r : ℕ, modPLowerCentralSeries (G := FreeGroup (Fin n)) p r ≤ q182 n d p r
  | 0 => fun g _ => q174 (Part4.TruncAlg.q108 n d g)
  | r + 1 => by
    refine sup_le ?_ ?_
    · rw [subgroupPow, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      change q167 p (r + 1) ((Part4.TruncAlg.q104 n d (x ^ p) : Part4.TruncAlg n d) - 1)
      rw [map_pow]
      exact q179 hp (q183 hp r hx)
    · rw [Subgroup.commutator_le]
      intro a _ b hb
      change q167 p (r + 1) ((Part4.TruncAlg.q104 n d ⁅a, b⁆ : Part4.TruncAlg n d) - 1)
      rw [map_commutatorElement]
      exact q181 (Part4.TruncAlg.q108 n d a)
        (q183 hp r hb)

/-- Divisibility of `q144 n m g` when `g ∈ q182 n d p r` and `1 ≤ m ≤ r + 1 ≤ d`. -/
lemma q184 {n d p r m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ r + 1)
    (hrd : r + 1 ≤ d) {g : FreeGroup (Fin n)} (hg : g ∈ q182 n d p r) :
    ∀ x : FreeMonoid (Fin n), ((p : ℤ) ^ (r + 1 - m)) ∣ (Part4.q144 n m g).coeff x := by
  intro x
  rw [← FreeMonoid.toList.symm_apply_apply x, Part4.q145 hm1]
  split_ifs with hlen
  · have hres := Part4.TruncAlg.q106 (n := n) (d₁ := m) (d₂ := d) (by omega) g
      ⟨FreeMonoid.toList x, le_of_eq hlen⟩
    have hsub : ((Part4.TruncAlg.q104 n m g : Part4.TruncAlg n m) - 1)
          ⟨FreeMonoid.toList x, le_of_eq hlen⟩ =
        ((Part4.TruncAlg.q104 n d g : Part4.TruncAlg n d) - 1)
          ⟨FreeMonoid.toList x, by omega⟩ := by
      simp only [Part4.TruncAlg.sub_apply, Part4.TruncAlg.q88, hres]
    rw [hsub]
    have hdvd := hg.2 ⟨FreeMonoid.toList x, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    simpa [hlen] using hdvd
  · exact dvd_zero _

lemma q185 {n d p r : ℕ} (hp : Nat.Prime p) (hrd : r + 1 ≤ d) :
    q182 n d p r ≤ modPLowerCentralSeries (G := FreeGroup (Fin n)) p r := by
  let F := FreeGroup (Fin n)
  -- Downward induction on `t = (r + 2) - m` for `1 ≤ m ≤ r + 2`
  have hdown : ∀ (t m : ℕ), 1 ≤ m → m + t = r + 2 →
      ∀ g ∈ q182 n d p r ⊓ Part4.q112 F m,
        g ∈ modPLowerCentralSeries (G := F) p r := by
    intro t
    induction t with
    | zero =>
      intro m _ hm g hg
      have hm_eq : m = r + 2 := by omega
      subst hm_eq
      exact q165 p r (Part4.q117 F (by omega : r + 1 ≤ r + 2) hg.2)
    | succ t ih =>
      intro m hm1 hmt g hg
      have hmr : m ≤ r + 1 := by omega
      have hmemL : Part4.q144 n m g ∈ Part3.q83 n m :=
        q160 hm1 hg.2
      have hdvd := q184 hm1 hmr hrd hg.1
      obtain ⟨v, hvL, hv_eq⟩ := Part3.q84 hmemL hdvd
      obtain ⟨h, hh, hmh⟩ := q162 hm1 hvL
      let N : ℕ := p ^ (r + 1 - m)
      let z : F := h ^ N
      have hz_modP : z ∈ modPLowerCentralSeries (G := F) p r :=
        q166 p r m hm1 hmr (Subgroup.subset_closure ⟨h, hh, rfl⟩)
      have hz_mag : z ∈ q182 n d p r :=
        q183 hp r hz_modP
      have hz_gam : z ∈ Part4.q112 F m := Subgroup.pow_mem _ hh N
      have hg'_mag : z⁻¹ * g ∈ q182 n d p r :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_mag) hg.1
      have hg'_gam : z⁻¹ * g ∈ Part4.q112 F m :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_gam) hg.2
      have hg'_zero : Part4.q144 n m (z⁻¹ * g) = 0 := by
        rw [q155 hm1 (Subgroup.inv_mem _ hz_gam) hg.2,
          q156 hm1 hz_gam, q157 hm1 hh N, hmh, hv_eq]
        simp [N]
      have hg'_next : z⁻¹ * g ∈ Part4.q112 F (m + 1) :=
        (q153 hm1 hg'_gam).mp hg'_zero
      have hg'_modP : z⁻¹ * g ∈ modPLowerCentralSeries (G := F) p r :=
        ih (m + 1) (by omega) (by omega) (z⁻¹ * g) ⟨hg'_mag, hg'_next⟩
      have hmul := Subgroup.mul_mem (modPLowerCentralSeries (G := F) p r) hz_modP hg'_modP
      rw [mul_inv_cancel_left] at hmul
      exact hmul
  intro g hg
  exact hdown (r + 1) 1 le_rfl (by omega) g ⟨hg, trivial⟩

theorem q186 {n d p r : ℕ} (hp : Nat.Prime p) (hrd : r + 1 ≤ d) :
    modPLowerCentralSeries (G := FreeGroup (Fin n)) p r = q182 n d p r :=
  le_antisymm (q183 hp r)
    (q185 hp hrd)

/-- Exact identification of `[F_n, γ_k^p(F_n)] = γ_{k+1}^p(F_n) ∩ [F_n, F_n]`. -/
theorem q187 {n p k : ℕ} (hp : Nat.Prime p) :
    ⁅(⊤ : Subgroup (FreeGroup (Fin n))), modPLowerCentralSeries (G := FreeGroup (Fin n)) p k⁆ =
      modPLowerCentralSeries (G := FreeGroup (Fin n)) p (k + 1) ⊓
        Part4.q112 (FreeGroup (Fin n)) 2 := by
  let F := FreeGroup (Fin n)
  let d := k + 2
  apply le_antisymm
  · refine le_inf le_sup_right ?_
    rw [Part4.q115]
    exact Subgroup.commutator_mono le_rfl le_top
  · -- Downward induction on `t = (k + 2) - m` for `2 ≤ m ≤ k + 2`
    have hdown : ∀ (t m : ℕ), 2 ≤ m → m + t = k + 2 →
        ∀ g ∈ modPLowerCentralSeries (G := F) p (k + 1) ⊓ Part4.q112 F m,
          g ∈ ⁅(⊤ : Subgroup F), modPLowerCentralSeries (G := F) p k⁆ := by
      intro t
      induction t with
      | zero =>
        intro m _ hm g hg
        have hm_eq : m = k + 2 := by omega
        subst hm_eq
        have hle : Part4.q112 F (k + 2) ≤ ⁅(⊤ : Subgroup F), modPLowerCentralSeries (G := F) p k⁆ := by
          rw [Part4.q116 (k + 1) (by omega), Subgroup.commutator_comm]
          exact Subgroup.commutator_mono le_rfl (q165 p k)
        exact hle hg.2
      | succ t ih =>
        intro m hm2 hmt g hg
        have hm1 : 1 ≤ m := by omega
        have hmk : m ≤ (k + 1) + 1 := by omega
        have hg_mag : g ∈ q182 n d p (k + 1) :=
          q183 hp (k + 1) hg.1
        have hmemL : Part4.q144 n m g ∈ Part3.q83 n m :=
          q160 hm1 hg.2
        have hdvd := q184 (d := d) (r := k + 1) hm1 hmk le_rfl hg_mag
        obtain ⟨v, hvL, hv_eq⟩ := Part3.q84 hmemL hdvd
        obtain ⟨h, hh, hmh⟩ := q162 hm1 hvL
        let m' : ℕ := m - 1
        have hm'1 : 1 ≤ m' := by omega
        have hm'_eq : m' + 1 = m := by omega
        let N : ℕ := p ^ ((k + 1) + 1 - m)
        obtain ⟨z, hz, hmz⟩ := q163 hm'1 N (hm'_eq.symm ▸ hh)
        have hpow_le : subgroupPow (Part4.q112 F m') N ≤ modPLowerCentralSeries (G := F) p k := by
          have hexp : (k + 1) + 1 - m = k + 1 - m' := by omega
          simpa only [N, hexp] using q166 p k m' hm'1 (by omega)
        have hz_comm : z ∈ ⁅(⊤ : Subgroup F), modPLowerCentralSeries (G := F) p k⁆ :=
          Subgroup.commutator_mono le_rfl hpow_le hz.1
        have hz_K : z ∈ modPLowerCentralSeries (G := F) p (k + 1) :=
          (le_sup_right : ⁅(⊤ : Subgroup F), modPLowerCentralSeries (G := F) p k⁆ ≤
            modPLowerCentralSeries (G := F) p (k + 1)) hz_comm
        have hz_gam : z ∈ Part4.q112 F m := hm'_eq ▸ hz.2
        have hmz' : Part4.q144 n m z = Part4.q144 n m g := by
          have h1 : Part4.q144 n m z = (N : ℤ) • Part4.q144 n m h := by
            rw [hm'_eq] at hmz; exact hmz
          rw [h1, hmh, hv_eq]
          simp [N]
        have hg'_K : z⁻¹ * g ∈ modPLowerCentralSeries (G := F) p (k + 1) :=
          Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_K) hg.1
        have hg'_gam : z⁻¹ * g ∈ Part4.q112 F m :=
          Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_gam) hg.2
        have hg'_zero : Part4.q144 n m (z⁻¹ * g) = 0 := by
          rw [q155 hm1 (Subgroup.inv_mem _ hz_gam) hg.2,
            q156 hm1 hz_gam, hmz', neg_add_cancel]
        have hg'_next : z⁻¹ * g ∈ Part4.q112 F (m + 1) :=
          (q153 hm1 hg'_gam).mp hg'_zero
        have hg'_comm := ih (m + 1) (by omega) (by omega) (z⁻¹ * g) ⟨hg'_K, hg'_next⟩
        have hmul := Subgroup.mul_mem _ hz_comm hg'_comm
        rw [mul_inv_cancel_left] at hmul
        exact hmul
    intro g hg
    exact hdown k 2 le_rfl (by omega) g hg

/-! ### Part 5C: Lyndon Basis Coordinates and `ZMod p`-Finrank Computation -/

abbrev q188 (n m : ℕ) : Type :=
  {w : {w : List (Fin n) // w.length = m} // Part3.q20 w.1}

private noncomputable instance lyndonTypeFintype (n m : ℕ) : Fintype (q188 n m) := by
  classical
  letI : Fintype {w : List (Fin n) // w.length = m} :=
    Fintype.ofEquiv (Fin m → Fin n) (Part4.q143 n m)
  exact inferInstance

lemma q189 (n m : ℕ) (hm : 0 < m) :
    Fintype.card (q188 n m) = wittRank n m := by
  have h := Part2.q47 n m hm
  exact (Fintype.card_congr (Equiv.refl _)).trans h

/-- The `ℤ`-basis of `Part3.q83 n m` indexed by `q188 n m`. -/
noncomputable def q190 (n m : ℕ) :
    Module.Basis (q188 n m) ℤ (Part3.q83 n m) := by
  let f : q188 n m → Part3.q64 n := fun u => Part3.q70 u.1.1 u.2
  have hli_all := Part3.q81 n
  let emb : q188 n m → {w : List (Fin n) // Part3.q20 w} := fun u => ⟨u.1.1, u.2⟩
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h => by
    have hval : u₁.1.1 = u₂.1.1 := congr_arg (fun x : {w : List (Fin n) // Part3.q20 w} => x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hli : LinearIndependent ℤ f := hli_all.comp emb hemb_inj
  have hspan : Part3.q83 n m = Submodule.span ℤ (Set.range f) := by
    unfold Part3.q83
    congr 1; ext z
    exact ⟨fun ⟨w, hw, hlen, h⟩ => ⟨⟨⟨w, hlen⟩, hw⟩, h.symm⟩,
           fun ⟨⟨⟨w, hlen⟩, hw⟩, h⟩ => ⟨w, hw, hlen, h.symm⟩⟩
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm)

lemma q191 (n m : ℕ) (u : q188 n m) :
    (q190 n m u : Part3.q64 n) = Part3.q70 u.1.1 u.2 := by
  simp [q190, Module.Basis.span_apply]

lemma q192 (n m : ℕ) (c : ℤ) (x : Part3.q83 n m) (u : q188 n m) :
    (q190 n m).repr (c • x) u = c * (q190 n m).repr x u := by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Exact `ZMod p`-finrank of the filtration pieces `V_m` of `γ_k^p(F_n) / γ_{k+1}^p(F_n)`. -/
theorem q193 (p n k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) :
    let F := FreeGroup (Fin n)
    let R := modPLowerCentralSeries (G := F) p k
    let K := modPLowerCentralSeries (G := F) p (k + 1)
    let H := R ⊓ commutator F
    let L := ⁅(⊤ : Subgroup F), R⁆
    letI : AddCommGroup (Part1.AbQuot (H ⧸ L.subgroupOf H)) :=
      Part1.q14 (Part1.q13 R L H le_rfl inf_le_left)
    letI : AddCommGroup (Part1.AbQuot (R ⧸ K.subgroupOf R)) :=
      Part1.q14 (Part1.q13 R K R le_sup_right le_rfl)
    Nonempty (Part1.AbQuot (H ⧸ L.subgroupOf H) ≃+
        (Fin (∑ m ∈ Finset.Icc 2 (k + 1), wittRank n m) → ZMod p)) ∧
    Nonempty (Part1.AbQuot (R ⧸ K.subgroupOf R) ≃+
        (Fin (∑ m ∈ Finset.Icc 1 (k + 1), wittRank n m) → ZMod p)) := by
  intro F R K H L
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : R.Normal := modPLowerCentralSeries_normal p k
  have : K.Normal := modPLowerCentralSeries_normal p (k + 1)
  have : L.Normal := inferInstance
  let V := Part1.AbQuot (R ⧸ K.subgroupOf R)
  letI : AddCommGroup V :=
    Part1.q14 (Part1.q13 R K R le_sup_right le_rfl)
  letI : AddCommGroup (Part1.AbQuot (H ⧸ L.subgroupOf H)) :=
    Part1.q14 (Part1.q13 R L H le_rfl inf_le_left)
  have hpow_V : ∀ v : V, p • v = 0 := by
    intro ⟨q⟩
    induction q using QuotientGroup.induction_on with | H r =>
    apply congr_arg Part1.AbQuot.mk
    change ((QuotientGroup.mk' (K.subgroupOf R)) r) ^ p = 1
    rw [← map_pow (QuotientGroup.mk' (K.subgroupOf R))]
    change (QuotientGroup.mk (r ^ p) : R ⧸ K.subgroupOf R) = 1
    rw [QuotientGroup.eq_one_iff]
    exact (le_sup_left : subgroupPow R p ≤ K) (Subgroup.subset_closure ⟨r.1, r.2, rfl⟩)
  have : Module (ZMod p) V := AddCommGroup.zmodModule hpow_V
  let mkV : R → V := fun r => ⟨QuotientGroup.mk r⟩
  have hmkV_mul : ∀ r₁ r₂ : R, mkV (r₁ * r₂) = mkV r₁ + mkV r₂ := fun _ _ => rfl
  have hmkV_one : mkV 1 = 0 := rfl
  have hmkV_inv : ∀ r : R, mkV r⁻¹ = -mkV r := fun _ => rfl
  have hmkV_eq_iff : ∀ r₁ r₂ : R, mkV r₁ = mkV r₂ ↔ r₁.1⁻¹ * r₂.1 ∈ K := by
    intro r₁ r₂
    constructor
    · intro h
      exact (@QuotientGroup.eq R _ (K.subgroupOf R) r₁ r₂).mp (Part1.AbQuot.mk.inj h)
    · intro h
      exact congr_arg Part1.AbQuot.mk ((@QuotientGroup.eq R _ (K.subgroupOf R) r₁ r₂).mpr h)
  -- Filtration submodules `filtSub m : Submodule (ZMod p) V`
  let filtSub (m : ℕ) : Submodule (ZMod p) V :=
    { carrier := {v : V | ∃ r : R, r.1 ∈ Part4.q112 F m ∧ mkV r = v}
      zero_mem' := ⟨1, Subgroup.one_mem _, hmkV_one⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ * r₂, Subgroup.mul_mem _ hr₁ hr₂, hmkV_mul r₁ r₂⟩
      smul_mem' := by
        rintro c _ ⟨r, hr, rfl⟩
        refine ⟨r ^ c.val, Subgroup.pow_mem _ hr c.val, ?_⟩
        have hsmul : c • mkV r = c.val • mkV r := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [hsmul]
        exact congr_arg Part1.AbQuot.mk (map_pow (QuotientGroup.mk' (K.subgroupOf R)) r c.val) }
  have hfilt_anti : ∀ (m : ℕ) {v : V}, v ∈ filtSub (m + 1) → v ∈ filtSub m := by
    intro m v hv
    rcases hv with ⟨r, hr, rfl⟩
    exact ⟨r, Part4.q117 F (Nat.le_succ m) hr, rfl⟩
  have hfilt_top : filtSub 1 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rcases v with ⟨q⟩
    induction q using QuotientGroup.induction_on with | H r =>
    exact ⟨r, trivial, rfl⟩
  have hfilt_bot : filtSub (k + 2) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨r, hr, rfl⟩
    rw [Submodule.mem_bot, ← hmkV_one, hmkV_eq_iff]
    simpa [Subgroup.inv_mem_iff] using q165 p (k + 1) hr
  -- Degree-m coordinate map `filtSub m →ₗ[ZMod p] (q188 n m → ZMod p)` for `1 ≤ m ≤ k + 1`
  let d := k + 2
  have hfilt_quot : ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 →
      ∃ φ : ↥(filtSub m) →ₗ[ZMod p] (q188 n m → ZMod p),
        Function.Surjective φ ∧
        LinearMap.ker φ = (filtSub (m + 1)).comap (filtSub m).subtype := by
    intro m hm1 hmk
    let E : ℤ := (p : ℤ) ^ (k + 1 - m)
    have hE_ne : E ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    -- Raw map on elements `g ∈ R ⊓ q112 F m`
    let rawCoord (g : F) (hgR : g ∈ R) (hgG : g ∈ Part4.q112 F m) (u : q188 n m) : ZMod p :=
      let v : Part3.q83 n m := ⟨Part4.q144 n m g, q160 hm1 hgG⟩
      (((q190 n m).repr v u) / E : ℤ)
    -- Divisibility of basis coordinates for `g ∈ R ⊓ q112 F m`
    have hcoord_dvd : ∀ (g : F) (hgR : g ∈ R) (hgG : g ∈ Part4.q112 F m) (u : q188 n m),
        E ∣ (q190 n m).repr ⟨Part4.q144 n m g, q160 hm1 hgG⟩ u := by
      intro g hgR hgG u
      have hg_mag : g ∈ q182 n d p k := q183 hp k hgR
      have hdvd := q184 (d := d) (r := k) hm1 hmk (by omega) hg_mag
      obtain ⟨w, hwL, hw_eq⟩ := Part3.q84 (q160 hm1 hgG) hdvd
      have hsub : (⟨Part4.q144 n m g, q160 hm1 hgG⟩ : Part3.q83 n m) =
          E • ⟨w, hwL⟩ := Subtype.ext hw_eq
      rw [hsub, q192]
      exact dvd_mul_right E _
    -- Vanishing on `K ⊓ q112 F m`
    have hcoord_zero_K : ∀ (g : F) (hgK : g ∈ K) (hgG : g ∈ Part4.q112 F m) (u : q188 n m),
        rawCoord g (q164 p (Nat.le_succ k) hgK) hgG u = 0 := by
      intro g hgK hgG u
      have hg_mag : g ∈ q182 n d p (k + 1) :=
        q183 hp (k + 1) hgK
      have hdvd := q184 (d := d) (r := k + 1) hm1 (by omega) le_rfl hg_mag
      obtain ⟨w, hwL, hw_eq⟩ := Part3.q84 (q160 hm1 hgG) hdvd
      have hexp : (k + 1) + 1 - m = (k + 1 - m) + 1 := by omega
      have hsub : (⟨Part4.q144 n m g, q160 hm1 hgG⟩ : Part3.q83 n m) =
          (E * (p : ℤ)) • ⟨w, hwL⟩ := Subtype.ext (by
            change Part4.q144 n m g = (E * (p : ℤ)) • w
            rw [hw_eq, hexp, pow_succ])
      simp only [rawCoord, hsub, q192]
      rw [mul_assoc, Int.mul_ediv_cancel_left _ hE_ne]
      push_cast
      simp
    -- Additivity of rawCoord
    have hcoord_add : ∀ (g₁ g₂ : F) (hR₁ : g₁ ∈ R) (hG₁ : g₁ ∈ Part4.q112 F m)
        (hR₂ : g₂ ∈ R) (hG₂ : g₂ ∈ Part4.q112 F m) (u : q188 n m),
        rawCoord (g₁ * g₂) (Subgroup.mul_mem R hR₁ hR₂) (Subgroup.mul_mem _ hG₁ hG₂) u =
          rawCoord g₁ hR₁ hG₁ u + rawCoord g₂ hR₂ hG₂ u := by
      intro g₁ g₂ hR₁ hG₁ hR₂ hG₂ u
      have hsum : (⟨Part4.q144 n m (g₁ * g₂),
            q160 hm1 (Subgroup.mul_mem _ hG₁ hG₂)⟩ : Part3.q83 n m) =
          ⟨Part4.q144 n m g₁, q160 hm1 hG₁⟩ +
          ⟨Part4.q144 n m g₂, q160 hm1 hG₂⟩ :=
        Subtype.ext (q155 hm1 hG₁ hG₂)
      simp only [rawCoord, hsum, map_add, Finsupp.add_apply]
      rw [Int.add_ediv_of_dvd_left (hcoord_dvd g₁ hR₁ hG₁ u)]
      push_cast; rfl
    -- Well-definedness on `filtSub m`!
    have hcoord_wd : ∀ (r₁ r₂ : R) (hG₁ : r₁.1 ∈ Part4.q112 F m) (hG₂ : r₂.1 ∈ Part4.q112 F m),
        mkV r₁ = mkV r₂ →
        (fun u => rawCoord r₁.1 r₁.2 hG₁ u) = (fun u => rawCoord r₂.1 r₂.2 hG₂ u) := by
      intro r₁ r₂ hG₁ hG₂ heq
      have hK : r₁.1⁻¹ * r₂.1 ∈ K := (hmkV_eq_iff r₁ r₂).mp heq
      have hG_diff : r₁.1⁻¹ * r₂.1 ∈ Part4.q112 F m :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hG₁) hG₂
      funext u
      have hmul := hcoord_add r₁.1 (r₁.1⁻¹ * r₂.1) r₁.2 hG₁
        (q164 p (Nat.le_succ k) hK) hG_diff u
      have hcancel : r₁.1 * (r₁.1⁻¹ * r₂.1) = r₂.1 := mul_inv_cancel_left r₁.1 r₂.1
      rw [hcoord_zero_K _ hK hG_diff u, add_zero] at hmul
      simpa only [hcancel] using hmul.symm
    -- Define `φ_fun : filtSub m → (q188 n m → ZMod p)` by choosing a representative
    let φ_fun : filtSub m → (q188 n m → ZMod p) := fun x =>
      let r := Classical.choose x.2
      let hr := Classical.choose_spec x.2
      fun u => rawCoord r.1 r.2 hr.1 u
    have hφ_mk : ∀ (r : R) (hr : r.1 ∈ Part4.q112 F m),
        φ_fun ⟨mkV r, ⟨r, hr, rfl⟩⟩ = fun u => rawCoord r.1 r.2 hr u := by
      intro r hr
      have hex : mkV r ∈ filtSub m := ⟨r, hr, rfl⟩
      exact hcoord_wd (Classical.choose hex) r (Classical.choose_spec hex).1 hr (Classical.choose_spec hex).2
    have hφ_add : ∀ x y : filtSub m, φ_fun (x + y) = φ_fun x + φ_fun y := by
      rintro ⟨v₁, r₁, hr₁, rfl⟩ ⟨v₂, r₂, hr₂, rfl⟩
      have hsum_eq : (⟨mkV r₁, ⟨r₁, hr₁, rfl⟩⟩ : filtSub m) + ⟨mkV r₂, ⟨r₂, hr₂, rfl⟩⟩ =
          ⟨mkV (r₁ * r₂), ⟨r₁ * r₂, Subgroup.mul_mem _ hr₁ hr₂, rfl⟩⟩ := Subtype.ext rfl
      rw [hsum_eq, hφ_mk (r₁ * r₂) (Subgroup.mul_mem _ hr₁ hr₂), hφ_mk r₁ hr₁, hφ_mk r₂ hr₂]
      funext u
      exact hcoord_add r₁.1 r₂.1 r₁.2 hr₁ r₂.2 hr₂ u
    let φ_add : filtSub m →+ (q188 n m → ZMod p) :=
      { toFun := φ_fun
        map_zero' := by
          have hz : (0 : filtSub m) = ⟨mkV 1, ⟨1, Subgroup.one_mem _, rfl⟩⟩ := Subtype.ext rfl
          rw [hz, hφ_mk 1 (Subgroup.one_mem _)]
          funext u
          exact hcoord_zero_K 1 (Subgroup.one_mem K) (Subgroup.one_mem _) u
        map_add' := hφ_add }
    let φ : filtSub m →ₗ[ZMod p] (q188 n m → ZMod p) :=
      Part1.q15 ZMod.intCast_surjective φ_add
    refine ⟨φ, ?_, ?_⟩
    · -- Surjectivity
      intro f
      let v : Part3.q83 n m := ∑ u : q188 n m, ((f u).val : ℤ) • q190 n m u
      obtain ⟨h, hh, hmh⟩ := q162 hm1 v.2
      let N : ℕ := p ^ (k + 1 - m)
      have hN_R : h ^ N ∈ R :=
        q166 p k m hm1 hmk (Subgroup.subset_closure ⟨h, hh, rfl⟩)
      have hN_G : h ^ N ∈ Part4.q112 F m := Subgroup.pow_mem _ hh N
      refine ⟨⟨mkV ⟨h ^ N, hN_R⟩, ⟨⟨h ^ N, hN_R⟩, hN_G, rfl⟩⟩, ?_⟩
      change φ_fun ⟨mkV ⟨h ^ N, hN_R⟩, ⟨⟨h ^ N, hN_R⟩, hN_G, rfl⟩⟩ = f
      rw [hφ_mk ⟨h ^ N, hN_R⟩ hN_G]
      funext u
      have hgr : (⟨Part4.q144 n m (h ^ N), q160 hm1 hN_G⟩ : Part3.q83 n m) =
          E • v := Subtype.ext (by
            change Part4.q144 n m (h ^ N) = E • (v : Part3.q64 n)
            rw [q157 hm1 hh N, hmh]; simp [E, N])
      simp only [rawCoord, hgr, q192, Int.mul_ediv_cancel_left _ hE_ne]
      have hrepr : (q190 n m).repr v u = ((f u).val : ℤ) := by
        simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hrepr]
      simp
    · -- Kernel = `(filtSub (m + 1)).comap (filtSub m).subtype`
      ext ⟨v, r, hr, rfl⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro hker
        change φ_fun ⟨mkV r, ⟨r, hr, rfl⟩⟩ = 0 at hker
        rw [hφ_mk r hr] at hker
        -- Every basis coordinate of `q144 n m r` is divisible by `E * p = p^(k + 2 - m)`!
        let v_elem : Part3.q83 n m := ⟨Part4.q144 n m r.1, q160 hm1 hr⟩
        have hdvd_p : ∀ u : q188 n m, (E * (p : ℤ)) ∣ (q190 n m).repr v_elem u := by
          intro u
          have h0 : (((q190 n m).repr v_elem u / E : ℤ) : ZMod p) = 0 := congr_fun hker u
          have hp_dvd : (p : ℤ) ∣ ((q190 n m).repr v_elem u) / E :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
          have hE_dvd := hcoord_dvd r.1 r.2 hr u
          rw [← Int.mul_ediv_cancel' hE_dvd]
          exact mul_dvd_mul_left E hp_dvd
        let w : Part3.q83 n m :=
          ∑ u : q188 n m, ((q190 n m).repr v_elem u / (E * (p : ℤ))) •
            q190 n m u
        have hv_eq_w : v_elem = (E * (p : ℤ)) • w := by
          apply (q190 n m).repr.injective
          ext u
          rw [q192]
          have hw_repr : (q190 n m).repr w u =
              (q190 n m).repr v_elem u / (E * (p : ℤ)) := by
            simp [w, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
          rw [hw_repr, Int.mul_ediv_cancel' (hdvd_p u)]
        obtain ⟨h, hh, hmh⟩ := q162 hm1 w.2
        let N' : ℕ := p ^ ((k + 1) + 1 - m)
        have hN'_eq : (N' : ℤ) = E * (p : ℤ) := by
          have hexp : (k + 1) + 1 - m = (k + 1 - m) + 1 := by omega
          simp [N', E, hexp, pow_succ]
        have hz_K : h ^ N' ∈ K :=
          q166 p (k + 1) m hm1 (by omega) (Subgroup.subset_closure ⟨h, hh, rfl⟩)
        have hz_R : h ^ N' ∈ R := q164 p (Nat.le_succ k) hz_K
        have hz_G : h ^ N' ∈ Part4.q112 F m := Subgroup.pow_mem _ hh N'
        let r' : R := ⟨(h ^ N')⁻¹ * r.1, Subgroup.mul_mem R (Subgroup.inv_mem R hz_R) r.2⟩
        have hr'_G : r'.1 ∈ Part4.q112 F m := Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_G) hr
        have hr'_zero : Part4.q144 n m r'.1 = 0 := by
          rw [q155 hm1 (Subgroup.inv_mem _ hz_G) hr,
            q156 hm1 hz_G, q157 hm1 hh N', hmh, hN'_eq]
          have hve : Part4.q144 n m r.1 = (E * (p : ℤ)) • (w : Part3.q64 n) :=
            congr_arg Subtype.val hv_eq_w
          rw [hve, neg_add_cancel]
        have hr'_next : r'.1 ∈ Part4.q112 F (m + 1) :=
          (q153 hm1 hr'_G).mp hr'_zero
        have hmk_eq : mkV r' = mkV r := by
          rw [hmkV_eq_iff]
          have hsimp : r'.1⁻¹ * r.1 = r.1⁻¹ * (h ^ N') * r.1 := by
            change ((h ^ N')⁻¹ * r.1)⁻¹ * r.1 = r.1⁻¹ * (h ^ N') * r.1
            rw [mul_inv_rev, inv_inv]
          rw [hsimp]
          have hconj := Subgroup.Normal.conj_mem (modPLowerCentralSeries_normal p (k + 1)) _ hz_K r.1⁻¹
          simpa [mul_assoc] using hconj
        exact ⟨r', hr'_next, hmk_eq⟩
      · rintro ⟨r', hr', hmk_eq⟩
        change φ_fun ⟨mkV r, ⟨r, hr, rfl⟩⟩ = 0
        rw [hφ_mk r hr]
        have heq_f := hcoord_wd r' r (Part4.q117 F (Nat.le_succ m) hr') hr hmk_eq
        rw [← heq_f]
        funext u
        have h0 : Part4.q144 n m r'.1 = 0 :=
          (q153 hm1 (Part4.q117 F (Nat.le_succ m) hr')).mpr hr'
        have hv0 : (⟨Part4.q144 n m r'.1,
            q160 hm1 (Part4.q117 F (Nat.le_succ m) hr')⟩ :
            Part3.q83 n m) = 0 := Subtype.ext h0
        simp [rawCoord, hv0]
  -- Downward induction on `t = (k + 2) - m` to compute `FiniteDimensional` and `finrank` of `filtSub m`
  have hdim : ∀ (t m : ℕ), 1 ≤ m → m + t = k + 2 →
      FiniteDimensional (ZMod p) (filtSub m) ∧
      Module.finrank (ZMod p) (filtSub m) = ∑ j ∈ Finset.Icc m (k + 1), wittRank n j := by
    intro t
    induction t with
    | zero =>
      intro m _ hm
      have hm_eq : m = k + 2 := by omega
      subst hm_eq
      rw [hfilt_bot]
      have hIcc : Finset.Icc (k + 2) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hIcc, Finset.sum_empty]
      exact ⟨inferInstance, finrank_bot (ZMod p) V⟩
    | succ t ih =>
      intro m hm1 hmt
      have hmk : m ≤ k + 1 := by omega
      obtain ⟨hfd_next, hfr_next⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨φ, hφ_surj, hφ_ker⟩ := hfilt_quot m hm1 hmk
      let S : Submodule (ZMod p) (filtSub m) := (filtSub (m + 1)).comap (filtSub m).subtype
      have hS_equiv : S ≃ₗ[ZMod p] filtSub (m + 1) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hfilt_anti m y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hfd_S : FiniteDimensional (ZMod p) S := hS_equiv.symm.finiteDimensional
      have hQ_equiv : (filtSub m ⧸ S) ≃ₗ[ZMod p] (q188 n m → ZMod p) :=
        (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
      have hfd_Q : FiniteDimensional (ZMod p) (filtSub m ⧸ S) :=
        hQ_equiv.symm.finiteDimensional
      have hfd_m : FiniteDimensional (ZMod p) (filtSub m) :=
        Module.Finite.of_submodule_quotient S
      refine ⟨hfd_m, ?_⟩
      have hadd := Submodule.finrank_quotient_add_finrank S
      rw [hQ_equiv.finrank_eq, hS_equiv.finrank_eq, hfr_next] at hadd
      have hcard_Q : Module.finrank (ZMod p) (q188 n m → ZMod p) = wittRank n m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Module.finrank_self, mul_one]
        exact q189 n m (by omega)
      rw [hcard_Q] at hadd
      rw [← hadd]
      have hIcc : Finset.Icc m (k + 1) = insert m (Finset.Icc (m + 1) (k + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
  -- Extract `m = 1` (gives `V`) and `m = 2` (gives `filtSub 2 ≃+ AbQuot (H ⧸ L)`)
  obtain ⟨hfd1, hfr1⟩ := hdim (k + 1) 1 le_rfl (by omega)
  obtain ⟨hfd2, hfr2⟩ := hdim k 2 (by omega) (by omega)
  have htop_equiv : (filtSub 1 : Type _) ≃ₗ[ZMod p] V :=
    (LinearEquiv.ofEq _ _ hfilt_top).trans Submodule.topEquiv
  have hfdV : FiniteDimensional (ZMod p) V := htop_equiv.finiteDimensional
  have hfrV : Module.finrank (ZMod p) V = ∑ j ∈ Finset.Icc 1 (k + 1), wittRank n j := by
    rw [← htop_equiv.finrank_eq, hfr1]
  have hV_lin : V ≃ₗ[ZMod p] (Fin (∑ j ∈ Finset.Icc 1 (k + 1), wittRank n j) → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) V hfrV).equivFun
  have hF2_lin : (filtSub 2 : Type _) ≃ₗ[ZMod p]
      (Fin (∑ j ∈ Finset.Icc 2 (k + 1), wittRank n j) → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) (filtSub 2) hfr2).equivFun
  -- Show `AbQuot (H ⧸ L.subgroupOf H) ≃+ filtSub 2` via Second Isomorphism Theorem!
  have hL_eq : L = K ⊓ Part4.q112 F 2 := q187 hp
  have hH_eq : H = R ⊓ Part4.q112 F 2 := by rw [Part4.q115]
  let toFilt2_mul : (H ⧸ L.subgroupOf H) →* Multiplicative (filtSub 2) :=
    QuotientGroup.lift (L.subgroupOf H)
      { toFun := fun h => Multiplicative.ofAdd
          ⟨mkV ⟨h.1, h.2.1⟩, ⟨⟨h.1, h.2.1⟩, by rw [Part4.q115]; exact h.2.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
      (fun h hh => by
        change Multiplicative.ofAdd (⟨mkV ⟨h.1, h.2.1⟩, _⟩ : filtSub 2) = Multiplicative.ofAdd 0
        refine congr_arg Multiplicative.ofAdd (Subtype.ext ?_)
        change mkV ⟨h.1, h.2.1⟩ = 0
        rw [← hmkV_one, hmkV_eq_iff]
        have hhK : h.1 ∈ K := (hL_eq ▸ hh).1
        simpa [Subgroup.inv_mem_iff] using hhK)
  let toFilt2 : Part1.AbQuot (H ⧸ L.subgroupOf H) →+ filtSub 2 :=
    { toFun := fun q => Multiplicative.toAdd (toFilt2_mul q.1)
      map_zero' := by change Multiplicative.toAdd (toFilt2_mul 1) = 0; rw [map_one]; rfl
      map_add' := fun q₁ q₂ => by
        change Multiplicative.toAdd (toFilt2_mul (q₁.1 * q₂.1)) = _
        rw [map_mul]; rfl }
  have htoFilt2_bij : Function.Bijective toFilt2 := by
    constructor
    · intro ⟨q₁⟩ ⟨q₂⟩ h
      induction q₁ using QuotientGroup.induction_on with | H h₁ =>
      induction q₂ using QuotientGroup.induction_on with | H h₂ =>
      have hmk : mkV ⟨h₁.1, h₁.2.1⟩ = mkV ⟨h₂.1, h₂.2.1⟩ := congr_arg Subtype.val h
      have hK : h₁.1⁻¹ * h₂.1 ∈ K := (hmkV_eq_iff ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩).mp hmk
      have hG2 : h₁.1⁻¹ * h₂.1 ∈ Part4.q112 F 2 := by
        rw [Part4.q115]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h₁.2.2) h₂.2.2
      have hL_mem : h₁.1⁻¹ * h₂.1 ∈ L := by rw [hL_eq]; exact ⟨hK, hG2⟩
      exact congr_arg Part1.AbQuot.mk ((@QuotientGroup.eq H _ (L.subgroupOf H) h₁ h₂).mpr hL_mem)
    · rintro ⟨v, r, hr, rfl⟩
      have hH_mem : r.1 ∈ H := ⟨r.2, by rw [← Part4.q115]; exact hr⟩
      refine ⟨⟨QuotientGroup.mk ⟨r.1, hH_mem⟩⟩, Subtype.ext rfl⟩
  let eW : Part1.AbQuot (H ⧸ L.subgroupOf H) ≃+ filtSub 2 :=
    AddEquiv.ofBijective toFilt2 htoFilt2_bij
  exact ⟨⟨eW.trans hF2_lin.toAddEquiv⟩, ⟨hV_lin.toAddEquiv⟩⟩

/-- Final assembly proving `OMA.S_mo_90076.main`. -/
theorem q194 :
    ∀ (p n k : ℕ), Nat.Prime p → 1 ≤ k →
      Nonempty (groupHomology (Rep.trivial ℤ (freeNilpotentPGroup p n k) ℤ) 2 ≃+
        (Fin (∑ m ∈ Finset.Icc 2 (k + 1), wittRank n m) → ZMod p)) ∧
      Nonempty (groupHomology (Rep.trivial (ZMod p) (freeNilpotentPGroup p n k) (ZMod p)) 2
        ≃ₗ[ZMod p] (Fin (∑ m ∈ Finset.Icc 1 (k + 1), wittRank n m) → ZMod p)) := by
  intro p n k hp hk
  have : NeZero p := ⟨hp.ne_zero⟩
  let F := FreeGroup (Fin n)
  let R : Subgroup F := modPLowerCentralSeries (G := F) p k
  let K : Subgroup F := modPLowerCentralSeries (G := F) p (k + 1)
  let H : Subgroup F := R ⊓ commutator F
  let L : Subgroup F := ⁅(⊤ : Subgroup F), R⁆
  have : R.Normal := modPLowerCentralSeries_normal p k
  have : K.Normal := modPLowerCentralSeries_normal p (k + 1)
  let : AddCommGroup (Part1.AbQuot (H ⧸ L.subgroupOf H)) :=
    Part1.q14 (Part1.q13 R L H le_rfl inf_le_left)
  let : AddCommGroup (Part1.AbQuot (R ⧸ K.subgroupOf R)) :=
    Part1.q14 (Part1.q13 R K R le_sup_right le_rfl)
  obtain ⟨⟨eW⟩, ⟨eV⟩⟩ := q193 p n k hp hk
  have hR_le : R ≤ Part1.q18 (⊤ : Subgroup F) p ⊔ commutator F := by
    have h1 : modPLowerCentralSeries (G := F) p 1 =
        Part1.q18 (⊤ : Subgroup F) p ⊔ commutator F := by
      change subgroupPow (⊤ : Subgroup F) p ⊔ ⁅(⊤ : Subgroup F), (⊤ : Subgroup F)⁆ = _
      rfl
    rw [← h1]
    exact q164 p hk
  obtain ⟨eInt⟩ := Part1.q17 R
  obtain ⟨eModP⟩ := Part1.q19 p R hR_le
  constructor
  · exact ⟨eInt.trans eW⟩
  · let eModP' : groupHomology (Rep.trivial (ZMod p) (freeNilpotentPGroup p n k) (ZMod p)) 2 ≃+
        Part1.AbQuot (R ⧸ K.subgroupOf R) := eModP
    let eAdd : groupHomology (Rep.trivial (ZMod p) (freeNilpotentPGroup p n k) (ZMod p)) 2 ≃+
        (Fin (∑ m ∈ Finset.Icc 1 (k + 1), wittRank n m) → ZMod p) := eModP'.trans eV
    let eLin : groupHomology (Rep.trivial (ZMod p) (freeNilpotentPGroup p n k) (ZMod p)) 2
        ≃ₗ[ZMod p] (Fin (∑ m ∈ Finset.Icc 1 (k + 1), wittRank n m) → ZMod p) :=
      { (Part1.q15 ZMod.intCast_surjective eAdd.toAddMonoidHom) with
        invFun := eAdd.symm
        left_inv := eAdd.left_inv
        right_inv := eAdd.right_inv }
    exact ⟨eLin⟩

end Part5


end OMA.P_mo_90076

theorem OMA.solution : type_of% @OMA.S_mo_90076.main :=
  OMA.P_mo_90076.Part5.q194
