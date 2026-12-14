import OMAStatements.S_mo_463585

open OMA.S_mo_463585 MeasureTheory

private lemma rightTrans_action {G : Type} [Group G] (g₁ g₂ : G) (η : G → ℂ) :
    rightTrans (1 : G) η = η ∧
    rightTrans (g₁ * g₂) η = rightTrans g₁ (rightTrans g₂ η) := by
  constructor <;> funext y <;> simp [rightTrans, mul_assoc]

private lemma contragredient_action {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) (g₁ g₂ : G) (t : V →ₗ[ℂ] ℂ) :
    contragredient π 1 t = t ∧
    contragredient π (g₁ * g₂) t = contragredient π g₁ (contragredient π g₂ t) := by
  constructor <;> ext v <;> simp [contragredient, mul_inv_rev]

private lemma haar_conv_inv {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (α β : G → ℂ) (y : G) :
    ∫ x, α x * rightTrans x⁻¹ β y ∂μ = conv μ β α y := by
  let f : G → ℂ := fun u => β u * α (u⁻¹ * y)
  have hrew : (fun x : G => α x * rightTrans x⁻¹ β y) = fun x : G => f (y / x) := by
    funext x
    simp only [f, rightTrans, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,
      mul_one, mul_comm]
  rw [hrew, integral_div_left_eq_self f μ y]
  rfl

private lemma haar_conv_identities {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (α β : G → ℂ) (y : G) :
    (∫ x, α x * rightTrans x⁻¹ β y ∂μ = conv μ β α y) ∧
    (∫ x, α x * rightTrans x β y ∂μ = conv μ β (reflect α) y) := by
  refine ⟨haar_conv_inv μ α β y, ?_⟩
  rw [← integral_inv_eq_self (fun x => α x * rightTrans x β y) μ]
  exact haar_conv_inv μ (reflect α) β y

private lemma equivariant_integral_step {G V : Type} [Group G] [MeasurableSpace G]
    [AddCommGroup V] [Module ℂ V] (μ : Measure G) (π : G →* (V →ₗ[ℂ] V))
    (S : (G → ℂ) →ₗ[ℂ] V) (t : V →ₗ[ℂ] ℂ) (α β : G → ℂ)
    (hS : ∀ g η, S (rightTrans g η) = π g (S η)) :
    (∫ x, α x * contragredient π x t (S β) ∂μ =
      ∫ x, α x * t (S (rightTrans x⁻¹ β)) ∂μ) ∧
    (∫ x, α x * t (π x (S β)) ∂μ =
      ∫ x, α x * t (S (rightTrans x β)) ∂μ) := by
  constructor
  · congr 1
    funext x
    simp [contragredient, hS]
  · congr 1
    funext x
    simp [hS]

private lemma rightTransFinsupp_apply {G : Type} [Group G] (g : G) (η : G →₀ ℂ) (y : G) :
    rightTransFinsupp g η y = η (y * g) := by
  rw [rightTransFinsupp, Finsupp.equivMapDomain_apply]
  simp [Equiv.mulRight]

private lemma reflectFinsupp_apply {G : Type} [Group G] (α : G →₀ ℂ) (x : G) :
    reflectFinsupp α x = α x⁻¹ := by
  rw [reflectFinsupp, Finsupp.equivMapDomain_apply]
  rfl

private lemma convFinsupp_eq_sum {G : Type} [Group G] (β α : G →₀ ℂ) :
    convFinsupp β α = ∑ x ∈ α.support, α x • rightTransFinsupp x⁻¹ β := by
  classical
  ext y
  rw [convFinsupp]
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    rightTransFinsupp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hsingle : ∀ u : G,
      Finsupp.single (u * x) (β u * α x) y = if u = y * x⁻¹ then β u * α x else 0 := by
    intro u
    rw [Finsupp.single_apply]
    by_cases h : u * x = y
    · have hu : u = y * x⁻¹ := by rw [← h, mul_inv_cancel_right]
      rw [if_pos h, if_pos hu]
    · have hu : u ≠ y * x⁻¹ := by
        intro heq
        apply h
        rw [heq, inv_mul_cancel_right]
      rw [if_neg h, if_neg hu]
  simp_rw [hsingle]
  rw [Finset.sum_ite_eq']
  by_cases hmem : y * x⁻¹ ∈ β.support
  · rw [if_pos hmem, mul_comm]
  · rw [if_neg hmem, Finsupp.notMem_support_iff.mp hmem, mul_zero]

private lemma convFinsupp_reflect_eq_sum {G : Type} [Group G] (β α : G →₀ ℂ) :
    convFinsupp β (reflectFinsupp α) = ∑ x ∈ α.support, α x • rightTransFinsupp x β := by
  rw [convFinsupp_eq_sum]
  refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    rwa [reflectFinsupp_apply] at hx
  · intro x₁ _ x₂ _ h
    exact inv_injective h
  · intro x hx
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    rw [Finsupp.mem_support_iff] at hx ⊢
    rwa [reflectFinsupp_apply, inv_inv]
  · intro x _
    rw [reflectFinsupp_apply]

private lemma finsupp_end_to_end {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) (S : (G →₀ ℂ) →ₗ[ℂ] V)
    (t : V →ₗ[ℂ] ℂ) (α β : G →₀ ℂ)
    (hS : ∀ g η, S (rightTransFinsupp g η) = π g (S η)) :
    (∑ x ∈ α.support, α x * contragredient π x t (S β) =
      t (S (convFinsupp β α))) ∧
    (∑ x ∈ α.support, α x * t (π x (S β)) =
      t (S (convFinsupp β (reflectFinsupp α)))) := by
  constructor
  · rw [convFinsupp_eq_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, map_smul, smul_eq_mul, hS]
    rfl
  · rw [convFinsupp_reflect_eq_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, map_smul, smul_eq_mul, hS]

private noncomputable def rightTransFinsuppRep (G : Type) [Group G] :
    G →* ((G →₀ ℂ) →ₗ[ℂ] (G →₀ ℂ)) where
  toFun g :=
    { toFun := rightTransFinsupp g
      map_add' := fun η₁ η₂ => by
        ext y
        simp [rightTransFinsupp_apply]
      map_smul' := fun c η => by
        ext y
        simp [rightTransFinsupp_apply] }
  map_one' := by
    ext η y
    simp [rightTransFinsupp_apply]
  map_mul' := fun g₁ g₂ => by
    ext η y
    simp [rightTransFinsupp_apply, mul_assoc]

private lemma separating_counterexample :
    ∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : G →* (V →ₗ[ℂ] V)) (S : (G →₀ ℂ) →ₗ[ℂ] V)
      (t : V →ₗ[ℂ] ℂ) (α β : G →₀ ℂ),
      (∀ g η, S (rightTransFinsupp g η) = π g (S η)) ∧
      (∑ x ∈ α.support, α x * t (S (rightTransFinsupp x β)) ≠
        t (S (convFinsupp β α))) := by
  let G := Equiv.Perm (Fin 3)
  let σ : G := Equiv.swap 0 1 * Equiv.swap 1 2
  let α : G →₀ ℂ := Finsupp.single σ 1
  let β : G →₀ ℂ := Finsupp.single 1 1
  let t : (G →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lapply σ
  refine ⟨G, inferInstance, G →₀ ℂ, inferInstance, inferInstance,
    rightTransFinsuppRep G, (LinearMap.id (R := ℂ)), t, α, β, fun g η => rfl, ?_⟩
  have hσ2 : σ * σ ≠ 1 := by
    intro h
    have h0 := Equiv.congr_fun h 0
    revert h0
    decide
  have hlhs : ∑ x ∈ α.support, α x * t ((LinearMap.id (R := ℂ)) (rightTransFinsupp x β)) = 0 := by
    have hsupp : α.support = {σ} := Finsupp.support_single σ one_ne_zero
    rw [hsupp, Finset.sum_singleton]
    simp only [α, β, t, LinearMap.id_apply, Finsupp.single_eq_same, one_mul,
      Finsupp.lapply_apply, rightTransFinsupp_apply, Finsupp.single_apply, if_neg hσ2.symm]
  have hrhs : t ((LinearMap.id (R := ℂ)) (convFinsupp β α)) = 1 := by
    rw [convFinsupp_eq_sum]
    have hsupp : α.support = {σ} := Finsupp.support_single σ one_ne_zero
    rw [hsupp, Finset.sum_singleton]
    simp only [α, β, t, LinearMap.id_apply, Finsupp.single_eq_same, one_smul,
      Finsupp.lapply_apply, rightTransFinsupp_apply, mul_inv_cancel]
  rw [hlhs, hrhs]
  exact zero_ne_one

theorem OMA.solution : type_of% @OMA.S_mo_463585.main :=
  ⟨⟨rightTrans_action, contragredient_action⟩,
   haar_conv_identities,
   equivariant_integral_step,
   finsupp_end_to_end,
   separating_counterexample⟩
