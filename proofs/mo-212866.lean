import OMAStatements.S_mo_212866
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_212866.Pf

theorem ad_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
  simp only [assocDefect, gerstComp, hochDiff2, map_add, LinearMap.add_apply]
  noncomm_ring

/-- the deformed multiplication -/
def dm {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) : S →ₗ[R] S →ₗ[R] S := LinearMap.mul R S + μ

theorem dm_apply {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y : S) : dm μ x y = x * y + μ x y := by
  simp [dm]

theorem ad_dm {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = dm μ (dm μ x y) z - dm μ x (dm μ y z) := by
  simp only [assocDefect, dm_apply]

theorem teich {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m : S →ₗ[R] S →ₗ[R] S) (x y z w : S) :
    let a : S → S → S → S := fun x y z => m (m x y) z - m x (m y z)
    m x (a y z w) - a (m x y) z w + a x (m y z) w - a x y (m z w) + m (a x y z) w = 0 := by
  intro a
  simp only [a, map_sub, LinearMap.sub_apply]
  abel

theorem part1 : ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S] (μ : S →ₗ[R] S →ₗ[R] S),
      (∀ x y z : S, assocDefect μ x y z = 0) ↔
      (∀ x y z : S, hochDiff2 μ x y z = gerstComp μ μ x y z) := by
  intro R S _ _ _ μ
  constructor
  · intro h x y z
    have := h x y z
    rw [ad_eq] at this
    exact (sub_eq_zero.mp this).symm
  · intro h x y z
    rw [ad_eq, h, sub_self]

theorem part2 : ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S] (μ μ' : S →ₗ[R] S →ₗ[R] S),
      ((∀ a₀ a₁ b₀ b₁ c₀ c₁ : S,
          let mul₁ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
          mul₁ (mul₁ (a₀, a₁) (b₀, b₁)) (c₀, c₁) =
            mul₁ (a₀, a₁) (mul₁ (b₀, b₁) (c₀, c₁))) ↔
        (∀ x y z : S, hochDiff2 μ x y z = 0)) ∧
      (∀ φ : S →ₗ[R] S,
        (∀ a₀ a₁ b₀ b₁ : S,
          let f : S × S → S × S := fun p => (p.1, p.2 + φ p.1)
          let mul₁ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ p.1 q.1)
          let mul₂ : S × S → S × S → S × S :=
            fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + μ' p.1 q.1)
          f (mul₁ (a₀, a₁) (b₀, b₁)) = mul₂ (f (a₀, a₁)) (f (b₀, b₁))) ↔
        (∀ x y : S, μ x y - μ' x y = hochDiff1 φ x y)) := by
  intro R S _ _ _ μ μ'
  refine ⟨⟨fun h x y z => ?_, fun h a₀ a₁ b₀ b₁ c₀ c₁ => ?_⟩, fun φ => ⟨fun h x y => ?_,
    fun h a₀ a₁ b₀ b₁ => ?_⟩⟩
  · have := congrArg Prod.snd (h x 0 y 0 z 0)
    simp only [mul_zero, zero_mul, add_zero, zero_add] at this
    simp only [hochDiff2]
    rw [← sub_eq_zero] at this
    rw [← neg_eq_zero, ← this]
    noncomm_ring
  · have := h a₀ b₀ c₀
    simp only [hochDiff2] at this
    simp only [Prod.mk.injEq, map_add, LinearMap.add_apply]
    refine ⟨mul_assoc _ _ _, ?_⟩
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    noncomm_ring
  · have := congrArg Prod.snd (h x 0 y 0)
    simp only [mul_zero, zero_mul, add_zero, zero_add, map_zero] at this
    simp only [hochDiff1]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    noncomm_ring
  · have := h a₀ b₀
    simp only [hochDiff1] at this
    simp only [Prod.mk.injEq, map_add, true_and]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    noncomm_ring

theorem ad_add_left {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (u v z w : S) :
    assocDefect μ (u + v) z w = assocDefect μ u z w + assocDefect μ v z w := by
  simp only [ad_dm, map_add, LinearMap.add_apply]; abel

theorem ad_add_mid {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (u v z w : S) :
    assocDefect μ z (u + v) w = assocDefect μ z u w + assocDefect μ z v w := by
  simp only [ad_dm, map_add, LinearMap.add_apply]; abel

theorem ad_add_right {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (u v z w : S) :
    assocDefect μ z w (u + v) = assocDefect μ z w u + assocDefect μ z w v := by
  simp only [ad_dm, map_add, LinearMap.add_apply]; abel

theorem part3 : ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (J M : Submodule R S) (_ : J ≤ M) (μ : S →ₗ[R] S →ₗ[R] S),
      (∀ x y : S, μ x y ∈ M) →
      (∀ x y z : S, assocDefect μ x y z ∈ J) →
      (∀ x : S, ∀ j ∈ J, μ x j = 0 ∧ μ j x = 0) →
      (∀ m ∈ M, ∀ x y : S,
        assocDefect μ m x y = 0 ∧ assocDefect μ x m y = 0 ∧ assocDefect μ x y m = 0) →
      (∀ x y z w : S, hochDiff3 (assocDefect μ) x y z w = 0) ∧
      (∀ η : S →ₗ[R] S →ₗ[R] S,
        (∀ x y : S, η x y ∈ J) →
        (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
        ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z) ∧
      ((∃ η : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, η x y ∈ J) ∧
          (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) ∧
          (∀ x y z : S, assocDefect (μ + η) x y z = 0)) ↔
       (∃ η : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, η x y ∈ J) ∧
          (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) ∧
          (∀ x y z : S, assocDefect μ x y z = hochDiff2 η x y z))) := by
  intro R S _ _ _ J M hJM μ hμM hAJ hμJ hAM
  have shift : ∀ η : S →ₗ[R] S →ₗ[R] S,
      (∀ x y : S, η x y ∈ J) →
      (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
      ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
    intro η hηJ hηM x y z
    rw [ad_eq, ad_eq]
    simp only [gerstComp, hochDiff2, LinearMap.add_apply, map_add]
    rw [(hμJ z _ (hηJ x y)).2, (hμJ x _ (hηJ y z)).1, (hηM z _ (hμM x y)).2,
      (hηM x _ (hμM y z)).1, (hηM z _ (hJM (hηJ x y))).2, (hηM x _ (hJM (hηJ y z))).1]
    noncomm_ring
  refine ⟨fun x y z w => ?_, shift, ⟨fun ⟨η, h1, h2, h3⟩ => ⟨η, h1, h2, fun x y z => ?_⟩,
    fun ⟨η, h1, h2, h3⟩ => ⟨η, h1, h2, fun x y z => ?_⟩⟩⟩
  · have T := teich (dm μ) x y z w
    simp only at T
    simp only [← ad_dm] at T
    simp only [dm_apply, ad_add_left, ad_add_mid, ad_add_right] at T
    rw [(hμJ x _ (hAJ y z w)).1, (hμJ w _ (hAJ x y z)).2, (hAM _ (hμM x y) z w).1,
      (hAM _ (hμM y z) x w).2.1, (hAM _ (hμM z w) x y).2.2] at T
    simp only [hochDiff3]
    rw [← T]; abel
  · have := shift η h1 h2 x y z
    rw [h3] at this
    exact (sub_eq_zero.mp this.symm)
  · rw [shift η h1 h2, h3, sub_self]

theorem part4a : ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (φ : Module.End R S) (N : ℕ) (hN : φ ^ N = 0),
        let g : Module.End R S := 1 + φ
        let gInv : Module.End R S := ∑ r ∈ Finset.range N, (-φ) ^ r
        g * gInv = 1 ∧ gInv * g = 1 := by
  intro R S _ _ _ φ N hN g gInv
  have hN' : (-φ) ^ N = 0 := by
    have e : (-φ : Module.End R S) = (-1 : Module.End R S) * φ := (neg_one_mul φ).symm
    rw [e, (Commute.neg_one_left φ).mul_pow, hN, mul_zero]
  have hg : g = 1 - (-φ) := by simp [g, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · rw [hg, mul_neg_geom_sum, hN', sub_zero]
  · rw [hg, geom_sum_mul_neg, hN', sub_zero]

theorem part4b : ∀ (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
        (g : S ≃ₗ[R] S) (μ : S →ₗ[R] S →ₗ[R] S),
        (∀ x y z : S, assocDefect μ x y z = 0) →
        ∃ μ' : S →ₗ[R] S →ₗ[R] S,
          (∀ x y : S, μ' x y = g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y) ∧
          (∀ x y z : S, hochDiff2 μ' x y z = gerstComp μ' μ' x y z) := by
  intro R S _ _ _ g μ h
  let μ' : S →ₗ[R] S →ₗ[R] S :=
    ((dm μ).compr₂ (g : S →ₗ[R] S)).compl₁₂ (g.symm : S →ₗ[R] S) (g.symm : S →ₗ[R] S) -
      LinearMap.mul R S
  have hμ' : ∀ x y : S, μ' x y =
      g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y := by
    intro x y
    simp [μ', dm_apply]
  have hdm : ∀ x y : S, dm μ' x y = g (dm μ (g.symm x) (g.symm y)) := by
    intro x y
    rw [dm_apply, hμ', dm_apply]; abel
  refine ⟨μ', hμ', ?_⟩
  rw [← part1]
  intro x y z
  rw [ad_dm, hdm, hdm, hdm, hdm]
  simp only [LinearEquiv.symm_apply_apply]
  rw [← map_sub, ← ad_dm, h, map_zero]

theorem part4c : ∀ (R L₁ L₂ M₁ M₂ : Type*) [CommRing R]
        [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup M₁] [AddCommGroup M₂]
        [Module R L₁] [Module R L₂] [Module R M₁] [Module R M₂]
        (dL : L₁ →ₗ[R] L₂) (brL : L₁ →ₗ[R] L₁ →ₗ[R] L₂)
        (dM : M₁ →ₗ[R] M₂) (brM : M₁ →ₗ[R] M₁ →ₗ[R] M₂)
        (f₁ : L₁ →ₗ[R] M₁) (f₂ : L₂ →ₗ[R] M₂),
        (∀ x : L₁, f₂ (dL x) = dM (f₁ x)) →
        (∀ x y : L₁, f₂ (brL x y) = brM (f₁ x) (f₁ y)) →
        ∀ x ∈ mcSet dL brL, f₁ x ∈ mcSet dM brM := by
  intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hbr x hx
  simp only [mcSet, Set.mem_ofPred_eq] at hx ⊢
  rw [← hd, ← hbr, ← map_smul, ← map_add, hx, map_zero]

end OMA.S_mo_212866.Pf

theorem OMA.solution : type_of% @OMA.S_mo_212866.main :=
  ⟨OMA.S_mo_212866.Pf.part1, OMA.S_mo_212866.Pf.part2, OMA.S_mo_212866.Pf.part3,
    OMA.S_mo_212866.Pf.part4a, OMA.S_mo_212866.Pf.part4b, OMA.S_mo_212866.Pf.part4c⟩
