import OMAStatements.S_mo_255428

namespace OMA.P_mo_255428

open OMA.S_mo_255428

/-! ### Basic action and 2-cocycle lemmas -/

private lemma act_zero {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (g : G) : θ g 0 = 0 := by
  have h : θ g 0 + θ g 0 = θ g 0 + 0 := by rw [← hθ.1, add_zero, add_zero]
  exact add_left_cancel h

private lemma act_inv_left {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (g : G) (a : A) : θ g⁻¹ (θ g a) = a := by
  rw [← hθ.2.2.2.2.2 g⁻¹ g a, inv_mul_cancel, hθ.2.2.2.2.1]

private lemma act_inv_right {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (g : G) (a : A) : θ g (θ g⁻¹ a) = a := by
  rw [← hθ.2.2.2.2.2 g g⁻¹ a, mul_inv_cancel, hθ.2.2.2.2.1]

private lemma central_star {A : Type*} [Ring A] [StarRing A] {c : A}
    (hc : ∀ x, c * x = x * c) (x : A) : star c * x = x * star c := by
  have h := congr_arg star (hc (star x))
  simpa [star_mul, star_star] using h.symm

private lemma central_act {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) {c : A}
    (hc : ∀ x, c * x = x * c) (g : G) (x : A) : θ g c * x = x * θ g c := by
  calc θ g c * x = θ g c * θ g (θ g⁻¹ x) := by rw [act_inv_right hθ]
    _ = θ g (c * θ g⁻¹ x) := (hθ.2.1 g c _).symm
    _ = θ g (θ g⁻¹ x * c) := by rw [hc]
    _ = θ g (θ g⁻¹ x) * θ g c := hθ.2.1 g _ c
    _ = x * θ g c := by rw [act_inv_right hθ]

private lemma omega_star_comm {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} {ω : G → G → A} (hω : IsTwistedCocycle θ ω) (g h : G) (x : A) :
    star (ω g h) * x = x * star (ω g h) :=
  central_star (hω.1 g h) x

private lemma omega_act_comm {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} {ω : G → G → A} (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω)
    (k g h : G) (x : A) : θ k (ω g h) * x = x * θ k (ω g h) :=
  central_act hθ (hω.1 g h) k x

private lemma omega_inv_symm {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} {ω : G → G → A} (hω : IsTwistedCocycle θ ω) (g : G) :
    θ g (ω g⁻¹ g) = ω g g⁻¹ := by
  have h := hω.2.2.2 g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, (hω.2.2.1 g).1, (hω.2.2.1 g).2, mul_one, mul_one] at h
  exact h.symm

private lemma omega_star_mul_id {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} {ω : G → G → A} (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) (g h : G) :
    θ (h⁻¹ * g⁻¹) (star (ω g h)) * star (ω (h⁻¹ * g⁻¹) (g * h)) =
      star (ω h⁻¹ h) * θ h⁻¹ (star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹ := by
  have hmain : ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h) =
      star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h := by
    have hmul : ω h⁻¹ g⁻¹ * (ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h)) =
        ω h⁻¹ g⁻¹ * (star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h) := by
      have hc1 := hω.2.2.2 h⁻¹ g⁻¹ (g * h)
      have hc2 := hω.2.2.2 g⁻¹ g h
      rw [inv_mul_cancel, (hω.2.2.1 h).1, mul_one] at hc2
      have hsimp : g⁻¹ * (g * h) = h := by simp [← mul_assoc]
      rw [hsimp] at hc1
      calc ω h⁻¹ g⁻¹ * (ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h))
          = (ω h⁻¹ g⁻¹ * ω (h⁻¹ * g⁻¹) (g * h)) * θ (h⁻¹ * g⁻¹) (ω g h) := (mul_assoc _ _ _).symm
        _ = (θ h⁻¹ (ω g⁻¹ (g * h)) * ω h⁻¹ h) * θ h⁻¹ (θ g⁻¹ (ω g h)) := by
              rw [hc1, hθ.2.2.2.2.2]
        _ = θ h⁻¹ (ω g⁻¹ (g * h)) * (ω h⁻¹ h * θ h⁻¹ (θ g⁻¹ (ω g h))) := mul_assoc _ _ _
        _ = θ h⁻¹ (ω g⁻¹ (g * h)) * (θ h⁻¹ (θ g⁻¹ (ω g h)) * ω h⁻¹ h) := by
              rw [hω.1 h⁻¹ h]
        _ = (θ h⁻¹ (ω g⁻¹ (g * h)) * θ h⁻¹ (θ g⁻¹ (ω g h))) * ω h⁻¹ h := (mul_assoc _ _ _).symm
        _ = θ h⁻¹ (ω g⁻¹ (g * h) * θ g⁻¹ (ω g h)) * ω h⁻¹ h := by rw [← hθ.2.1]
        _ = θ h⁻¹ (θ g⁻¹ (ω g h) * ω g⁻¹ (g * h)) * ω h⁻¹ h := by rw [hω.1 g⁻¹ (g * h)]
        _ = θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h := by rw [← hc2]
        _ = 1 * (θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h) := (one_mul _).symm
        _ = (ω h⁻¹ g⁻¹ * star (ω h⁻¹ g⁻¹)) * (θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h) := by
              rw [(hω.2.1 h⁻¹ g⁻¹).2]
        _ = ω h⁻¹ g⁻¹ * (star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h) := by
              simp only [mul_assoc]
    calc ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h)
        = (star (ω h⁻¹ g⁻¹) * ω h⁻¹ g⁻¹) *
            (ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h)) := by
            rw [(hω.2.1 h⁻¹ g⁻¹).1, one_mul]
      _ = star (ω h⁻¹ g⁻¹) *
            (ω h⁻¹ g⁻¹ * (ω (h⁻¹ * g⁻¹) (g * h) * θ (h⁻¹ * g⁻¹) (ω g h))) := mul_assoc _ _ _
      _ = star (ω h⁻¹ g⁻¹) *
            (ω h⁻¹ g⁻¹ * (star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h)) := by rw [hmul]
      _ = (star (ω h⁻¹ g⁻¹) * ω h⁻¹ g⁻¹) *
            (star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h) := (mul_assoc _ _ _).symm
      _ = star (ω h⁻¹ g⁻¹) * θ h⁻¹ (ω g⁻¹ g) * ω h⁻¹ h := by
            rw [(hω.2.1 h⁻¹ g⁻¹).1, one_mul]
  have hst := congr_arg star hmain
  simp only [star_mul, star_star, ← hθ.2.2.2.1] at hst
  simpa only [mul_assoc] using hst

/-! ### Linearity helpers for `twistedMul`, `twistedStar`, `multOp`, `factorSlice`, `gaugeMap` -/

private lemma twistedMul_single_single {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} {ω : G → G → A} (hθ : IsStarAction θ)
    (g h : G) (x y : A) :
    twistedMul θ ω (Finsupp.single g x) (Finsupp.single h y) =
      Finsupp.single (g * h) (x * θ g y * ω g h) := by
  unfold twistedMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp [act_zero hθ]
  · simp

private lemma twistedMul_zero_left {G A : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ω : G → G → A) (f : G →₀ A) :
    twistedMul θ ω 0 f = 0 := by
  simp [twistedMul]

private lemma twistedMul_zero_right {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (_hθ : IsStarAction θ) (ω : G → G → A) (f : G →₀ A) :
    twistedMul θ ω f 0 = 0 := by
  simp [twistedMul]

private lemma twistedMul_add_left {G A : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ω : G → G → A) (f₁ f₂ f₃ : G →₀ A) :
    twistedMul θ ω (f₁ + f₂) f₃ = twistedMul θ ω f₁ f₃ + twistedMul θ ω f₂ f₃ := by
  unfold twistedMul
  rw [Finsupp.sum_add_index']
  · intro g; simp
  · intro g a₁ a₂
    simp only [Finsupp.sum, add_mul, Finsupp.single_add]
    rw [Finset.sum_add_distrib]

private lemma twistedMul_add_right {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (f₁ f₂ f₃ : G →₀ A) :
    twistedMul θ ω f₁ (f₂ + f₃) = twistedMul θ ω f₁ f₂ + twistedMul θ ω f₁ f₃ := by
  unfold twistedMul
  have hinner : ∀ g a,
      (f₂ + f₃).sum (fun h b => Finsupp.single (g * h) (a * θ g b * ω g h)) =
        f₂.sum (fun h b => Finsupp.single (g * h) (a * θ g b * ω g h)) +
        f₃.sum (fun h b => Finsupp.single (g * h) (a * θ g b * ω g h)) := by
    intro g a
    rw [Finsupp.sum_add_index']
    · intro h; simp [act_zero hθ]
    · intro h b₁ b₂; simp [hθ.1, mul_add, add_mul, Finsupp.single_add]
  change f₁.support.sum (fun g => (f₂ + f₃).sum (fun h b =>
      Finsupp.single (g * h) (f₁ g * θ g b * ω g h))) =
    f₁.support.sum (fun g => f₂.sum (fun h b =>
      Finsupp.single (g * h) (f₁ g * θ g b * ω g h))) +
    f₁.support.sum (fun g => f₃.sum (fun h b =>
      Finsupp.single (g * h) (f₁ g * θ g b * ω g h)))
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]

private lemma twistedMul_finset_sum_left {G A ι : Type*} [Group G] [Ring A]
    (θ : G → A → A) (ω : G → G → A) (s : Finset ι) (F : ι → G →₀ A) (f : G →₀ A) :
    twistedMul θ ω (s.sum F) f = s.sum (fun i => twistedMul θ ω (F i) f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twistedMul_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, twistedMul_add_left, ih]

private lemma twistedMul_finset_sum_right {G A ι : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A)
    (f : G →₀ A) (s : Finset ι) (F : ι → G →₀ A) :
    twistedMul θ ω f (s.sum F) = s.sum (fun i => twistedMul θ ω f (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twistedMul_zero_right hθ]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, twistedMul_add_right hθ, ih]

private lemma twistedStar_single {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (g : G) (x : A) :
    twistedStar θ ω (Finsupp.single g x) =
      Finsupp.single g⁻¹ (θ g⁻¹ (star x) * star (ω g⁻¹ g)) := by
  unfold twistedStar
  rw [Finsupp.sum_single_index]
  simp [act_zero hθ]

private lemma twistedStar_add {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (f₁ f₂ : G →₀ A) :
    twistedStar θ ω (f₁ + f₂) = twistedStar θ ω f₁ + twistedStar θ ω f₂ := by
  unfold twistedStar
  rw [Finsupp.sum_add_index']
  · intro g; simp [act_zero hθ]
  · intro g a₁ a₂; simp [star_add, hθ.1, add_mul, Finsupp.single_add]

private lemma twistedStar_finset_sum {G A ι : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (s : Finset ι) (F : ι → G →₀ A) :
    twistedStar θ ω (s.sum F) = s.sum (fun i => twistedStar θ ω (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twistedStar]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, twistedStar_add hθ, ih]

private lemma multOp_single {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ξ : G →₀ A) (g : G) (x : A) :
    multOp θ ξ (Finsupp.single g x) = Finsupp.single g (hsMultiplier θ ξ g * x) := by
  unfold multOp
  rw [Finsupp.sum_single_index]
  simp

private lemma multOp_add {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ξ f₁ f₂ : G →₀ A) :
    multOp θ ξ (f₁ + f₂) = multOp θ ξ f₁ + multOp θ ξ f₂ := by
  unfold multOp
  rw [Finsupp.sum_add_index']
  · intro g; simp
  · intro g a₁ a₂; simp [mul_add, Finsupp.single_add]

private lemma multOp_finset_sum {G A ι : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ξ : G →₀ A) (s : Finset ι) (F : ι → G →₀ A) :
    multOp θ ξ (s.sum F) = s.sum (fun i => multOp θ ξ (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multOp]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, multOp_add, ih]

private lemma gaugeMap_single {G A : Type*} [Group G] [Ring A]
    (c : G → A) (g : G) (x : A) :
    gaugeMap c (Finsupp.single g x) = Finsupp.single g (x * c g) := by
  unfold gaugeMap
  rw [Finsupp.sum_single_index]
  simp

private lemma gaugeMap_add {G A : Type*} [Group G] [Ring A]
    (c : G → A) (f₁ f₂ : G →₀ A) :
    gaugeMap c (f₁ + f₂) = gaugeMap c f₁ + gaugeMap c f₂ := by
  unfold gaugeMap
  rw [Finsupp.sum_add_index']
  · intro g; simp
  · intro g a₁ a₂; simp [add_mul, Finsupp.single_add]

/-! ### Part 1: Twisted crossed product `*`-algebra & conditional expectation -/

private lemma part1 {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A)
    (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) :
    (∀ f₁ f₂ f₃ : G →₀ A,
      twistedMul θ ω (twistedMul θ ω f₁ f₂) f₃ =
        twistedMul θ ω f₁ (twistedMul θ ω f₂ f₃)) ∧
    (∀ f : G →₀ A,
      twistedMul θ ω twistedOne f = f ∧ twistedMul θ ω f twistedOne = f) ∧
    (∀ f : G →₀ A, twistedStar θ ω (twistedStar θ ω f) = f) ∧
    (∀ f₁ f₂ : G →₀ A,
      twistedStar θ ω (twistedMul θ ω f₁ f₂) =
        twistedMul θ ω (twistedStar θ ω f₂) (twistedStar θ ω f₁)) ∧
    (∀ g h : G, ∀ x y : A,
      twistedMul θ ω (Finsupp.single g x) (Finsupp.single h y) =
        Finsupp.single (g * h) (x * θ g y * ω g h)) ∧
    (∀ f : G →₀ A,
      condExp (twistedMul θ ω (twistedStar θ ω f) f) =
        f.sum fun g a => θ g⁻¹ (star a * a)) := by
  refine ⟨?_, ?_, ?_, ?_, fun g h x y => twistedMul_single_single hθ g h x y, ?_⟩
  · intro f₁ f₂ f₃
    induction f₁ using Finsupp.induction with
    | zero => simp [twistedMul_zero_left]
    | single_add g x f₁ _ _ ih1 =>
        rw [twistedMul_add_left, twistedMul_add_left, twistedMul_add_left, ih1]
        congr 1
        clear ih1
        induction f₂ using Finsupp.induction with
        | zero => simp [twistedMul_zero_left, twistedMul_zero_right hθ]
        | single_add h y f₂ _ _ ih2 =>
            rw [twistedMul_add_right hθ, twistedMul_add_left, twistedMul_add_left,
              twistedMul_add_right hθ, ih2]
            congr 1
            clear ih2
            induction f₃ using Finsupp.induction with
            | zero => simp [twistedMul_zero_right hθ]
            | single_add k z f₃ _ _ ih3 =>
                rw [twistedMul_add_right hθ, twistedMul_add_right hθ,
                  twistedMul_add_right hθ, ih3]
                congr 1
                rw [twistedMul_single_single hθ, twistedMul_single_single hθ,
                  twistedMul_single_single hθ, twistedMul_single_single hθ, mul_assoc]
                congr 1
                calc (x * θ g y * ω g h) * θ (g * h) z * ω (g * h) k
                    = x * θ g y * (ω g h * θ (g * h) z) * ω (g * h) k := by simp only [mul_assoc]
                  _ = x * θ g y * (θ (g * h) z * ω g h) * ω (g * h) k := by rw [hω.1 g h]
                  _ = x * θ g y * θ g (θ h z) * (ω g h * ω (g * h) k) := by
                        rw [hθ.2.2.2.2.2]; simp only [mul_assoc]
                  _ = x * θ g y * θ g (θ h z) * (θ g (ω h k) * ω g (h * k)) := by
                        rw [hω.2.2.2 g h k]
                  _ = x * θ g (y * θ h z * ω h k) * ω g (h * k) := by
                        rw [hθ.2.1, hθ.2.1]; simp only [mul_assoc]
  · intro f
    constructor
    · induction f using Finsupp.induction with
      | zero => simp [twistedMul_zero_right hθ]
      | single_add g x f _ _ ih =>
          rw [twistedMul_add_right hθ, ih]
          congr 1
          rw [twistedOne, twistedMul_single_single hθ, one_mul, hθ.2.2.2.2.1,
            (hω.2.2.1 g).1, one_mul, mul_one]
    · induction f using Finsupp.induction with
      | zero => simp [twistedMul_zero_left]
      | single_add g x f _ _ ih =>
          rw [twistedMul_add_left, ih]
          congr 1
          rw [twistedOne, twistedMul_single_single hθ, mul_one, hθ.2.2.1,
            (hω.2.2.1 g).2, mul_one, mul_one]
  · intro f
    induction f using Finsupp.induction with
    | zero => simp [twistedStar]
    | single_add g x f _ _ ih =>
        rw [twistedStar_add hθ, twistedStar_add hθ, ih]
        congr 1
        rw [twistedStar_single hθ, twistedStar_single hθ, inv_inv]
        congr 1
        calc θ g (star (θ g⁻¹ (star x) * star (ω g⁻¹ g))) * star (ω g g⁻¹)
            = θ g (ω g⁻¹ g * θ g⁻¹ x) * star (ω g g⁻¹) := by
                rw [star_mul, star_star, ← hθ.2.2.2.1, star_star]
          _ = θ g (ω g⁻¹ g) * θ g (θ g⁻¹ x) * star (ω g g⁻¹) := by rw [hθ.2.1]
          _ = ω g g⁻¹ * x * star (ω g g⁻¹) := by rw [omega_inv_symm hω, act_inv_right hθ]
          _ = x * ω g g⁻¹ * star (ω g g⁻¹) := by rw [hω.1 g g⁻¹]
          _ = x * (ω g g⁻¹ * star (ω g g⁻¹)) := mul_assoc _ _ _
          _ = x := by rw [(hω.2.1 g g⁻¹).2, mul_one]
  · intro f₁ f₂
    induction f₁ using Finsupp.induction with
    | zero => simp [twistedMul_zero_left, twistedMul_zero_right hθ, twistedStar]
    | single_add g x f₁ _ _ ih1 =>
        rw [twistedMul_add_left, twistedStar_add hθ, twistedStar_add hθ,
          twistedMul_add_right hθ, ih1]
        congr 1
        clear ih1
        induction f₂ using Finsupp.induction with
        | zero => simp [twistedMul_zero_left, twistedMul_zero_right hθ, twistedStar]
        | single_add h y f₂ _ _ ih2 =>
            rw [twistedMul_add_right hθ, twistedStar_add hθ, twistedStar_add hθ,
              twistedMul_add_left, ih2]
            congr 1
            rw [twistedMul_single_single hθ, twistedStar_single hθ,
              twistedStar_single hθ, twistedStar_single hθ, twistedMul_single_single hθ,
              mul_inv_rev]
            congr 1
            have hmid : θ (h⁻¹ * g⁻¹) (star (x * θ g y * ω g h)) * star (ω (h⁻¹ * g⁻¹) (g * h)) =
                θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x) *
                  (θ (h⁻¹ * g⁻¹) (star (ω g h)) * star (ω (h⁻¹ * g⁻¹) (g * h))) := by
              rw [star_mul, star_mul, hθ.2.1, hθ.2.1]
              have h1 : θ (h⁻¹ * g⁻¹) (star (θ g y)) = θ h⁻¹ (star y) := by
                rw [← hθ.2.2.2.1, hθ.2.2.2.2.2, act_inv_left hθ]
              rw [h1]
              have hcomm := central_act hθ (omega_star_comm hω g h) (h⁻¹ * g⁻¹)
              calc θ (h⁻¹ * g⁻¹) (star (ω g h)) *
                      (θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x)) *
                      star (ω (h⁻¹ * g⁻¹) (g * h))
                  = (θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x)) *
                      θ (h⁻¹ * g⁻¹) (star (ω g h)) * star (ω (h⁻¹ * g⁻¹) (g * h)) := by
                      rw [hcomm]
                _ = θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x) *
                      (θ (h⁻¹ * g⁻¹) (star (ω g h)) * star (ω (h⁻¹ * g⁻¹) (g * h))) := by
                      simp only [mul_assoc]
            rw [hmid, omega_star_mul_id hθ hω g h]
            have hrhs : θ h⁻¹ (star y) * star (ω h⁻¹ h) *
                  θ h⁻¹ (θ g⁻¹ (star x) * star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹ =
                θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x) *
                  (star (ω h⁻¹ h) * θ h⁻¹ (star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹) := by
              rw [hθ.2.1, ← hθ.2.2.2.2.2 h⁻¹ g⁻¹]
              have hc1 := omega_star_comm hω h⁻¹ h (θ (h⁻¹ * g⁻¹) (star x))
              calc θ h⁻¹ (star y) * star (ω h⁻¹ h) *
                      (θ (h⁻¹ * g⁻¹) (star x) * θ h⁻¹ (star (ω g⁻¹ g))) * ω h⁻¹ g⁻¹
                  = θ h⁻¹ (star y) * (star (ω h⁻¹ h) * θ (h⁻¹ * g⁻¹) (star x)) *
                      θ h⁻¹ (star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹ := by simp only [mul_assoc]
                _ = θ h⁻¹ (star y) * (θ (h⁻¹ * g⁻¹) (star x) * star (ω h⁻¹ h)) *
                      θ h⁻¹ (star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹ := by rw [hc1]
                _ = θ h⁻¹ (star y) * θ (h⁻¹ * g⁻¹) (star x) *
                      (star (ω h⁻¹ h) * θ h⁻¹ (star (ω g⁻¹ g)) * ω h⁻¹ g⁻¹) := by
                      simp only [mul_assoc]
            exact hrhs.symm
  · intro f
    classical
    have hts : twistedStar θ ω f =
        f.support.sum fun g => Finsupp.single g⁻¹ (θ g⁻¹ (star (f g)) * star (ω g⁻¹ g)) := rfl
    have hf : f = f.support.sum fun h => Finsupp.single h (f h) := (Finsupp.sum_single f).symm
    have hprod : twistedMul θ ω (twistedStar θ ω f) f =
        f.support.sum fun g => f.support.sum fun h =>
          Finsupp.single (g⁻¹ * h)
            ((θ g⁻¹ (star (f g)) * star (ω g⁻¹ g)) * θ g⁻¹ (f h) * ω g⁻¹ h) := by
      have h0 : twistedMul θ ω (twistedStar θ ω f) f =
          twistedMul θ ω
            (f.support.sum fun g => Finsupp.single g⁻¹ (θ g⁻¹ (star (f g)) * star (ω g⁻¹ g)))
            (f.support.sum fun h => Finsupp.single h (f h)) := by
        rw [← hts, ← hf]
      rw [h0, twistedMul_finset_sum_left]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [twistedMul_finset_sum_right hθ]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact twistedMul_single_single hθ _ _ _ _
    unfold condExp
    rw [hprod]
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun g hg_mem => ?_
    rw [Finset.sum_eq_single g]
    · rw [inv_mul_cancel, if_pos rfl]
      calc θ g⁻¹ (star (f g)) * star (ω g⁻¹ g) * θ g⁻¹ (f g) * ω g⁻¹ g
          = θ g⁻¹ (star (f g)) * (star (ω g⁻¹ g) * θ g⁻¹ (f g)) * ω g⁻¹ g := by
              simp only [mul_assoc]
        _ = θ g⁻¹ (star (f g)) * (θ g⁻¹ (f g) * star (ω g⁻¹ g)) * ω g⁻¹ g := by
              rw [omega_star_comm hω g⁻¹ g]
        _ = (θ g⁻¹ (star (f g)) * θ g⁻¹ (f g)) * (star (ω g⁻¹ g) * ω g⁻¹ g) := by
              simp only [mul_assoc]
        _ = θ g⁻¹ (star (f g) * f g) := by
              rw [(hω.2.1 g⁻¹ g).1, mul_one, ← hθ.2.1]
    · intro h _ hhg
      have hne : g⁻¹ * h ≠ 1 := fun heq => hhg (inv_mul_eq_one.mp heq).symm
      rw [if_neg hne]
    · intro hg; exact absurd hg_mem hg

/-! ### Part 2: Faithful twisted left-regular representation -/

private lemma regRep_single {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (g : G) (a : A) (ξ : G → A) (h : G) :
    regRep θ ω (Finsupp.single g a) ξ h = θ h⁻¹ a * ω h⁻¹ g * ξ (g⁻¹ * h) := by
  unfold regRep
  rw [Finsupp.sum_single_index]
  simp [act_zero hθ]

private lemma regRep_add {G A : Type*} [Group G] [Ring A] [StarRing A]
    {θ : G → A → A} (hθ : IsStarAction θ) (ω : G → G → A) (f₁ f₂ : G →₀ A) (ξ : G → A) (h : G) :
    regRep θ ω (f₁ + f₂) ξ h = regRep θ ω f₁ ξ h + regRep θ ω f₂ ξ h := by
  unfold regRep
  rw [Finsupp.sum_add_index']
  · intro g; simp [act_zero hθ]
  · intro g a₁ a₂; simp [hθ.1, add_mul]

private lemma part2 {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A)
    (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) :
    (∀ g₁ g₂ : G, ∀ ξ : G → A,
      regU ω g₁ (regU ω g₂ ξ) = regA θ (ω g₁ g₂) (regU ω (g₁ * g₂) ξ)) ∧
    (∀ g : G, ∀ a : A, ∀ ξ : G → A,
      regU ω g (regA θ a ξ) = regA θ (θ g a) (regU ω g ξ)) ∧
    (∀ f₁ f₂ : G →₀ A, ∀ ξ : G → A,
      regRep θ ω (twistedMul θ ω f₁ f₂) ξ = regRep θ ω f₁ (regRep θ ω f₂ ξ)) ∧
    (∀ f : G →₀ A, (∀ ξ : G → A, regRep θ ω f ξ = 0) → f = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ ξ
    funext h
    simp only [regU, regA]
    have hinv : (g₁⁻¹ * h)⁻¹ = h⁻¹ * g₁ := by simp [mul_inv_rev]
    have harg : g₂⁻¹ * (g₁⁻¹ * h) = (g₁ * g₂)⁻¹ * h := by simp [mul_inv_rev, mul_assoc]
    rw [hinv, harg, ← mul_assoc, ← mul_assoc, hω.2.2.2 h⁻¹ g₁ g₂]
  · intro g a ξ
    funext h
    simp only [regU, regA]
    have hinv : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by simp [mul_inv_rev]
    rw [hinv, hθ.2.2.2.2.2 h⁻¹ g a, ← mul_assoc, ← mul_assoc, hω.1 h⁻¹ g]
  · intro f₁ f₂ ξ
    funext h
    induction f₁ using Finsupp.induction generalizing h with
    | zero => simp [twistedMul_zero_left, regRep]
    | single_add g₁ x f₁ _ _ ih1 =>
        rw [twistedMul_add_left, regRep_add hθ, regRep_add hθ, ih1]
        congr 1
        clear ih1
        induction f₂ using Finsupp.induction with
        | zero => simp [twistedMul_zero_right hθ, regRep]
        | single_add g₂ y f₂ _ _ ih2 =>
            have hsplit : regRep θ ω (Finsupp.single g₁ x)
                  (regRep θ ω (Finsupp.single g₂ y + f₂) ξ) h =
                regRep θ ω (Finsupp.single g₁ x) (regRep θ ω (Finsupp.single g₂ y) ξ) h +
                regRep θ ω (Finsupp.single g₁ x) (regRep θ ω f₂ ξ) h := by
              simp only [regRep_single hθ, regRep_add hθ, mul_add]
            rw [twistedMul_add_right hθ, regRep_add hθ, hsplit, ih2]
            congr 1
            rw [twistedMul_single_single hθ, regRep_single hθ, regRep_single hθ, regRep_single hθ]
            have hinv : (g₁⁻¹ * h)⁻¹ = h⁻¹ * g₁ := by simp [mul_inv_rev]
            have harg : g₂⁻¹ * (g₁⁻¹ * h) = (g₁ * g₂)⁻¹ * h := by simp [mul_inv_rev, mul_assoc]
            rw [hinv, harg]
            calc θ h⁻¹ (x * θ g₁ y * ω g₁ g₂) * ω h⁻¹ (g₁ * g₂) * ξ ((g₁ * g₂)⁻¹ * h)
                = θ h⁻¹ x * θ h⁻¹ (θ g₁ y) * (θ h⁻¹ (ω g₁ g₂) * ω h⁻¹ (g₁ * g₂)) *
                    ξ ((g₁ * g₂)⁻¹ * h) := by rw [hθ.2.1, hθ.2.1]; simp only [mul_assoc]
              _ = θ h⁻¹ x * θ h⁻¹ (θ g₁ y) * (ω h⁻¹ g₁ * ω (h⁻¹ * g₁) g₂) *
                    ξ ((g₁ * g₂)⁻¹ * h) := by rw [← hω.2.2.2 h⁻¹ g₁ g₂]
              _ = θ h⁻¹ x * (θ h⁻¹ (θ g₁ y) * ω h⁻¹ g₁) * ω (h⁻¹ * g₁) g₂ *
                    ξ ((g₁ * g₂)⁻¹ * h) := by simp only [mul_assoc]
              _ = θ h⁻¹ x * (ω h⁻¹ g₁ * θ h⁻¹ (θ g₁ y)) * ω (h⁻¹ * g₁) g₂ *
                    ξ ((g₁ * g₂)⁻¹ * h) := by rw [hω.1 h⁻¹ g₁]
              _ = θ h⁻¹ x * ω h⁻¹ g₁ * (θ (h⁻¹ * g₁) y * ω (h⁻¹ * g₁) g₂ *
                    ξ ((g₁ * g₂)⁻¹ * h)) := by rw [hθ.2.2.2.2.2]; simp only [mul_assoc]
  · intro f hrep
    classical
    let δ₁ : G → A := fun h => if h = 1 then 1 else 0
    ext g
    have h0 : regRep θ ω f δ₁ g = 0 := congr_fun (hrep δ₁) g
    unfold regRep at h0
    simp only [Finsupp.sum] at h0
    by_cases hg : g ∈ f.support
    · rw [Finset.sum_eq_single g] at h0
      · simp only [δ₁, inv_mul_cancel, ite_true, mul_one] at h0
        have h1 : θ g⁻¹ (f g) = 0 := by
          calc θ g⁻¹ (f g) = θ g⁻¹ (f g) * (ω g⁻¹ g * star (ω g⁻¹ g)) := by
                  rw [(hω.2.1 g⁻¹ g).2, mul_one]
            _ = (θ g⁻¹ (f g) * ω g⁻¹ g) * star (ω g⁻¹ g) := (mul_assoc _ _ _).symm
            _ = 0 := by rw [h0, zero_mul]
        calc f g = θ g (θ g⁻¹ (f g)) := (act_inv_right hθ g (f g)).symm
          _ = θ g 0 := by rw [h1]
          _ = 0 := act_zero hθ g
      · intro k _ hkg
        have hne : k⁻¹ * g ≠ 1 := fun heq => hkg (inv_mul_eq_one.mp heq)
        simp [δ₁, hne]
      · intro hnot; exact absurd hg hnot
    · exact Finsupp.notMem_support_iff.mp hg

/-! ### Part 3: Cocycle-independent amenability multiplier CP factorization & cohomological invariance -/

private lemma part3 {G A : Type*} [Group G] [Ring A] [StarRing A]
    (θ : G → A → A) (ω : G → G → A)
    (hθ : IsStarAction θ) (hω : IsTwistedCocycle θ ω) :
    (∀ (ξ f : G →₀ A), (∀ h a, ξ h * a = a * ξ h) →
      multOp θ ξ twistedOne = Finsupp.single (1 : G) (hsMultiplier θ ξ 1) ∧
      ∃ S : Finset G,
        S.sum (fun h =>
          twistedMul θ ω (twistedStar θ ω (factorSlice θ ξ f h)) (factorSlice θ ξ f h)) =
        multOp θ ξ (twistedMul θ ω (twistedStar θ ω f) f)) ∧
    (∀ c : G → A,
      c 1 = 1 → (∀ g a, c g * a = a * c g) →
      (∀ g, star (c g) * c g = 1 ∧ c g * star (c g) = 1) →
      let ω' := coboundaryTwist θ ω c
      IsTwistedCocycle θ ω' ∧
      (∀ f₁ f₂ : G →₀ A,
        gaugeMap c (twistedMul θ ω' f₁ f₂) =
          twistedMul θ ω (gaugeMap c f₁) (gaugeMap c f₂)) ∧
      (∀ f : G →₀ A,
        gaugeMap c (twistedStar θ ω' f) = twistedStar θ ω (gaugeMap c f)) ∧
      (∀ f : G →₀ A, condExp (gaugeMap c f) = condExp f) ∧
      (∀ f : G →₀ A, gaugeMap (fun g => star (c g)) (gaugeMap c f) = f)) := by
  constructor
  · intro ξ f hξ_cent
    constructor
    · rw [twistedOne, multOp_single, mul_one]
    · classical
      let S : Finset G := f.support.biUnion fun g => ξ.support.image fun k => g * k
      refine ⟨S, ?_⟩
      have hts : twistedStar θ ω f =
          f.support.sum fun g₁ => Finsupp.single g₁⁻¹ (θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁)) := rfl
      have hf : f = f.support.sum fun g₂ => Finsupp.single g₂ (f g₂) := (Finsupp.sum_single f).symm
      have hrhs : multOp θ ξ (twistedMul θ ω (twistedStar θ ω f) f) =
          f.support.sum fun g₁ => f.support.sum fun g₂ =>
            Finsupp.single (g₁⁻¹ * g₂)
              (hsMultiplier θ ξ (g₁⁻¹ * g₂) *
                ((θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁)) * θ g₁⁻¹ (f g₂) * ω g₁⁻¹ g₂)) := by
        have h0 : twistedMul θ ω (twistedStar θ ω f) f =
            twistedMul θ ω
              (f.support.sum fun g₁ => Finsupp.single g₁⁻¹ (θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁)))
              (f.support.sum fun g₂ => Finsupp.single g₂ (f g₂)) := by
          rw [← hts, ← hf]
        rw [h0, twistedMul_finset_sum_left, multOp_finset_sum]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [twistedMul_finset_sum_right hθ, multOp_finset_sum]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [twistedMul_single_single hθ, multOp_single]
      have hlhs : ∀ h : G,
          twistedMul θ ω (twistedStar θ ω (factorSlice θ ξ f h)) (factorSlice θ ξ f h) =
          f.support.sum fun g₁ => f.support.sum fun g₂ =>
            Finsupp.single (g₁⁻¹ * g₂)
              ((star (ξ (g₁⁻¹ * h)) * θ (g₁⁻¹ * g₂) (ξ (g₂⁻¹ * h))) *
                ((θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁)) * θ g₁⁻¹ (f g₂) * ω g₁⁻¹ g₂)) := by
        intro h
        have hslice : factorSlice θ ξ f h =
            f.support.sum fun g => Finsupp.single g (f g * θ g (ξ (g⁻¹ * h))) := rfl
        rw [hslice, twistedStar_finset_sum hθ, twistedMul_finset_sum_left]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [twistedStar_single hθ, twistedMul_finset_sum_right hθ]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [twistedMul_single_single hθ]
        congr 1
        set c₁ := ξ (g₁⁻¹ * h)
        set c₂ := ξ (g₂⁻¹ * h)
        have hst1 : θ g₁⁻¹ (star (f g₁ * θ g₁ c₁)) = star c₁ * θ g₁⁻¹ (star (f g₁)) := by
          rw [star_mul, hθ.2.1, ← hθ.2.2.2.1, act_inv_left hθ]
        have hact2 : θ g₁⁻¹ (f g₂ * θ g₂ c₂) = θ g₁⁻¹ (f g₂) * θ (g₁⁻¹ * g₂) c₂ := by
          rw [hθ.2.1, hθ.2.2.2.2.2]
        rw [hst1, hact2]
        have hcomm2 := central_act hθ (hξ_cent (g₂⁻¹ * h)) (g₁⁻¹ * g₂)
        set A₁ := θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁)
        calc star c₁ * θ g₁⁻¹ (star (f g₁)) * star (ω g₁⁻¹ g₁) *
                (θ g₁⁻¹ (f g₂) * θ (g₁⁻¹ * g₂) c₂) * ω g₁⁻¹ g₂
            = star c₁ * (A₁ * θ g₁⁻¹ (f g₂)) * θ (g₁⁻¹ * g₂) c₂ * ω g₁⁻¹ g₂ := by
                simp only [A₁, mul_assoc]
          _ = star c₁ * (A₁ * θ g₁⁻¹ (f g₂) * θ (g₁⁻¹ * g₂) c₂) * ω g₁⁻¹ g₂ := by
                simp only [mul_assoc]
          _ = star c₁ * (θ (g₁⁻¹ * g₂) c₂ * (A₁ * θ g₁⁻¹ (f g₂))) * ω g₁⁻¹ g₂ := by
                rw [← hcomm2]
          _ = (star c₁ * θ (g₁⁻¹ * g₂) c₂) * (A₁ * θ g₁⁻¹ (f g₂) * ω g₁⁻¹ g₂) := by
                simp only [mul_assoc]
      simp_rw [hlhs]
      rw [hrhs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      have hsingle_sum : ∀ (t : Finset G) (φ : G → A) (x : G),
          t.sum (fun h => Finsupp.single x (φ h)) = Finsupp.single x (t.sum φ) := by
        intro t φ x
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finsupp.single_add]
      rw [hsingle_sum, ← Finset.sum_mul]
      congr 1
      congr 1
      -- Show `S.sum (fun h => star (ξ (g₁⁻¹ * h)) * θ (g₁⁻¹ * g₂) (ξ (g₂⁻¹ * h))) = hsMultiplier θ ξ (g₁⁻¹ * g₂)`
      have hsub : ξ.support.image (fun k => g₁ * k) ⊆ S := by
        intro h hh
        exact Finset.mem_biUnion.mpr ⟨g₁, hg₁, hh⟩
      have hzero : ∀ h ∈ S, h ∉ ξ.support.image (fun k => g₁ * k) →
          star (ξ (g₁⁻¹ * h)) * θ (g₁⁻¹ * g₂) (ξ (g₂⁻¹ * h)) = 0 := by
        intro h _ hnot
        have hnotk : g₁⁻¹ * h ∉ ξ.support := by
          intro hk
          apply hnot
          exact Finset.mem_image.mpr ⟨g₁⁻¹ * h, hk, by simp⟩
        have hξ0 : ξ (g₁⁻¹ * h) = 0 := Finsupp.notMem_support_iff.mp hnotk
        simp [hξ0]
      rw [← Finset.sum_subset hsub hzero]
      rw [Finset.sum_image (fun k₁ _ k₂ _ heq => mul_left_cancel heq)]
      unfold hsMultiplier
      simp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : g₁⁻¹ * (g₁ * k) = k := by simp
      have h2 : g₂⁻¹ * (g₁ * k) = (g₁⁻¹ * g₂)⁻¹ * k := by simp [mul_inv_rev, mul_assoc]
      rw [h1, h2]
  · intro c hc1 hccent hcunit
    set ω' := coboundaryTwist θ ω c
    have hcstar_cent : ∀ g a, star (c g) * a = a * star (c g) :=
      fun g => central_star (hccent g)
    have hcact_cent : ∀ k g a, θ k (c g) * a = a * θ k (c g) :=
      fun k g => central_act hθ (hccent g) k
    have hω'_cent : ∀ g h a, ω' g h * a = a * ω' g h := by
      intro g h a
      simp only [ω', coboundaryTwist]
      calc c g * θ g (c h) * star (c (g * h)) * ω g h * a
          = c g * θ g (c h) * star (c (g * h)) * (a * ω g h) := by
              rw [mul_assoc, hω.1 g h a]
        _ = c g * θ g (c h) * (a * star (c (g * h))) * ω g h := by
              simp only [mul_assoc]; rw [← mul_assoc (star (c (g * h))) a, hcstar_cent]
              simp only [mul_assoc]
        _ = c g * (a * θ g (c h)) * star (c (g * h)) * ω g h := by
              simp only [mul_assoc]; rw [← mul_assoc (θ g (c h)) a, hcact_cent]
              simp only [mul_assoc]
        _ = a * (c g * θ g (c h) * star (c (g * h)) * ω g h) := by
              simp only [mul_assoc]; rw [← mul_assoc (c g) a, hccent]
              simp only [mul_assoc]
    have hω'_unit : ∀ g h, star (ω' g h) * ω' g h = 1 ∧ ω' g h * star (ω' g h) = 1 := by
      intro g h
      have hact_unit1 : star (θ g (c h)) * θ g (c h) = 1 := by
        rw [← hθ.2.2.2.1, ← hθ.2.1, (hcunit h).1, hθ.2.2.1]
      have hact_unit2 : θ g (c h) * star (θ g (c h)) = 1 := by
        rw [← hθ.2.2.2.1, ← hθ.2.1, (hcunit h).2, hθ.2.2.1]
      constructor
      · simp only [ω', coboundaryTwist, star_mul, star_star]
        calc star (ω g h) * (c (g * h) * (star (θ g (c h)) * star (c g))) *
              (c g * θ g (c h) * star (c (g * h)) * ω g h)
            = star (ω g h) * (c (g * h) * (star (θ g (c h)) *
                ((star (c g) * c g) * θ g (c h))) * star (c (g * h))) * ω g h := by
                simp only [mul_assoc]
          _ = star (ω g h) * (c (g * h) * (star (θ g (c h)) * θ g (c h)) * star (c (g * h))) *
                ω g h := by rw [(hcunit g).1, one_mul]
          _ = star (ω g h) * (c (g * h) * star (c (g * h))) * ω g h := by
                rw [hact_unit1, mul_one]
          _ = star (ω g h) * ω g h := by rw [(hcunit (g * h)).2, mul_one]
          _ = 1 := (hω.2.1 g h).1
      · simp only [ω', coboundaryTwist, star_mul, star_star]
        calc c g * θ g (c h) * star (c (g * h)) * ω g h *
              (star (ω g h) * (c (g * h) * (star (θ g (c h)) * star (c g))))
            = c g * θ g (c h) * star (c (g * h)) * ((ω g h * star (ω g h)) *
                (c (g * h) * (star (θ g (c h)) * star (c g)))) := by simp only [mul_assoc]
          _ = c g * θ g (c h) * ((star (c (g * h)) * c (g * h)) *
                (star (θ g (c h)) * star (c g))) := by
                rw [(hω.2.1 g h).2, one_mul]; simp only [mul_assoc]
          _ = c g * ((θ g (c h) * star (θ g (c h))) * star (c g)) := by
                rw [(hcunit (g * h)).1, one_mul]; simp only [mul_assoc]
          _ = c g * star (c g) := by rw [hact_unit2, one_mul]
          _ = 1 := (hcunit g).2
    have hω'_norm : ∀ g, ω' 1 g = 1 ∧ ω' g 1 = 1 := by
      intro g
      constructor
      · simp only [ω', coboundaryTwist, hc1, one_mul, hθ.2.2.2.2.1, (hω.2.2.1 g).1, mul_one]
        exact (hcunit g).2
      · simp only [ω', coboundaryTwist, hc1, hθ.2.2.1, mul_one, (hω.2.2.1 g).2]
        exact (hcunit g).2
    have hω'_coc : ∀ g h k, ω' g h * ω' (g * h) k = θ g (ω' h k) * ω' g (h * k) := by
      intro g h k
      simp only [ω', coboundaryTwist]
      have hmove : ∀ (u v x y : A), (∀ z, x * z = z * x) →
          (u * x) * (v * y) = u * v * (x * y) := by
        intro u v x y hx
        calc (u * x) * (v * y) = u * (x * v) * y := by simp only [mul_assoc]
          _ = u * (v * x) * y := by rw [hx v]
          _ = u * v * (x * y) := by simp only [mul_assoc]
      have hlhs : c g * θ g (c h) * star (c (g * h)) * ω g h *
            (c (g * h) * θ (g * h) (c k) * star (c (g * h * k)) * ω (g * h) k) =
          c g * θ g (c h) * θ (g * h) (c k) * star (c (g * h * k)) * (ω g h * ω (g * h) k) := by
        rw [hmove _ _ _ _ (hω.1 g h)]
        calc c g * θ g (c h) * star (c (g * h)) *
              (c (g * h) * θ (g * h) (c k) * star (c (g * h * k))) * (ω g h * ω (g * h) k)
            = c g * θ g (c h) * ((star (c (g * h)) * c (g * h)) *
                (θ (g * h) (c k) * star (c (g * h * k)))) * (ω g h * ω (g * h) k) := by
                simp only [mul_assoc]
          _ = c g * θ g (c h) * θ (g * h) (c k) * star (c (g * h * k)) *
                (ω g h * ω (g * h) k) := by
                rw [(hcunit (g * h)).1, one_mul]; simp only [mul_assoc]
      have hrhs : θ g (c h * θ h (c k) * star (c (h * k)) * ω h k) *
            (c g * θ g (c (h * k)) * star (c (g * (h * k))) * ω g (h * k)) =
          c g * θ g (c h) * θ (g * h) (c k) * star (c (g * h * k)) *
            (θ g (ω h k) * ω g (h * k)) := by
        rw [hθ.2.1, hθ.2.1, hθ.2.1, ← hθ.2.2.2.2.2 g h, ← mul_assoc g h k]
        rw [hmove _ _ _ _ (omega_act_comm hθ hω g h k)]
        have hact_star : θ g (star (c (h * k))) * θ g (c (h * k)) = 1 := by
          rw [← hθ.2.1, (hcunit (h * k)).1, hθ.2.2.1]
        calc θ g (c h) * θ (g * h) (c k) * θ g (star (c (h * k))) *
              (c g * θ g (c (h * k)) * star (c (g * h * k))) * (θ g (ω h k) * ω g (h * k))
            = ((θ g (c h) * θ (g * h) (c k) * θ g (star (c (h * k)))) * c g) *
                θ g (c (h * k)) * star (c (g * h * k)) * (θ g (ω h k) * ω g (h * k)) := by
                simp only [mul_assoc]
          _ = (c g * (θ g (c h) * θ (g * h) (c k) * θ g (star (c (h * k))))) *
                θ g (c (h * k)) * star (c (g * h * k)) * (θ g (ω h k) * ω g (h * k)) := by
                rw [← hccent g]
          _ = c g * θ g (c h) * θ (g * h) (c k) *
                (θ g (star (c (h * k))) * θ g (c (h * k))) *
                star (c (g * h * k)) * (θ g (ω h k) * ω g (h * k)) := by
                simp only [mul_assoc]
          _ = c g * θ g (c h) * θ (g * h) (c k) * star (c (g * h * k)) *
                (θ g (ω h k) * ω g (h * k)) := by
                rw [hact_star, mul_one]
      rw [hlhs, hrhs, hω.2.2.2 g h k]
    have hω'_is : IsTwistedCocycle θ ω' := ⟨hω'_cent, hω'_unit, hω'_norm, hω'_coc⟩
    refine ⟨hω'_is, ?_, ?_, ?_, ?_⟩
    · intro f₁ f₂
      induction f₁ using Finsupp.induction with
      | zero => simp [twistedMul_zero_left, gaugeMap]
      | single_add g x f₁ _ _ ih1 =>
          rw [twistedMul_add_left, gaugeMap_add, gaugeMap_add, twistedMul_add_left, ih1]
          congr 1
          clear ih1
          induction f₂ using Finsupp.induction with
          | zero => simp [twistedMul_zero_right hθ, gaugeMap]
          | single_add h y f₂ _ _ ih2 =>
              rw [twistedMul_add_right hθ, gaugeMap_add, gaugeMap_add,
                twistedMul_add_right hθ, ih2]
              congr 1
              rw [twistedMul_single_single hθ, gaugeMap_single, gaugeMap_single,
                gaugeMap_single, twistedMul_single_single hθ]
              congr 1
              simp only [ω', coboundaryTwist]
              calc x * θ g y * (c g * θ g (c h) * star (c (g * h)) * ω g h) * c (g * h)
                  = x * θ g y * (c g * θ g (c h) * star (c (g * h)) * c (g * h)) * ω g h := by
                      simp only [mul_assoc]; rw [hω.1 g h]
                _ = x * θ g y * (c g * θ g (c h)) * ω g h := by
                      rw [mul_assoc (c g * θ g (c h)), (hcunit (g * h)).1, mul_one]
                _ = x * (θ g y * c g) * θ g (c h) * ω g h := by simp only [mul_assoc]
                _ = x * (c g * θ g y) * θ g (c h) * ω g h := by rw [hccent g]
                _ = x * c g * θ g (y * c h) * ω g h := by rw [hθ.2.1]; simp only [mul_assoc]
    · intro f
      induction f using Finsupp.induction with
      | zero => simp [twistedStar, gaugeMap]
      | single_add g x f _ _ ih =>
          rw [twistedStar_add hθ, gaugeMap_add, gaugeMap_add, twistedStar_add hθ, ih]
          congr 1
          rw [twistedStar_single hθ, gaugeMap_single, gaugeMap_single, twistedStar_single hθ]
          congr 1
          simp only [ω', coboundaryTwist, inv_mul_cancel, hc1, star_one, mul_one, star_mul]
          calc θ g⁻¹ (star x) * (star (ω g⁻¹ g) * (star (θ g⁻¹ (c g)) * star (c g⁻¹))) * c g⁻¹
              = θ g⁻¹ (star x) * star (ω g⁻¹ g) * star (θ g⁻¹ (c g)) * (star (c g⁻¹) * c g⁻¹) := by
                  simp only [mul_assoc]
            _ = θ g⁻¹ (star x) * (star (ω g⁻¹ g) * θ g⁻¹ (star (c g))) := by
                  rw [(hcunit g⁻¹).1, mul_one, ← hθ.2.2.2.1, mul_assoc]
            _ = θ g⁻¹ (star x) * (θ g⁻¹ (star (c g)) * star (ω g⁻¹ g)) := by
                  rw [omega_star_comm hω g⁻¹ g]
            _ = θ g⁻¹ (star (c g) * star x) * star (ω g⁻¹ g) := by
                  have hc' := central_act hθ (hcstar_cent g) g⁻¹ (θ g⁻¹ (star x))
                  rw [← mul_assoc, ← hc', ← hθ.2.1]
    · intro f
      induction f using Finsupp.induction with
      | zero => simp [condExp, gaugeMap]
      | single_add g x f _ _ ih =>
          rw [gaugeMap_add]
          simp only [condExp, Finsupp.add_apply] at ih ⊢
          rw [ih, gaugeMap_single]
          congr 1
          by_cases hg : g = 1
          · simp [hg, hc1]
          · simp [hg]
    · intro f
      induction f using Finsupp.induction with
      | zero => simp [gaugeMap]
      | single_add g x f _ _ ih =>
          rw [gaugeMap_add, gaugeMap_add, ih, gaugeMap_single, gaugeMap_single,
            mul_assoc, (hcunit g).2, mul_one]

/-! ### Part 4: Concrete non-commutative amenable benchmark on `V₄` over `ℂ` -/

private lemma part4 :
    let θ_triv : V4 → ℂ → ℂ := fun _ z => z
    let ξ_unif : V4 →₀ ℂ :=
      Finsupp.single V4.e (1 / 2 : ℂ) + Finsupp.single V4.a (1 / 2 : ℂ) +
      Finsupp.single V4.b (1 / 2 : ℂ) + Finsupp.single V4.c (1 / 2 : ℂ)
    IsStarAction θ_triv ∧
    IsTwistedCocycle θ_triv omegaV4 ∧
    twistedMul θ_triv omegaV4 (Finsupp.single V4.b (1 : ℂ)) (Finsupp.single V4.a (1 : ℂ)) ≠
      twistedMul θ_triv omegaV4 (Finsupp.single V4.a (1 : ℂ)) (Finsupp.single V4.b (1 : ℂ)) ∧
    (∀ g : V4, hsMultiplier θ_triv ξ_unif g = 1) ∧
    (∀ f : V4 →₀ ℂ, multOp θ_triv ξ_unif f = f) := by
  intro θ_triv ξ_unif
  have hθ : IsStarAction θ_triv :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have hω : IsTwistedCocycle θ_triv omegaV4 := by
    refine ⟨fun g h a => mul_comm _ _, ?_, ?_, ?_⟩
    · intro g h
      cases g <;> cases h <;> simp [omegaV4]
    · intro g
      cases g <;> simp [omegaV4]
    · intro g h k
      change omegaV4 g h * omegaV4 (V4.mul g h) k = omegaV4 h k * omegaV4 g (V4.mul h k)
      cases g <;> cases h <;> cases k <;> norm_num [omegaV4, V4.mul]
  have hnoncomm :
      twistedMul θ_triv omegaV4 (Finsupp.single V4.b (1 : ℂ)) (Finsupp.single V4.a (1 : ℂ)) ≠
        twistedMul θ_triv omegaV4 (Finsupp.single V4.a (1 : ℂ)) (Finsupp.single V4.b (1 : ℂ)) := by
    rw [twistedMul_single_single hθ, twistedMul_single_single hθ]
    intro heq
    have hc := congr_arg (fun f : V4 →₀ ℂ => f V4.c) heq
    have hba : V4.b * V4.a = V4.c := rfl
    have hab : V4.a * V4.b = V4.c := rfl
    rw [hba, hab] at hc
    simp only [Finsupp.single_eq_same, θ_triv, omegaV4, one_mul] at hc
    have h2 : (2 : ℂ) = 0 := by
      calc (2 : ℂ) = 1 - (-1) := by norm_num
        _ = 1 - 1 := by rw [hc]
        _ = 0 := sub_self 1
    exact two_ne_zero h2
  have hξ_val : ∀ x : V4, ξ_unif x = (1 / 2 : ℂ) := by
    intro x
    cases x <;> simp [ξ_unif]
  have hmult : ∀ g : V4, hsMultiplier θ_triv ξ_unif g = 1 := by
    intro g
    have hsupp : ξ_unif.support = {V4.e, V4.a, V4.b, V4.c} := by
      ext x
      simp only [Finsupp.mem_support_iff, hξ_val, Finset.mem_insert, Finset.mem_singleton]
      cases x <;> simp
    unfold hsMultiplier
    rw [Finsupp.sum, hsupp]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hξ_val, θ_triv, reduceCtorEq, or_self, not_false_eq_true]
    norm_num
  have hmultOp : ∀ f : V4 →₀ ℂ, multOp θ_triv ξ_unif f = f := by
    intro f
    induction f using Finsupp.induction with
    | zero => simp [multOp]
    | single_add g x f _ _ ih =>
        rw [multOp_add, multOp_single, hmult g, one_mul, ih]
  exact ⟨hθ, hω, hnoncomm, hmult, hmultOp⟩

end OMA.P_mo_255428

theorem OMA.solution : type_of% @OMA.S_mo_255428.main :=
  ⟨fun θ ω hθ hω => OMA.P_mo_255428.part1 θ ω hθ hω,
   fun θ ω hθ hω => OMA.P_mo_255428.part2 θ ω hθ hω,
   fun θ ω hθ hω => OMA.P_mo_255428.part3 θ ω hθ hω,
   OMA.P_mo_255428.part4⟩
