import OMAStatements.S_mo_428350
import Mathlib.Tactic.Ring

open OMA.S_mo_428350

namespace OMA_Helpers

section CrossedProduct

variable {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]

private lemma crossedMul_single_single (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (g h : G) (a b : E) :
    crossedMul τ c (Finsupp.single g a) (Finsupp.single h b) =
      Finsupp.single (g * h) (a * τ g b * (c g h : E)) := by
  unfold crossedMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

private lemma crossedMul_zero_left (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ) (y : G →₀ E) :
    crossedMul τ c 0 y = 0 := by
  unfold crossedMul
  simp

private lemma crossedMul_zero_right (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ) (x : G →₀ E) :
    crossedMul τ c x 0 = 0 := by
  unfold crossedMul
  simp

private lemma crossedMul_add_left (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (x₁ x₂ y : G →₀ E) :
    crossedMul τ c (x₁ + x₂) y = crossedMul τ c x₁ y + crossedMul τ c x₂ y := by
  unfold crossedMul
  rw [Finsupp.sum_add_index']
  · intro g
    simp
  · intro g a₁ a₂
    rw [← Finsupp.sum_add]
    congr 1
    ext h b
    simp [add_mul, Finsupp.single_add]

private lemma crossedMul_add_right (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (x y₁ y₂ : G →₀ E) :
    crossedMul τ c x (y₁ + y₂) = crossedMul τ c x y₁ + crossedMul τ c x y₂ := by
  unfold crossedMul
  rw [← Finsupp.sum_add]
  congr 1
  ext g a
  rw [Finsupp.sum_add_index']
  · intro h
    simp
  · intro h b₁ b₂
    simp [map_add, mul_add, add_mul, Finsupp.single_add]

private lemma crossedMul_smul_left (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (e : E) (x y : G →₀ E) :
    crossedMul τ c (e • x) y = e • crossedMul τ c x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [crossedMul_zero_left]
  | add x₁ x₂ h₁ h₂ => rw [smul_add, crossedMul_add_left, crossedMul_add_left, h₁, h₂, smul_add]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [crossedMul_zero_right]
    | add y₁ y₂ h₁ h₂ => rw [crossedMul_add_right, crossedMul_add_right, h₁, h₂, smul_add]
    | single h b =>
      rw [Finsupp.smul_single, crossedMul_single_single, crossedMul_single_single,
        Finsupp.smul_single]
      congr 1
      simp only [smul_eq_mul]
      ring

private lemma crossedMul_smul_right_alg (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (t : F) (x y : G →₀ E) :
    crossedMul τ c x ((algebraMap F E t) • y) = (algebraMap F E t) • crossedMul τ c x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [crossedMul_zero_left]
  | add x₁ x₂ h₁ h₂ => rw [crossedMul_add_left, crossedMul_add_left, h₁, h₂, smul_add]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [crossedMul_zero_right]
    | add y₁ y₂ h₁ h₂ => rw [smul_add, crossedMul_add_right, crossedMul_add_right, h₁, h₂, smul_add]
    | single h b =>
      rw [Finsupp.smul_single, crossedMul_single_single, crossedMul_single_single,
        Finsupp.smul_single]
      congr 1
      simp only [smul_eq_mul, map_mul, AlgEquiv.commutes]
      ring

private lemma crossedMul_assoc (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) (x y z : G →₀ E) :
    crossedMul τ c (crossedMul τ c x y) z = crossedMul τ c x (crossedMul τ c y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [crossedMul_zero_left]
  | add x₁ x₂ h₁ h₂ => simp [crossedMul_add_left, h₁, h₂]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [crossedMul_zero_left, crossedMul_zero_right]
    | add y₁ y₂ h₁ h₂ => simp [crossedMul_add_left, crossedMul_add_right, h₁, h₂]
    | single h b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [crossedMul_zero_right]
      | add z₁ z₂ h₁ h₂ => simp [crossedMul_add_right, h₁, h₂]
      | single k d =>
        rw [crossedMul_single_single, crossedMul_single_single,
          crossedMul_single_single, crossedMul_single_single, mul_assoc]
        congr 1
        have hτ : τ (g * h) d = τ g (τ h d) := by
          rw [map_mul]
          rfl
        have hcoc := hc g h k
        simp only [map_mul, hτ]
        calc
          a * τ g b * (c g h : E) * τ g (τ h d) * (c (g * h) k : E)
              = a * τ g b * τ g (τ h d) * ((c (g * h) k : E) * (c g h : E)) := by ring
          _ = a * τ g b * τ g (τ h d) * (τ g (c h k : E) * (c g (h * k) : E)) := by rw [← hcoc]
          _ = a * (τ g b * τ g (τ h d) * τ g (c h k : E)) * (c g (h * k) : E) := by ring

private lemma cocycle_one_left (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) (k : G) :
    (c 1 k : E) = (c 1 1 : E) := by
  have h := hc 1 1 k
  simp only [map_one, AlgEquiv.one_apply, one_mul] at h
  exact mul_left_cancel₀ (c 1 k).ne_zero (by simpa [mul_comm] using h)

private lemma cocycle_one_right (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) (g : G) :
    (c g 1 : E) = τ g (c 1 1 : E) := by
  have h := hc g 1 1
  simp only [mul_one] at h
  exact (mul_right_cancel₀ (c g 1).ne_zero h).symm

private lemma crossedMul_one_left (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) (x : G →₀ E) :
    crossedMul τ c (crossedOne c) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact crossedMul_zero_right τ c _
  | add x₁ x₂ h₁ h₂ => rw [crossedMul_add_right, h₁, h₂]
  | single h b =>
    unfold crossedOne
    rw [crossedMul_single_single, one_mul, map_one, AlgEquiv.one_apply, cocycle_one_left τ c hc h]
    congr 1
    calc
      (((c 1 1)⁻¹ : Eˣ) : E) * b * (c 1 1 : E)
          = b * ((((c 1 1)⁻¹ : Eˣ) : E) * (c 1 1 : E)) := by ring
      _ = b * 1 := by rw [Units.inv_mul]
      _ = b := mul_one b

private lemma crossedMul_one_right (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) (x : G →₀ E) :
    crossedMul τ c x (crossedOne c) = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact crossedMul_zero_left τ c _
  | add x₁ x₂ h₁ h₂ => rw [crossedMul_add_left, h₁, h₂]
  | single g a =>
    unfold crossedOne
    rw [crossedMul_single_single, mul_one, cocycle_one_right τ c hc g]
    congr 1
    have hinv : τ g (((c 1 1)⁻¹ : Eˣ) : E) * τ g (c 1 1 : E) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc
      a * τ g (((c 1 1)⁻¹ : Eˣ) : E) * τ g (c 1 1 : E)
          = a * (τ g (((c 1 1)⁻¹ : Eˣ) : E) * τ g (c 1 1 : E)) := by ring
      _ = a * 1 := by rw [hinv]
      _ = a := mul_one a

private noncomputable def crossedRing (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) : Ring (G →₀ E) :=
  { (inferInstance : AddCommGroup (G →₀ E)) with
    mul := crossedMul τ c
    one := crossedOne c
    left_distrib := crossedMul_add_right τ c
    right_distrib := crossedMul_add_left τ c
    zero_mul := crossedMul_zero_left τ c
    mul_zero := crossedMul_zero_right τ c
    mul_assoc := crossedMul_assoc τ c hc
    one_mul := crossedMul_one_left τ c hc
    mul_one := crossedMul_one_right τ c hc }

private noncomputable def crossedAlgebra (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (hc : IsTwoCocycle τ c) :
    @Algebra F (G →₀ E) _ (crossedRing τ c hc).toSemiring := by
  letI r : Ring (G →₀ E) := crossedRing τ c hc
  refine
    { smul := fun t x => (algebraMap F E t) • x
      algebraMap :=
        { toFun := fun t => (algebraMap F E t) • crossedOne c
          map_one' := by
            show (algebraMap F E 1) • crossedOne c = crossedOne c
            simp
          map_mul' := fun t₁ t₂ => by
            show (algebraMap F E (t₁ * t₂)) • crossedOne c =
              crossedMul τ c ((algebraMap F E t₁) • crossedOne c)
                ((algebraMap F E t₂) • crossedOne c)
            rw [crossedMul_smul_left, crossedMul_smul_right_alg,
              crossedMul_one_left τ c hc, map_mul, mul_smul]
          map_zero' := by
            show (algebraMap F E 0) • crossedOne c = 0
            simp
          map_add' := fun t₁ t₂ => by
            show (algebraMap F E (t₁ + t₂)) • crossedOne c =
              (algebraMap F E t₁) • crossedOne c + (algebraMap F E t₂) • crossedOne c
            rw [map_add, add_smul] }
      commutes' := fun t x => by
        show crossedMul τ c ((algebraMap F E t) • crossedOne c) x =
          crossedMul τ c x ((algebraMap F E t) • crossedOne c)
        rw [crossedMul_smul_left, crossedMul_one_left τ c hc,
          crossedMul_smul_right_alg, crossedMul_one_right τ c hc]
      smul_def' := fun t x => by
        show (algebraMap F E t) • x = crossedMul τ c ((algebraMap F E t) • crossedOne c) x
        rw [crossedMul_smul_left, crossedMul_one_left τ c hc] }

private noncomputable def scaleMap (α : G → Eˣ) (x : G →₀ E) : G →₀ E :=
  x.sum fun g a => Finsupp.single g (a * (α g : E))

private lemma scaleMap_single (α : G → Eˣ) (g : G) (a : E) :
    scaleMap α (Finsupp.single g a) = Finsupp.single g (a * (α g : E)) := by
  unfold scaleMap
  rw [Finsupp.sum_single_index]
  simp

private lemma scaleMap_zero (α : G → Eˣ) : scaleMap α (0 : G →₀ E) = 0 := by
  unfold scaleMap
  simp

private lemma scaleMap_add (α : G → Eˣ) (x y : G →₀ E) :
    scaleMap α (x + y) = scaleMap α x + scaleMap α y := by
  unfold scaleMap
  rw [Finsupp.sum_add_index']
  · intro g
    simp
  · intro g a₁ a₂
    simp [add_mul, Finsupp.single_add]

private lemma scaleMap_smul (α : G → Eˣ) (e : E) (x : G →₀ E) :
    scaleMap α (e • x) = e • scaleMap α x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scaleMap_zero]
  | add x₁ x₂ h₁ h₂ => simp [smul_add, scaleMap_add, h₁, h₂]
  | single g a =>
    rw [Finsupp.smul_single, scaleMap_single, scaleMap_single, Finsupp.smul_single]
    congr 1
    simp only [smul_eq_mul]
    ring

private lemma scaleMap_inv_left (α : G → Eˣ) (x : G →₀ E) :
    scaleMap (fun g => (α g)⁻¹) (scaleMap α x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scaleMap_zero]
  | add x₁ x₂ h₁ h₂ => simp [scaleMap_add, h₁, h₂]
  | single g a =>
    rw [scaleMap_single, scaleMap_single]
    congr 1
    rw [mul_assoc, Units.mul_inv, mul_one]

private lemma scaleMap_inv_right (α : G → Eˣ) (x : G →₀ E) :
    scaleMap α (scaleMap (fun g => (α g)⁻¹) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [scaleMap_zero]
  | add x₁ x₂ h₁ h₂ => simp [scaleMap_add, h₁, h₂]
  | single g a =>
    rw [scaleMap_single, scaleMap_single]
    congr 1
    rw [mul_assoc, Units.inv_mul, mul_one]

private lemma scaleMap_mul (τ : G →* (E ≃ₐ[F] E)) (c c' : G → G → Eˣ) (α : G → Eˣ)
    (hcohom : ∀ g h : G, (c' g h : E) =
      (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E))
    (x y : G →₀ E) :
    scaleMap α (crossedMul τ c' x y) = crossedMul τ c (scaleMap α x) (scaleMap α y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [crossedMul_zero_left, scaleMap_zero]
  | add x₁ x₂ h₁ h₂ => simp [crossedMul_add_left, scaleMap_add, h₁, h₂]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [crossedMul_zero_right, scaleMap_zero]
    | add y₁ y₂ h₁ h₂ => simp [crossedMul_add_right, scaleMap_add, h₁, h₂]
    | single h b =>
      rw [crossedMul_single_single, scaleMap_single, scaleMap_single, scaleMap_single,
        crossedMul_single_single, hcohom g h, map_mul]
      congr 1
      have hcancel : (((α (g * h))⁻¹ : Eˣ) : E) * (α (g * h) : E) = 1 := Units.inv_mul _
      calc
        a * τ g b * ((α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E)) *
            (α (g * h) : E)
            = a * (α g : E) * (τ g b * τ g (α h : E)) * (c g h : E) *
                ((((α (g * h))⁻¹ : Eˣ) : E) * (α (g * h) : E)) := by ring
        _ = a * (α g : E) * (τ g b * τ g (α h : E)) * (c g h : E) * 1 := by rw [hcancel]
        _ = a * (α g : E) * (τ g b * τ g (α h : E)) * (c g h : E) := mul_one _

private lemma scaleMap_one (τ : G →* (E ≃ₐ[F] E)) (c c' : G → G → Eˣ) (α : G → Eˣ)
    (hcohom : ∀ g h : G, (c' g h : E) =
      (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E)) :
    scaleMap α (crossedOne c') = crossedOne c := by
  unfold crossedOne
  rw [scaleMap_single]
  congr 1
  have h11 : (c' 1 1 : E) = (α 1 : E) * (c 1 1 : E) := by
    have h := hcohom 1 1
    simp only [map_one, AlgEquiv.one_apply, one_mul] at h
    calc
      (c' 1 1 : E)
          = (α 1 : E) * ((α 1 : E) * (((α 1)⁻¹ : Eˣ) : E)) * (c 1 1 : E) := by
            rw [h]; ring
      _ = (α 1 : E) * 1 * (c 1 1 : E) := by rw [Units.mul_inv]
      _ = (α 1 : E) * (c 1 1 : E) := by ring
  apply mul_right_cancel₀ (c 1 1).ne_zero
  calc
    (((c' 1 1)⁻¹ : Eˣ) : E) * (α 1 : E) * (c 1 1 : E)
        = (((c' 1 1)⁻¹ : Eˣ) : E) * ((α 1 : E) * (c 1 1 : E)) := by ring
    _ = (((c' 1 1)⁻¹ : Eˣ) : E) * (c' 1 1 : E) := by rw [← h11]
    _ = 1 := Units.inv_mul _
    _ = (((c 1 1)⁻¹ : Eˣ) : E) * (c 1 1 : E) := (Units.inv_mul _).symm

private noncomputable def mkAlgEquiv {F R₁ R₂ : Type} [CommSemiring F]
    [Semiring R₁] [Semiring R₂] [Algebra F R₁] [Algebra F R₂]
    (toFun : R₁ → R₂) (invFun : R₂ → R₁)
    (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y)
    (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (commutes' : ∀ t, toFun (algebraMap F R₁ t) = algebraMap F R₂ t) :
    R₁ ≃ₐ[F] R₂ :=
  { toFun, invFun, left_inv, right_inv, map_mul', map_add', commutes' }

end CrossedProduct

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_428350.main := by
  intro F E G _ _ _ _ τ c hc
  refine ⟨OMA_Helpers.crossedRing τ c hc, OMA_Helpers.crossedAlgebra τ c hc, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  · intro c' α hcohom r' a' hAlg'
    rcases hAlg' with ⟨hadd', hzero', hmul', hone', hsmul'⟩
    let r := OMA_Helpers.crossedRing τ c hc
    let a := OMA_Helpers.crossedAlgebra τ c hc
    refine ⟨@OMA_Helpers.mkAlgEquiv F (G →₀ E) (G →₀ E) _ r'.toSemiring r.toSemiring a' a
      (OMA_Helpers.scaleMap α)
      (OMA_Helpers.scaleMap (fun g => (α g)⁻¹))
      (OMA_Helpers.scaleMap_inv_left α)
      (OMA_Helpers.scaleMap_inv_right α)
      (fun x y => by
        show OMA_Helpers.scaleMap α (r'.mul x y) =
          r.mul (OMA_Helpers.scaleMap α x) (OMA_Helpers.scaleMap α y)
        rw [hmul']
        exact OMA_Helpers.scaleMap_mul τ c c' α hcohom x y)
      (fun x y => by
        show OMA_Helpers.scaleMap α (r'.add x y) =
          r.add (OMA_Helpers.scaleMap α x) (OMA_Helpers.scaleMap α y)
        rw [hadd']
        exact OMA_Helpers.scaleMap_add α x y)
      (fun t => by
        have h1 : @algebraMap F (G →₀ E) _ r'.toSemiring a' t =
            (algebraMap F E t) • crossedOne c' := by
          have hdef := @Algebra.smul_def F (G →₀ E) _ r'.toSemiring a' t r'.one
          have hmul1 : @HMul.hMul _ _ _ (@instHMul _ r'.toMul)
              (@algebraMap F (G →₀ E) _ r'.toSemiring a' t) r'.one =
              @algebraMap F (G →₀ E) _ r'.toSemiring a' t :=
            @mul_one _ r'.toMonoid.toMulOneClass _
          rw [hmul1] at hdef
          rw [← hdef]
          change a'.smul t r'.one = (algebraMap F E t) • crossedOne c'
          rw [hsmul', hone']
        rw [h1]
        show OMA_Helpers.scaleMap α ((algebraMap F E t) • crossedOne c') =
          (algebraMap F E t) • crossedOne c
        rw [OMA_Helpers.scaleMap_smul, OMA_Helpers.scaleMap_one τ c c' α hcohom]), ?_⟩
    intro g x
    exact OMA_Helpers.scaleMap_single α g x
