import OMAStatements.S_mo_336973

/-
Crux. For every field K in which 2 and 3 are nonzero, and all b, t, u in K
with t³ = b * u and u, u + 1, u - 8 nonzero, put
  x₁ = t * (-(5*u + 32)) / (2^4 * (u + 1)),
  x₂ = t * (5*u - 4) / (3^2 * u),
  y = 2^6 * (u + 1)^2 / (3^3 * u * (u - 8)).
Then (x₁^3 + b) * y^2 + x₂^3 + b = 0.
-/

private theorem kummer_param_identity {K : Type*} [Field K] (b t u : K)
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (ht : t ^ 3 = b * u)
    (hu : u ≠ 0) (hu₁ : u + 1 ≠ 0) (hu₈ : u - 8 ≠ 0) :
    ((t * (-(5 * u + 32)) / (2 ^ 4 * (u + 1))) ^ 3 + b) *
      (2 ^ 6 * (u + 1) ^ 2 / (3 ^ 3 * u * (u - 8))) ^ 2 +
      (t * (5 * u - 4) / (3 ^ 2 * u)) ^ 3 + b = 0 := by
  simp only [div_pow, mul_pow, ht]
  field_simp [h₂, h₃, hu, hu₁, hu₈] <;> ring

private theorem aeval_X_ne_zero_of_eval_zero {K : Type*} [Field K] (P : Polynomial K)
    (hP : Polynomial.eval 0 P ≠ 0) :
    Polynomial.aeval (RatFunc.X : RatFunc K) P ≠ 0 := by
  rw [RatFunc.aeval_X_left_eq_algebraMap]
  intro h
  have hzero : P = 0 := (RatFunc.algebraMap_injective K) (by simpa using h)
  exact hP (by simp [hzero])

theorem OMA.solution : type_of% @OMA.S_mo_336973.main := by
  intro p _ hp₃ hp₄ b hb _
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))
  have h₂K : (2 : ZMod p) ≠ 0 := hsmall 2 (by decide) (by omega)
  have h₃K : (3 : ZMod p) ≠ 0 := hsmall 3 (by decide) (by omega)
  have hcast (n : ℕ) (hn : (n : ZMod p) ≠ 0) : (n : RatFunc (ZMod p)) ≠ 0 := by
    intro hz
    exact hn ((algebraMap (ZMod p) (RatFunc (ZMod p))).injective (by simpa using hz))
  have h₂ : (2 : RatFunc (ZMod p)) ≠ 0 := hcast 2 h₂K
  have h₃ : (3 : RatFunc (ZMod p)) ≠ 0 := hcast 3 h₃K
  let t : RatFunc (ZMod p) := RatFunc.X
  let B := algebraMap (ZMod p) (RatFunc (ZMod p)) b
  let u := t ^ 3 / B
  have hB : B ≠ 0 := by
    intro h
    exact hb ((algebraMap (ZMod p) (RatFunc (ZMod p))).injective (by simpa [B] using h))
  have ht : t ^ 3 = B * u := by
    dsimp only [u]
    field_simp [hB] <;> ring
  have ht₀ : t ≠ 0 := by
    change (RatFunc.X : RatFunc (ZMod p)) ≠ 0
    rw [← RatFunc.algebraMap_X]
    intro h
    exact Polynomial.X_ne_zero ((RatFunc.algebraMap_injective (ZMod p)) (by simpa using h))
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero 3 ht₀) hB

  let U : Polynomial (ZMod p) := Polynomial.X ^ 3 * Polynomial.C b⁻¹
  let φ : Polynomial (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) := Polynomial.aeval t
  have hφ (P : Polynomial (ZMod p)) (hP : Polynomial.eval 0 P ≠ 0) : φ P ≠ 0 :=
    aeval_X_ne_zero_of_eval_zero P hP
  have hU : φ U = u := by
    simp [φ, U, u, t, B, div_eq_mul_inv] <;> ring
  have hU₀ : Polynomial.eval 0 U = 0 := by simp [U]
  have h₄K : (4 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 2 h₂K using 1 <;> norm_num
  have h₈K : (8 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 3 h₂K using 1 <;> norm_num
  have h₃₂K : (32 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 5 h₂K using 1 <;> norm_num
  have hu₁ : u + 1 ≠ 0 := by
    simpa only [map_add, map_one, hU] using
      hφ (U + 1) (by simp [hU₀])
  have hu₈ : u - 8 ≠ 0 := by
    simpa only [map_sub, map_ofNat, hU] using hφ (U - 8) (by simp [hU₀, h₈K])
  have hu₃₂ : 5 * u + 32 ≠ 0 := by
    simpa only [map_add, map_mul, map_ofNat, hU] using
      hφ (5 * U + 32) (by simp [hU₀, h₃₂K])
  have hu₄ : 5 * u - 4 ≠ 0 := by
    simpa only [map_sub, map_mul, map_ofNat, hU] using hφ (5 * U - 4) (by simp [hU₀, h₄K])
  have hpoly : (5 * u + 280) * u + 32 ≠ 0 := by
    simpa only [map_add, map_mul, map_ofNat, hU] using
      hφ ((5 * U + 280) * U + 32) (by simp [hU₀, h₃₂K])

  let x₁ := t * (-(5 * u + 32)) / (2 ^ 4 * (u + 1))
  let x₂ := t * (5 * u - 4) / (3 ^ 2 * u)
  let y := 2 ^ 6 * (u + 1) ^ 2 / (3 ^ 3 * u * (u - 8))
  refine ⟨x₁, x₂, y, kummer_param_identity B t u h₂ h₃ ht hu hu₁ hu₈, ?_⟩

  -- Two quadratic equations for u recover it linearly from x₂ / x₁ and y.
  let r := -(3 ^ 2) * x₂ / (2 ^ 4 * x₁)
  let s := 3 ^ 3 * y / 2 ^ 6
  let A := (s - 1) * (32 * r - 1) + (5 * r - 5) * (8 * s + 2)
  let D := 4 * s + 5 * r - 9
  have hx₁den : 2 ^ 4 * (u + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 4 h₂) hu₁
  have hx₁₀ : x₁ ≠ 0 := div_ne_zero (mul_ne_zero ht₀ (neg_ne_zero.mpr hu₃₂)) hx₁den
  have hx₁eq : x₁ * (2 ^ 4 * (u + 1)) = t * (-(5 * u + 32)) :=
    div_mul_cancel₀ _ hx₁den
  have hx₂eq : x₂ * (3 ^ 2 * u) = t * (5 * u - 4) :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 h₃) hu)
  have hyeq : y * (3 ^ 3 * u * (u - 8)) = 2 ^ 6 * (u + 1) ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₃) hu) hu₈)
  have hreq : r * (2 ^ 4 * x₁) = -(3 ^ 2) * x₂ :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 4 h₂) hx₁₀)
  have hseq : s * 2 ^ 6 = 3 ^ 3 * y := div_mul_cancel₀ _ (pow_ne_zero 6 h₂)
  have hr : r * (u * (5 * u + 32)) = (5 * u - 4) * (u + 1) := by
    apply mul_right_cancel₀ ht₀
    linear_combination -(u * (u + 1)) * hreq + (r * u) * hx₁eq + (u + 1) * hx₂eq
  have hs : s * (u * (u - 8)) = (u + 1) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 h₂)
    linear_combination (u * (u - 8)) * hseq + hyeq
  have hr' : (5 * r - 5) * u ^ 2 + (32 * r - 1) * u + 4 = 0 := by
    linear_combination hr
  have hs' : (s - 1) * u ^ 2 - (8 * s + 2) * u - 1 = 0 := by
    linear_combination hs
  have hlin : A * u + D = 0 := by
    dsimp only [A, D]
    linear_combination (s - 1) * hr' - (5 * r - 5) * hs'
  have hD : D * (u * (u - 8) * (5 * u + 32)) = 9 * ((5 * u + 280) * u + 32) := by
    dsimp only [D]
    linear_combination (5 * (u - 8)) * hr + (4 * (5 * u + 32)) * hs
  have h₉ : (9 : RatFunc (ZMod p)) ≠ 0 := by
    convert pow_ne_zero 2 h₃ using 1 <;> norm_num
  have hD₀ : D ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hD
    exact (mul_ne_zero h₉ hpoly) hD.symm
  have hA : A ≠ 0 := by
    intro hz
    exact hD₀ (by simpa [hz] using hlin)
  have recoverU : u = -D / A := (eq_div_iff hA).2 (by linear_combination hlin)
  have recoverT : t = 3 ^ 2 * x₂ * u / (5 * u - 4) :=
    (eq_div_iff hu₄).2 (by linear_combination -hx₂eq)

  let S := IntermediateField.adjoin (ZMod p) ({x₁, x₂, y} : Set (RatFunc (ZMod p)))
  have hx₁ : x₁ ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
  have hx₂ : x₂ ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
  have hy : y ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
  have hnum (n : ℕ) : (n : RatFunc (ZMod p)) ∈ S := natCast_mem S n
  have hrS : r ∈ S := S.div_mem (S.mul_mem (S.neg_mem (S.pow_mem (hnum 3) 2)) hx₂)
    (S.mul_mem (S.pow_mem (hnum 2) 4) hx₁)
  have hsS : s ∈ S := S.div_mem (S.mul_mem (S.pow_mem (hnum 3) 3) hy) (S.pow_mem (hnum 2) 6)
  have hAS : A ∈ S := S.add_mem
    (S.mul_mem (S.sub_mem hsS S.one_mem) (S.sub_mem (S.mul_mem (hnum 32) hrS) S.one_mem))
    (S.mul_mem (S.sub_mem (S.mul_mem (hnum 5) hrS) (hnum 5))
      (S.add_mem (S.mul_mem (hnum 8) hsS) (hnum 2)))
  have hDS : D ∈ S := S.sub_mem
    (S.add_mem (S.mul_mem (hnum 4) hsS) (S.mul_mem (hnum 5) hrS)) (hnum 9)
  have huS : u ∈ S := by
    rw [recoverU]
    exact S.div_mem (S.neg_mem hDS) hAS
  have htS : t ∈ S := by
    rw [recoverT]
    exact S.div_mem (S.mul_mem (S.mul_mem (S.pow_mem (hnum 3) 2) hx₂) huS)
      (S.sub_mem (S.mul_mem (hnum 5) huS) (hnum 4))
  have hle : IntermediateField.adjoin (ZMod p) ({t} : Set (RatFunc (ZMod p))) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rw [Set.singleton_subset_iff]
      exact htS)
  rw [show IntermediateField.adjoin (ZMod p) ({t} : Set (RatFunc (ZMod p))) = ⊤ from
    RatFunc.adjoin_X] at hle
  exact top_unique hle
