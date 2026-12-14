import OMAStatements.S_mo_505965

/-!
# Simplicity of PSp(4, F) for finite fields F with |F| ≠ 2

We prove that for any finite field `F`, `PSp(4, F)` is simple if and only if
`|F| ≠ 2`. For `|F| ≠ 2`, we apply Iwasawa's simplicity criterion to the action
of `PSp(4, F)` on `ℙ³(F)` with root subgroups of symplectic transvections,
and prove that `Sp(4, F)` is perfect. For `|F| = 2`, we construct a nontrivial
sign homomorphism from `PSp(4, F)` to `ℤˣ` via its action on the six
non-degenerate quadratic forms of Arf invariant `1` polarizing to `ω`.
-/

namespace OMA.Proof_mo_505965

open Matrix
open scoped Pointwise commutatorElement

abbrev V (F : Type) := (Fin 2 ⊕ Fin 2) → F
abbrev Sp4 (F : Type) [CommRing F] := Matrix.symplecticGroup (Fin 2) F

section SymplecticForm

variable {F : Type} [CommRing F]

/-- The standard symplectic bilinear form on `V F`. -/
def ω (u v : V F) : F := dotProduct u (Matrix.J (Fin 2) F *ᵥ v)

theorem ω_eq (u v : V F) :
    ω u v = u (Sum.inl 0) * (-v (Sum.inr 0)) + u (Sum.inl 1) * (-v (Sum.inr 1)) +
      u (Sum.inr 0) * v (Sum.inl 0) + u (Sum.inr 1) * v (Sum.inl 1) := by
  unfold ω Matrix.J
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply]
  norm_num
  ring

theorem ω_self (u : V F) : ω u u = 0 := by
  rw [ω_eq]; ring

theorem ω_skew (u v : V F) : ω v u = -ω u v := by
  rw [ω_eq, ω_eq]; ring

theorem ω_add_left (u₁ u₂ v : V F) : ω (u₁ + u₂) v = ω u₁ v + ω u₂ v := by
  simp only [ω, add_dotProduct]

theorem ω_add_right (u v₁ v₂ : V F) : ω u (v₁ + v₂) = ω u v₁ + ω u v₂ := by
  simp only [ω, Matrix.mulVec_add, dotProduct_add]

theorem ω_sub_left (u₁ u₂ v : V F) : ω (u₁ - u₂) v = ω u₁ v - ω u₂ v := by
  rw [ω_eq, ω_eq, ω_eq]; simp; ring

theorem ω_sub_right (u v₁ v₂ : V F) : ω u (v₁ - v₂) = ω u v₁ - ω u v₂ := by
  rw [ω_eq, ω_eq, ω_eq]; simp; ring

theorem ω_smul_left (c : F) (u v : V F) : ω (c • u) v = c * ω u v := by
  simp only [ω, smul_dotProduct, smul_eq_mul]

theorem ω_smul_right (c : F) (u v : V F) : ω u (c • v) = c * ω u v := by
  simp only [ω, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp] theorem ω_zero_left (v : V F) : ω 0 v = 0 := by simp [ω]
@[simp] theorem ω_zero_right (u : V F) : ω u 0 = 0 := by simp [ω]

theorem mem_symplecticGroup_iff_ω {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F} :
    A ∈ Matrix.symplecticGroup (Fin 2) F ↔ ∀ u v : V F, ω (A *ᵥ u) (A *ᵥ v) = ω u v := by
  rw [SymplecticGroup.mem_iff']
  have hmove : ∀ (x y : V F), dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) :=
    fun x y => by rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  constructor
  · intro hA u v
    unfold ω
    calc dotProduct (A *ᵥ u) (Matrix.J (Fin 2) F *ᵥ (A *ᵥ v))
        = dotProduct u (Aᵀ *ᵥ (Matrix.J (Fin 2) F *ᵥ (A *ᵥ v))) := hmove u _
      _ = dotProduct u ((Aᵀ * Matrix.J (Fin 2) F * A) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (Matrix.J (Fin 2) F *ᵥ v) := by rw [hA]
  · intro hω
    ext i j
    have h1 := hω (Pi.single i 1) (Pi.single j 1)
    unfold ω at h1
    rw [hmove, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mul_assoc] using h1

theorem ω_apply_mem (g : Sp4 F) (u v : V F) :
    ω ((g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ u)
      ((g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ v) = ω u v :=
  (mem_symplecticGroup_iff_ω.mp g.2) u v

def e₀ : V F := Pi.single (Sum.inl 0) 1
def e₁ : V F := Pi.single (Sum.inl 1) 1
def e₂ : V F := Pi.single (Sum.inr 0) 1
def e₃ : V F := Pi.single (Sum.inr 1) 1

@[simp] theorem ω_e₀_e₂ : ω (e₀ : V F) e₂ = -1 := by simp [ω_eq, e₀, e₂]
@[simp] theorem ω_e₂_e₀ : ω (e₂ : V F) e₀ = 1 := by simp [ω_eq, e₀, e₂]
@[simp] theorem ω_e₁_e₃ : ω (e₁ : V F) e₃ = -1 := by simp [ω_eq, e₁, e₃]
@[simp] theorem ω_e₃_e₁ : ω (e₃ : V F) e₁ = 1 := by simp [ω_eq, e₁, e₃]
@[simp] theorem ω_e₀_e₁ : ω (e₀ : V F) e₁ = 0 := by simp [ω_eq, e₀, e₁]
@[simp] theorem ω_e₁_e₀ : ω (e₁ : V F) e₀ = 0 := by simp [ω_eq, e₀, e₁]
@[simp] theorem ω_e₀_e₃ : ω (e₀ : V F) e₃ = 0 := by simp [ω_eq, e₀, e₃]
@[simp] theorem ω_e₃_e₀ : ω (e₃ : V F) e₀ = 0 := by simp [ω_eq, e₀, e₃]
@[simp] theorem ω_e₂_e₁ : ω (e₂ : V F) e₁ = 0 := by simp [ω_eq, e₂, e₁]
@[simp] theorem ω_e₁_e₂ : ω (e₁ : V F) e₂ = 0 := by simp [ω_eq, e₂, e₁]
@[simp] theorem ω_e₂_e₃ : ω (e₂ : V F) e₃ = 0 := by simp [ω_eq, e₂, e₃]
@[simp] theorem ω_e₃_e₂ : ω (e₃ : V F) e₂ = 0 := by simp [ω_eq, e₂, e₃]

end SymplecticForm

section Transvections

variable {F : Type} [Field F]

/-- The matrix of the symplectic transvection `x ↦ x + c * ω x v • v`. -/
def transvectionMat (v : V F) (c : F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  1 + Matrix.of fun i j => c * v i * (Matrix.J (Fin 2) F *ᵥ v) j

theorem transvectionMat_mulVec (v : V F) (c : F) (x : V F) :
    transvectionMat v c *ᵥ x = x + (c * ω x v) • v := by
  ext i
  unfold transvectionMat ω
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (Matrix.of fun a b => c * v a * (Matrix.J (Fin 2) F *ᵥ v) b) *ᵥ x =
      fun a => c * v a * dotProduct x (Matrix.J (Fin 2) F *ᵥ v) := by
    ext a
    simp [Matrix.mulVec, dotProduct, mul_assoc, mul_left_comm, mul_comm]
    ring
  rw [h1]
  dsimp
  ring

theorem transvectionMat_mem (v : V F) (c : F) :
    transvectionMat v c ∈ Matrix.symplecticGroup (Fin 2) F := by
  rw [mem_symplecticGroup_iff_ω]
  intro x y
  rw [transvectionMat_mulVec, transvectionMat_mulVec]
  rw [ω_add_left, ω_add_right, ω_add_right, ω_smul_left, ω_smul_right, ω_smul_right,
    ω_smul_left, ω_self]
  have hskew : ω v y = -ω y v := ω_skew y v
  rw [hskew]
  ring

/-- The symplectic transvection `x ↦ x + c * ω x v • v` as an element of `Sp4 F`. -/
def transvection (v : V F) (c : F) : Sp4 F :=
  ⟨transvectionMat v c, transvectionMat_mem v c⟩

theorem transvection_mulVec (v : V F) (c : F) (x : V F) :
    ((transvection v c : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ x =
      x + (c * ω x v) • v :=
  transvectionMat_mulVec v c x

theorem transvection_zero (v : V F) : transvection v (0 : F) = 1 := by
  ext i j
  simp [transvection, transvectionMat]

theorem ext_mulVec {A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (h : ∀ x : V F, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa using hij

theorem sp4_ext_mulVec {g h : Sp4 F}
    (hvec : ∀ x : V F,
      ((g : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ x =
      ((h : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ x) : g = h :=
  Subtype.ext (ext_mulVec hvec)

theorem transvection_mul (v : V F) (c₁ c₂ : F) :
    transvection v c₁ * transvection v c₂ = transvection v (c₁ + c₂) := by
  refine sp4_ext_mulVec fun x => ?_
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    transvection_mulVec, transvection_mulVec, transvection_mulVec,
    ω_add_left, ω_smul_left, ω_self, mul_zero, add_zero]
  rw [add_assoc, ← add_smul, add_mul, add_comm (c₂ * ω x v)]

theorem transvection_inv (v : V F) (c : F) :
    (transvection v c)⁻¹ = transvection v (-c) := by
  calc (transvection v c)⁻¹
      = (transvection v c)⁻¹ * (transvection v c * transvection v (-c)) := by
          rw [transvection_mul, add_neg_cancel, transvection_zero, mul_one]
    _ = transvection v (-c) := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem transvection_smul (v : V F) (a c : F) :
    transvection (a • v) c = transvection v (a ^ 2 * c) := by
  refine sp4_ext_mulVec fun x => ?_
  rw [transvection_mulVec, transvection_mulVec, ω_smul_right, smul_smul]
  congr 1
  congr 1
  ring

theorem conj_transvection (g : Sp4 F) (v : V F) (c : F) :
    g * transvection v c * g⁻¹ =
      transvection (((g : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ v) c := by
  refine sp4_ext_mulVec fun x => ?_
  have hginv : ∀ y : V F,
      ((g : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ
        (((g⁻¹ : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ y) = y := by
    intro y
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one, Matrix.one_mulVec]
  have hω : ω (((g⁻¹ : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ x) v =
      ω x (((g : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ v) := by
    have h1 := ω_apply_mem g
      (((g⁻¹ : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ x) v
    rw [hginv x] at h1
    exact h1.symm
  rw [Submonoid.coe_mul, Submonoid.coe_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transvection_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    hginv x, hω, transvection_mulVec]

end Transvections

section TransvectionGeneration

variable {F : Type} [Field F]

/-- The subgroup of `Sp4 F` generated by all symplectic transvections. -/
def transvectionSubgroup (F : Type) [Field F] : Subgroup (Sp4 F) :=
  Subgroup.closure {g | ∃ v c, g = transvection v c}

theorem transvection_mem_transvectionSubgroup (v : V F) (c : F) :
    transvection v c ∈ transvectionSubgroup F :=
  Subgroup.subset_closure ⟨v, c, rfl⟩

theorem exists_ω_ne_zero {u : V F} (hu : u ≠ 0) : ∃ z : V F, ω u z ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : u (Sum.inl 0) = 0 := by have := hall e₂; simpa [ω_eq, e₂] using this
  have h1 : u (Sum.inl 1) = 0 := by have := hall e₃; simpa [ω_eq, e₃] using this
  have h2 : u (Sum.inr 0) = 0 := by have := hall e₀; simpa [ω_eq, e₀] using this
  have h3 : u (Sum.inr 1) = 0 := by have := hall e₁; simpa [ω_eq, e₁] using this
  apply hu
  ext i
  rcases i with i | i <;> fin_cases i <;> assumption

theorem exists_common_nonorth {u w : V F} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ z : V F, ω u z ≠ 0 ∧ ω w z ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := exists_ω_ne_zero hu
  by_cases hw1 : ω w z₁ ≠ 0
  · exact ⟨z₁, hz₁, hw1⟩
  · push Not at hw1
    obtain ⟨z₂, hz₂⟩ := exists_ω_ne_zero hw
    by_cases hu2 : ω u z₂ ≠ 0
    · exact ⟨z₂, hu2, hz₂⟩
    · push Not at hu2
      refine ⟨z₁ + z₂, ?_, ?_⟩
      · rw [ω_add_right, hu2, add_zero]; exact hz₁
      · rw [ω_add_right, hw1, zero_add]; exact hz₂

theorem transvection_transitive_nonzero {u w : V F} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ h ∈ transvectionSubgroup F,
      ((h : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ u = w := by
  by_cases hω : ω u w ≠ 0
  · refine ⟨transvection (w - u) (ω u w)⁻¹, transvection_mem_transvectionSubgroup _ _, ?_⟩
    rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hω, one_smul]
    abel
  · push Not at hω
    obtain ⟨z, hzu, hzw⟩ := exists_common_nonorth hu hw
    have hzw' : ω z w ≠ 0 := by rw [ω_skew]; exact neg_ne_zero.mpr hzw
    refine ⟨transvection (w - z) (ω z w)⁻¹ * transvection (z - u) (ω u z)⁻¹,
      Subgroup.mul_mem _ (transvection_mem_transvectionSubgroup _ _)
        (transvection_mem_transvectionSubgroup _ _), ?_⟩
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    have step1 : ((transvection (z - u) (ω u z)⁻¹ : Sp4 F) : Matrix _ _ F) *ᵥ u = z := by
      rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hzu, one_smul]
      abel
    have step2 : ((transvection (w - z) (ω z w)⁻¹ : Sp4 F) : Matrix _ _ F) *ᵥ z = w := by
      rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hzw', one_smul]
      abel
    rw [step1, step2]

theorem transvection_transitive_hyperbolic {u v : V F} (huv : ω u v = -1) :
    ∃ h ∈ transvectionSubgroup F,
      ((h : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ u = e₀ ∧
      ((h : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ v = e₂ := by
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, ω_zero_left] at huv
    norm_num at huv
  have he0 : (e₀ : V F) ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inl 0)
    simp [e₀] at this
  obtain ⟨h₁, hh₁, hu1⟩ := transvection_transitive_nonzero hu he0
  let v₁ := ((h₁ : Sp4 F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ v
  have hv₁ : ω (e₀ : V F) v₁ = -1 := by
    rw [← hu1, ω_apply_mem, huv]
  by_cases hω : ω v₁ (e₂ : V F) ≠ 0
  · refine ⟨transvection (e₂ - v₁) (ω v₁ e₂)⁻¹ * h₁,
      Subgroup.mul_mem _ (transvection_mem_transvectionSubgroup _ _) hh₁, ?_, ?_⟩
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hu1, transvection_mulVec,
        ω_sub_right, ω_e₀_e₂, hv₁, sub_self, mul_zero, zero_smul, add_zero]
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      change ((transvection (e₂ - v₁) (ω v₁ e₂)⁻¹ : Sp4 F) : Matrix _ _ F) *ᵥ v₁ = e₂
      rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hω, one_smul]
      abel
  · push Not at hω
    let v₂ : V F := e₂ + e₀
    have hv12 : ω v₁ v₂ = 1 := by
      dsimp [v₂]
      rw [ω_add_right, hω, ω_skew, hv₁]
      ring
    have hv2e2 : ω v₂ (e₂ : V F) = -1 := by
      dsimp [v₂]
      rw [ω_add_left, ω_self, ω_e₀_e₂, zero_add]
    let t₁ := transvection (v₂ - v₁) (ω v₁ v₂)⁻¹
    let t₂ := transvection (e₂ - v₂) (ω v₂ e₂)⁻¹
    refine ⟨t₂ * t₁ * h₁,
      Subgroup.mul_mem _ (Subgroup.mul_mem _
        (transvection_mem_transvectionSubgroup _ _)
        (transvection_mem_transvectionSubgroup _ _)) hh₁, ?_, ?_⟩
    · have ht1e0 : ((t₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
        rw [transvection_mulVec, ω_sub_right]
        have hω02 : ω (e₀ : V F) v₂ = -1 := by
          dsimp [v₂]; rw [ω_add_right, ω_e₀_e₂, ω_self, add_zero]
        rw [hω02, hv₁, sub_self, mul_zero, zero_smul, add_zero]
      have ht2e0 : ((t₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
        rw [transvection_mulVec, ω_sub_right]
        have hω02 : ω (e₀ : V F) v₂ = -1 := by
          dsimp [v₂]; rw [ω_add_right, ω_e₀_e₂, ω_self, add_zero]
        rw [ω_e₀_e₂, hω02, sub_self, mul_zero, zero_smul, add_zero]
      simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hu1, ht1e0, ht2e0]
    · have ht1v1 : ((t₁ : Sp4 F) : Matrix _ _ F) *ᵥ v₁ = v₂ := by
        rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ (by rw [hv12]; exact one_ne_zero),
          one_smul]
        abel
      have ht2v2 : ((t₂ : Sp4 F) : Matrix _ _ F) *ᵥ v₂ = e₂ := by
        rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ (by rw [hv2e2]; norm_num),
          one_smul]
        abel
      have hmul3 : ((t₂ * t₁ * h₁ : Sp4 F).1 : Matrix _ _ F) *ᵥ v =
          t₂.1 *ᵥ (t₁.1 *ᵥ (h₁.1 *ᵥ v)) := by
        simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hmul3]
      change t₂.1 *ᵥ (t₁.1 *ᵥ v₁) = e₂
      rw [ht1v1, ht2v2]

theorem transvections_generate_Sp4 : transvectionSubgroup F = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hω02 : ω (((g : Sp4 F) : Matrix _ _ F) *ᵥ e₀) (((g : Sp4 F) : Matrix _ _ F) *ᵥ e₂) = -1 := by
    rw [ω_apply_mem, ω_e₀_e₂]
  obtain ⟨h₁, hh₁, hg1e0, hg1e2⟩ := transvection_transitive_hyperbolic hω02
  let g₁ : Sp4 F := h₁ * g
  have h1e0 : ((g₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
    simpa [g₁, Submonoid.coe_mul, ← Matrix.mulVec_mulVec] using hg1e0
  have h1e2 : ((g₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₂ = e₂ := by
    simpa [g₁, Submonoid.coe_mul, ← Matrix.mulVec_mulVec] using hg1e2
  let u : V F := ((g₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₁
  have hu_e0 : ω (e₀ : V F) u = 0 := by
    dsimp [u]; rw [← h1e0, ω_apply_mem, ω_e₀_e₁]
  have hu_e2 : ω (e₂ : V F) u = 0 := by
    dsimp [u]; rw [← h1e2, ω_apply_mem, ω_e₂_e₁]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := ω_apply_mem g₁ e₁ e₃
    change ω u (((g₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₃) = ω e₁ e₃ at h1
    rw [h0, ω_zero_left, ω_e₁_e₃] at h1
    norm_num at h1
  have hu_coords : u (Sum.inl 0) = 0 ∧ u (Sum.inr 0) = 0 := by
    constructor
    · simpa [ω_eq, e₂] using hu_e2
    · simpa [ω_eq, e₀] using hu_e0
  obtain ⟨h₂, hh₂, h2e0, h2e2, h2u⟩ : ∃ h₂ ∈ transvectionSubgroup F,
      ((h₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ ∧
      ((h₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₂ = e₂ ∧
      ((h₂ : Sp4 F) : Matrix _ _ F) *ᵥ u = e₁ := by
    by_cases hω1 : ω u (e₁ : V F) ≠ 0
    · refine ⟨transvection (e₁ - u) (ω u e₁)⁻¹, transvection_mem_transvectionSubgroup _ _, ?_, ?_, ?_⟩
      · rw [transvection_mulVec, ω_sub_right, ω_e₀_e₁, hu_e0, sub_self, mul_zero, zero_smul, add_zero]
      · rw [transvection_mulVec, ω_sub_right, ω_e₂_e₁, hu_e2, sub_self, mul_zero, zero_smul, add_zero]
      · rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hω1, one_smul]
        abel
    · push Not at hω1
      have hu3 : u (Sum.inr 1) = 0 := by simpa [ω_eq, e₁] using hω1
      have hu1 : u (Sum.inl 1) ≠ 0 := by
        intro h1
        apply hu_ne
        ext i; rcases i with i | i <;> fin_cases i
        · exact hu_coords.1
        · exact h1
        · exact hu_coords.2
        · exact hu3
      have hωu3 : ω u (e₃ : V F) ≠ 0 := by
        simpa [ω_eq, e₃] using neg_ne_zero.mpr hu1
      let t₁ := transvection (e₃ - u) (ω u e₃)⁻¹
      let t₂ := transvection (e₁ - e₃) (ω (e₃ : V F) e₁)⁻¹
      refine ⟨t₂ * t₁, Subgroup.mul_mem _ (transvection_mem_transvectionSubgroup _ _)
          (transvection_mem_transvectionSubgroup _ _), ?_, ?_, ?_⟩
      · have ht1 : ((t₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
          rw [transvection_mulVec, ω_sub_right, ω_e₀_e₃, hu_e0, sub_self, mul_zero, zero_smul, add_zero]
        have ht2 : ((t₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
          rw [transvection_mulVec, ω_sub_right, ω_e₀_e₁, ω_e₀_e₃, sub_self, mul_zero, zero_smul, add_zero]
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ht1, ht2]
      · have ht1 : ((t₁ : Sp4 F) : Matrix _ _ F) *ᵥ e₂ = e₂ := by
          rw [transvection_mulVec, ω_sub_right, ω_e₂_e₃, hu_e2, sub_self, mul_zero, zero_smul, add_zero]
        have ht2 : ((t₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₂ = e₂ := by
          rw [transvection_mulVec, ω_sub_right, ω_e₂_e₁, ω_e₂_e₃, sub_self, mul_zero, zero_smul, add_zero]
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ht1, ht2]
      · have ht1 : ((t₁ : Sp4 F) : Matrix _ _ F) *ᵥ u = e₃ := by
          rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ hωu3, one_smul]
          abel
        have ht2 : ((t₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₃ = e₁ := by
          rw [transvection_mulVec, ω_sub_right, ω_self, sub_zero, inv_mul_cancel₀ (by rw [ω_e₃_e₁]; exact one_ne_zero),
            one_smul]
          abel
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ht1, ht2]
  let g₂ : Sp4 F := h₂ * g₁
  have h2e0' : ((g₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₀ = e₀ := by
    rw [show g₂ = h₂ * g₁ from rfl, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h1e0, h2e0]
  have h2e2' : ((g₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₂ = e₂ := by
    rw [show g₂ = h₂ * g₁ from rfl, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h1e2, h2e2]
  have h2e1' : ((g₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₁ = e₁ := by
    rw [show g₂ = h₂ * g₁ from rfl, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    exact h2u
  let w : V F := ((g₂ : Sp4 F) : Matrix _ _ F) *ᵥ e₃
  have hw0 : ω (e₀ : V F) w = 0 := by dsimp [w]; rw [← h2e0', ω_apply_mem, ω_e₀_e₃]
  have hw2 : ω (e₂ : V F) w = 0 := by dsimp [w]; rw [← h2e2', ω_apply_mem, ω_e₂_e₃]
  have hw1 : ω (e₁ : V F) w = -1 := by dsimp [w]; rw [← h2e1', ω_apply_mem, ω_e₁_e₃]
  let c : F := w (Sum.inl 1)
  have hw_eq : w = c • e₁ + e₃ := by
    ext i
    rcases i with i | i <;> fin_cases i
    · have := hw2; simp [ω_eq, e₂] at this; simp [c, e₁, e₃, this]
    · simp [c, e₁, e₃]
    · have := hw0; simp [ω_eq, e₀] at this; simp [c, e₁, e₃, this]
    · have := hw1; simp [ω_eq, e₁] at this; simp [c, e₁, e₃, this]
  let h₃ : Sp4 F := transvection e₁ (-c)
  have hh₃ : h₃ ∈ transvectionSubgroup F := transvection_mem_transvectionSubgroup _ _
  have hprod : h₃ * g₂ = 1 := by
    have hbasis : ∀ i : Fin 2 ⊕ Fin 2,
        ((h₃ * g₂ : Sp4 F).1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *ᵥ Pi.single i 1 = Pi.single i 1 := by
      intro i
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rcases i with i | i <;> fin_cases i
      · change h₃.1 *ᵥ (g₂.1 *ᵥ e₀) = e₀
        rw [h2e0', transvection_mulVec, ω_e₀_e₁, mul_zero, zero_smul, add_zero]
      · change h₃.1 *ᵥ (g₂.1 *ᵥ e₁) = e₁
        rw [h2e1', transvection_mulVec, ω_self, mul_zero, zero_smul, add_zero]
      · change h₃.1 *ᵥ (g₂.1 *ᵥ e₂) = e₂
        rw [h2e2', transvection_mulVec, ω_e₂_e₁, mul_zero, zero_smul, add_zero]
      · change h₃.1 *ᵥ (g₂.1 *ᵥ e₃) = e₃
        change h₃.1 *ᵥ w = e₃
        rw [hw_eq, transvection_mulVec, ω_add_left, ω_smul_left, ω_self, mul_zero, zero_add,
          ω_e₃_e₁, mul_one, neg_smul]
        abel
    have hmat : ((h₃ * g₂ : Sp4 F).1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) = 1 := by
      ext i j
      have hij := congrFun (hbasis j) i
      simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hij
    exact Subtype.ext hmat
  have hg_eq : g = (h₃ * h₂ * h₁)⁻¹ := by
    have : (h₃ * h₂ * h₁) * g = 1 := by
      simpa [g₂, g₁, mul_assoc] using hprod
    exact (inv_eq_of_mul_eq_one_right this).symm
  rw [hg_eq]
  exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hh₃ hh₂) hh₁)

end TransvectionGeneration

section ProjectiveAction

open Projectivization OMA.S_mo_505965

variable {F : Type} [Field F]

abbrev P3 (F : Type) [Field F] := Projectivization F (V F)

noncomputable def sp4LinearEquiv (g : Sp4 F) : V F ≃ₗ[F] V F where
  toLinearMap := Matrix.mulVecLin g.1
  invFun := Matrix.mulVecLin (g⁻¹).1
  left_inv x := by
    change (g⁻¹).1 *ᵥ (g.1 *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.one_mulVec]
  right_inv x := by
    change g.1 *ᵥ ((g⁻¹).1 *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
      Submonoid.coe_one, Matrix.one_mulVec]

theorem sp4LinearEquiv_apply (g : Sp4 F) (x : V F) :
    sp4LinearEquiv g x = g.1 *ᵥ x := rfl

theorem sp4LinearEquiv_one (x : V F) : sp4LinearEquiv (1 : Sp4 F) x = x := by
  simp [sp4LinearEquiv_apply]

theorem sp4LinearEquiv_mul (g h : Sp4 F) (x : V F) :
    sp4LinearEquiv (g * h) x = sp4LinearEquiv g (sp4LinearEquiv h x) := by
  simp [sp4LinearEquiv_apply, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

noncomputable instance instMulActionSp4P3 : MulAction (Sp4 F) (P3 F) where
  smul g p := Projectivization.map (sp4LinearEquiv g).toLinearMap (sp4LinearEquiv g).injective p
  one_smul p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.map _ _ (Projectivization.mk F v hv) = _
      rw [Projectivization.map_mk]
      congr 1
      exact sp4LinearEquiv_one v
  mul_smul g h p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.map _ _ (Projectivization.mk F v hv) =
        Projectivization.map _ _ (Projectivization.map _ _ (Projectivization.mk F v hv))
      rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
      congr 1
      exact sp4LinearEquiv_mul g h v

theorem sp4_mulVec_ne_zero (g : Sp4 F) {v : V F} (hv : v ≠ 0) : g.1 *ᵥ v ≠ 0 := by
  simpa [sp4LinearEquiv_apply] using (sp4LinearEquiv g).injective.ne hv

theorem sp4_smul_mk (g : Sp4 F) {v : V F} (hv : v ≠ 0) :
    g • Projectivization.mk F v hv =
      Projectivization.mk F (g.1 *ᵥ v) (sp4_mulVec_ne_zero g hv) :=
  rfl

theorem sp4_smul_eq_self_iff_exists_scalar (g : Sp4 F) :
    (∀ x : P3 F, g • x = x) ↔ ∀ v : V F, ∃ c : F, g.1 *ᵥ v = c • v := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst hx; exact ⟨1, by simp⟩
    · have hmk := h (Projectivization.mk F x hx)
      rw [sp4_smul_mk, Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨c, hc⟩
      exact ⟨(c : F), hc.symm⟩
  · intro h x
    induction x using Projectivization.ind with
    | h v hv =>
      rcases h v with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hc
        exact sp4_mulVec_ne_zero g hv hc
      rw [sp4_smul_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 c hc0, hc.symm⟩

theorem scalar_matrix_of_all_eigenvectors {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (h : ∀ v : V F, ∃ c : F, A *ᵥ v = c • v) :
    ∃ c : F, A = c • 1 := by
  obtain ⟨c₀, hc₀⟩ := h e₀
  obtain ⟨c₁, hc₁⟩ := h e₁
  obtain ⟨c₂, hc₂⟩ := h e₂
  obtain ⟨c₃, hc₃⟩ := h e₃
  have eq01 : c₀ = c₁ := by
    obtain ⟨c, hc⟩ := h (e₀ + e₁)
    rw [Matrix.mulVec_add, hc₀, hc₁, smul_add] at hc
    have h0 := congrFun hc (Sum.inl 0)
    have h1 := congrFun hc (Sum.inl 1)
    simp [e₀, e₁] at h0 h1
    rw [h0, h1]
  have eq02 : c₀ = c₂ := by
    obtain ⟨c, hc⟩ := h (e₀ + e₂)
    rw [Matrix.mulVec_add, hc₀, hc₂, smul_add] at hc
    have h0 := congrFun hc (Sum.inl 0)
    have h2 := congrFun hc (Sum.inr 0)
    simp [e₀, e₂] at h0 h2
    rw [h0, h2]
  have eq03 : c₀ = c₃ := by
    obtain ⟨c, hc⟩ := h (e₀ + e₃)
    rw [Matrix.mulVec_add, hc₀, hc₃, smul_add] at hc
    have h0 := congrFun hc (Sum.inl 0)
    have h3 := congrFun hc (Sum.inr 1)
    simp [e₀, e₃] at h0 h3
    rw [h0, h3]
  refine ⟨c₀, ?_⟩
  ext i j
  have hcol : A *ᵥ Pi.single j 1 = c₀ • Pi.single j 1 := by
    rcases j with j | j <;> fin_cases j
    · exact hc₀
    · rw [eq01]; exact hc₁
    · rw [eq02]; exact hc₂
    · rw [eq03]; exact hc₃
  have hij := congrFun hcol i
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hij

theorem center_Sp4_iff (g : Sp4 F) :
    g ∈ Subgroup.center (Sp4 F) ↔ g.1 = 1 ∨ g.1 = -1 := by
  constructor
  · intro hg
    have hall : ∀ x : P3 F, g • x = x := by
      rw [sp4_smul_eq_self_iff_exists_scalar]
      intro v
      by_cases hv : v = 0
      · subst hv; exact ⟨1, by simp⟩
      · have hcomm : g * transvection v 1 * g⁻¹ = transvection v 1 := by
          have := (Subgroup.mem_center_iff.mp hg) (transvection v 1)
          rw [← this, mul_inv_cancel_right]
        rw [conj_transvection] at hcomm
        obtain ⟨z, hz⟩ := exists_ω_ne_zero hv
        have hvec := congrArg (fun k : Sp4 F => k.1 *ᵥ z) hcomm
        simp only [transvection_mulVec, one_mul] at hvec
        have hlin : (ω z (g.1 *ᵥ v)) • (g.1 *ᵥ v) = (ω z v) • v := by
          simpa using hvec
        have hωne : ω z (g.1 *ᵥ v) ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hlin
          have hzv0 : ω z v = 0 := by
            by_contra hnz
            exact hv (smul_eq_zero.mp hlin.symm |>.resolve_left hnz)
          rw [ω_skew] at hz
          exact hz (neg_eq_zero.mpr hzv0)
        refine ⟨(ω z (g.1 *ᵥ v))⁻¹ * ω z v, ?_⟩
        calc g.1 *ᵥ v = (ω z (g.1 *ᵥ v))⁻¹ • ((ω z (g.1 *ᵥ v)) • (g.1 *ᵥ v)) := by
              rw [smul_smul, inv_mul_cancel₀ hωne, one_smul]
          _ = (ω z (g.1 *ᵥ v))⁻¹ • ((ω z v) • v) := by rw [hlin]
          _ = ((ω z (g.1 *ᵥ v))⁻¹ * ω z v) • v := by rw [smul_smul]
    obtain ⟨c, hc⟩ := scalar_matrix_of_all_eigenvectors
      ((sp4_smul_eq_self_iff_exists_scalar g).mp hall)
    have hω := ω_apply_mem g e₀ e₂
    rw [hc, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec, ω_smul_left, ω_smul_right, ω_e₀_e₂] at hω
    have hc2 : c ^ 2 = 1 := by
      have : -(c * c) = -1 := by simpa [mul_assoc] using hω
      calc c ^ 2 = c * c := sq c
        _ = 1 := by rw [← neg_inj, this]
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  · rintro (h1 | h1)
    · have : g = 1 := Subtype.ext h1
      subst this
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro k
      refine Subtype.ext ?_
      simp [Submonoid.coe_mul, h1]

theorem smul_eq_self_iff_mem_center (g : Sp4 F) :
    (∀ x : P3 F, g • x = x) ↔ g ∈ Subgroup.center (Sp4 F) := by
  constructor
  · intro hall
    obtain ⟨c, hc⟩ := scalar_matrix_of_all_eigenvectors
      ((sp4_smul_eq_self_iff_exists_scalar g).mp hall)
    have hω := ω_apply_mem g e₀ e₂
    rw [hc, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.one_mulVec, ω_smul_left, ω_smul_right, ω_e₀_e₂] at hω
    have hc2 : c ^ 2 = 1 := by
      have : -(c * c) = -1 := by simpa [mul_assoc] using hω
      calc c ^ 2 = c * c := sq c
        _ = 1 := by rw [← neg_inj, this]
    rw [center_Sp4_iff]
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact Or.inl (by simpa using hc)
    · exact Or.inr (by simpa using hc)
  · intro hg
    rw [center_Sp4_iff] at hg
    rw [sp4_smul_eq_self_iff_exists_scalar]
    rcases hg with h1 | h1
    · intro v; exact ⟨1, by simp [h1]⟩
    · intro v; exact ⟨-1, by simp [h1, Matrix.neg_mulVec]⟩

noncomputable instance instMulActionPSp4P3 : MulAction (PSp4 F) (P3 F) where
  smul q x := Quotient.liftOn' q (fun g => g • x) fun g₁ g₂ hr => by
    have hmem : g₁⁻¹ * g₂ ∈ Subgroup.center (Sp4 F) := QuotientGroup.leftRel_apply.mp hr
    have hfix : (g₁⁻¹ * g₂) • x = x := (smul_eq_self_iff_mem_center _).mpr hmem x
    calc g₁ • x = g₁ • ((g₁⁻¹ * g₂) • x) := by rw [hfix]
      _ = (g₁ * (g₁⁻¹ * g₂)) • x := by rw [← mul_smul]
      _ = g₂ • x := by simp
  one_smul x := one_smul (Sp4 F) x
  mul_smul q₁ q₂ x := by
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change (g₁ * g₂) • x = g₁ • (g₂ • x)
        exact mul_smul g₁ g₂ x

@[simp]
theorem psp4_mk_smul (g : Sp4 F) (x : P3 F) :
    (QuotientGroup.mk g : PSp4 F) • x = g • x := rfl

instance instFaithfulSMulPSp4P3 : FaithfulSMul (PSp4 F) (P3 F) where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        rw [QuotientGroup.eq]
        rw [← smul_eq_self_iff_mem_center]
        intro x
        rw [mul_smul]
        have hx := h x
        simp only [psp4_mk_smul] at hx
        rw [← hx, ← mul_smul, inv_mul_cancel, one_smul]

theorem transvection_e0_not_mem_center :
    transvection (e₀ : V F) 1 ∉ Subgroup.center (Sp4 F) := by
  intro hc
  have hfix := (smul_eq_self_iff_mem_center _).mpr hc
  rw [sp4_smul_eq_self_iff_exists_scalar] at hfix
  obtain ⟨c, hc2⟩ := hfix e₂
  rw [transvection_mulVec, ω_e₂_e₀, mul_one, one_smul] at hc2
  have h0 := congrFun hc2 (Sum.inl 0)
  simp [e₀, e₂] at h0

instance instNontrivialPSp4 : Nontrivial (PSp4 F) := by
  refine ⟨⟨QuotientGroup.mk (transvection (e₀ : V F) 1), 1, ?_⟩⟩
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  exact transvection_e0_not_mem_center h

instance instIsPretransitiveSp4P3 : MulAction.IsPretransitive (Sp4 F) (P3 F) where
  exists_smul_eq x y := by
    induction x using Projectivization.ind with
    | h u hu =>
      induction y using Projectivization.ind with
      | h v hv =>
        obtain ⟨g, _, hgu⟩ := transvection_transitive_nonzero hu hv
        refine ⟨g, ?_⟩
        rw [sp4_smul_mk]
        congr 1

instance instIsPretransitivePSp4P3 : MulAction.IsPretransitive (PSp4 F) (P3 F) where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Sp4 F) x y
    exact ⟨QuotientGroup.mk g, hg⟩

theorem block_eq_univ_of_nonorth {B : Set (P3 F)} (hB : MulAction.IsBlock (PSp4 F) B)
    {u v : V F} (hu : u ≠ 0) (hv : v ≠ 0)
    (huB : Projectivization.mk F u hu ∈ B) (hvB : Projectivization.mk F v hv ∈ B)
    (hω : ω u v ≠ 0) : B = Set.univ := by
  have hmem_of_nonorth : ∀ {a b c : V F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0),
      Projectivization.mk F a ha ∈ B → Projectivization.mk F b hb ∈ B →
      ω a b ≠ 0 → ω a c ≠ 0 → Projectivization.mk F c hc ∈ B := by
    intro a b c ha hb hc haB hbB hab hac
    let b' : V F := (-(ω a b)⁻¹) • b
    let c' : V F := (-(ω a c)⁻¹) • c
    have hab' : ω a b' = -1 := by
      dsimp [b']; rw [ω_smul_right, neg_mul, inv_mul_cancel₀ hab]
    have hac' : ω a c' = -1 := by
      dsimp [c']; rw [ω_smul_right, neg_mul, inv_mul_cancel₀ hac]
    obtain ⟨h₁, _, h₁a, h₁b⟩ := transvection_transitive_hyperbolic hab'
    obtain ⟨h₂, _, h₂a, h₂c⟩ := transvection_transitive_hyperbolic hac'
    let g : Sp4 F := h₂⁻¹ * h₁
    have hga : g • Projectivization.mk F a ha = Projectivization.mk F a ha := by
      rw [sp4_smul_mk]
      have hvec : g.1 *ᵥ a = a := by
        change (h₂⁻¹ * h₁).1 *ᵥ a = a
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h₁a, ← h₂a,
          Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
          Submonoid.coe_one, Matrix.one_mulVec]
      congr 1
    have hgb : g • Projectivization.mk F b hb = Projectivization.mk F c hc := by
      have hmkb : Projectivization.mk F b hb = Projectivization.mk F b'
          (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hab)) hb) := by
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(ω a b)) (neg_ne_zero.mpr hab), ?_⟩
        change (-(ω a b) : F) • b' = b
        dsimp [b']
        rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hab, one_smul]
      have hmkc : Projectivization.mk F c hc = Projectivization.mk F c'
          (smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hac)) hc) := by
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(ω a c)) (neg_ne_zero.mpr hac), ?_⟩
        change (-(ω a c) : F) • c' = c
        dsimp [c']
        rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ hac, one_smul]
      rw [hmkb, hmkc, sp4_smul_mk]
      have hvec : g.1 *ᵥ b' = c' := by
        change (h₂⁻¹ * h₁).1 *ᵥ b' = c'
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h₁b, ← h₂c,
          Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
          Submonoid.coe_one, Matrix.one_mulVec]
      congr 1
    have hq_eq : (QuotientGroup.mk g : PSp4 F) • B = B := by
      by_contra hne
      have hdisj := hB (g₁ := QuotientGroup.mk g) (g₂ := 1) (by simpa using hne)
      rw [one_smul] at hdisj
      have hin : Projectivization.mk F a ha ∈ (QuotientGroup.mk g : PSp4 F) • B ∩ B :=
        ⟨⟨Projectivization.mk F a ha, haB, by simpa [psp4_mk_smul] using hga⟩, haB⟩
      exact (Set.disjoint_iff.mp hdisj) hin
    rw [← hq_eq]
    exact ⟨Projectivization.mk F b hb, hbB, by simpa [psp4_mk_smul] using hgb⟩
  ext x
  simp only [Set.mem_univ, iff_true]
  induction x using Projectivization.ind with
  | h z hz =>
    by_cases hωz : ω u z ≠ 0
    · exact hmem_of_nonorth hu hv hz huB hvB hω hωz
    · push Not at hωz
      obtain ⟨w, huw, hzw⟩ := exists_common_nonorth hu hz
      have hw : w ≠ 0 := by
        intro h0
        rw [h0, ω_zero_right] at huw
        exact huw rfl
      have hwB : Projectivization.mk F w hw ∈ B := hmem_of_nonorth hu hv hw huB hvB hω huw
      have hwu : ω w u ≠ 0 := by rw [ω_skew]; exact neg_ne_zero.mpr huw
      have hwz : ω w z ≠ 0 := by rw [ω_skew]; exact neg_ne_zero.mpr hzw
      exact hmem_of_nonorth hw hu hz hwB huB hwu hwz

instance instIsPreprimitivePSp4P3 : MulAction.IsPreprimitive (PSp4 F) (P3 F) where
  isTrivialBlock_of_isBlock {B} hB := by
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · right
      rw [Set.not_subsingleton_iff] at hsub
      rcases hsub with ⟨L₁, hL₁, L₂, hL₂, hne⟩
      induction L₁ using Projectivization.ind with
      | h u hu =>
        induction L₂ using Projectivization.ind with
        | h v hv =>
          by_cases hω : ω u v ≠ 0
          · exact block_eq_univ_of_nonorth hB hu hv hL₁ hL₂ hω
          · push Not at hω
            obtain ⟨h, _, hhu⟩ := transvection_transitive_nonzero hu (show (e₀ : V F) ≠ 0 by
              intro h0; have := congrFun h0 (Sum.inl 0); simp [e₀] at this)
            let v' : V F := h.1 *ᵥ v
            have hv'ne : v' ≠ 0 := sp4_mulVec_ne_zero h hv
            have hv'0 : ω (e₀ : V F) v' = 0 := by
              dsimp [v']; rw [← hhu, ω_apply_mem, hω]
            have hv'inr0 : v' (Sum.inr 0) = 0 := by simpa [ω_eq, e₀] using hv'0
            have hnot_sc : ¬ ∃ c : F, v' = c • e₀ := by
              rintro ⟨c, hc⟩
              have hc0 : c ≠ 0 := by
                intro h0; rw [h0, zero_smul] at hc; exact hv'ne hc
              have hsame : Projectivization.mk F u hu = Projectivization.mk F v hv := by
                have hsm : h • Projectivization.mk F u hu = h • Projectivization.mk F v hv := by
                  rw [sp4_smul_mk, sp4_smul_mk]
                  have he0ne : (e₀ : V F) ≠ 0 := by
                    intro h0; have := congrFun h0 (Sum.inl 0); simp [e₀] at this
                  have h1 : Projectivization.mk F (h.1 *ᵥ u) (sp4_mulVec_ne_zero h hu) =
                      Projectivization.mk F e₀ he0ne := by
                    congr 1
                  rw [h1]
                  change Projectivization.mk F e₀ he0ne = Projectivization.mk F v' hv'ne
                  rw [Projectivization.mk_eq_mk_iff]
                  refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), ?_⟩
                  rw [hc, Units.smul_def, Units.val_mk0, smul_smul, inv_mul_cancel₀ hc0, one_smul]
                exact (MulAction.injective h) hsm
              exact hne hsame
            have hex_coord : v' (Sum.inl 1) ≠ 0 ∨ v' (Sum.inr 1) ≠ 0 := by
              by_contra hboth
              push Not at hboth
              apply hnot_sc
              refine ⟨v' (Sum.inl 0), ?_⟩
              ext i
              rcases i with i | i <;> fin_cases i
              · simp [e₀]
              · simp [e₀, hboth.1]
              · simp [e₀, hv'inr0]
              · simp [e₀, hboth.2]
            obtain ⟨z', hz'0, hv'z'⟩ : ∃ z' : V F, ω (e₀ : V F) z' = 0 ∧ ω v' z' ≠ 0 := by
              rcases hex_coord with h1 | h3
              · exact ⟨e₃, ω_e₀_e₃, by simpa [ω_eq, e₃] using neg_ne_zero.mpr h1⟩
              · exact ⟨e₁, ω_e₀_e₁, by simpa [ω_eq, e₁] using h3⟩
            let z : V F := (h⁻¹).1 *ᵥ z'
            have hginv : ∀ y : V F, h.1 *ᵥ ((h⁻¹).1 *ᵥ y) = y := fun y => by
              rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
                Submonoid.coe_one, Matrix.one_mulVec]
            have huz : ω u z = 0 := by
              have := ω_apply_mem h u z
              rw [hhu, show h.1 *ᵥ z = z' from hginv z', hz'0] at this
              exact this.symm
            have hvz : ω v z ≠ 0 := by
              have := ω_apply_mem h v z
              change ω v' (h.1 *ᵥ z) = ω v z at this
              rw [hginv z'] at this
              rw [← this]
              exact hv'z'
            let g : Sp4 F := transvection z 1
            have hgu : g • Projectivization.mk F u hu = Projectivization.mk F u hu := by
              rw [sp4_smul_mk]
              have hvec : g.1 *ᵥ u = u := by
                dsimp [g]; rw [transvection_mulVec, huz, mul_zero, zero_smul, add_zero]
              congr 1
            have hq_eq : (QuotientGroup.mk g : PSp4 F) • B = B := by
              by_contra hneB
              have hdisj := hB (g₁ := QuotientGroup.mk g) (g₂ := 1) (by simpa using hneB)
              rw [one_smul] at hdisj
              have hin : Projectivization.mk F u hu ∈ (QuotientGroup.mk g : PSp4 F) • B ∩ B :=
                ⟨⟨Projectivization.mk F u hu, hL₁, by simpa [psp4_mk_smul] using hgu⟩, hL₁⟩
              exact (Set.disjoint_iff.mp hdisj) hin
            have hgvB : Projectivization.mk F (g.1 *ᵥ v) (sp4_mulVec_ne_zero g hv) ∈ B := by
              rw [← hq_eq]
              exact ⟨Projectivization.mk F v hv, hL₂, rfl⟩
            have hωvgv : ω v (g.1 *ᵥ v) ≠ 0 := by
              dsimp [g]
              rw [transvection_mulVec, ω_add_right, ω_self, zero_add, ω_smul_right, one_mul]
              exact mul_ne_zero hvz hvz
            exact block_eq_univ_of_nonorth hB hv (sp4_mulVec_ne_zero g hv) hL₂ hgvB hωvgv

end ProjectiveAction

section IwasawaAndPerfect

open Projectivization OMA.S_mo_505965

variable {F : Type} [Field F]

theorem transvection_zero_vec (c : F) : transvection (0 : V F) c = 1 := by
  ext i j
  simp [transvection, transvectionMat]

/-- The abelian root subgroup of `Sp4 F` consisting of transvections along `v`. -/
def transvectionLine (v : V F) : Subgroup (Sp4 F) where
  carrier := {g | ∃ c : F, g = transvection v c}
  mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, transvection_mul v c₁ c₂⟩
  one_mem' := ⟨0, (transvection_zero v).symm⟩
  inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, transvection_inv v c⟩

/-- The Iwasawa structure on `PSp4 F` acting on `ℙ³(F)`. -/
noncomputable def psp4Iwasawa (F : Type) [Field F] : MulAction.IwasawaStructure (PSp4 F) (P3 F) where
  T L := Subgroup.map (QuotientGroup.mk' (Subgroup.center (Sp4 F))) (transvectionLine L.rep)
  is_comm L := by
    refine ⟨⟨fun x y => ?_⟩⟩
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases hx with ⟨_, ⟨c₁, rfl⟩, rfl⟩
    rcases hy with ⟨_, ⟨c₂, rfl⟩, rfl⟩
    apply Subtype.ext
    change QuotientGroup.mk (transvection L.rep c₁ * transvection L.rep c₂) =
      QuotientGroup.mk (transvection L.rep c₂ * transvection L.rep c₁)
    rw [transvection_mul, transvection_mul, add_comm]
  is_conj q L := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hmk_eq : Projectivization.mk F (g.1 *ᵥ L.rep) (sp4_mulVec_ne_zero g L.rep_nonzero) =
          (QuotientGroup.mk g : PSp4 F) • L := by
        conv_rhs => rw [← Projectivization.mk_rep L]
        rfl
      have hrep : ∃ a : Fˣ, (a : F) • ((QuotientGroup.mk g : PSp4 F) • L).rep = g.1 *ᵥ L.rep := by
        have h1 : Projectivization.mk F (g.1 *ᵥ L.rep) (sp4_mulVec_ne_zero g L.rep_nonzero) =
            Projectivization.mk F ((QuotientGroup.mk g : PSp4 F) • L).rep
              ((QuotientGroup.mk g : PSp4 F) • L).rep_nonzero := by
          rw [Projectivization.mk_rep, hmk_eq]
        rw [Projectivization.mk_eq_mk_iff] at h1
        rcases h1 with ⟨a, ha⟩
        rw [Units.smul_def] at ha
        exact ⟨a, ha⟩
      rcases hrep with ⟨a, ha⟩
      ext k
      simp only [Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        MulAut.smul_def]
      constructor
      · rintro ⟨t, ⟨c, rfl⟩, rfl⟩
        have hconj_t : transvection ((QuotientGroup.mk g : PSp4 F) • L).rep c =
            g * transvection L.rep ((a⁻¹ : Fˣ) ^ 2 * c) * g⁻¹ := by
          have h1 : transvection ((a : F) • ((QuotientGroup.mk g : PSp4 F) • L).rep) ((a⁻¹ : Fˣ) ^ 2 * c) =
              transvection ((QuotientGroup.mk g : PSp4 F) • L).rep c := by
            rw [transvection_smul]
            congr 1
            have hinv : (a : F) * (a⁻¹ : Fˣ) = 1 := by exact_mod_cast a.mul_inv
            calc (a : F) ^ 2 * ((a⁻¹ : Fˣ) ^ 2 * c) = ((a : F) * (a⁻¹ : Fˣ)) ^ 2 * c := by ring
              _ = c := by rw [hinv, one_pow, one_mul]
          rw [← h1, ha, ← conj_transvection]
        rw [hconj_t]
        refine ⟨transvection L.rep ((a⁻¹ : Fˣ) ^ 2 * c), ⟨_, rfl⟩, ?_⟩
        rw [← map_inv, MulAut.conj_apply]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv]
        group
      · rintro ⟨t, ⟨c, rfl⟩, hk⟩
        have hconj_t : g * transvection L.rep c * g⁻¹ =
            transvection ((QuotientGroup.mk g : PSp4 F) • L).rep ((a : F) ^ 2 * c) := by
          rw [conj_transvection, ← ha, transvection_smul]
        refine ⟨transvection ((QuotientGroup.mk g : PSp4 F) • L).rep ((a : F) ^ 2 * c), ⟨_, rfl⟩, ?_⟩
        rw [← hconj_t]
        rw [← map_inv, MulAut.conj_apply] at hk
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hk]
        simp only [inv_inv]
        group
  is_generator := by
    rw [Subgroup.eq_top_iff']
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hg : g ∈ transvectionSubgroup F := by rw [transvections_generate_Sp4]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨v, c, rfl⟩
        by_cases hv : v = 0
        · subst hv
          rw [transvection_zero_vec]
          exact Subgroup.one_mem _
        · let L := Projectivization.mk F v hv
          have hrep : ∃ a : Fˣ, (a : F) • L.rep = v := by
            have h1 : Projectivization.mk F v hv = Projectivization.mk F L.rep L.rep_nonzero :=
              (Projectivization.mk_rep L).symm
            rw [Projectivization.mk_eq_mk_iff] at h1
            rcases h1 with ⟨a, ha⟩
            rw [Units.smul_def] at ha
            exact ⟨a, ha⟩
          rcases hrep with ⟨a, ha⟩
          refine Subgroup.mem_iSup_of_mem L ?_
          refine ⟨transvection L.rep ((a : F) ^ 2 * c), ⟨_, rfl⟩, ?_⟩
          rw [← transvection_smul, ha]
          rfl
      | one => exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy =>
        change QuotientGroup.mk (x * y) ∈ _
        rw [QuotientGroup.mk_mul]
        exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        change QuotientGroup.mk (x⁻¹) ∈ _
        rw [QuotientGroup.mk_inv]
        exact Subgroup.inv_mem _ ihx

theorem transvection_e0_mem_commutator [Fintype F] (hcard : Fintype.card F ≠ 2) (c : F) :
    transvection (e₀ : V F) c ∈ commutator (Sp4 F) := by
  classical
  by_cases h2 : (2 : F) ≠ 0
  · let b : F := c / 2
    let A₁mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
      Matrix.fromBlocks !![1, 1; 0, 1] 0 0 !![1, 0; -1, 1]
    let A₂mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
      Matrix.fromBlocks 1 !![0, b; b, 0] 0 1
    have hA₁ : A₁mat ∈ Matrix.symplecticGroup (Fin 2) F := by
      rw [SymplecticGroup.mem_iff]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [A₁mat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hA₂ : A₂mat ∈ Matrix.symplecticGroup (Fin 2) F := by
      rw [SymplecticGroup.mem_iff]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [A₂mat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    let A₁ : Sp4 F := ⟨A₁mat, hA₁⟩
    let A₂ : Sp4 F := ⟨A₂mat, hA₂⟩
    have hcomm_eq : A₁ * A₂ = transvection (e₀ : V F) c * (A₂ * A₁) := by
      refine Subtype.ext ?_
      ext i j
      have h2b : 2 * b = c := mul_div_cancel₀ c h2
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        (simp [A₁, A₂, A₁mat, A₂mat, transvection, transvectionMat, e₀, Matrix.J,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; try (rw [← h2b]; ring))
    have hcomm_eq' : ⁅A₁, A₂⁆ = transvection (e₀ : V F) c := by
      rw [commutatorElement_def, hcomm_eq]
      group
    rw [← hcomm_eq']
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top A₁) (Subgroup.mem_top A₂)
  · push Not at h2
    have hcard_gt : 2 < Fintype.card F := by
      have h1 : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    obtain ⟨a, ha0, ha1⟩ : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · simp [hall x hx]
      have hle := Finset.card_le_card hsub
      have h2le : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ] at hle
      omega
    have ha2 : a ^ 2 - 1 ≠ 0 := by
      intro hsq
      have hdiff : (a - 1) ^ 2 = a ^ 2 - 1 := by
        calc (a - 1) ^ 2 = a ^ 2 - (2 : F) * a + 1 := by ring
          _ = a ^ 2 - 0 * a + 1 := by rw [h2]
          _ = a ^ 2 + 1 := by ring
          _ = a ^ 2 - 1 := by
            have hneg1 : (-1 : F) = 1 := by
              calc (-1 : F) = (2 : F) - 1 := by rw [h2, zero_sub]
                _ = 1 := by ring
            rw [sub_eq_add_neg, hneg1]
      rw [← hdiff, sq_eq_zero_iff] at hsq
      exact ha1 (sub_eq_zero.mp hsq)
    let Dmat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
      Matrix.fromBlocks !![a, 0; 0, 1] 0 0 !![a⁻¹, 0; 0, 1]
    have hD : Dmat ∈ Matrix.symplecticGroup (Fin 2) F := by
      rw [SymplecticGroup.mem_iff]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Dmat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, ha0]
    let D : Sp4 F := ⟨Dmat, hD⟩
    have hDe0 : D.1 *ᵥ (e₀ : V F) = a • e₀ := by
      ext i
      rcases i with i | i <;> fin_cases i <;>
        simp [D, Dmat, e₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    let b : F := c * (a ^ 2 - 1)⁻¹
    have hcomm : ⁅D, transvection (e₀ : V F) b⁆ = transvection (e₀ : V F) c := by
      rw [commutatorElement_def, conj_transvection, hDe0, transvection_smul,
        transvection_inv, transvection_mul]
      congr 1
      calc a ^ 2 * b + -b = (a ^ 2 - 1) * (c * (a ^ 2 - 1)⁻¹) := by dsimp [b]; ring
        _ = c := by rw [mul_comm c _, ← mul_assoc, mul_inv_cancel₀ ha2, one_mul]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top D)
      (Subgroup.mem_top (transvection e₀ b))

theorem commutator_Sp4_eq_top [Fintype F] (hcard : Fintype.card F ≠ 2) :
    commutator (Sp4 F) = ⊤ := by
  rw [eq_top_iff, ← transvections_generate_Sp4]
  unfold transvectionSubgroup
  rw [Subgroup.closure_le]
  rintro _ ⟨v, c, rfl⟩
  by_cases hv : v = 0
  · subst hv; rw [transvection_zero_vec]; exact Subgroup.one_mem _
  · have he0 : (e₀ : V F) ≠ 0 := by
      intro h0; have := congrFun h0 (Sum.inl 0); simp [e₀] at this
    obtain ⟨g, _, hge0⟩ := transvection_transitive_nonzero he0 hv
    rw [← hge0, ← conj_transvection]
    exact Subgroup.Normal.conj_mem (inferInstance) _ (transvection_e0_mem_commutator hcard c) g

theorem isSimpleGroup_PSp4_of_card_ne_two [Fintype F] (hcard : Fintype.card F ≠ 2) :
    IsSimpleGroup (PSp4 F) := by
  have hperfect : commutator (PSp4 F) = ⊤ := by
    have hmap : Subgroup.map (QuotientGroup.mk' (Subgroup.center (Sp4 F))) (commutator (Sp4 F)) =
        commutator (PSp4 F) := by
      rw [commutator, commutator, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    rw [← hmap, commutator_Sp4_eq_top hcard]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  exact (psp4Iwasawa F).isSimpleGroup hperfect inferInstance

end IwasawaAndPerfect

section FieldSizeTwo

open OMA.S_mo_505965

variable {F : Type} [Field F] [Fintype F]

theorem f2_elems (hcard : Fintype.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  classical
  have huniv : ({0, 1} : Finset F) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    rw [Finset.card_pair h01, Finset.card_univ, hcard]
  have hx : x ∈ ({0, 1} : Finset F) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

theorem f2_two_eq_zero (hcard : Fintype.card F = 2) : (2 : F) = 0 := by
  rcases f2_elems hcard ((1 : F) + 1) with h0 | h1
  · simpa [← one_add_one_eq_two] using h0
  · exfalso
    have : (1 : F) = 0 := by
      calc (1 : F) = (1 + 1) - 1 := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    exact one_ne_zero this

theorem f2_neg_eq_self (hcard : Fintype.card F = 2) (x : F) : -x = x := by
  have h2 := f2_two_eq_zero hcard
  calc -x = (2 : F) * x - x := by rw [h2, zero_mul, zero_sub]
    _ = x := by ring

theorem f2_mul_self (hcard : Fintype.card F = 2) (x : F) : x * x = x := by
  rcases f2_elems hcard x with rfl | rfl <;> simp

/-- Standard quadratic form `q₀(u) = u₀ u₂ + u₁ u₃` polarizing to `ω` in characteristic 2. -/
def q₀ (u : V F) : F :=
  u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inl 1) * u (Sum.inr 1)

theorem q₀_add (hcard : Fintype.card F = 2) (u v : V F) :
    q₀ (u + v) = q₀ u + q₀ v + ω u v := by
  simp only [q₀, ω_eq, Pi.add_apply]
  have h0 := f2_neg_eq_self hcard (v (Sum.inr 0))
  have h1 := f2_neg_eq_self hcard (v (Sum.inr 1))
  rw [h0, h1]
  ring

theorem q₀_smul (hcard : Fintype.card F = 2) (c : F) (u : V F) :
    q₀ (c • u) = c * q₀ u := by
  simp only [q₀, Pi.smul_apply, smul_eq_mul]
  have hmul : c * c = c := f2_mul_self hcard c
  calc (c * u (Sum.inl 0)) * (c * u (Sum.inr 0)) + (c * u (Sum.inl 1)) * (c * u (Sum.inr 1))
      = (c * c) * (u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inl 1) * u (Sum.inr 1)) := by ring
    _ = c * (u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inl 1) * u (Sum.inr 1)) := by rw [hmul]

omit [Fintype F] in
theorem q₀_e₀ : q₀ (e₀ : V F) = 0 := by simp [q₀, e₀]

/-- Quadratic forms polarizing to `ω` with 6 zeros (Arf invariant 1). -/
abbrev Q1 (F : Type) [Field F] :=
  { q : V F → F // (∀ u v, q (u + v) = q u + q v + ω u v) ∧
    Nat.card { u : V F // q u = 0 } = 6 }

noncomputable def sp4ActQ1 (g : Sp4 F) (q : Q1 F) : Q1 F :=
  ⟨fun u => q.1 ((g⁻¹).1 *ᵥ u),
    ⟨fun u v => by
      dsimp only
      rw [Matrix.mulVec_add, q.2.1, ω_apply_mem],
     by
      trans Nat.card { u : V F // q.1 u = 0 }
      · refine Nat.card_congr ?_
        refine ⟨fun ⟨u, hu⟩ => ⟨(g⁻¹).1 *ᵥ u, hu⟩,
                fun ⟨w, hw⟩ => ⟨g.1 *ᵥ w, ?_⟩, ?_, ?_⟩
        · change q.1 ((g⁻¹).1 *ᵥ (g.1 *ᵥ w)) = 0
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
            Submonoid.coe_one, Matrix.one_mulVec]
          exact hw
        · intro ⟨u, hu⟩
          ext i
          change (g.1 *ᵥ ((g⁻¹).1 *ᵥ u)) i = u i
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel,
            Submonoid.coe_one, Matrix.one_mulVec]
        · intro ⟨w, hw⟩
          ext i
          change ((g⁻¹).1 *ᵥ (g.1 *ᵥ w)) i = w i
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
            Submonoid.coe_one, Matrix.one_mulVec]
      · exact q.2.2⟩⟩

noncomputable instance instMulActionSp4Q1 : MulAction (Sp4 F) (Q1 F) where
  smul := sp4ActQ1
  one_smul q := by
    ext u
    change q.1 (((1 : Sp4 F)⁻¹).1 *ᵥ u) = q.1 u
    simp
  mul_smul g₁ g₂ q := by
    ext u
    change q.1 (((g₁ * g₂)⁻¹).1 *ᵥ u) = q.1 ((g₂⁻¹).1 *ᵥ ((g₁⁻¹).1 *ᵥ u))
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

theorem q₀_zero_card (hcard : Fintype.card F = 2) :
    Nat.card { v : V F // q₀ v = 0 } = 10 := by
  classical
  let eV : V F ≃ (F × F) × (F × F) :=
    { toFun := fun v => ((v (Sum.inl 0), v (Sum.inr 0)), (v (Sum.inl 1), v (Sum.inr 1)))
      invFun := fun p i => match i with
        | Sum.inl 0 => p.1.1
        | Sum.inr 0 => p.1.2
        | Sum.inl 1 => p.2.1
        | Sum.inr 1 => p.2.2
      left_inv := fun v => by ext i; rcases i with i | i <;> fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
  have heq : Nat.card { v : V F // q₀ v = 0 } =
      Nat.card { p : (F × F) × (F × F) // p.1.1 * p.1.2 + p.2.1 * p.2.2 = 0 } := by
    refine Nat.card_congr ?_
    exact ⟨fun ⟨v, hv⟩ => ⟨eV v, hv⟩, fun ⟨p, hp⟩ => ⟨eV.symm p, hp⟩,
      fun ⟨v, _⟩ => Subtype.ext (eV.left_inv v), fun ⟨p, _⟩ => Subtype.ext (eV.right_inv p)⟩
  rw [heq]
  let eF : F ≃ Bool :=
    { toFun := fun x => decide (x = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun x => by rcases f2_elems hcard x with rfl | rfl <;> simp [zero_ne_one]
      right_inv := fun b => by cases b <;> simp [zero_ne_one] }
  have h11 : (1 : F) + 1 = 0 := by simpa [← one_add_one_eq_two] using f2_two_eq_zero hcard
  have heq2 : Nat.card { p : (F × F) × (F × F) // p.1.1 * p.1.2 + p.2.1 * p.2.2 = 0 } =
      Nat.card { q : (Bool × Bool) × (Bool × Bool) // ((q.1.1 && q.1.2) != (q.2.1 && q.2.2)) = false } := by
    refine Nat.card_congr ?_
    have hiff : ∀ p : (F × F) × (F × F),
        (p.1.1 * p.1.2 + p.2.1 * p.2.2 = 0) ↔
          (((eF p.1.1 && eF p.1.2) != (eF p.2.1 && eF p.2.2)) = false) := by
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rcases f2_elems hcard a with rfl | rfl <;>
        rcases f2_elems hcard b with rfl | rfl <;>
        rcases f2_elems hcard c with rfl | rfl <;>
        rcases f2_elems hcard d with rfl | rfl <;>
        simp [eF, zero_ne_one, one_ne_zero, h11]
    exact
      { toFun := fun ⟨p, hp⟩ => ⟨((eF p.1.1, eF p.1.2), (eF p.2.1, eF p.2.2)), (hiff p).mp hp⟩
        invFun := fun ⟨q, hq⟩ =>
          ⟨((eF.symm q.1.1, eF.symm q.1.2), (eF.symm q.2.1, eF.symm q.2.2)),
            (hiff _).mpr (by simpa [eF.apply_symm_apply] using hq)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, _⟩ => by simp [eF.symm_apply_apply]
        right_inv := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, _⟩ => by simp [eF.apply_symm_apply] }
  rw [heq2, Nat.card_eq_fintype_card]
  decide

theorem q₀_one_card (hcard : Fintype.card F = 2) :
    Nat.card { v : V F // q₀ v = 1 } = 6 := by
  classical
  have htot : Nat.card (V F) = 16 := by
    rw [Nat.card_eq_fintype_card]
    simp [V, Fintype.card_sum, hcard]
  have hpart : Nat.card { v : V F // q₀ v = 0 } +
      Nat.card { v : V F // q₀ v = 1 } = Nat.card (V F) := by
    have heqv : { v : V F // q₀ v = 0 } ⊕ { v : V F // q₀ v = 1 } ≃ V F :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v => if hv : q₀ v = 0 then Sum.inl ⟨v, hv⟩ else
          Sum.inr ⟨v, (f2_elems hcard (q₀ v)).resolve_left hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · have hv0 : q₀ v ≠ 0 := by rw [hv]; exact one_ne_zero
            simp [hv0]
        right_inv := fun v => by by_cases hv : q₀ v = 0 <;> simp [hv] }
    rw [← Nat.card_sum]
    exact Nat.card_congr heqv
  rw [q₀_zero_card hcard, htot] at hpart
  omega

def qOf (a : V F) (u : V F) : F := q₀ u + ω a u

theorem qOf_polarizes (hcard : Fintype.card F = 2) (a u v : V F) :
    qOf a (u + v) = qOf a u + qOf a v + ω u v := by
  simp only [qOf, q₀_add hcard, ω_add_right]
  ring

theorem qOf_card_eq_six_iff (hcard : Fintype.card F = 2) (a : V F) :
    Nat.card { u : V F // qOf a u = 0 } = 6 ↔ q₀ a = 1 := by
  have hshift : ∀ u : V F, qOf a u = q₀ (u + a) + q₀ a := by
    intro u
    rw [q₀_add hcard, ω_skew a u, f2_neg_eq_self hcard (ω a u), qOf]
    have : q₀ a + q₀ a = 0 := by
      calc q₀ a + q₀ a = (2 : F) * q₀ a := by ring
        _ = 0 := by rw [f2_two_eq_zero hcard, zero_mul]
    calc q₀ u + ω a u = q₀ u + ω a u + (q₀ a + q₀ a) := by rw [this, add_zero]
      _ = q₀ u + q₀ a + ω a u + q₀ a := by ring
  have hcard_eq : Nat.card { u : V F // qOf a u = 0 } =
      Nat.card { v : V F // q₀ v = q₀ a } := by
    refine Nat.card_congr ?_
    have heqv_cond : ∀ u : V F, qOf a u = 0 ↔ q₀ (u + a) = q₀ a := by
      intro u
      rw [hshift u]
      constructor
      · intro h
        have h2 := f2_two_eq_zero hcard
        calc q₀ (u + a) = (q₀ (u + a) + q₀ a) + q₀ a - (2 : F) * q₀ a := by ring
          _ = 0 + q₀ a - 0 := by rw [h, h2, zero_mul]
          _ = q₀ a := by ring
      · intro h
        rw [h]
        calc q₀ a + q₀ a = (2 : F) * q₀ a := by ring
          _ = 0 := by rw [f2_two_eq_zero hcard, zero_mul]
    exact
      { toFun := fun ⟨u, hu⟩ => ⟨u + a, (heqv_cond u).mp hu⟩
        invFun := fun ⟨v, hv⟩ => ⟨v - a, (heqv_cond (v - a)).mpr (by simpa using hv)⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (add_sub_cancel_right u a)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (sub_add_cancel v a) }
  rw [hcard_eq]
  rcases f2_elems hcard (q₀ a) with h0 | h1
  · rw [h0, q₀_zero_card hcard]
    constructor <;> intro h <;> simp_all
  · rw [h1, q₀_one_card hcard]
    simp

theorem exists_a_of_Q1 (hcard : Fintype.card F = 2) (q : Q1 F) :
    ∃! a : V F, q₀ a = 1 ∧ q.1 = qOf a := by
  let L : V F → F := fun u => q.1 u - q₀ u
  have hL_add : ∀ u v : V F, L (u + v) = L u + L v := by
    intro u v
    simp only [L, q.2.1 u v, q₀_add hcard]
    ring
  have hL_smul : ∀ c : F, ∀ u : V F, L (c • u) = c * L u := by
    intro c u
    rcases f2_elems hcard c with rfl | rfl
    · have h0 : L 0 = 0 := by
        have := hL_add 0 0
        rw [zero_add] at this
        calc L 0 = L 0 + L 0 - L 0 := by ring
          _ = L 0 - L 0 := by rw [← this]
          _ = 0 := sub_self _
      simp [h0]
    · simp
  let a : V F := fun i => match i with
    | Sum.inl 0 => L e₂
    | Sum.inl 1 => L e₃
    | Sum.inr 0 => L e₀
    | Sum.inr 1 => L e₁
  have hωa : ∀ u : V F, ω a u = L u := by
    intro u
    have hu : u = u (Sum.inl 0) • e₀ + u (Sum.inl 1) • e₁ +
        u (Sum.inr 0) • e₂ + u (Sum.inr 1) • e₃ := by
      ext i; rcases i with i | i <;> fin_cases i <;> simp [e₀, e₁, e₂, e₃]
    conv_rhs => rw [hu]
    rw [hL_add, hL_add, hL_add, hL_smul, hL_smul, hL_smul, hL_smul]
    rw [ω_eq]
    have h0 := f2_neg_eq_self hcard (u (Sum.inr 0))
    have h1 := f2_neg_eq_self hcard (u (Sum.inr 1))
    rw [h0, h1]
    simp [a]
    ring
  have hqeq : q.1 = qOf a := by
    ext u
    have := hωa u
    dsimp [L] at this
    dsimp [qOf]
    calc q.1 u = q₀ u + (q.1 u - q₀ u) := by ring
      _ = q₀ u + ω a u := by rw [this]
  have hq0 : q₀ a = 1 := by
    rw [← qOf_card_eq_six_iff hcard a, ← hqeq]
    exact q.2.2
  refine ⟨a, ⟨hq0, hqeq⟩, ?_⟩
  rintro a' ⟨_, ha'⟩
  have hωeq : ∀ u : V F, ω (a' - a) u = 0 := by
    intro u
    have := congrFun ha' u
    rw [hqeq] at this
    dsimp [qOf] at this
    rw [ω_sub_left]
    calc ω a' u - ω a u = (q₀ u + ω a' u) - (q₀ u + ω a u) := by ring
      _ = 0 := by rw [this, sub_self]
  by_contra hne
  obtain ⟨z, hz⟩ := exists_ω_ne_zero (sub_ne_zero.mpr hne)
  exact hz (hωeq z)

theorem transvection_e0_act_qOf (hcard : Fintype.card F = 2) (a : V F) :
    (fun u => qOf a (((transvection (e₀ : V F) 1)⁻¹).1 *ᵥ u)) =
      qOf (a + (1 + ω a e₀) • e₀) := by
  ext u
  rw [transvection_inv, f2_neg_eq_self hcard (1 : F), transvection_mulVec, one_mul]
  simp only [qOf]
  rw [q₀_add hcard, q₀_smul hcard, q₀_e₀, mul_zero, add_zero]
  rw [ω_smul_right, ω_add_right, ω_smul_right, ω_add_left, ω_smul_left]
  have hsq : ω u e₀ * ω u e₀ = ω u e₀ := f2_mul_self hcard _
  have hskew2 : ω u e₀ = ω e₀ u := by rw [ω_skew, f2_neg_eq_self hcard]
  calc q₀ u + ω u e₀ * ω u e₀ + (ω a u + ω u e₀ * ω a e₀)
      = q₀ u + ω u e₀ + (ω a u + ω u e₀ * ω a e₀) := by rw [hsq]
    _ = q₀ u + (ω a u + (1 + ω a e₀) * ω e₀ u) := by rw [← hskew2]; ring

theorem sign_transvection_e0 [DecidableEq (Q1 F)] [Fintype (Q1 F)] (hcard : Fintype.card F = 2) :
    Equiv.Perm.sign (MulAction.toPerm (transvection (e₀ : V F) 1 : Sp4 F) : Equiv.Perm (Q1 F)) = -1 := by
  let a₁ : V F := e₁ + e₃
  let a₂ : V F := e₀ + e₁ + e₃
  have hq1 : q₀ a₁ = 1 := by simp [a₁, q₀, e₁, e₃]
  have hq2 : q₀ a₂ = 1 := by simp [a₂, q₀, e₀, e₁, e₃]
  let Q₁ : Q1 F := ⟨qOf a₁, ⟨qOf_polarizes hcard a₁, (qOf_card_eq_six_iff hcard a₁).mpr hq1⟩⟩
  let Q₂ : Q1 F := ⟨qOf a₂, ⟨qOf_polarizes hcard a₂, (qOf_card_eq_six_iff hcard a₂).mpr hq2⟩⟩
  have hne12 : Q₁ ≠ Q₂ := by
    intro heq
    have h1 := congrArg (fun q : Q1 F => q.1 e₂) heq
    have : qOf a₁ e₂ = qOf a₂ e₂ := h1
    simp [qOf, a₁, a₂, ω_add_left] at this
  have hswap : (MulAction.toPerm (transvection (e₀ : V F) 1 : Sp4 F) : Equiv.Perm (Q1 F)) =
      Equiv.swap Q₁ Q₂ := by
    refine Equiv.ext fun q => ?_
    rcases exists_a_of_Q1 hcard q with ⟨a, ⟨hqa, hqeq⟩, _⟩
    have hact : ((transvection (e₀ : V F) 1 : Sp4 F) • q).1 = qOf (a + (1 + ω a e₀) • e₀) := by
      change (fun u => q.1 (((transvection (e₀ : V F) 1)⁻¹).1 *ᵥ u)) = _
      rw [hqeq, transvection_e0_act_qOf hcard a]
    rcases f2_elems hcard (ω a e₀) with hω0 | hω1
    · have ha2 : a (Sum.inr 0) = 0 := by simpa [ω_eq, e₀] using hω0
      have hprod : a (Sum.inl 1) * a (Sum.inr 1) = 1 := by
        simpa [q₀, ha2] using hqa
      have ha1 : a (Sum.inl 1) = 1 := by
        rcases f2_elems hcard (a (Sum.inl 1)) with h0 | h1
        · rw [h0, zero_mul] at hprod; exact absurd hprod zero_ne_one
        · exact h1
      have ha3 : a (Sum.inr 1) = 1 := by
        rcases f2_elems hcard (a (Sum.inr 1)) with h0 | h1
        · rw [h0, mul_zero] at hprod; exact absurd hprod zero_ne_one
        · exact h1
      rcases f2_elems hcard (a (Sum.inl 0)) with ha0 | ha0
      · have haeq1 : a = a₁ := by
          ext i; rcases i with i | i <;> fin_cases i <;> simp [a₁, e₁, e₃, ha0, ha1, ha2, ha3]
        have hqQ1 : q = Q₁ := Subtype.ext (by rw [hqeq, haeq1])
        subst hqQ1
        rw [Equiv.swap_apply_left]
        apply Subtype.ext
        change ((transvection (e₀ : V F) 1 : Sp4 F) • Q₁).1 = Q₂.1
        rw [hact]
        have hsum : a + (1 + ω a e₀) • e₀ = a₂ := by
          rw [haeq1, show ω a₁ e₀ = 0 from by simp [a₁, ω_add_left], add_zero, one_smul]
          ext i; rcases i with i | i <;> fin_cases i <;> simp [a₁, a₂, e₀, e₁, e₃]
        rw [hsum]
      · have haeq2 : a = a₂ := by
          ext i; rcases i with i | i <;> fin_cases i <;> simp [a₂, e₀, e₁, e₃, ha0, ha1, ha2, ha3]
        have hqQ2 : q = Q₂ := Subtype.ext (by rw [hqeq, haeq2])
        subst hqQ2
        rw [Equiv.swap_apply_right]
        apply Subtype.ext
        change ((transvection (e₀ : V F) 1 : Sp4 F) • Q₂).1 = Q₁.1
        rw [hact]
        have hsum : a + (1 + ω a e₀) • e₀ = a₁ := by
          rw [haeq2, show ω a₂ e₀ = 0 from by simp [a₂, ω_add_left, ω_self], add_zero, one_smul]
          have h11 : (1 : F) + 1 = 0 := by simpa [← one_add_one_eq_two] using f2_two_eq_zero hcard
          ext i; rcases i with i | i <;> fin_cases i <;>
            simp [a₁, a₂, e₀, e₁, e₃, h11]
        rw [hsum]
    · have hne1 : q ≠ Q₁ := by
        intro h
        have h1 := congrArg (fun x : Q1 F => x.1 e₀) h
        change q.1 e₀ = qOf a₁ e₀ at h1
        rw [hqeq, qOf, q₀_e₀, hω1, zero_add] at h1
        simp [qOf, q₀, a₁, ω_eq, e₀, e₁, e₃] at h1
      have hne2 : q ≠ Q₂ := by
        intro h
        have h1 := congrArg (fun x : Q1 F => x.1 e₀) h
        change q.1 e₀ = qOf a₂ e₀ at h1
        rw [hqeq, qOf, q₀_e₀, hω1, zero_add] at h1
        simp [qOf, q₀, a₂, ω_eq, e₀, e₁, e₃] at h1
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      apply Subtype.ext
      change ((transvection (e₀ : V F) 1 : Sp4 F) • q).1 = q.1
      rw [hact, hqeq, hω1]
      have h11 : (1 : F) + 1 = 0 := by simpa [← one_add_one_eq_two] using f2_two_eq_zero hcard
      rw [h11, zero_smul, add_zero]
  rw [hswap, Equiv.Perm.sign_swap hne12]

theorem isSimpleGroup_PSp4_of_card_eq_two (hcard : Fintype.card F = 2) :
    ¬ IsSimpleGroup (PSp4 F) := by
  classical
  intro hsimple
  have hcenter_bot : Subgroup.center (Sp4 F) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [center_Sp4_iff] at hg
    refine Subtype.ext ?_
    rcases hg with h1 | h1
    · exact h1
    · rw [h1]
      ext i j
      simp [f2_neg_eq_self hcard]
  let φ₀ : Sp4 F →* ℤˣ := (Equiv.Perm.sign : Equiv.Perm (Q1 F) →* ℤˣ).comp
    (MulAction.toPermHom (Sp4 F) (Q1 F))
  let φ : PSp4 F →* ℤˣ := QuotientGroup.lift (Subgroup.center (Sp4 F)) φ₀ (by
    intro g hg
    rw [hcenter_bot, Subgroup.mem_bot] at hg
    subst hg
    exact map_one φ₀)
  let t₀ : Sp4 F := transvection (e₀ : V F) 1
  let t₁ : Sp4 F := transvection (e₁ : V F) 1
  have hφt0 : φ (QuotientGroup.mk t₀) = -1 := sign_transvection_e0 hcard
  have hconj01 : ∃ g : Sp4 F, g * t₀ * g⁻¹ = t₁ := by
    have he0 : (e₀ : V F) ≠ 0 := by intro h; have := congrFun h (Sum.inl 0); simp [e₀] at this
    have he1 : (e₁ : V F) ≠ 0 := by intro h; have := congrFun h (Sum.inl 1); simp [e₁] at this
    obtain ⟨g, _, hge⟩ := transvection_transitive_nonzero he0 he1
    exact ⟨g, by rw [conj_transvection, hge]⟩
  rcases hconj01 with ⟨g, hg01⟩
  have hφt1 : φ (QuotientGroup.mk t₁) = -1 := by
    have h1 : φ (QuotientGroup.mk t₁) = φ (QuotientGroup.mk (g * t₀ * g⁻¹)) := by rw [hg01]
    rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      map_mul, map_mul, map_inv, hφt0]
    calc φ (QuotientGroup.mk g) * (-1) * (φ (QuotientGroup.mk g))⁻¹
        = (-1) * (φ (QuotientGroup.mk g) * (φ (QuotientGroup.mk g))⁻¹) := by
            rw [mul_comm (φ (QuotientGroup.mk g)) (-1), mul_assoc]
      _ = -1 := by rw [mul_inv_cancel, mul_one]
  let k : Sp4 F := t₀ * t₁
  have hφk : φ (QuotientGroup.mk k) = 1 := by
    dsimp [k]
    change φ (QuotientGroup.mk t₀ * QuotientGroup.mk t₁) = 1
    rw [map_mul, hφt0, hφt1]
    norm_num
  have hk_ne : (QuotientGroup.mk k : PSp4 F) ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff, hcenter_bot, Subgroup.mem_bot] at h1
    have hv := congrArg (fun x : Sp4 F => x.1 *ᵥ (e₂ : V F)) h1
    have hke2 : k.1 *ᵥ (e₂ : V F) = e₂ + e₀ := by
      change (t₀ * t₁).1 *ᵥ (e₂ : V F) = e₂ + e₀
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      have ht1e2 : t₁.1 *ᵥ (e₂ : V F) = e₂ := by
        dsimp [t₁]; rw [transvection_mulVec, ω_e₂_e₁, mul_zero, zero_smul, add_zero]
      have ht0e2 : t₀.1 *ᵥ (e₂ : V F) = e₂ + e₀ := by
        dsimp [t₀]; rw [transvection_mulVec, ω_e₂_e₀, mul_one, one_smul]
      rw [ht1e2, ht0e2]
    rw [hke2, Submonoid.coe_one, Matrix.one_mulVec] at hv
    have h0 := congrFun hv (Sum.inl 0)
    simp [e₀, e₂] at h0
  rcases hsimple.eq_bot_or_eq_top_of_normal φ.ker inferInstance with hbot | htop
  · have hmem : (QuotientGroup.mk k : PSp4 F) ∈ φ.ker := hφk
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hk_ne hmem
  · have hmem : (QuotientGroup.mk t₀ : PSp4 F) ∈ φ.ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker, hφt0] at hmem
    norm_num at hmem

end FieldSizeTwo

end OMA.Proof_mo_505965

theorem OMA.solution : type_of% @OMA.S_mo_505965.main := by
  intro F _ _
  constructor
  · intro hsimple hcard
    exact OMA.Proof_mo_505965.isSimpleGroup_PSp4_of_card_eq_two hcard hsimple
  · intro hne
    exact OMA.Proof_mo_505965.isSimpleGroup_PSp4_of_card_ne_two hne
