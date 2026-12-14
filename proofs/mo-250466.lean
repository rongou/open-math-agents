import OMAStatements.S_mo_250466

-- Problem: Exceptional symmetric spaces with quaternionic structure
-- Upstream: statements/mo-250466.lean
-- Credit: @TeranUpchurch

namespace MO250466

open OMA.S_mo_250466
open scoped Matrix Quaternion

private instance endLieRing {M : Type*} [AddCommGroup M] [Module ℝ M] :
    LieRing (Module.End ℝ M) :=
  LieRing.ofAssociativeRing

private instance endLieAlgebra {M : Type*} [AddCommGroup M] [Module ℝ M] :
    LieAlgebra ℝ (Module.End ℝ M) :=
  LieAlgebra.ofAssociativeAlgebra

private instance matLieRing (n : Type*) [Fintype n] [DecidableEq n] :
    LieRing (Matrix n n ℝ) :=
  LieRing.ofAssociativeRing

private instance matLieAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    LieAlgebra ℝ (Matrix n n ℝ) :=
  LieAlgebra.ofAssociativeAlgebra

/-! ### Part 1: General quaternionic structure from the `Sp(1)` factor -/

lemma quat_normSq_eq (q : ℍ[ℝ]) :
    q.normSq = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def]; ring

lemma quat_add_normSq (a b : ℍ[ℝ]) :
    (a + b).normSq = (a.re + b.re) ^ 2 + (a.imI + b.imI) ^ 2 +
      (a.imJ + b.imJ) ^ 2 + (a.imK + b.imK) ^ 2 := by
  simp [Quaternion.normSq_def]; ring

lemma normSq_quatI : quatI.1.normSq = 1 := by
  rw [quat_normSq_eq]
  change (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
  norm_num

lemma normSq_quatJ : quatJ.1.normSq = 1 := by
  rw [quat_normSq_eq]
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = 1
  norm_num

lemma normSq_quatK : quatK.1.normSq = 1 := by
  rw [quat_normSq_eq]
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2 = 1
  norm_num

lemma normSq_quatI_add_quatJ : (quatI + quatJ).1.normSq = 2 := by
  change (quatI.1 + quatJ.1).normSq = 2
  rw [quat_add_normSq]
  change (0 + 0 : ℝ) ^ 2 + (1 + 0) ^ 2 + (0 + 1) ^ 2 + (0 + 0) ^ 2 = 2
  norm_num

lemma normSq_quatJ_add_quatK : (quatJ + quatK).1.normSq = 2 := by
  change (quatJ.1 + quatK.1).normSq = 2
  rw [quat_add_normSq]
  change (0 + 0 : ℝ) ^ 2 + (0 + 0) ^ 2 + (1 + 0) ^ 2 + (0 + 1) ^ 2 = 2
  norm_num

lemma normSq_quatK_add_quatI : (quatK + quatI).1.normSq = 2 := by
  change (quatK.1 + quatI.1).normSq = 2
  rw [quat_add_normSq]
  change (0 + 0 : ℝ) ^ 2 + (0 + 1) ^ 2 + (0 + 0) ^ 2 + (1 + 0) ^ 2 = 2
  norm_num

lemma quat_comm_re (a b : ℍ[ℝ]) : (a * b - b * a).re = 0 := by simp; ring
lemma quat_comm_imI (a b : ℍ[ℝ]) :
    (a * b - b * a).imI = 2 * (a.imJ * b.imK - a.imK * b.imJ) := by simp; ring
lemma quat_comm_imJ (a b : ℍ[ℝ]) :
    (a * b - b * a).imJ = 2 * (a.imK * b.imI - a.imI * b.imK) := by simp; ring
lemma quat_comm_imK (a b : ℍ[ℝ]) :
    (a * b - b * a).imK = 2 * (a.imI * b.imJ - a.imJ * b.imI) := by simp; ring

lemma bracket_quatI_quatJ : ⁅quatI, quatJ⁆ = (2 : ℝ) • quatK := by
  apply Subtype.ext
  change quatI.1 * quatJ.1 - quatJ.1 * quatI.1 = (2 : ℝ) • quatK.1
  ext
  · rw [quat_comm_re]; change (0 : ℝ) = 2 * 0; norm_num
  · rw [quat_comm_imI]; change 2 * ((0 : ℝ) * 0 - 0 * 1) = 2 * 0; norm_num
  · rw [quat_comm_imJ]; change 2 * ((0 : ℝ) * 0 - 1 * 0) = 2 * 0; norm_num
  · rw [quat_comm_imK]; change 2 * ((1 : ℝ) * 1 - 0 * 0) = 2 * 1; norm_num

lemma bracket_quatJ_quatK : ⁅quatJ, quatK⁆ = (2 : ℝ) • quatI := by
  apply Subtype.ext
  change quatJ.1 * quatK.1 - quatK.1 * quatJ.1 = (2 : ℝ) • quatI.1
  ext
  · rw [quat_comm_re]; change (0 : ℝ) = 2 * 0; norm_num
  · rw [quat_comm_imI]; change 2 * ((1 : ℝ) * 1 - 0 * 0) = 2 * 1; norm_num
  · rw [quat_comm_imJ]; change 2 * ((0 : ℝ) * 0 - 0 * 1) = 2 * 0; norm_num
  · rw [quat_comm_imK]; change 2 * ((0 : ℝ) * 0 - 1 * 0) = 2 * 0; norm_num

lemma bracket_quatK_quatI : ⁅quatK, quatI⁆ = (2 : ℝ) • quatJ := by
  apply Subtype.ext
  change quatK.1 * quatI.1 - quatI.1 * quatK.1 = (2 : ℝ) • quatJ.1
  ext
  · rw [quat_comm_re]; change (0 : ℝ) = 2 * 0; norm_num
  · rw [quat_comm_imI]; change 2 * ((0 : ℝ) * 0 - 1 * 0) = 2 * 0; norm_num
  · rw [quat_comm_imJ]; change 2 * ((1 : ℝ) * 1 - 0 * 0) = 2 * 1; norm_num
  · rw [quat_comm_imK]; change 2 * ((0 : ℝ) * 0 - 0 * 1) = 2 * 0; norm_num

lemma sp1_decomp (q : sp1Lie) :
    q = q.1.imI • quatI + q.1.imJ • quatJ + q.1.imK • quatK := by
  apply Subtype.ext
  ext
  · have hq : q.1.re = 0 := q.2
    change q.1.re = q.1.imI * 0 + q.1.imJ * 0 + q.1.imK * 0
    linarith
  · change q.1.imI = q.1.imI * 1 + q.1.imJ * 0 + q.1.imK * 0; ring
  · change q.1.imJ = q.1.imI * 0 + q.1.imJ * 1 + q.1.imK * 0; ring
  · change q.1.imK = q.1.imI * 0 + q.1.imJ * 0 + q.1.imK * 1; ring

lemma end_mul_of_anticomm_comm {M : Type*} [AddCommGroup M] [Module ℝ M]
    {A B C : Module.End ℝ M}
    (hA : A ^ 2 = -1) (hB : B ^ 2 = -1)
    (hAB2 : (A + B) ^ 2 = -(2 : ℝ) • (1 : Module.End ℝ M))
    (hLie : A * B - B * A = (2 : ℝ) • C) :
    A * B = C := by
  have hAnti : A * B + B * A = 0 := by
    have h1 : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
      rw [sq, sq, sq]; noncomm_ring
    rw [hAB2, hA, hB] at h1
    have h2 : -(2 : ℝ) • (1 : Module.End ℝ M) = -1 + -1 := by
      rw [neg_smul, two_smul, neg_add]
    rw [h2] at h1
    have h3 : (A * B + B * A) + (-1 + -1) = 0 + (-1 + -1) := by
      calc (A * B + B * A) + (-1 + -1) = -1 + A * B + B * A + -1 := by abel
        _ = -1 + -1 := h1.symm
        _ = 0 + (-1 + -1) := (zero_add _).symm
    exact add_right_cancel h3
  have h2AB : (2 : ℝ) • (A * B) = (2 : ℝ) • C := by
    rw [two_smul, ← hLie]
    calc A * B + A * B = (A * B + B * A) + (A * B - B * A) := by abel
      _ = 0 + (A * B - B * A) := by rw [hAnti]
      _ = A * B - B * A := zero_add _
  exact smul_right_injective (Module.End ℝ M) two_ne_zero h2AB

def quatToEnd {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (J₁ J₂ J₃ : Module.End ℝ (pSub θ))
    (h1 : J₁ ^ 2 = -1) (h2 : J₂ ^ 2 = -1) (h3 : J₃ ^ 2 = -1)
    (h12 : J₁ * J₂ = J₃) (h23 : J₂ * J₃ = J₁) (h31 : J₃ * J₁ = J₂) :
    ℍ[ℝ] →+* Module.End ℝ (pSub θ) where
  toFun q := q.re • 1 + q.imI • J₁ + q.imJ • J₂ + q.imK • J₃
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    change (x.re + y.re) • 1 + (x.imI + y.imI) • J₁ + (x.imJ + y.imJ) • J₂ +
      (x.imK + y.imK) • J₃ = _
    simp only [add_smul]
    abel
  map_mul' x y := by
    have h21 : J₂ * J₁ = -J₃ := by
      calc J₂ * J₁ = J₂ * (J₂ * J₃) := by rw [h23]
        _ = (J₂ ^ 2) * J₃ := by rw [sq, mul_assoc]
        _ = -1 * J₃ := by rw [h2]
        _ = -J₃ := by ext v; simp
    have h32 : J₃ * J₂ = -J₁ := by
      calc J₃ * J₂ = J₃ * (J₃ * J₁) := by rw [h31]
        _ = (J₃ ^ 2) * J₁ := by rw [sq, mul_assoc]
        _ = -1 * J₁ := by rw [h3]
        _ = -J₁ := by ext v; simp
    have h13 : J₁ * J₃ = -J₂ := by
      calc J₁ * J₃ = J₁ * (J₁ * J₂) := by rw [h12]
        _ = (J₁ ^ 2) * J₂ := by rw [sq, mul_assoc]
        _ = -1 * J₂ := by rw [h1]
        _ = -J₂ := by ext v; simp
    have h1sq : J₁ * J₁ = -1 := by rw [← sq, h1]
    have h2sq : J₂ * J₂ = -1 := by rw [← sq, h2]
    have h3sq : J₃ * J₃ = -1 := by rw [← sq, h3]
    have hre : (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK := by
      simp
    have himI : (x * y).imI = x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ := by
      simp
    have himJ : (x * y).imJ = x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI := by
      simp
    have himK : (x * y).imK = x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re := by
      simp
    rw [hre, himI, himJ, himK]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      h1sq, h2sq, h3sq, h12, h23, h31, h21, h32, h13, smul_neg, neg_smul,
      sub_eq_add_neg, add_smul, smul_add, mul_smul]
    module

theorem wolf_quat_structure {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (W : WolfPairData θ) :
    let J₁ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatI)
    let J₂ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatJ)
    let J₃ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatK)
    let Q : Submodule ℝ (Module.End ℝ (pSub θ)) := Submodule.span ℝ {J₁, J₂, J₃}
    J₁ ^ 2 = -1 ∧ J₂ ^ 2 = -1 ∧ J₃ ^ 2 = -1 ∧
    J₁ * J₂ = J₃ ∧ J₂ * J₃ = J₁ ∧ J₃ * J₁ = J₂ ∧ J₁ * J₂ * J₃ = -1 ∧
    (∃ _ : Module ℍ[ℝ] (pSub θ),
      ∀ (r : ℝ) (v : pSub θ), (algebraMap ℝ ℍ[ℝ] r) • v = r • v) ∧
    (∀ x : W.kSub,
      isotropyRep θ (x : hSub θ) * J₁ - J₁ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₂ - J₂ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₃ - J₃ * isotropyRep θ (x : hSub θ) = 0) ∧
    (∀ (x : hSub θ) (T : Module.End ℝ (pSub θ)),
      T ∈ Q → isotropyRep θ x * T - T * isotropyRep θ x ∈ Q) := by
  intro J₁ J₂ J₃ Q
  have hneg1 : -(1 : ℝ) • (1 : Module.End ℝ (pSub θ)) = -1 := by ext v; simp
  have h1 : J₁ ^ 2 = -1 := by
    have h := W.quat_action quatI
    rw [normSq_quatI] at h
    exact h.trans hneg1
  have h2 : J₂ ^ 2 = -1 := by
    have h := W.quat_action quatJ
    rw [normSq_quatJ] at h
    exact h.trans hneg1
  have h3 : J₃ ^ 2 = -1 := by
    have h := W.quat_action quatK
    rw [normSq_quatK] at h
    exact h.trans hneg1
  have h12 : J₁ * J₂ = J₃ := by
    apply end_mul_of_anticomm_comm h1 h2
    · have h := W.quat_action (quatI + quatJ)
      rw [normSq_quatI_add_quatJ] at h
      simpa [J₁, J₂, map_add] using h
    · change ⁅J₁, J₂⁆ = (2 : ℝ) • J₃
      simp only [J₁, J₂, J₃, ← LieHom.map_lie, bracket_quatI_quatJ, map_smul]
  have h23 : J₂ * J₃ = J₁ := by
    apply end_mul_of_anticomm_comm h2 h3
    · have h := W.quat_action (quatJ + quatK)
      rw [normSq_quatJ_add_quatK] at h
      simpa [J₂, J₃, map_add] using h
    · change ⁅J₂, J₃⁆ = (2 : ℝ) • J₁
      simp only [J₁, J₂, J₃, ← LieHom.map_lie, bracket_quatJ_quatK, map_smul]
  have h31 : J₃ * J₁ = J₂ := by
    apply end_mul_of_anticomm_comm h3 h1
    · have h := W.quat_action (quatK + quatI)
      rw [normSq_quatK_add_quatI] at h
      simpa [J₁, J₃, map_add] using h
    · change ⁅J₃, J₁⁆ = (2 : ℝ) • J₂
      simp only [J₁, J₂, J₃, ← LieHom.map_lie, bracket_quatK_quatI, map_smul]
  have h123 : J₁ * J₂ * J₃ = -1 := by
    rw [h12, ← sq, h3]
  have hMod : ∃ _ : Module ℍ[ℝ] (pSub θ),
      ∀ (r : ℝ) (v : pSub θ), (algebraMap ℝ ℍ[ℝ] r) • v = r • v := by
    let f := quatToEnd θ J₁ J₂ J₃ h1 h2 h3 h12 h23 h31
    refine ⟨Module.compHom (pSub θ) f, ?_⟩
    intro r v
    change f (algebraMap ℝ ℍ[ℝ] r) v = r • v
    simp [f, quatToEnd, Quaternion.algebraMap_def]
  have hkComm : ∀ x : W.kSub,
      isotropyRep θ (x : hSub θ) * J₁ - J₁ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₂ - J₂ * isotropyRep θ (x : hSub θ) = 0 ∧
      isotropyRep θ (x : hSub θ) * J₃ - J₃ * isotropyRep θ (x : hSub θ) = 0 := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · change ⁅isotropyRep θ (x : hSub θ), isotropyRep θ (W.sp1Hom quatI)⁆ = 0
      rw [← LieHom.map_lie, W.comm_k_sp1 x quatI, map_zero]
    · change ⁅isotropyRep θ (x : hSub θ), isotropyRep θ (W.sp1Hom quatJ)⁆ = 0
      rw [← LieHom.map_lie, W.comm_k_sp1 x quatJ, map_zero]
    · change ⁅isotropyRep θ (x : hSub θ), isotropyRep θ (W.sp1Hom quatK)⁆ = 0
      rw [← LieHom.map_lie, W.comm_k_sp1 x quatK, map_zero]
  have hNorm : ∀ (x : hSub θ) (T : Module.End ℝ (pSub θ)),
      T ∈ Q → isotropyRep θ x * T - T * isotropyRep θ x ∈ Q := by
    intro x T hT
    have hx : x ∈ W.kSub.toSubmodule ⊔ W.sp1Hom.range.toSubmodule := by
      rw [W.span_h]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨kx, hkx, yx, hyx, rfl⟩
    rcases hyx with ⟨q, rfl⟩
    have hsp1_mem : ∀ r : sp1Lie, isotropyRep θ (W.sp1Hom r) ∈ Q := by
      intro r
      rw [sp1_decomp r]
      simp only [map_add, map_smul]
      refine Q.add_mem (Q.add_mem ?_ ?_) ?_
      · exact Q.smul_mem _ (Submodule.subset_span (by left; rfl))
      · exact Q.smul_mem _ (Submodule.subset_span (by right; left; rfl))
      · exact Q.smul_mem _ (Submodule.subset_span (by right; right; rfl))
    have h_basis : ∀ (r : sp1Lie),
        isotropyRep θ (kx + W.sp1Hom q) * isotropyRep θ (W.sp1Hom r) -
          isotropyRep θ (W.sp1Hom r) * isotropyRep θ (kx + W.sp1Hom q) ∈ Q := by
      intro r
      change ⁅isotropyRep θ (kx + W.sp1Hom q), isotropyRep θ (W.sp1Hom r)⁆ ∈ Q
      rw [← LieHom.map_lie, add_lie, W.comm_k_sp1 ⟨kx, hkx⟩ r, zero_add,
        ← LieHom.map_lie]
      exact hsp1_mem ⁅q, r⁆
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · intro S hS
      rcases hS with rfl | rfl | rfl
      · exact h_basis quatI
      · exact h_basis quatJ
      · exact h_basis quatK
    · simp [Q.zero_mem]
    · intro A B _ _ hA hB
      have hadd : ∀ Z : Module.End ℝ (pSub θ),
          Z * (A + B) - (A + B) * Z = (Z * A - A * Z) + (Z * B - B * Z) :=
        fun Z => by noncomm_ring
      rw [hadd]
      exact Q.add_mem hA hB
    · intro c A _ hA
      simpa [smul_sub] using Q.smul_mem c hA
  exact ⟨h1, h2, h3, h12, h23, h31, h123, hMod, hkComm, hNorm⟩

/-! ### Part 2: Concrete Grassmannian Wolf spaces `G^+_{4,m}` in `so(4+m)` -/

def matL1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def matL2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

def matL3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

lemma matL1_transpose : matL1ᵀ = -matL1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL1]

lemma matL2_transpose : matL2ᵀ = -matL2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL2]

lemma matL3_transpose : matL3ᵀ = -matL3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matL3]

lemma matL1_sq : matL1 * matL1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL2_sq : matL2 * matL2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL2, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL3_sq : matL3 * matL3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL1_mul_L2 : matL1 * matL2 = matL3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL2_mul_L1 : matL2 * matL1 = -matL3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL2_mul_L3 : matL2 * matL3 = matL1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL3_mul_L2 : matL3 * matL2 = -matL1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL3_mul_L1 : matL3 * matL1 = matL2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

lemma matL1_mul_L3 : matL1 * matL3 = -matL2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, matL2, matL3, Matrix.mul_apply, Fin.sum_univ_four]

def quatMat (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  q.imI • matL1 + q.imJ • matL2 + q.imK • matL3

lemma quatMat_transpose (q : ℍ[ℝ]) : (quatMat q)ᵀ = -quatMat q := by
  simp only [quatMat, Matrix.transpose_add, Matrix.transpose_smul,
    matL1_transpose, matL2_transpose, matL3_transpose, smul_neg, neg_add]

lemma quatMat_sq (q : sp1Lie) : quatMat q.1 * quatMat q.1 = -(q.1.normSq) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hre : q.1.re = 0 := q.2
  simp only [quatMat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    matL1_sq, matL2_sq, matL3_sq, matL1_mul_L2, matL2_mul_L1, matL2_mul_L3, matL3_mul_L2,
    matL3_mul_L1, matL1_mul_L3, Quaternion.normSq_def]
  ext i j
  by_cases hij : i = j <;> simp [hij, hre] <;> ring

lemma quatMat_lie (x y : sp1Lie) :
    quatMat (⁅x, y⁆ : sp1Lie).1 = quatMat x.1 * quatMat y.1 - quatMat y.1 * quatMat x.1 := by
  have hx : x.1.re = 0 := x.2
  have hy : y.1.re = 0 := y.2
  have hI : (⁅x, y⁆ : sp1Lie).1.imI = 2 * (x.1.imJ * y.1.imK - x.1.imK * y.1.imJ) := by
    change (x.1 * y.1 - y.1 * x.1).imI = _
    simp [hx, hy]; ring
  have hJ : (⁅x, y⁆ : sp1Lie).1.imJ = 2 * (x.1.imK * y.1.imI - x.1.imI * y.1.imK) := by
    change (x.1 * y.1 - y.1 * x.1).imJ = _
    simp [hx, hy]; ring
  have hK : (⁅x, y⁆ : sp1Lie).1.imK = 2 * (x.1.imI * y.1.imJ - x.1.imJ * y.1.imI) := by
    change (x.1 * y.1 - y.1 * x.1).imK = _
    simp [hx, hy]; ring
  simp only [quatMat, hI, hJ, hK, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, matL1_sq, matL2_sq, matL3_sq, matL1_mul_L2, matL2_mul_L1,
    matL2_mul_L3, matL3_mul_L2, matL3_mul_L1, matL1_mul_L3]
  ext i j
  simp
  ring

lemma blockSign_eq_fromBlocks (m : ℕ) :
    blockSign m = Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0
      (-1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j <;> simp [blockSign, hij]
  · simp [blockSign]
  · simp [blockSign]
  · by_cases hij : i = j <;> simp [blockSign, hij]

lemma grassmannInvolution_invol (m : ℕ) (x : soLie m) :
    grassmannInvolution m (grassmannInvolution m x) = x := by
  apply Subtype.ext
  have hSS : blockSign m * blockSign m = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;> simp [blockSign, Matrix.one_apply, hij]
    · simp [blockSign]
    · simp [blockSign]
    · by_cases hij : i = j <;> simp [blockSign, Matrix.one_apply, hij]
  change blockSign m * (blockSign m * (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) *
      blockSign m) * blockSign m = (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)
  calc blockSign m * (blockSign m * (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) *
          blockSign m) * blockSign m
      = (blockSign m * blockSign m) * (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) *
          (blockSign m * blockSign m) := by
        simp only [Matrix.mul_assoc]
    _ = (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := by
        rw [hSS, Matrix.one_mul, Matrix.mul_one]

def grassmannSp1Hom (m : ℕ) : sp1Lie →ₗ⁅ℝ⁆ hSub (grassmannInvolution m) where
  toFun q := ⟨⟨Matrix.fromBlocks (quatMat q.1) 0 0 0, by
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks (quatMat q.1) 0 0 0)ᵀ * 1 =
      1 * -(Matrix.fromBlocks (quatMat q.1) 0 0 0)
    simp [Matrix.fromBlocks_transpose, quatMat_transpose, Matrix.fromBlocks_neg]⟩, by
    change grassmannInvolution m ⟨Matrix.fromBlocks (quatMat q.1) 0 0 0, _⟩ =
      ⟨Matrix.fromBlocks (quatMat q.1) 0 0 0, _⟩
    apply Subtype.ext
    change blockSign m * Matrix.fromBlocks (quatMat q.1) 0 0 0 * blockSign m =
      Matrix.fromBlocks (quatMat q.1) 0 0 0
    rw [blockSign_eq_fromBlocks m, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    simp [quatMat, add_smul, Matrix.fromBlocks_add]
    abel
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext
    simp [quatMat, mul_smul, Matrix.fromBlocks_smul]
  map_lie' {x y} := by
    apply Subtype.ext; apply Subtype.ext
    change Matrix.fromBlocks (quatMat (⁅x, y⁆ : sp1Lie).1) 0 0 0 =
      Matrix.fromBlocks (quatMat x.1) 0 0 0 * Matrix.fromBlocks (quatMat y.1) 0 0 0 -
      Matrix.fromBlocks (quatMat y.1) 0 0 0 * Matrix.fromBlocks (quatMat x.1) 0 0 0
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, quatMat_lie]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

def grassmannKSub (m : ℕ) : LieSubalgebra ℝ (hSub (grassmannInvolution m)) where
  carrier := {x : hSub (grassmannInvolution m) | ∀ q : sp1Lie, ⁅x, grassmannSp1Hom m q⁆ = 0}
  zero_mem' q := by simp
  add_mem' {x y} hx hy q := by
    change ⁅x + y, grassmannSp1Hom m q⁆ = 0
    rw [add_lie, hx q, hy q, add_zero]
  smul_mem' c {x} hx q := by
    change ⁅c • x, grassmannSp1Hom m q⁆ = 0
    rw [smul_lie, hx q, smul_zero]
  lie_mem' {x y} hx hy q := by
    rw [lie_lie, hy q, hx q, lie_zero, lie_zero, sub_self]

lemma hSub_grassmann_block (m : ℕ) (x : hSub (grassmannInvolution m)) :
    (∀ i : Fin 4, ∀ j : Fin m, (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i) (Sum.inr j) = 0) ∧
    (∀ j : Fin m, ∀ i : Fin 4, (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inr j) (Sum.inl i) = 0) := by
  have hx : grassmannInvolution m x.1 = x.1 := x.2
  have hxM := congr_arg (fun z : soLie m => (z : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)) hx
  constructor
  · intro i j
    have hij := congr_fun (congr_fun hxM (Sum.inl i)) (Sum.inr j)
    change (blockSign m * (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)
        (Sum.inl i) (Sum.inr j) =
      (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i) (Sum.inr j) at hij
    simp only [blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr,
      one_mul, mul_neg, mul_one] at hij
    linarith
  · intro j i
    have hji := congr_fun (congr_fun hxM (Sum.inr j)) (Sum.inl i)
    change (blockSign m * (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)
        (Sum.inr j) (Sum.inl i) =
      (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inr j) (Sum.inl i) at hji
    simp only [blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr,
      neg_mul, one_mul, mul_one] at hji
    linarith

lemma pSub_grassmann_block (m : ℕ) (v : pSub (grassmannInvolution m)) :
    (∀ i₁ i₂ : Fin 4, (v : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i₁) (Sum.inl i₂) = 0) ∧
    (∀ j₁ j₂ : Fin m, (v : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inr j₁) (Sum.inr j₂) = 0) := by
  have hv : grassmannInvolution m v.1 = -v.1 := v.2
  have hvM := congr_arg (fun z : soLie m => (z : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)) hv
  constructor
  · intro i₁ i₂
    have hii := congr_fun (congr_fun hvM (Sum.inl i₁)) (Sum.inl i₂)
    change (blockSign m * (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)
        (Sum.inl i₁) (Sum.inl i₂) =
      -((v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i₁) (Sum.inl i₂)) at hii
    simp only [blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl,
      one_mul, mul_one] at hii
    linarith
  · intro j₁ j₂
    have hjj := congr_fun (congr_fun hvM (Sum.inr j₁)) (Sum.inr j₂)
    change (blockSign m * (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)
        (Sum.inr j₁) (Sum.inr j₂) =
      -((v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inr j₁) (Sum.inr j₂)) at hjj
    simp only [blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inr,
      neg_mul, mul_neg, neg_neg, one_mul, mul_one] at hjj
    linarith

lemma so4_comm_of_vanish (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hSkew : Dᵀ = -D)
    (h1 : D 0 1 + D 2 3 = 0) (h2 : D 0 2 - D 1 3 = 0) (h3 : D 0 3 + D 1 2 = 0) :
    D * matL1 = matL1 * D ∧ D * matL2 = matL2 * D ∧ D * matL3 = matL3 * D := by
  have hD : ∀ i j : Fin 4, D j i = -D i j := by
    intro i j
    have := congr_fun (congr_fun hSkew i) j
    simpa using this
  have h00 := hD 0 0; have h11 := hD 1 1; have h22 := hD 2 2; have h33 := hD 3 3
  have h10 := hD 0 1; have h20 := hD 0 2; have h30 := hD 0 3
  have h21 := hD 1 2; have h31 := hD 1 3; have h32 := hD 2 3
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL1, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL2, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matL3, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

def grassmannWolfPair (m : ℕ) : WolfPairData (grassmannInvolution m) where
  hθ := grassmannInvolution_invol m
  kSub := grassmannKSub m
  sp1Hom := grassmannSp1Hom m
  comm_k_sp1 x q := x.2 q
  span_h := by
    rw [eq_top_iff]
    intro x _
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j =>
      (x : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i) (Sum.inl j))
    let c₁ : ℝ := -(A 0 1 + A 2 3) / 2
    let c₂ : ℝ := -(A 0 2 - A 1 3) / 2
    let c₃ : ℝ := -(A 0 3 + A 1 2) / 2
    let q : sp1Lie := c₁ • quatI + c₂ • quatJ + c₃ • quatK
    have hkx : x - grassmannSp1Hom m q ∈ grassmannKSub m := by
      intro r
      apply Subtype.ext; apply Subtype.ext
      let D : Matrix (Fin 4) (Fin 4) ℝ := A - quatMat q.1
      have hA_skew : Aᵀ = -A := by
        have hxA := x.1.2
        rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hxA
        have hxT : (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)ᵀ =
            -(x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := by
          simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using hxA
        ext i j
        have := congr_fun (congr_fun hxT (Sum.inl i)) (Sum.inl j)
        simpa [A] using this
      have hD_skew : Dᵀ = -D := by
        simp [D, Matrix.transpose_sub, hA_skew, quatMat_transpose]
        abel
      have hq_coords : q.1.imI = c₁ ∧ q.1.imJ = c₂ ∧ q.1.imK = c₃ := by
        refine ⟨?_, ?_, ?_⟩
        · change c₁ * 1 + c₂ * 0 + c₃ * 0 = c₁; ring
        · change c₁ * 0 + c₂ * 1 + c₃ * 0 = c₂; ring
        · change c₁ * 0 + c₂ * 0 + c₃ * 1 = c₃; ring
      have hD1 : D 0 1 + D 2 3 = 0 := by
        simp [D, quatMat, matL1, matL2, matL3, hq_coords.1, hq_coords.2.1, hq_coords.2.2, c₁]
        ring
      have hD2 : D 0 2 - D 1 3 = 0 := by
        simp [D, quatMat, matL1, matL2, matL3, hq_coords.1, hq_coords.2.1, hq_coords.2.2, c₂]
        ring
      have hD3 : D 0 3 + D 1 2 = 0 := by
        simp [D, quatMat, matL1, matL2, matL3, hq_coords.1, hq_coords.2.1, hq_coords.2.2, c₃]
        ring
      have hDcomm := so4_comm_of_vanish D hD_skew hD1 hD2 hD3
      have hDr : D * quatMat r.1 = quatMat r.1 * D := by
        simp only [quatMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hDcomm.1, hDcomm.2.1, hDcomm.2.2]
      have hblk := hSub_grassmann_block m x
      have hX_split : (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) -
          (grassmannSp1Hom m q).1.1 =
          Matrix.fromBlocks D 0 0 (Matrix.of (fun i j =>
            (x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inr i) (Sum.inr j))) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp [D, A, grassmannSp1Hom, Matrix.fromBlocks]
        · simp [hblk.1 i j, grassmannSp1Hom, Matrix.fromBlocks]
        · simp [hblk.2 i j, grassmannSp1Hom, Matrix.fromBlocks]
        · simp [grassmannSp1Hom, Matrix.fromBlocks]
      change ((x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) - (grassmannSp1Hom m q).1.1) *
          (grassmannSp1Hom m r).1.1 -
        (grassmannSp1Hom m r).1.1 *
          ((x.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) - (grassmannSp1Hom m q).1.1) = 0
      rw [hX_split]
      change Matrix.fromBlocks D 0 0 _ * Matrix.fromBlocks (quatMat r.1) 0 0 0 -
        Matrix.fromBlocks (quatMat r.1) 0 0 0 * Matrix.fromBlocks D 0 0 _ = 0
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hDr]
      simp [sub_self]
    have hmem : (x - grassmannSp1Hom m q) + grassmannSp1Hom m q ∈
        (grassmannKSub m).toSubmodule ⊔ (grassmannSp1Hom m).range.toSubmodule :=
      Submodule.add_mem_sup hkx ⟨q, rfl⟩
    simpa using hmem
  quat_action q := by
    ext1 v
    apply Subtype.ext; apply Subtype.ext
    rw [sq]
    have hv_blk := pSub_grassmann_block m v
    let B : Matrix (Fin 4) (Fin m) ℝ := Matrix.of (fun i j =>
      (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i) (Sum.inr j))
    have hv_skew : (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)ᵀ =
        -(v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := by
      have hvA := v.1.2
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hvA
      simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using hvA
    have hv_split : (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) =
        Matrix.fromBlocks 0 B (-Bᵀ) 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [hv_blk.1 i j, Matrix.fromBlocks]
      · simp [B, Matrix.fromBlocks]
      · have := congr_fun (congr_fun hv_skew (Sum.inr i)) (Sum.inl j)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        simp [B, Matrix.fromBlocks, this]
      · simp [hv_blk.2 i j, Matrix.fromBlocks]
    change (((isotropyRep (grassmannInvolution m) (grassmannSp1Hom m q))
        (isotropyRep (grassmannInvolution m) (grassmannSp1Hom m q) v) : pSub (grassmannInvolution m)) :
        Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) =
      -(q.1.normSq) • (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)
    have hstep : ∀ (W : Matrix (Fin 4) (Fin m) ℝ),
        Matrix.fromBlocks (quatMat q.1) 0 0 0 * Matrix.fromBlocks 0 W (-Wᵀ) 0 -
        Matrix.fromBlocks 0 W (-Wᵀ) 0 * Matrix.fromBlocks (quatMat q.1) 0 0 0 =
        Matrix.fromBlocks 0 (quatMat q.1 * W) (-(quatMat q.1 * W)ᵀ) 0 := by
      intro W
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.transpose_mul, quatMat_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]
    have hq_mat : ((grassmannSp1Hom m q).1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) =
        Matrix.fromBlocks (quatMat q.1) 0 0 0 := rfl
    change (grassmannSp1Hom m q).1.1 * ((grassmannSp1Hom m q).1.1 * (v.1 : Matrix _ _ ℝ) -
        (v.1 : Matrix _ _ ℝ) * (grassmannSp1Hom m q).1.1) -
      ((grassmannSp1Hom m q).1.1 * (v.1 : Matrix _ _ ℝ) -
        (v.1 : Matrix _ _ ℝ) * (grassmannSp1Hom m q).1.1) * (grassmannSp1Hom m q).1.1 =
      -(q.1.normSq) • (v.1 : Matrix _ _ ℝ)
    rw [hv_split, hq_mat, hstep B, hstep (quatMat q.1 * B), ← Matrix.mul_assoc, quatMat_sq q]
    simp [neg_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_neg]

def pEquiv (m : ℕ) : pSub (grassmannInvolution m) ≃ₗ[ℝ] Matrix (Fin 4) (Fin m) ℝ where
  toFun v := Matrix.of (fun i j =>
    (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) (Sum.inl i) (Sum.inr j))
  map_add' u v := by ext i j; simp
  map_smul' c v := by ext i j; simp
  invFun B := ⟨⟨Matrix.fromBlocks 0 B (-Bᵀ) 0, by
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks 0 B (-Bᵀ) 0)ᵀ * 1 = 1 * -(Matrix.fromBlocks 0 B (-Bᵀ) 0)
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]⟩, by
    change grassmannInvolution m ⟨Matrix.fromBlocks 0 B (-Bᵀ) 0, _⟩ =
      -⟨Matrix.fromBlocks 0 B (-Bᵀ) 0, _⟩
    apply Subtype.ext
    change blockSign m * Matrix.fromBlocks 0 B (-Bᵀ) 0 * blockSign m =
      -Matrix.fromBlocks 0 B (-Bᵀ) 0
    rw [blockSign_eq_fromBlocks m, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_neg]⟩
  left_inv v := by
    apply Subtype.ext; apply Subtype.ext
    have hv_blk := pSub_grassmann_block m v
    have hv_skew : (v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)ᵀ =
        -(v.1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := by
      have hvA := v.1.2
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hvA
      simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using hvA
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [hv_blk.1 i j, Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · have := congr_fun (congr_fun hv_skew (Sum.inr i)) (Sum.inl j)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp [Matrix.fromBlocks, this]
    · simp [hv_blk.2 i j, Matrix.fromBlocks]
  right_inv B := by
    ext i j
    simp [Matrix.fromBlocks]

theorem grassmann_wolf (m : ℕ) (_hm : 1 ≤ m) :
    Nonempty (WolfPairData (grassmannInvolution m)) ∧
    Module.finrank ℝ (pSub (grassmannInvolution m)) = 4 * m := by
  refine ⟨⟨grassmannWolfPair m⟩, ?_⟩
  rw [(pEquiv m).finrank_eq, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one]

/-! ### Part 3: Exceptional chain dimension identities -/

theorem exceptional_dims :
    (∀ k : Fin 4,
      let a := divAlgDim k
      let dimH := wolfKDim k + 3
      let dimP := titsLieDim k - dimH
      titsLieDim k = ([52, 78, 133, 248].getD k 0) ∧
      dimH = ([24, 38, 69, 136].getD k 0) ∧
      dimP = ([28, 40, 64, 112].getD k 0) ∧
      dimP = 16 + 12 * a ∧
      dimP = 4 * (4 + 3 * a) ∧
      dimP = grassmannDim 4 (4 + a) + 8 * a ∧
      grassmannDim 4 (4 + a) = ([20, 24, 32, 48].getD k 0)) ∧
    (∀ k : Fin 3,
      let a := 2 ^ (k : ℕ)
      (titsLieDim ⟨k + 1, by omega⟩ - (wolfKDim ⟨k + 1, by omega⟩ + 3)) -
        (titsLieDim ⟨k, by omega⟩ - (wolfKDim ⟨k, by omega⟩ + 3)) = 12 * a ∧
      grassmannDim 4 (4 + 2 * a) - grassmannDim 4 (4 + a) = 4 * a) ∧
    (grassmannDim 4 5 = 20 ∧ grassmannDim 4 4 = 16 ∧ grassmannDim 4 3 = 12 ∧ 14 - 6 = 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [divAlgDim, derDim, titsLieDim, wolfKDim, grassmannDim]
  · intro k
    fin_cases k <;> norm_num [divAlgDim, derDim, titsLieDim, wolfKDim, grassmannDim]
  · norm_num [grassmannDim]

end MO250466

theorem OMA.solution : type_of% @OMA.S_mo_250466.main :=
  ⟨fun θ W => MO250466.wolf_quat_structure θ W,
   fun m hm => MO250466.grassmann_wolf m hm,
   MO250466.exceptional_dims⟩
