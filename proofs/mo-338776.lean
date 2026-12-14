import OMAStatements.S_mo_338776
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.S_mo_338776

variable {F : Type*} [Field F]

theorem x_finSum_eq (g : ℕ → F) : ∀ n, finSum n g = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by rw [finSum, x_finSum_eq g n, Finset.sum_range_succ]

theorem x_finSumFin_eq {n : ℕ} (f : Fin n → F) : finSumFin f = ∑ i, f i := by
  rw [finSumFin, x_finSum_eq, ← Fin.sum_univ_eq_sum_range]
  simp

theorem x_mm {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : matMul A B = A * B := by
  funext i j
  simp [matMul, x_finSumFin_eq, Matrix.mul_apply]

theorem x_mid {n : ℕ} : (matId : Mat F n) = (1 : Matrix (Fin n) (Fin n) F) := by
  funext i j
  simp [matId, Matrix.one_apply]

theorem x_msm {n : ℕ} (c : F) (A : Matrix (Fin n) (Fin n) F) : matSmul c A = c • A := by
  funext i j
  simp [matSmul]

theorem x_mv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) : matVecMul A v = A *ᵥ v := by
  funext i
  simp [matVecMul, x_finSumFin_eq, Matrix.mulVec, dotProduct]

def x_conjHom (H : HermitianField F) : F →+* F where
  toFun := H.conj
  map_one' := H.conj_one
  map_mul' := H.conj_mul
  map_zero' := H.conj_zero
  map_add' := H.conj_add

def x_ct (H : HermitianField F) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => H.conj (A j i)

theorem x_ct_eq (H : HermitianField F) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    matConjTranspose H A = x_ct H A := rfl

theorem x_ct_mul (H : HermitianField F) {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    x_ct H (A * B) = x_ct H B * x_ct H A := by
  funext i j
  simp only [x_ct, Matrix.mul_apply]
  have := map_sum (x_conjHom H) (fun k => A j k * B k i) Finset.univ
  simp only [x_conjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [this]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [H.conj_mul, mul_comm]

theorem x_ct_smul (H : HermitianField F) {n : ℕ} (c : F) (A : Matrix (Fin n) (Fin n) F) :
    x_ct H (c • A) = H.conj c • x_ct H A := by
  funext i j
  simp [x_ct, H.conj_mul]

theorem x_ct_one (H : HermitianField F) {n : ℕ} : x_ct H (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  funext i j
  simp only [x_ct, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [H.conj_one]
  · rw [if_neg (Ne.symm h), if_neg h, H.conj_zero]

theorem x_ct_ct (H : HermitianField F) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    x_ct H (x_ct H A) = A := by
  funext i j; simp [x_ct, H.conj_conj]


theorem x_ne_zero_of_inv {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) F) (h : A * B = 1) :
    A ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro hA
  rw [hA, Matrix.zero_mul] at h
  exact zero_ne_one h

theorem x_pos (H : HermitianField F) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (h : ∑ i, ∑ k, H.conj (A k i) * A k i = 0) : A = 0 := by
  let g : Fin n × Fin n → F := fun p => A p.1 p.2
  let f : ℕ → F := fun t => if ht : t < n * n then g (finProdFinEquiv.symm ⟨t, ht⟩) else 0
  have e1 : finSum (n * n) (fun t => H.conj (f t) * f t) =
      ∑ t : Fin (n * n), H.conj (g (finProdFinEquiv.symm t)) * g (finProdFinEquiv.symm t) := by
    rw [x_finSum_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [f]
  have e2 : ∑ t : Fin (n * n), H.conj (g (finProdFinEquiv.symm t)) * g (finProdFinEquiv.symm t) =
      ∑ p : Fin n × Fin n, H.conj (g p) * g p :=
    Equiv.sum_comp finProdFinEquiv.symm (fun p => H.conj (g p) * g p)
  have e3 : ∑ p : Fin n × Fin n, H.conj (g p) * g p = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact h
  have hz := H.sum_norm_sq_eq_zero (n * n) f (by rw [e1, e2, e3])
  funext k i
  have := hz (finProdFinEquiv (k, i)).1 (finProdFinEquiv (k, i)).2
  simp only [f, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply, g] at this
  exact this

theorem x_trace_ct (H : HermitianField F) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    Matrix.trace (x_ct H A * A) = ∑ i, ∑ k, H.conj (A k i) * A k i := by
  simp [Matrix.trace, Matrix.mul_apply, x_ct]

theorem x_schur (H : HermitianField F) {I : Type*} {n : ℕ} (hev : HasEigenvalue F n)
    (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ γ, matMul M (ρ.rep γ) = matMul (ρ.rep γ) M) :
    ∃ c : F, M = c • (1 : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨c, v, ⟨i, hi⟩, hv⟩ := hev M
  let R : I → Matrix (Fin n) (Fin n) F := fun γ => ρ.rep γ
  have hM' : ∀ γ, M * R γ = R γ * M := fun γ => by
    have := hM γ
    rw [x_mm M (ρ.rep γ), x_mm (ρ.rep γ) M] at this
    exact this
  rw [x_mv M v] at hv
  refine ⟨c, ?_⟩
  let W : (Fin n → F) → Prop := fun w => M *ᵥ w = c • w
  have hW : IsInvariantSubspace ρ W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show M *ᵥ 0 = c • 0
      simp
    · intro u w hu hw
      show M *ᵥ (u + w) = c • (u + w)
      rw [Matrix.mulVec_add, hu, hw, smul_add]
    · intro a w hw
      show M *ᵥ (a • w) = c • (a • w)
      rw [Matrix.mulVec_smul, hw, smul_comm]
    · intro γ w hw
      show M *ᵥ (matVecMul (ρ.rep γ) w) = c • (matVecMul (ρ.rep γ) w)
      rw [x_mv (ρ.rep γ) w]
      show M *ᵥ (R γ *ᵥ w) = c • (R γ *ᵥ w)
      rw [Matrix.mulVec_mulVec, hM' γ, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  rcases hirr W hW with h | h
  · exact absurd (h v hv i) hi
  · funext a b
    have := congrFun (h (Pi.single b 1)) a
    simp [Pi.single_apply, Matrix.one_apply] at this ⊢
    exact this


def x_rp {H : HermitianField F} {I : Type*} {n : ℕ} (ρ : UnitaryRep H I n) (γ : I) :
    Matrix (Fin n) (Fin n) F := ρ.rep γ

theorem x_conv {H : HermitianField F} {I : Type*} {n : ℕ} (ρ : UnitaryRep H I n) (γ : I)
    (A : Matrix (Fin n) (Fin n) F) (χ : F) :
    matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) ↔ A * x_rp ρ γ = χ • (x_rp ρ γ * A) := by
  rw [x_mm A (ρ.rep γ), x_mm (ρ.rep γ) A, x_msm]
  rfl

theorem x_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsInvertible A ↔ ∃ B : Matrix (Fin n) (Fin n) F, A * B = 1 ∧ B * A = 1 := by
  constructor
  · rintro ⟨B, h1, h2⟩
    rw [x_mm A B, x_mid] at h1
    rw [x_mm B A, x_mid] at h2
    exact ⟨B, h1, h2⟩
  · rintro ⟨B, h1, h2⟩
    refine ⟨B, ?_, ?_⟩
    · rw [x_mm A B, x_mid]; exact h1
    · rw [x_mm B A, x_mid]; exact h2

theorem x_unit {H : HermitianField F} {I : Type*} {n : ℕ} (ρ : UnitaryRep H I n) (γ : I) :
    x_ct H (x_rp ρ γ) * x_rp ρ γ = 1 ∧ x_rp ρ γ * x_ct H (x_rp ρ γ) = 1 := by
  obtain ⟨h1, h2⟩ := ρ.unitary γ
  rw [x_ct_eq H (ρ.rep γ), x_mm (x_ct H (ρ.rep γ)) (ρ.rep γ), x_mid] at h1
  rw [x_ct_eq H (ρ.rep γ), x_mm (ρ.rep γ) (x_ct H (ρ.rep γ)), x_mid] at h2
  exact ⟨h1, h2⟩

theorem x_mult (H : HermitianField F) {n : ℕ} (A R : Matrix (Fin n) (Fin n) F) (hA : A ≠ 0)
    (hu1 : x_ct H R * R = 1) (hu2 : R * x_ct H R = 1) (χ : F) (h : A * R = χ • (R * A)) :
    H.conj χ * χ = 1 ∧ R * (x_ct H A * A) = (x_ct H A * A) * R := by
  have hct : x_ct H R * x_ct H A = H.conj χ • (x_ct H A * x_ct H R) := by
    rw [← x_ct_mul, h, x_ct_smul, x_ct_mul]
  have h1 : x_ct H R * (x_ct H A * A) * R = (H.conj χ * χ) • (x_ct H A * A) := by
    calc x_ct H R * (x_ct H A * A) * R = (x_ct H R * x_ct H A) * (A * R) := by
          simp only [Matrix.mul_assoc]
      _ = (H.conj χ • (x_ct H A * x_ct H R)) * (χ • (R * A)) := by rw [hct, h]
      _ = (H.conj χ * χ) • (x_ct H A * (x_ct H R * R) * A) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu1, Matrix.mul_one]
  have htr : Matrix.trace (x_ct H R * (x_ct H A * A) * R) = Matrix.trace (x_ct H A * A) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu2, Matrix.one_mul]
  have hP : Matrix.trace (x_ct H A * A) ≠ 0 := by
    rw [x_trace_ct]; intro h0; exact hA (x_pos H A h0)
  have hc : H.conj χ * χ = 1 := by
    rw [h1, Matrix.trace_smul, smul_eq_mul] at htr
    exact mul_right_cancel₀ hP (htr.trans (one_mul _).symm)
  refine ⟨hc, ?_⟩
  rw [hc, one_smul] at h1
  calc R * (x_ct H A * A) = R * (x_ct H R * (x_ct H A * A) * R) := by rw [h1]
    _ = (R * x_ct H R) * (x_ct H A * A) * R := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu2, Matrix.one_mul]

theorem x_p1 (F I : Type) [Field F] (H : HermitianField F) (n : Nat)
    (hn : 1 ≤ n) (hev : HasEigenvalue F n) (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ)
    (A : Matrix (Fin n) (Fin n) F) (hA : IsProjCentralizer ρ A) :
    IsUnitaryProj H A ∧
        (∀ (γ : I) (χ : F), matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
          H.conj χ * χ = 1) := by
  obtain ⟨hinv, hcent⟩ := hA
  obtain ⟨B, hAB, _⟩ := (x_inv A).1 hinv
  have hA0 := x_ne_zero_of_inv hn A B hAB
  have hmult : ∀ γ χ, matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
      H.conj χ * χ = 1 ∧ x_rp ρ γ * (x_ct H A * A) = (x_ct H A * A) * x_rp ρ γ := by
    intro γ χ h
    exact x_mult H A (x_rp ρ γ) hA0 (x_unit ρ γ).1 (x_unit ρ γ).2 χ ((x_conv ρ γ A χ).1 h)
  refine ⟨?_, fun γ χ h => (hmult γ χ h).1⟩
  obtain ⟨c, hc⟩ := x_schur H hev ρ hirr (x_ct H A * A) (fun γ => by
    obtain ⟨χ, h⟩ := hcent γ
    rw [x_mm (x_ct H A * A) (ρ.rep γ), x_mm (ρ.rep γ) (x_ct H A * A)]
    exact ((hmult γ χ h).2).symm)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, zero_smul] at hc
    apply hA0
    apply x_pos H A
    rw [← x_trace_ct, hc, Matrix.trace_zero]
  · have e : x_ct H (x_ct H A * A) = x_ct H A * A := by rw [x_ct_mul, x_ct_ct]
    rw [hc, x_ct_smul, x_ct_one] at e
    have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this
  · rw [x_ct_eq H A, x_mm (x_ct H A) A, x_mid, x_msm, hc]

theorem x_uniq {n : ℕ} (hn : 1 ≤ n) (A B R Rc : Matrix (Fin n) (Fin n) F) (hAB : A * B = 1)
    (hu2 : R * Rc = 1) (χ₁ χ₂ : F) (h1 : A * R = χ₁ • (R * A)) (h2 : A * R = χ₂ • (R * A)) :
    χ₁ = χ₂ := by
  have hRA : R * A ≠ 0 := x_ne_zero_of_inv hn (R * A) (B * Rc) (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, hu2])
  have : (χ₁ - χ₂) • (R * A) = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hRA

theorem x_chi_ne {n : ℕ} (hn : 1 ≤ n) (A B R Rc : Matrix (Fin n) (Fin n) F) (hBA : B * A = 1)
    (hu2 : R * Rc = 1) (χ : F) (h : A * R = χ • (R * A)) : χ ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at h
  have : (1 : Matrix (Fin n) (Fin n) F) = 0 := by
    calc (1 : Matrix (Fin n) (Fin n) F) = B * A * (R * Rc) := by rw [hBA, hu2, Matrix.one_mul]
      _ = B * (A * R) * Rc := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h]; simp
  exact x_ne_zero_of_inv hn 1 1 (Matrix.one_mul 1) this

theorem x_p2b (H : HermitianField F) {I : Type*} {n : ℕ} (hn : 1 ≤ n) (hev : HasEigenvalue F n)
    (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ)
    (A Ai B Bi : Matrix (Fin n) (Fin n) F) (hAAi : A * Ai = 1) (hAiA : Ai * A = 1)
    (hBBi : B * Bi = 1)
    (hcent : ∀ γ, ∃ χ : F, A * x_rp ρ γ = χ • (x_rp ρ γ * A) ∧ B * x_rp ρ γ = χ • (x_rp ρ γ * B)) :
    ∃ c : F, c ≠ 0 ∧ B = c • A := by
  obtain ⟨c, hc⟩ := x_schur H hev ρ hirr (B * Ai) (fun γ => by
    rw [x_mm (B * Ai) (ρ.rep γ), x_mm (ρ.rep γ) (B * Ai)]
    show B * Ai * x_rp ρ γ = x_rp ρ γ * (B * Ai)
    obtain ⟨χ, hA, hB⟩ := hcent γ
    have hχ := x_chi_ne hn A Ai (x_rp ρ γ) _ hAiA (x_unit ρ γ).2 χ hA
    have hRA : x_rp ρ γ * Ai = χ • (Ai * x_rp ρ γ) := by
      calc x_rp ρ γ * Ai = Ai * (A * x_rp ρ γ) * Ai := by
            rw [← Matrix.mul_assoc Ai A, hAiA, Matrix.one_mul]
        _ = Ai * (χ • (x_rp ρ γ * A)) * Ai := by rw [hA]
        _ = χ • (Ai * x_rp ρ γ * (A * Ai)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = χ • (Ai * x_rp ρ γ) := by rw [hAAi, Matrix.mul_one]
    have hAiR : Ai * x_rp ρ γ = χ⁻¹ • (x_rp ρ γ * Ai) := by
      rw [hRA, smul_smul, inv_mul_cancel₀ hχ, one_smul]
    calc B * Ai * x_rp ρ γ = B * (Ai * x_rp ρ γ) := Matrix.mul_assoc _ _ _
      _ = χ⁻¹ • (B * x_rp ρ γ * Ai) := by rw [hAiR, Matrix.mul_smul, Matrix.mul_assoc]
      _ = χ⁻¹ • (χ • (x_rp ρ γ * B) * Ai) := by rw [hB]
      _ = x_rp ρ γ * (B * Ai) := by
          rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hχ, one_smul, Matrix.mul_assoc])
  have hBe : B = c • A := by
    calc B = B * (Ai * A) := by rw [hAiA, Matrix.mul_one]
      _ = (B * Ai) * A := (Matrix.mul_assoc _ _ _).symm
      _ = c • A := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨c, ?_, hBe⟩
  intro h0
  rw [h0, zero_smul] at hBe
  exact x_ne_zero_of_inv hn B Bi hBBi hBe


theorem x_p2 (F I : Type) [Field F] (H : HermitianField F) (n : Nat)
    (hn : 1 ≤ n) (hev : HasEigenvalue F n) (ρ : UnitaryRep H I n) (hirr : IsIrreducible ρ) :
        (∀ (A : Matrix (Fin n) (Fin n) F), IsInvertible A →
          ∀ (γ : I) (χ₁ χ₂ : F),
            matMul A (ρ.rep γ) = matSmul χ₁ (matMul (ρ.rep γ) A) →
            matMul A (ρ.rep γ) = matSmul χ₂ (matMul (ρ.rep γ) A) → χ₁ = χ₂) ∧
        (∀ (A B : Matrix (Fin n) (Fin n) F), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
          (∀ (γ : I) (χ : F),
            matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
            matMul B (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) B)) →
          ProjEq A B) ∧
        (∀ (A B : Matrix (Fin n) (Fin n) F), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
          ProjEq (matMul A B) (matMul B A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA γ χ₁ χ₂ h1 h2
    obtain ⟨B, hAB, _⟩ := (x_inv A).1 hA
    exact x_uniq hn A B (x_rp ρ γ) _ hAB (x_unit ρ γ).2 χ₁ χ₂ ((x_conv ρ γ A χ₁).1 h1)
      ((x_conv ρ γ A χ₂).1 h2)
  · intro A B hA hB hsame
    obtain ⟨Ai, hAAi, hAiA⟩ := (x_inv A).1 hA.1
    obtain ⟨Bi, hBBi, _⟩ := (x_inv B).1 hB.1
    obtain ⟨c, hc0, hc⟩ := x_p2b H hn hev ρ hirr A Ai B Bi hAAi hAiA hBBi (fun γ => by
      obtain ⟨χ, h⟩ := hA.2 γ
      exact ⟨χ, (x_conv ρ γ A χ).1 h, (x_conv ρ γ B χ).1 (hsame γ χ h)⟩)
    refine ⟨c, hc0, ?_⟩
    rw [x_msm c A]
    exact hc
  · intro A B hA hB
    obtain ⟨Ai, hAAi, hAiA⟩ := (x_inv A).1 hA.1
    obtain ⟨Bi, hBBi, hBiB⟩ := (x_inv B).1 hB.1
    have hcA := hA.2
    have hcB := hB.2
    show ∃ c : F, c ≠ 0 ∧ matMul B A = matSmul c (matMul A B)
    rw [x_mm A B, x_mm B A]
    obtain ⟨c, hc0, hc⟩ := x_p2b H hn hev ρ hirr (A * B) (Bi * Ai) (B * A) (Ai * Bi)
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBBi, Matrix.one_mul, hAAi])
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ai, hAiA, Matrix.one_mul, hBiB])
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAAi, Matrix.one_mul, hBBi])
      (fun γ => by
        obtain ⟨χA, hA'⟩ := hcA γ
        obtain ⟨χB, hB'⟩ := hcB γ
        rw [x_conv ρ γ A χA] at hA'
        rw [x_conv ρ γ B χB] at hB'
        refine ⟨χA * χB, ?_, ?_⟩
        · rw [Matrix.mul_assoc, hB', Matrix.mul_smul, ← Matrix.mul_assoc, hA', Matrix.smul_mul,
            smul_smul, Matrix.mul_assoc, mul_comm]
        · rw [Matrix.mul_assoc, hA', Matrix.mul_smul, ← Matrix.mul_assoc, hB', Matrix.smul_mul,
            smul_smul, Matrix.mul_assoc])
    refine ⟨c, hc0, ?_⟩
    rw [x_msm]
    exact hc


def x_HC : HermitianField ℂ where
  conj := starRingEnd ℂ
  conj_zero := by simp
  conj_one := by simp
  conj_add := fun a b => by simp
  conj_neg := fun a => by simp
  conj_mul := fun a b => by simp
  conj_conj := fun a => by simp
  sum_norm_sq_eq_zero := by
    intro m f h i hi
    rw [x_finSum_eq] at h
    have h2 : ((∑ j ∈ Finset.range m, Complex.normSq (f j) : ℝ) : ℂ) = 0 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]
    rw [Complex.ofReal_eq_zero] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (f j))).1 h2 i
      (Finset.mem_range.2 hi)
    exact Complex.normSq_eq_zero.1 h3

def x_D : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def x_J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def x_K : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
noncomputable def x_Rm : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -4/5; 4/5, 3/5]
noncomputable def x_S : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5 * Complex.I; 4/5 * Complex.I, 3/5]

theorem x_ct2 (a b c d : ℂ) : x_ct x_HC !![a, b; c, d] = !![(starRingEnd ℂ) a, (starRingEnd ℂ) c;
    (starRingEnd ℂ) b, (starRingEnd ℂ) d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem x_isU (U : Matrix (Fin 2) (Fin 2) ℂ) (h1 : x_ct x_HC U * U = 1) (h2 : U * x_ct x_HC U = 1) :
    IsUnitary x_HC U :=
  ⟨by rw [x_ct_eq x_HC U, x_mm (x_ct x_HC U) U, x_mid]; exact h1,
   by rw [x_ct_eq x_HC U, x_mm U (x_ct x_HC U), x_mid]; exact h2⟩

theorem x_U_D : IsUnitary x_HC x_D := by
  apply x_isU <;> simp [x_D, x_ct2, Matrix.one_fin_two]

theorem x_U_J : IsUnitary x_HC x_J := by
  apply x_isU <;> simp [x_J, x_ct2, Matrix.one_fin_two]

theorem x_U_K : IsUnitary x_HC x_K := by
  apply x_isU <;> simp [x_K, x_ct2, Matrix.one_fin_two]

theorem x_U_one : IsUnitary x_HC (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply x_isU <;> simp [x_ct_one]

theorem x_c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
theorem x_c4 : (starRingEnd ℂ) 4 = 4 := map_ofNat _ 4
theorem x_c5 : (starRingEnd ℂ) 5 = 5 := map_ofNat _ 5

theorem x_U_R : IsUnitary x_HC x_Rm := by
  apply x_isU <;> simp [x_Rm, x_ct2, Matrix.one_fin_two, x_c3, x_c4, x_c5] <;> norm_num

theorem x_U_S : IsUnitary x_HC x_S := by
  apply x_isU <;> simp [x_S, x_ct2, Matrix.one_fin_two, x_c3, x_c4, x_c5] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num


theorem x_irr {ι : Type} (ρ : UnitaryRep x_HC ι 2) (a b : ι) (ha : ρ.rep a = x_D)
    (hb : ρ.rep b = x_J) : IsIrreducible ρ := by
  intro W ⟨h0, hadd, hsm, hrep⟩
  by_cases hall : ∀ v, W v → ∀ i, v i = 0
  · left; exact hall
  right
  push Not at hall
  obtain ⟨v, hv, i, hi⟩ := hall
  have hlin : ∀ (x y : Fin 2 → ℂ) (α β : ℂ), W x → W y → W (fun i => α * x i + β * y i) :=
    fun x y α β hx hy => hadd _ _ (hsm α x hx) (hsm β y hy)
  have hD : ∀ x, W x → W ![Complex.I * x 0, -Complex.I * x 1] := by
    intro x hx
    have := hrep a x hx
    rw [ha] at this
    convert this using 1
    funext j
    fin_cases j <;> simp [matVecMul, x_finSumFin_eq, Fin.sum_univ_two, x_D]
  have hJ : ∀ x, W x → W ![x 1, -x 0] := by
    intro x hx
    have := hrep b x hx
    rw [hb] at this
    convert this using 1
    funext j
    fin_cases j <;> simp [matVecMul, x_finSumFin_eq, Fin.sum_univ_two, x_J]
  have he : W ![1, 0] ∨ W ![0, 1] := by
    fin_cases i
    · left
      have := hlin v _ (1 / (2 * v 0)) (-Complex.I / (2 * v 0)) hv (hD v hv)
      convert this using 1
      funext j
      fin_cases j
      · simp at hi ⊢
        field_simp
        ring_nf
        simp [Complex.I_sq]
        ring
      · simp at hi ⊢
        field_simp
        ring_nf
        simp [Complex.I_sq]
    · right
      have := hlin v _ (1 / (2 * v 1)) (Complex.I / (2 * v 1)) hv (hD v hv)
      convert this using 1
      funext j
      fin_cases j
      · simp at hi ⊢
        field_simp
        ring_nf
        simp [Complex.I_sq]
      · simp at hi ⊢
        field_simp
        ring_nf
        simp [Complex.I_sq]
        ring
  have h10 : W ![1, 0] := by
    rcases he with h | h
    · exact h
    · have := hJ _ h
      convert this using 1
      funext j
      fin_cases j <;> simp
  have h01 : W ![0, 1] := by
    have := hsm (-1) _ (hJ _ h10)
    convert this using 1
    funext j
    fin_cases j <;> simp
  intro w
  have := hlin _ _ (w 0) (w 1) h10 h01
  convert this using 1
  funext j
  fin_cases j <;> simp


def x_ρ3 : UnitaryRep x_HC (Fin 2) 2 :=
  ⟨![x_D, x_J], fun γ => by fin_cases γ; exact x_U_D; exact x_U_J⟩

noncomputable def x_ρ4 : UnitaryRep x_HC (Fin 4) 2 :=
  ⟨![x_D, x_J, x_Rm, x_S], fun γ => by
    fin_cases γ; exact x_U_D; exact x_U_J; exact x_U_R; exact x_U_S⟩

def x_M4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, x_D, x_J, x_K]

theorem x_isPC {ι : Type} (ρ : UnitaryRep x_HC ι 2) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsUnitary x_HC A) (hc : ∀ γ, ∃ χ : ℂ, A * x_rp ρ γ = χ • (x_rp ρ γ * A)) :
    IsProjCentralizer ρ A := by
  obtain ⟨h1, h2⟩ := hA
  rw [x_ct_eq x_HC A, x_mm (x_ct x_HC A) A, x_mid] at h1
  rw [x_ct_eq x_HC A, x_mm A (x_ct x_HC A), x_mid] at h2
  refine ⟨(x_inv A).2 ⟨x_ct x_HC A, h2, h1⟩, fun γ => ?_⟩
  obtain ⟨χ, h⟩ := hc γ
  exact ⟨χ, (x_conv ρ γ A χ).2 h⟩

theorem x_notPE (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ c : ℂ, c ≠ 0 → B ≠ c • A) :
    ¬ ProjEq A B := by
  rintro ⟨c, hc, h'⟩
  rw [x_msm c A] at h'
  exact h c hc h'

theorem x_part3 : ∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 2) 2),
        IsIrreducible ρ ∧
        ∃ M : Fin 4 → Mat F 2,
          (∀ k : Fin 4, IsUnitary H (M k) ∧ IsProjCentralizer ρ (M k)) ∧
          (∀ j k : Fin 4, j ≠ k → ¬ ProjEq (M j) (M k)) := by
  refine ⟨ℂ, inferInstance, x_HC, x_ρ3, x_irr x_ρ3 0 1 rfl rfl, x_M4, ?_, ?_⟩
  · intro k
    have hU : ∀ k, IsUnitary x_HC (x_M4 k) := by
      intro k; fin_cases k
      · exact x_U_one
      · exact x_U_D
      · exact x_U_J
      · exact x_U_K
    refine ⟨hU k, x_isPC _ _ (hU k) ?_⟩
    intro γ
    fin_cases k <;> fin_cases γ
    all_goals first
      | (refine ⟨1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
          simp [x_M4, x_rp, x_ρ3, x_D, x_J, x_K, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
      | (refine ⟨-1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
          simp [x_M4, x_rp, x_ρ3, x_D, x_J, x_K, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
  · intro j k hjk
    apply x_notPE
    intro c hc h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    fin_cases j <;> fin_cases k <;> simp [x_M4, x_D, x_J, x_K] at hjk e00 e01 e10 e11
    all_goals (clear h; simp [Complex.ext_iff] at *; linarith)

theorem x_chi_one (A Ai R : Matrix (Fin 2) (Fin 2) ℂ) (h1 : A * Ai = 1) (h2 : Ai * A = 1)
    (htr : Matrix.trace R ≠ 0) (χ : ℂ) (h : A * R = χ • (R * A)) : A * R = R * A := by
  have t1 : Matrix.trace (A * R * Ai) = Matrix.trace R := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
  have t2 : Matrix.trace (A * R * Ai) = χ * Matrix.trace R := by
    rw [h, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, h1, Matrix.mul_one, smul_eq_mul]
  have hχ : χ = 1 := mul_right_cancel₀ htr ((t2.symm.trans t1).trans (one_mul _).symm)
  rw [hχ, one_smul] at h
  exact h

theorem x_scal (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsProjCentralizer x_ρ4 A) : IsScalarMat A := by
  obtain ⟨hinv, hc⟩ := hA
  obtain ⟨Ai, h1, h2⟩ := (x_inv A).1 hinv
  have hR : A * x_Rm = x_Rm * A := by
    obtain ⟨χ, h⟩ := hc 2
    rw [x_conv x_ρ4 2 A χ] at h
    exact x_chi_one A Ai x_Rm h1 h2 (by simp [x_Rm, Matrix.trace_fin_two]) χ h
  have hS : A * x_S = x_S * A := by
    obtain ⟨χ, h⟩ := hc 3
    rw [x_conv x_ρ4 3 A χ] at h
    exact x_chi_one A Ai x_S h1 h2 (by simp [x_S, Matrix.trace_fin_two]) χ h
  have e1 := congrFun (congrFun hR 0) 0
  have e2 := congrFun (congrFun hR 0) 1
  have e3 := congrFun (congrFun hS 0) 0
  simp [x_Rm, x_S, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have hsum : A 0 1 + A 1 0 = 0 := by linear_combination (5 / 4 : ℂ) * e1
  have hd : A 1 1 = A 0 0 := by linear_combination (5 / 4 : ℂ) * e2
  have hI : (A 0 1 - A 1 0) * Complex.I = 0 := by linear_combination (5 / 4 : ℂ) * e3
  have heq : A 0 1 - A 1 0 = 0 := by
    rcases mul_eq_zero.1 hI with h | h
    · exact h
    · exact absurd h Complex.I_ne_zero
  have hb : A 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * (hsum + heq)
  have hc' : A 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * (hsum - heq)
  have hAe : A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc', hd]
  refine ⟨A 0 0, ?_, ?_⟩
  · intro h0
    rw [h0, zero_smul] at hAe
    exact x_ne_zero_of_inv (by norm_num) A Ai h1 hAe
  · rw [x_mid, x_msm]
    exact hAe

end OMA.S_mo_338776

theorem OMA.solution : type_of% @OMA.S_mo_338776.main :=
  ⟨fun F I _ H n hn hev ρ hirr A hA => OMA.S_mo_338776.x_p1 F I H n hn hev ρ hirr A hA,
   fun F I _ H n hn hev ρ hirr => OMA.S_mo_338776.x_p2 F I H n hn hev ρ hirr,
   OMA.S_mo_338776.x_part3,
   ⟨ℂ, inferInstance, OMA.S_mo_338776.x_HC, OMA.S_mo_338776.x_ρ4,
    OMA.S_mo_338776.x_irr OMA.S_mo_338776.x_ρ4 0 1 rfl rfl, OMA.S_mo_338776.x_scal⟩⟩
