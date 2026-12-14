import OMAStatements.S_mo_60836

open OMA.S_mo_60836
open scoped commutatorElement

namespace OMA.P_mo_60836

theorem key {Q : Type*} [Group Q] (A B c : Q) (hBA : B * A = A * B * c)
    (hA : c * A = A * c) (hB : c * B = B * c) :
    (A * B) ^ 3 = A ^ 3 * B ^ 3 * c ^ 3 := by
  calc (A * B) ^ 3 = A * (B * A) * (B * A) * B := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = A * (A * B * c) * (A * B * c) * B := by rw [hBA]
    _ = A * A * B * (c * A) * B * (c * B) := by group
    _ = A * A * B * (A * c) * B * (B * c) := by rw [hA, hB]
    _ = A * A * (B * A) * (c * B) * B * c := by group
    _ = A * A * (A * B * c) * (B * c) * B * c := by rw [hBA, hB]
    _ = A * A * A * B * (c * B) * (c * B) * c := by group
    _ = A * A * A * B * (B * c) * (B * c) * c := by rw [hB]
    _ = A * A * A * B * B * (c * B) * c * c := by group
    _ = A * A * A * B * B * (B * c) * c * c := by rw [hB]
    _ = A ^ 3 * B ^ 3 * c ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem cent {G : Type*} [Group G] (x y z : G ⧸ (⊤ : Subgroup G).lowerCentralSeries 2) :
    ⁅x, y⁆ * z = z * ⁅x, y⁆ := by
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  induction z using QuotientGroup.induction_on with | H z => ?_
  rw [commutatorElement_def]
  simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  rw [QuotientGroup.eq]
  have hm : ⁅⁅y, x⁆, z⁻¹⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) (Subgroup.mem_top _)
  have he : (x * y * x⁻¹ * y⁻¹ * z)⁻¹ * (z * (x * y * x⁻¹ * y⁻¹)) = (⁅⁅y, x⁆, z⁻¹⁆)⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [he]
  exact Subgroup.inv_mem _ hm

theorem fin (c : FreeGroup (Fin 2))
    (hq : ((a ^ 3 * b ^ 3 * c ^ 3 : FreeGroup (Fin 2)) :
        FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)
      = (((a * b) ^ 3 : FreeGroup (Fin 2)) :
        FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)) :
    ∃ g₃ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 * g₃ := by
  refine ⟨(a ^ 3 * b ^ 3 * c ^ 3)⁻¹ * (a * b) ^ 3, QuotientGroup.eq.mp hq, ?_⟩
  exact (mul_inv_cancel_left _ _).symm

theorem both {Q : Type*} [Group Q] (A B : Q) (hc : ∀ x y z : Q, ⁅x, y⁆ * z = z * ⁅x, y⁆) :
    A ^ 3 * B ^ 3 * (B⁻¹ * A⁻¹ * B * A) ^ 3 = (A * B) ^ 3 ∧
    A ^ 3 * B ^ 3 * (B * A * B⁻¹ * A⁻¹) ^ 3 = (A * B) ^ 3 := by
  constructor
  · have e1 : B⁻¹ * A⁻¹ * B * A = ⁅B⁻¹, A⁻¹⁆ := by rw [commutatorElement_def]; simp
    rw [e1]
    symm
    apply key
    · rw [← e1]; group
    · exact hc _ _ _
    · exact hc _ _ _
  · have e1 : B * A * B⁻¹ * A⁻¹ = ⁅B, A⁆ := by rw [commutatorElement_def]
    rw [e1]
    symm
    have h1 : ⁅B, A⁆ * A = A * ⁅B, A⁆ := hc _ _ _
    have h2 : ⁅B, A⁆ * B = B * ⁅B, A⁆ := hc _ _ _
    apply key _ _ _ _ h1 h2
    calc B * A = ⁅B, A⁆ * A * B := by rw [commutatorElement_def]; group
      _ = A * ⁅B, A⁆ * B := by rw [h1]
      _ = A * (⁅B, A⁆ * B) := by group
      _ = A * B * ⁅B, A⁆ := by rw [h2]; group

end OMA.P_mo_60836

open OMA.P_mo_60836 in
theorem OMA.solution : type_of% @OMA.S_mo_60836.main := by
  have h := both ((a : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)
    ((b : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) cent
  simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_inv] at h
  exact ⟨fin _ h.1, fin _ h.2⟩
