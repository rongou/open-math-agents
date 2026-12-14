import OMAStatements.S_mo_333880
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_333880

namespace OMA.X333880

theorem mem_weight_iff {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ) (x : V) :
    x ∈ OMA.S_mo_333880.weight ρ μ ↔ ∀ h, ρ h x = μ h • x := by
  simp only [OMA.S_mo_333880.weight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem compl {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (E O : Submodule ℂ V) (ρ : H →ₗ[ℂ] Module.End ℂ V) (μ : H →ₗ[ℂ] ℂ)
    (hEO : IsCompl E O) (hE : ∀ h, ∀ x ∈ E, ρ h x ∈ E) (hO : ∀ h, ∀ x ∈ O, ρ h x ∈ O) :
    IsCompl (E.comap (OMA.S_mo_333880.weight ρ μ).subtype)
      (O.comap (OMA.S_mo_333880.weight ρ μ).subtype) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have : (x : V) ∈ E ⊓ O := ⟨hx1, hx2⟩
    rw [hEO.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ E ⊔ O := by rw [hEO.sup_eq_top]; trivial
    obtain ⟨e, he, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
    rw [mem_weight_iff] at hx
    have key : ∀ h, ρ h e = μ h • e ∧ ρ h o = μ h • o := by
      intro h
      have h1 : ρ h e - μ h • e = -(ρ h o - μ h • o) := by
        have := hx h
        rw [map_add, smul_add] at this
        rw [neg_sub, eq_sub_iff_add_eq, sub_add_eq_add_sub, this]; abel
      have hm1 : ρ h e - μ h • e ∈ E := E.sub_mem (hE h e he) (E.smul_mem _ he)
      have hm2 : ρ h e - μ h • e ∈ O := by
        rw [h1]; exact O.neg_mem (O.sub_mem (hO h o ho) (O.smul_mem _ ho))
      have h0 : ρ h e - μ h • e = 0 := by
        have : ρ h e - μ h • e ∈ E ⊓ O := ⟨hm1, hm2⟩
        rwa [hEO.inf_eq_bot, Submodule.mem_bot] at this
      refine ⟨sub_eq_zero.1 h0, ?_⟩
      rw [h0] at h1
      exact sub_eq_zero.1 (neg_eq_zero.1 h1.symm)
    have heW : e ∈ OMA.S_mo_333880.weight ρ μ := (mem_weight_iff _ _ _).2 fun h => (key h).1
    have hoW : o ∈ OMA.S_mo_333880.weight ρ μ := (mem_weight_iff _ _ _).2 fun h => (key h).2
    have : (⟨e + o, by rw [mem_weight_iff]; exact hx⟩ : OMA.S_mo_333880.weight ρ μ) =
        ⟨e, heW⟩ + ⟨o, hoW⟩ := rfl
    rw [this]
    exact Submodule.add_mem_sup (by simpa using he) (by simpa using ho)

theorem tr_comm {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P A B : Module.End ℂ W) (hA : P * A = A * P) :
    OMA.S_mo_333880.strace P (A * B - B * A) = 0 := by
  simp only [OMA.S_mo_333880.strace]
  have : LinearMap.trace ℂ W (P * (B * A)) = LinearMap.trace ℂ W (P * (A * B)) := by
    calc LinearMap.trace ℂ W (P * (B * A)) = LinearMap.trace ℂ W ((P * B) * A) := by
          rw [mul_assoc]
      _ = LinearMap.trace ℂ W (A * (P * B)) := LinearMap.trace_mul_comm ℂ _ _
      _ = LinearMap.trace ℂ W ((P * A) * B) := by rw [hA, mul_assoc]
      _ = LinearMap.trace ℂ W (P * (A * B)) := by rw [mul_assoc]
  rw [mul_sub, map_sub, this, sub_self]

theorem tr_anti {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P A B : Module.End ℂ W) (hA : P * A = -(A * P)) :
    OMA.S_mo_333880.strace P (A * B + B * A) = 0 := by
  simp only [OMA.S_mo_333880.strace]
  have : LinearMap.trace ℂ W (P * (B * A)) = -LinearMap.trace ℂ W (P * (A * B)) := by
    calc LinearMap.trace ℂ W (P * (B * A)) = LinearMap.trace ℂ W ((P * B) * A) := by
          rw [mul_assoc]
      _ = LinearMap.trace ℂ W (A * (P * B)) := LinearMap.trace_mul_comm ℂ _ _
      _ = LinearMap.trace ℂ W (-((P * A) * B)) := by rw [hA, neg_mul, neg_neg, mul_assoc]
      _ = -LinearMap.trace ℂ W (P * (A * B)) := by rw [map_neg, mul_assoc]
  rw [mul_add, map_add, this, add_neg_cancel]

theorem trace_part {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U D : Submodule ℂ W) (hUD : IsCompl U D) :
    ∃ P : Module.End ℂ W,
        (∀ x ∈ U, P x = x) ∧ (∀ x ∈ D, P x = -x) ∧
        LinearMap.trace ℂ W LinearMap.id = (Module.finrank ℂ W : ℂ) ∧
        OMA.S_mo_333880.strace P 1 = (Module.finrank ℂ U : ℂ) - (Module.finrank ℂ D : ℂ) ∧
        (∀ A B : Module.End ℂ W, P * A = A * P →
          OMA.S_mo_333880.strace P (A * B - B * A) = 0) ∧
        (∀ A B : Module.End ℂ W, P * A = -(A * P) →
          OMA.S_mo_333880.strace P (A * B + B * A) = 0) := by
  let e := Submodule.prodEquivOfIsCompl U D hUD
  refine ⟨e.conj (LinearMap.prodMap LinearMap.id (-LinearMap.id)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [LinearEquiv.conj_apply_apply]
    have : e.symm x = ((⟨x, hx⟩ : U), 0) := Submodule.prodEquivOfIsCompl_symm_apply_left U D hUD (⟨x, hx⟩ : U)
    rw [this]; simp [e]
  · intro x hx
    rw [LinearEquiv.conj_apply_apply]
    have : e.symm x = (0, (⟨x, hx⟩ : D)) := Submodule.prodEquivOfIsCompl_symm_apply_right U D hUD (⟨x, hx⟩ : D)
    rw [this]; simp [e]
  · exact LinearMap.trace_id ℂ W
  · simp only [OMA.S_mo_333880.strace, mul_one]
    rw [LinearMap.trace_conj', LinearMap.trace_prodMap', map_neg, LinearMap.trace_id,
      LinearMap.trace_id]
    simp [sub_eq_add_neg]
  · intro A B hA
    exact tr_comm _ A B hA
  · intro A B hA
    exact tr_anti _ A B hA

end OMA.X333880

theorem OMA.solution : type_of% @OMA.S_mo_333880.main := by
  intro H V _ _ _ _ E O ρ μ hEO hE hO
  refine ⟨OMA.X333880.mem_weight_iff ρ μ, OMA.X333880.compl E O ρ μ hEO hE hO, ?_⟩
  intro hfin
  exact OMA.X333880.trace_part _ _ (OMA.X333880.compl E O ρ μ hEO hE hO)
