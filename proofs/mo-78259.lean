import OMAStatements.S_mo_78259
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_78259

universe u

theorem x78_char {L : Type u} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] (φ : L →ₙₐ[ℂ] ℂ) :
    IsUnitalChar (fun a : L × ℂ => φ a.1 + a.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro a b
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  · intro z a
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
    ring
  · intro a b
    simp only [mulU, map_add, map_mul, map_smul, smul_eq_mul]
    ring

theorem x78_decomp {L : Type u} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    (ψ : L × ℂ → ℂ) (hψ : IsUnitalChar ψ) (a : L × ℂ) :
    ψ a = ψ (a.1, 0) + a.2 := by
  obtain ⟨h1, hadd, hsmul, _⟩ := hψ
  have : a = (a.1, 0) + a.2 • ((0 : L), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [this]
  rw [hadd, hsmul, h1, mul_one]

noncomputable def x78_restrict {L : Type u} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    (ψ : L × ℂ → ℂ) (hψ : IsUnitalChar ψ) : L →ₙₐ[ℂ] ℂ where
  toFun f := ψ (f, 0)
  map_smul' z f := by
    have h := hψ.2.2.1 z (f, 0)
    simp only [Prod.smul_mk, smul_zero] at h
    simp only [MonoidHom.id_apply, smul_eq_mul]
    exact h
  map_zero' := by
    have h := hψ.2.1 ((0 : L), (0 : ℂ)) ((0 : L), (0 : ℂ))
    simp only [Prod.mk_add_mk, add_zero] at h
    linear_combination -h
  map_add' f g := by
    have h := hψ.2.1 (f, 0) (g, 0)
    simp only [Prod.mk_add_mk, add_zero] at h
    exact h
  map_mul' f g := by
    have h := hψ.2.2.2 (f, 0) (g, 0)
    simp only [mulU, zero_smul, add_zero, mul_zero] at h
    exact h

theorem x78_all {L : Type u} [NonUnitalNormedRing L] [NormedSpace ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] :
      normU (0, (1 : ℂ)) (L := L) = 1 ∧
      (∀ a b : L × ℂ, normU (a + b) ≤ normU a + normU b) ∧
      (∀ (z : ℂ) (a : L × ℂ), normU (z • a) = ‖z‖ * normU a) ∧
      (∀ a b : L × ℂ, normU (mulU a b) ≤ normU a * normU b) ∧
      (∀ φ : L →ₙₐ[ℂ] ℂ, ∃! ψ : L × ℂ → ℂ, IsUnitalChar ψ ∧ ∀ f : L, ψ (f, 0) = φ f) ∧
      (∀ a : L × ℂ,
        (∀ ψ : L × ℂ → ℂ, IsUnitalChar ψ → ψ a = 0) ↔
        a.2 = 0 ∧ ∀ φ : L →ₙₐ[ℂ] ℂ, φ a.1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [normU]
  · intro a b
    simp only [normU, Prod.fst_add, Prod.snd_add]
    linarith [norm_add_le a.1 b.1, norm_add_le a.2 b.2]
  · intro z a
    simp only [normU, Prod.smul_fst, Prod.smul_snd, norm_smul]
    ring
  · intro a b
    simp only [normU, mulU]
    have h1 := norm_add_le (a.1 * b.1 + a.2 • b.1) (b.2 • a.1)
    have h2 := norm_add_le (a.1 * b.1) (a.2 • b.1)
    have h3 := norm_mul_le a.1 b.1
    rw [norm_smul] at h1 h2
    rw [norm_mul]
    have := norm_nonneg a.1
    have := norm_nonneg b.1
    have := norm_nonneg a.2
    have := norm_nonneg b.2
    nlinarith
  · intro φ
    refine ⟨fun a => φ a.1 + a.2, ⟨x78_char φ, fun f => by simp⟩, ?_⟩
    rintro ψ ⟨hψ, hf⟩
    funext a
    rw [x78_decomp ψ hψ a, hf]
  · intro a
    constructor
    · intro h
      have h0 := h _ (x78_char (0 : L →ₙₐ[ℂ] ℂ))
      simp only [NonUnitalAlgHom.coe_zero, Pi.zero_apply, zero_add] at h0
      refine ⟨h0, fun φ => ?_⟩
      have h1 := h _ (x78_char φ)
      simp only [h0, add_zero] at h1
      exact h1
    · rintro ⟨h2, hφ⟩ ψ hψ
      rw [x78_decomp ψ hψ a, h2, add_zero]
      exact hφ (x78_restrict ψ hψ)

theorem OMA.solution : type_of% @OMA.S_mo_78259.main := by
  intro L _ _ _ _
  exact x78_all
