import OMAStatements.S_mo_341709

open OMA.S_mo_341709

namespace OMA.P_mo_341709
open MeasureTheory
open scoped ENNReal

theorem key {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (pres : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    ∃ α : G → (Lp ℂ ∞ μ ≃ₗᵢ[ℂ] Lp ℂ ∞ μ),
      (∀ g f, (α g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x)) ∧
      (∀ f, α 1 f = f) ∧
      (∀ g h f, α (g * h) f = α g (α h f)) := by
  let T : G → (Lp ℂ ∞ μ →ₗᵢ[ℂ] Lp ℂ ∞ μ) := fun g =>
    Lp.compMeasurePreservingₗᵢ ℂ (fun x : X => g⁻¹ • x) (pres g⁻¹)
  have hT : ∀ g f, (T g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x) := fun g f =>
    Lp.coeFn_compMeasurePreserving f (pres g⁻¹)
  have hmul : ∀ g h f, T (g * h) f = T g (T h f) := by
    intro g h f
    apply Lp.ext
    have h1 := hT g (T h f)
    have h2 : (fun x => (T h f : X → ℂ) (g⁻¹ • x)) =ᵐ[μ]
        fun x => (f : X → ℂ) (h⁻¹ • g⁻¹ • x) :=
      (pres g⁻¹).quasiMeasurePreserving.ae_eq_comp (hT h f)
    have h3 := hT (g * h) f
    filter_upwards [h1, h2, h3] with x e1 e2 e3
    rw [e3, e1, e2, mul_inv_rev, mul_smul]
  have hone : ∀ f, T 1 f = f := by
    intro f
    apply Lp.ext
    filter_upwards [hT 1 f] with x e
    rw [e, inv_one, one_smul]
  have hsurj : ∀ g, Function.Surjective (T g) := by
    intro g f
    refine ⟨T g⁻¹ f, ?_⟩
    rw [← hmul, mul_inv_cancel, hone]
  refine ⟨fun g => LinearIsometryEquiv.ofSurjective (T g) (hsurj g), ?_, ?_, ?_⟩
  · intro g f
    exact hT g f
  · intro f
    exact hone f
  · intro g h f
    exact hmul g h f

end OMA.P_mo_341709

theorem OMA.solution : type_of% @OMA.S_mo_341709.main := by
  intro G X _ _ _ μ _ pres m q a coord
  obtain ⟨α, h1, h2, h3⟩ := OMA.P_mo_341709.key μ pres
  refine ⟨α, h1, h2, h3, ?_⟩
  intro g n b f hf
  have e1 := h1 g f
  have e2 := (pres g⁻¹).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [e1, e2] with x x1 x2
  rw [x1]
  have x3 : (f : X → ℂ) (g⁻¹ • x) = if q n (g⁻¹ • x) = b then 1 else 0 := x2
  rw [x3]
  have hc := coord g n (g⁻¹ • x)
  rw [smul_inv_smul] at hc
  rw [hc]
  by_cases hb : q n (g⁻¹ • x) = b <;> simp [hb]
