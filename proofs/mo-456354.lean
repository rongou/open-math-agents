import OMAStatements.S_mo_456354

-- Problem: Strong uniqueness implies weak uniqueness for mean field FBSDE
-- Upstream: statements/mo-456354.lean
-- Credit: @TeranUpchurch

namespace MO456354

open OMA.S_mo_456354
open MeasureTheory ProbabilityTheory Set

theorem strong_implies_weak_mf_fbsde :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {d k : ℕ} (T : ℝ)
      (b : (Fin d → ℝ) → (Fin k → ℝ) → (Fin d → ℝ)) (σ : ℝ)
      (g : (Fin d → ℝ) → (Fin k → ℝ))
      (f : (Fin d → ℝ) → Measure (Fin d → ℝ) → (Fin k → ℝ) → (Fin k → ℝ))
      (itoInt : (Ω → ℝ → Fin k → Fin d → ℝ) → ℝ → Ω → (Fin k → ℝ))
      (W : Ω → ℝ → (Fin d → ℝ))
      (ξ₁ ξ₂ : Ω → (Fin d → ℝ))
      (X₁ X₂ : Ω → ℝ → (Fin d → ℝ)) (Y₁ Y₂ : Ω → ℝ → (Fin k → ℝ))
      (Z₁ Z₂ : Ω → ℝ → (Fin k → Fin d → ℝ)),
      AEMeasurable W P →
      ξ₁ ⟂ᵢ[P] W →
      ξ₂ ⟂ᵢ[P] W →
      IdentDistrib ξ₁ ξ₂ P P →
      StrongUniquenessMF P T b σ g f itoInt W →
      YamadaWatanabeFrozen P T b σ g f itoInt W →
      IsMeanFieldFBSDE P T b σ g f itoInt W ξ₁ X₁ Y₁ Z₁ →
      IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂ X₂ Y₂ Z₂ →
      ∀ s ∈ Icc (0 : ℝ) T,
        Measure.map (fun ω => X₁ ω s) P = Measure.map (fun ω => X₂ ω s) P := by
  intro Ω _ P _ d k T b σ g f itoInt W ξ₁ ξ₂ X₁ X₂ Y₁ Y₂ Z₁ Z₂
    hW hξ₁W hξ₂W hId hStrong hYW hSol₁ hSol₂ s hs
  let μ : ℝ → Measure (Fin d → ℝ) := fun t => Measure.map (fun ω => X₁ ω t) P
  obtain ⟨Φ, hΦ_meas, hΦ_ae, hΦ_sol⟩ := hYW μ ξ₁ X₁ Y₁ Z₁ hξ₁W hSol₁
  let X' : Ω → ℝ → (Fin d → ℝ) := fun ω => (Φ (ξ₂ ω, W ω)).1
  let Y' : Ω → ℝ → (Fin k → ℝ) := fun ω => (Φ (ξ₂ ω, W ω)).2.1
  let Z' : Ω → ℝ → (Fin k → Fin d → ℝ) := fun ω => (Φ (ξ₂ ω, W ω)).2.2
  have hFrozen' : IsFrozenFBSDE P T b σ g f itoInt W μ ξ₂ X' Y' Z' :=
    hΦ_sol ξ₂ hξ₂W hId
  have hPair : IdentDistrib (fun ω => (ξ₁ ω, W ω)) (fun ω => (ξ₂ ω, W ω)) P P :=
    hId.prodMk (IdentDistrib.refl hW) hξ₁W hξ₂W
  have hLaw_eq : ∀ t : ℝ, Measure.map (fun ω => X' ω t) P = μ t := by
    intro t
    have hproj_meas : Measurable (fun p : (Fin d → ℝ) × (ℝ → Fin d → ℝ) => (Φ p).1 t) :=
      (measurable_pi_apply t).comp (measurable_fst.comp hΦ_meas)
    have hId_t : IdentDistrib (fun ω => (Φ (ξ₁ ω, W ω)).1 t) (fun ω => X' ω t) P P :=
      hPair.comp hproj_meas
    have hAe_t : (fun ω => X₁ ω t) =ᵐ[P] (fun ω => (Φ (ξ₁ ω, W ω)).1 t) := by
      filter_upwards [hΦ_ae] with ω hω
      exact congrArg (fun q => q.1 t) hω
    calc
      Measure.map (fun ω => X' ω t) P
          = Measure.map (fun ω => (Φ (ξ₁ ω, W ω)).1 t) P := hId_t.map_eq.symm
      _ = Measure.map (fun ω => X₁ ω t) P := (Measure.map_congr hAe_t).symm
  have hMF' : IsMeanFieldFBSDE P T b σ g f itoInt W ξ₂ X' Y' Z' := by
    refine ⟨hFrozen'.1, hFrozen'.2.1, ?_⟩
    filter_upwards [hFrozen'.2.2] with ω hω t ht
    simpa only [hLaw_eq] using hω t ht
  have hUniq := hStrong ξ₂ ξ₂ X₂ X' Y₂ Y' Z₂ Z' Filter.EventuallyEq.rfl hSol₂ hMF' s hs
  have hX_ae : (fun ω => X₂ ω s) =ᵐ[P] (fun ω => X' ω s) := by
    filter_upwards [hUniq] with ω hω
    exact congrArg Prod.fst hω
  calc
    Measure.map (fun ω => X₁ ω s) P = μ s := rfl
    _ = Measure.map (fun ω => X' ω s) P := (hLaw_eq s).symm
    _ = Measure.map (fun ω => X₂ ω s) P := (Measure.map_congr hX_ae).symm

end MO456354

theorem OMA.solution : type_of% @OMA.S_mo_456354.main :=
  @MO456354.strong_implies_weak_mf_fbsde
