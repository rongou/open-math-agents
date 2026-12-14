import OMAStatements.S_mo_437044
import Mathlib
namespace OMA.S_mo_437044
theorem cc {n} (v : V n) : C n (C n v) = v := by funext i; exact star_star _
theorem cs {n} (z : ℂ) (v : V n) : C n (z • v) = star z • C n v := by funext i; exact map_mul (starRingEnd ℂ) _ _
theorem P {n} {g : V n → V n} {x} {L : V n →L[ℝ] V n} (h : HasFDerivAt g L x) (s : ∀ (z : ℂ) v, L (z • v) = z • L v) : DifferentiableAt ℂ g x :=
 (hasFDerivAt_of_restrictScalars ℝ h (f' := ({L with map_smul' := s} : V n →L[ℂ] V n)) rfl).differentiableAt
theorem post {n} (g : V n → V n) x : DifferentiableAt ℂ (C n ∘ g) x ↔ Anti g x :=
 ⟨fun h => ⟨_, by simpa only [Function.comp_def, cc] using (C n).hasFDerivAt.comp x (h.hasFDerivAt.restrictScalars ℝ), fun z v => by simp [cs]⟩,
  fun ⟨L, h, s⟩ => P ((C n).hasFDerivAt.comp x h) fun z v => by simp [s, cs]⟩
theorem pre {n} (g : V n → V n) x : DifferentiableAt ℂ (g ∘ C n) (C n x) ↔ Anti g x :=
 ⟨fun h => ⟨_, by simpa only [Function.comp_def, cc] using (h.hasFDerivAt.restrictScalars ℝ).comp x (C n).hasFDerivAt, fun z v => by simp [cs]⟩,
  fun ⟨L, h, s⟩ => P ((cc x ▸ h).comp (C n x) (C n).hasFDerivAt) fun z v => by simp [s, cs]⟩
end OMA.S_mo_437044
open OMA.S_mo_437044 in
theorem OMA.solution : type_of% @OMA.S_mo_437044.main := by
 intros; simp only [InCharts, post, pre]
