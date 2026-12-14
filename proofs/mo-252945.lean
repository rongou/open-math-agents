import OMAStatements.S_mo_252945
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X201w4D

lemma ident {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] (P : Measure H) [IsProbabilityMeasure P]
    (hm : MemLp (id : H → H) 2 P) (μ : H) (hμ : ∫ y, y ∂P = μ) (p : H) :
    ∫ x, ‖p - x‖ ^ 2 ∂P = (∫ x, ‖x - μ‖ ^ 2 ∂P) + ‖p - μ‖ ^ 2 := by
  have hint : Integrable (id : H → H) P := hm.integrable (by norm_num)
  have hf : Integrable (fun x : H => μ - x) P := (integrable_const μ).sub hint
  have hfm : MemLp (fun x : H => x - μ) 2 P := hm.sub (memLp_const μ)
  have hsq : Integrable (fun x : H => ‖x - μ‖ ^ 2) P := by
    have := hfm.integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  have hin : Integrable (fun x : H => @inner ℝ H _ (p - μ) (μ - x)) P := hf.const_inner (p - μ)
  have expand : ∀ x : H, ‖p - x‖ ^ 2 =
      (‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) + ‖p - μ‖ ^ 2 := by
    intro x
    have e : p - x = (p - μ) + (μ - x) := by abel
    rw [e, norm_add_sq_real, norm_sub_rev μ x]
    ring
  have hfun : (fun x : H => ‖p - x‖ ^ 2) =
      fun x => (‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) + ‖p - μ‖ ^ 2 := funext expand
  rw [hfun]
  have hcross : ∫ x, @inner ℝ H _ (p - μ) (μ - x) ∂P = 0 := by
    have hint' : Integrable (fun x : H => x) P := hint
    rw [integral_inner hf, integral_sub (integrable_const μ) hint', hμ]
    simp
  have s1 : ∫ x, ((‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) + ‖p - μ‖ ^ 2) ∂P =
      (∫ x, (‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) ∂P) + ‖p - μ‖ ^ 2 := by
    have hA : Integrable (fun x : H => ‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) P :=
      hsq.add (hin.const_mul 2)
    rw [integral_add hA (integrable_const _)]
    simp
  have s2 : ∫ x, (‖x - μ‖ ^ 2 + 2 * @inner ℝ H _ (p - μ) (μ - x)) ∂P =
      (∫ x, ‖x - μ‖ ^ 2 ∂P) + 2 * ∫ x, @inner ℝ H _ (p - μ) (μ - x) ∂P := by
    have hB : Integrable (fun x : H => 2 * @inner ℝ H _ (p - μ) (μ - x)) P := hin.const_mul 2
    rw [integral_add hsq hB, integral_const_mul]
  rw [s1, s2, hcross]
  ring

theorem sol : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ hm μ
  have hid := ident P hm μ rfl
  refine ⟨hid, fun p => ⟨fun h => ?_, fun h q => ?_⟩⟩
  · have h1 := h μ
    rw [hid p, hid μ] at h1
    simp only [sub_self, norm_zero] at h1
    have h2 : ‖p - μ‖ ^ 2 ≤ 0 := by nlinarith
    have h3 : ‖p - μ‖ = 0 := by nlinarith [norm_nonneg (p - μ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · rw [hid p, hid q, h]
    simp only [sub_self, norm_zero]
    nlinarith [norm_nonneg (q - μ)]

end OMA.X201w4D

theorem OMA.solution : type_of% @OMA.S_mo_252945.main := OMA.X201w4D.sol
