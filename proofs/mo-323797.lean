import OMAStatements.S_mo_323797
import Mathlib
open MeasureTheory OMA.S_mo_323797

theorem OMA.solution : type_of% @OMA.S_mo_323797.main := by
  intro X _ _ _ _ μ _ _ k _ _ _ trans simple l f hl hf he hn
  have nz : ∃ x, f x ≠ 0 := by
    by_contra! h
    simp [h] at hn
  have same (x y : X) : f y ^ 2 = f x ^ 2 := by
    obtain ⟨e, ex, hm, hk⟩ := trans x y
    have emb := e.toMeasurableEquiv.measurableEmbedding
    have eig (a : X) : T μ k (fun b => f (e b)) a = l * f (e a) := by
      rw [← he]
      calc
        _ = ∫ b, k (e a) (e b) * f (e b) ∂μ := by simp [T, hk]
        _ = _ := hm.integral_comp emb (fun b => k (e a) b * f b)
    obtain ⟨c, hc⟩ := simple l hl f (fun b => f (e b)) hf (hf.comp e.continuous) nz he eig
    change ∀ b, f (e b) = c * f b at hc
    have h := hm.integral_comp emb (fun b => f b ^ 2)
    simp only [hc, mul_pow, integral_const_mul, hn, mul_one] at h
    simp [← ex, hc, mul_pow, h]
  intro x
  have h : f x ^ 2 = 1 := by
    calc
      _ = ∫ _ : X, f x ^ 2 ∂μ := by simp
      _ = ∫ b, f b ^ 2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun b => (same x b).symm)
      _ = 1 := hn
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

