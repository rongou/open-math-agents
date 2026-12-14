import OMAStatements.S_mo_498525
import Mathlib

namespace OMA.P_mo_498525

variable {F K : Type} [Field F] [Field K] [Algebra F K]

lemma den_ne (a b c d : F) (h : a * d - b * c ≠ 0) (z : K)
    (hz : z ∉ Set.range (algebraMap F K)) : algebraMap F K c * z + algebraMap F K d ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · subst hc
    have : d = 0 := by
      have := h0; simp at this; exact this
    exact h (by simp [this])
  · apply hz
    refine ⟨-d / c, ?_⟩
    have hc' : algebraMap F K c ≠ 0 := (map_ne_zero _).2 hc
    rw [map_div₀, map_neg, div_eq_iff hc']
    linear_combination -h0

lemma maps (a b c d : F) (h : a * d - b * c ≠ 0) (z : K)
    (hz : z ∉ Set.range (algebraMap F K)) :
    (algebraMap F K a * z + algebraMap F K b) / (algebraMap F K c * z + algebraMap F K d)
      ∉ Set.range (algebraMap F K) := by
  have hden := den_ne a b c d h z hz
  rintro ⟨w, hw⟩
  rw [eq_div_iff hden] at hw
  by_cases hac : a - w * c = 0
  · apply h
    have hb : (algebraMap F K) (w * d - b) = 0 := by
      have : algebraMap F K (a - w * c) = 0 := by simp [hac]
      simp only [map_sub, map_mul] at this ⊢
      linear_combination hw + z * this
    have hb' : w * d - b = 0 := (map_eq_zero_iff _ (RingHom.injective _)).1 hb
    linear_combination d * hac + c * hb'
  · apply hz
    refine ⟨(w * d - b) / (a - w * c), ?_⟩
    have : algebraMap F K (a - w * c) ≠ 0 := (map_ne_zero _).2 hac
    rw [map_div₀, div_eq_iff this]
    simp only [map_sub, map_mul]
    linear_combination hw

end OMA.P_mo_498525

open OMA.P_mo_498525 in
theorem OMA.solution : type_of% @OMA.S_mo_498525.main := by
  intro K _ _ a b c d h
  have hdet : algebraMap ℚ_[2] K a * algebraMap ℚ_[2] K d -
      algebraMap ℚ_[2] K b * algebraMap ℚ_[2] K c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero _).2 h
  refine ⟨fun z hz => maps a b c d h z hz, ?_, ?_⟩
  · intro z1 h1 z2 h2 heq
    have d1 := den_ne a b c d h z1 h1
    have d2 := den_ne a b c d h z2 h2
    simp only at heq
    rw [div_eq_div_iff d1 d2] at heq
    have : (algebraMap ℚ_[2] K a * algebraMap ℚ_[2] K d - algebraMap ℚ_[2] K b * algebraMap ℚ_[2] K c)
        * (z1 - z2) = 0 := by linear_combination heq
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hdet
    · exact sub_eq_zero.1 h0
  · intro w hw
    have h' : d * a - (-b) * (-c) ≠ 0 := by intro h0; apply h; linear_combination h0
    refine ⟨(algebraMap ℚ_[2] K d * w + algebraMap ℚ_[2] K (-b)) /
      (algebraMap ℚ_[2] K (-c) * w + algebraMap ℚ_[2] K a), maps d (-b) (-c) a h' w hw, ?_⟩
    have dw := den_ne d (-b) (-c) a h' w hw
    set u := (algebraMap ℚ_[2] K d * w + algebraMap ℚ_[2] K (-b)) /
      (algebraMap ℚ_[2] K (-c) * w + algebraMap ℚ_[2] K a) with hu_def
    have hu : u * (algebraMap ℚ_[2] K (-c) * w + algebraMap ℚ_[2] K a) =
        algebraMap ℚ_[2] K d * w + algebraMap ℚ_[2] K (-b) := div_mul_cancel₀ _ dw
    simp only [map_neg] at hu dw
    have hcu : algebraMap ℚ_[2] K c * u + algebraMap ℚ_[2] K d ≠ 0 := by
      intro h0
      apply hdet
      linear_combination (-(algebraMap ℚ_[2] K c)) * hu +
        (-(algebraMap ℚ_[2] K c) * w + algebraMap ℚ_[2] K a) * h0
    show (algebraMap ℚ_[2] K a * u + algebraMap ℚ_[2] K b) /
      (algebraMap ℚ_[2] K c * u + algebraMap ℚ_[2] K d) = w
    rw [div_eq_iff hcu]
    apply mul_right_cancel₀ dw
    linear_combination (algebraMap ℚ_[2] K a - w * algebraMap ℚ_[2] K c) * hu
