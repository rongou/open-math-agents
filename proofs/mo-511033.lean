import OMAStatements.S_mo_511033
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ hbound
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ p : E × F,
      ‖b p.1 p.2 - b x₀ y₀‖ ≤
        P (p.1 - x₀) * Q (p.2 - y₀) + P (p.1 - x₀) * Q y₀ + P x₀ * Q (p.2 - y₀) := by
    intro ⟨x, y⟩
    have hsplit : b x y - b x₀ y₀ = b (x - x₀) (y - y₀) + b (x - x₀) y₀ + b x₀ (y - y₀) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [hsplit]
    have h1 := norm_add_le (b (x - x₀) (y - y₀) + b (x - x₀) y₀) (b x₀ (y - y₀))
    have h2 := norm_add_le (b (x - x₀) (y - y₀)) (b (x - x₀) y₀)
    have hb1 := hbound (x - x₀) (y - y₀)
    have hb2 := hbound (x - x₀) y₀
    have hb3 := hbound x₀ (y - y₀)
    linarith
  have hP0 : Filter.Tendsto (fun p : E × F => P (p.1 - x₀)) (nhds (x₀, y₀)) (nhds 0) := by
    have hsub : Filter.Tendsto (fun p : E × F => p.1 - x₀) (nhds (x₀, y₀)) (nhds (x₀ - x₀)) :=
      (continuous_fst.sub continuous_const).continuousAt
    rw [sub_self] at hsub
    have := (hP.tendsto 0).comp hsub
    simpa [Function.comp_def, map_zero] using this
  have hQ0 : Filter.Tendsto (fun p : E × F => Q (p.2 - y₀)) (nhds (x₀, y₀)) (nhds 0) := by
    have hsub : Filter.Tendsto (fun p : E × F => p.2 - y₀) (nhds (x₀, y₀)) (nhds (y₀ - y₀)) :=
      (continuous_snd.sub continuous_const).continuousAt
    rw [sub_self] at hsub
    have := (hQ.tendsto 0).comp hsub
    simpa [Function.comp_def, map_zero] using this
  have hrhs :
      Filter.Tendsto
        (fun p : E × F => P (p.1 - x₀) * Q (p.2 - y₀) + P (p.1 - x₀) * Q y₀ + P x₀ * Q (p.2 - y₀))
        (nhds (x₀, y₀)) (nhds 0) := by
    have h1 := ((hP0.mul hQ0).add (hP0.mul (tendsto_const_nhds (x := Q y₀)))).add
      ((tendsto_const_nhds (x := P x₀)).mul hQ0)
    simpa using h1
  exact squeeze_zero (fun _ => norm_nonneg _) hle hrhs
