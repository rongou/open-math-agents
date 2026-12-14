-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1
/-! Periodicity and reflection reduce every frequency to the half-period. -/

theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨F, w, hF, hw, hbd⟩ := h (n + 1) (by omega)
  refine ⟨F, w, hF, hw, fun θ => ?_⟩
  let m := ⌊θ⌋
  let t := θ - (m : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le θ)
  have ht' : t < 1 := Int.fract_lt_one θ
  let u := if t ≤ 1 / 2 then t else 1 - t
  have hu : 0 ≤ u ∧ u ≤ 1 / 2 := by dsimp [u]; split <;> constructor <;> linarith
  have hcos (d : ℕ) : Real.cos (2 * Real.pi * d * θ) = Real.cos (2 * Real.pi * d * u) := by
    have hshift : Real.cos (2 * Real.pi * d * θ) = Real.cos (2 * Real.pi * d * t) := by
      convert Real.cos_add_int_mul_two_pi (2 * Real.pi * d * t) ((d : ℤ) * m) using 2
      push_cast
      dsimp [t]
      ring
    rw [hshift]
    dsimp [u]
    split
    · rfl
    · symm
      calc
        _ = Real.cos (-(2 * Real.pi * d * t) + (d : ℤ) * (2 * Real.pi)) := by push_cast; congr 1; ring
        _ = _ := by rw [Real.cos_add_int_mul_two_pi, Real.cos_neg]
  simp_rw [hcos]
  have hb := hbd u hu.1 hu.2
  rw [Nat.cast_add_one] at hb
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hεn := (div_lt_iff₀ hk).mp hn
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_left hc hk]
