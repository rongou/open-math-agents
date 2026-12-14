import OMAStatements.S_mo_47862
import Mathlib

private lemma iterate_eq_of_fixed {f : ℝ → ℝ} {x : ℝ} (hx : f (f x) = f x) :
    ∀ n : ℕ, 1 ≤ n → f^[n] x = f x := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply', ih (by omega), hx]

theorem OMA.solution : type_of% @OMA.S_mo_47862.main := by
  constructor
  · intro f a b
    constructor
    · intro h
      have h2 := h 2 (by omega)
      simpa [Function.iterate_succ_apply'] using h2
    · rintro ⟨ha, hb⟩ n hn
      exact ⟨iterate_eq_of_fixed ha n hn, iterate_eq_of_fixed hb n hn⟩
  · intro g a b c d x₀ hg hac hcx hxd hdb hgx₀
    let fL : ℝ → ℝ := fun x => x₀ + (g c - x₀) * (x - a) / (c - a)
    let fR : ℝ → ℝ := fun x => g d + (x₀ - g d) * (x - d) / (b - d)
    let f : ℝ → ℝ := fun x => if x ≤ c then fL x else if x ≤ d then g x else fR x
    have hca : c - a ≠ 0 := by linarith
    have hbd : b - d ≠ 0 := by linarith
    have hfL_cont : Continuous fL := by
      dsimp only [fL]
      fun_prop
    have hfR_cont : Continuous fR := by
      dsimp only [fR]
      fun_prop
    have hf_cont : Continuous f := by
      dsimp only [f]
      refine Continuous.if_le hfL_cont (Continuous.if_le hg hfR_cont continuous_id continuous_const ?_)
        continuous_id continuous_const ?_
      · intro x hx
        dsimp only [fR]
        rw [hx]
        simp
      · intro x hx
        dsimp only [fL]
        rw [hx]
        have hcd : c ≤ d := le_trans hcx hxd
        rw [if_pos hcd]
        field_simp [hca]
        ring
    have hf_icc : ∀ x ∈ Set.Icc c d, f x = g x := by
      intro x ⟨hcx', hxd'⟩
      dsimp only [f]
      by_cases hxc : x ≤ c
      · have hxeq : x = c := le_antisymm hxc hcx'
        rw [if_pos hxc, hxeq]
        dsimp only [fL]
        field_simp [hca]
        ring
      · rw [if_neg hxc, if_pos hxd']
    have hfa : f a = x₀ := by
      dsimp only [f, fL]
      rw [if_pos (le_of_lt hac)]
      simp
    have hfb : f b = x₀ := by
      dsimp only [f, fR]
      have hbc : ¬ b ≤ c := by linarith
      have hbd' : ¬ b ≤ d := by linarith
      rw [if_neg hbc, if_neg hbd']
      field_simp [hbd]
      ring
    have hfx₀ : f x₀ = x₀ := by
      rw [hf_icc x₀ ⟨hcx, hxd⟩, hgx₀]
    refine ⟨f, hf_cont, hf_icc, hfa, hfb, ?_⟩
    intro n hn
    exact ⟨iterate_eq_of_fixed (by rw [hfa, hfx₀]) n hn,
           iterate_eq_of_fixed (by rw [hfb, hfx₀]) n hn⟩
