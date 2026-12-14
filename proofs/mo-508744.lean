import OMAStatements.S_mo_508744
import Mathlib

open OMA.S_mo_508744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508744.main) := by
  intro h
  set s : ℝ := Real.sqrt 2 / 2 with e
  have a : 0 < s := by positivity
  have b : s < 1 := by
    have c : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [e]; linarith
  have d : covered 1 (1 / 2) (1 / 2 - s) (Real.pi / 4) = ∅ := by
    ext ⟨a, b⟩
    simp only [covered, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v₁, ⟨f, g⟩, v₂, ⟨j, k⟩, l, m⟩
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← e] at l m
    push_cast at g k
    have n : ((a + b - 1 : ℤ) : ℝ) = s * (2 * v₁ - 1) := by push_cast; linarith
    have o : ((b - a : ℤ) : ℝ) = s * (2 * v₂ - 1) := by push_cast; linarith
    have p : ((a + b - 1 : ℤ) : ℝ) < 1 := by rw [n]; nlinarith
    have q : ((a + b - 1 : ℤ) : ℝ) > -1 := by rw [n]; nlinarith
    have r : ((b - a : ℤ) : ℝ) < 1 := by rw [o]; nlinarith
    have t : ((b - a : ℤ) : ℝ) > -1 := by rw [o]; nlinarith
    have v : a + b - 1 < 1 := by exact_mod_cast p
    have w : a + b - 1 > -1 := by exact_mod_cast q
    have x : b - a < 1 := by exact_mod_cast r
    have y : b - a > -1 := by exact_mod_cast t
    omega
  have z : (0 : ℕ) ∈ {k : ℕ | ∃ c₁ c₂ θ : ℝ, (covered 1 c₁ c₂ θ).ncard = k} :=
    ⟨1 / 2, 1 / 2 - s, Real.pi / 4, by rw [d, Set.ncard_empty]⟩
  rw [h 1 le_rfl] at z
  simp at z
