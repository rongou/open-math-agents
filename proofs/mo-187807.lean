import OMAStatements.S_mo_187807
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_187807

private lemma int_add_half_sq_ge (m : ℤ) : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hm)
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have hgap : ∀ (α : Fin 3 → Bool) (k : Fin 3 → ℤ),
      (∃ i : Fin 3, α i = false) → (1 / 4 : ℝ) ≤ diracEigSq α k := by
    rintro α k ⟨i, hi⟩
    unfold diracEigSq
    have hle : (shiftedMom α k i) ^ 2 ≤ ∑ j : Fin 3, (shiftedMom α k j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (shiftedMom α k j)) (Finset.mem_univ i)
    have hi_val : shiftedMom α k i = (k i : ℝ) + 1 / 2 := by
      simp [shiftedMom, hi]
    rw [hi_val] at hle
    linarith [int_add_half_sq_ge (k i)]
  have htriv : ∀ k : Fin 3 → ℤ, diracEigSq (fun _ => true) k = 0 ↔ k = 0 := by
    intro k
    constructor
    · intro h0
      ext i
      unfold diracEigSq at h0
      have hle : (shiftedMom (fun _ => true) k i) ^ 2 ≤
          ∑ j : Fin 3, (shiftedMom (fun _ => true) k j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : (shiftedMom (fun _ => true) k i) ^ 2 = 0 :=
        le_antisymm (hle.trans_eq h0) (sq_nonneg _)
      have hm0 : shiftedMom (fun _ => true) k i = 0 := sq_eq_zero_iff.mp hsq0
      simp only [shiftedMom, ↓reduceIte, add_zero] at hm0
      exact_mod_cast hm0
    · rintro rfl
      simp [diracEigSq, shiftedMom]
  refine ⟨hgap, htriv, ?_⟩
  intro α
  constructor
  · rintro ⟨k, hk⟩
    by_contra hall
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hfalse : α i = false := Bool.eq_false_iff.mpr hi
    have hge := hgap α k ⟨i, hfalse⟩
    linarith
  · intro hall
    have hα : α = fun _ => true := funext hall
    rw [hα]
    exact ⟨0, (htriv 0).mpr rfl⟩
