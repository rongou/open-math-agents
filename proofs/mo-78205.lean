import OMAStatements.S_mo_78205
import Mathlib

lemma OMA.key78205 {m : ℕ} (a c x : Fin m → ℝ) (i : Fin m) :
    ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2
      = a i * x i ^ 2 - 2 * a i * c i * x i + ∑ j, a j * c j ^ 2 := by
  have h : ∀ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2
      = (if j = i then a i * x i ^ 2 - 2 * a i * c i * x i else 0) + a j * c j ^ 2 := by
    intro j
    unfold OMA.S_mo_78205.axis
    split_ifs with hj
    · subst hj; ring
    · ring
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha,
      fun i => ⟨(h i).1, ?_, fun j => ?_⟩⟩
    · have h1 := (h i).2.1
      rw [OMA.key78205] at h1
      beta_reduce
      linear_combination h1
    · have h2 := (h i).2.2 j
      beta_reduce
      linear_combination h2
  · rintro ⟨a, b, t, s, ha, h⟩
    have hne : ∀ j, a j ≠ 0 := fun j => (ha j).ne'
    have hj : ∀ i j, a j * (OMA.S_mo_78205.axis x i j - (-(b j / a j))) = t i * u i j := by
      intro i j
      have haj := hne j
      rw [← (h i).2.2 j]
      field_simp <;> ring
    have hsum : ∀ i, ∑ j, a j * (OMA.S_mo_78205.axis x i j - (-(b j / a j))) ^ 2
        = s + ∑ j, a j * (-(b j / a j)) ^ 2 := by
      intro i
      rw [OMA.key78205]
      have hai := hne i
      have e : a i * (-(b i / a i)) = -b i := by field_simp
      have h3 := (h i).2.1
      linear_combination h3 - 2 * x i * e
    refine ⟨a, fun j => -(b j / a j), t, s + ∑ j, a j * (-(b j / a j)) ^ 2, ?_, ha,
      fun i => ⟨(h i).1, hsum i, hj i⟩⟩
    rw [← hsum 0]
    have hex : ∃ j, u 0 j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have h4 := hu 0
      simp [hcon] at h4
    obtain ⟨j0, hj0⟩ := hex
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (ha j).le (sq_nonneg _)
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      have hprod : a j0 * (OMA.S_mo_78205.axis x 0 j0 - (-(b j0 / a j0))) ≠ 0 := by
        rw [hj 0 j0]
        exact mul_ne_zero (h 0).1.ne' hj0
      have hdiff : OMA.S_mo_78205.axis x 0 j0 - (-(b j0 / a j0)) ≠ 0 :=
        right_ne_zero_of_mul hprod
      exact mul_pos (ha j0) (by positivity)
