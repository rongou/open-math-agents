import OMAStatements.S_mo_60638

open OMA.S_mo_60638

private lemma a (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, F x = F ![0,0] + F ![0,1] + (F ![1,0] + F ![1,1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60638.main) := by
  intro h
  let Q (i j : Fin 2) : ℝ := if i = j then -1 else 1
  let p (_ : Fin 2) : ℝ := 1/2
  let c (_ : Fin 2) : ℝ := 1
  have b : admissible Q p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp [Q, hij]
    · intro i
      fin_cases i <;> norm_num [Q, Fin.sum_univ_two]
    · intro i j
      by_cases he : i = j
      · subst j
        exact .refl
      · exact Relation.ReflTransGen.single ⟨he, by simp [Q, he]⟩
    · intro i
      norm_num [p]
    · norm_num [p, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [p, Q, Fin.sum_univ_two]
  obtain ⟨f, m, n⟩ := h 2 2 (by decide) (by decide) Q p c b (by intro i; norm_num [c])
  let G (x : Fin 2 → Fin 2) : ℝ := if x 0 = 0 then 1 else -1
  have d : variance p G = 1 := by
    norm_num [variance, a, Fin.prod_univ_two, p, G]
  have e : energy Q p c G = 2 := by
    norm_num [energy, a, Fin.sum_univ_two, Fin.prod_univ_two, G, Q, p, c,
      Function.update_apply]
  specialize n G (by rw [d]; norm_num)
  rw [d, e, mul_one] at n
  have g : energy Q p c (powerTest f) - 2 * variance p (powerTest (N := 2) f) =
      (f 0 - f 1) ^ 4 / 8 := by
    norm_num [energy, variance, a, Fin.sum_univ_two, Fin.prod_univ_two, powerTest,
      Q, p, c, Function.update_apply] <;> ring
  have k : f 0 ≠ f 1 := by
    intro he
    simp [variance, a, Fin.prod_univ_two, powerTest, p, he] at m
    nlinarith
  have l : 0 < (f 0 - f 1) ^ 4 :=
    (Even.pow_pos ⟨2, rfl⟩ (sub_ne_zero.mpr k))
  linarith
