import OMAStatements.S_mo_53534

open OMA.S_mo_53534

private lemma mo_53534_kl_to_one (x : W) : KL x 1 := by
  intro S I hT hC
  have h10 : (1, 0) ∈ I := by
    simpa [C] using hC
  have h01 : (0, 1) ∈ I := by
    have h := hT (1, 0) h10
    simpa [Tmul] using h
  by_cases hx : x = 1
  · simpa [C, hx] using h10
  · have hmem := I.add_mem
      (I.smul_mem (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) h10) h01
    simpa [C, hx] using hmem

private lemma mo_53534_not_stein :
    ¬ Stein (Equiv.swap (0 : Fin 2) 1) 1 := by
  let A : M := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  have hAstrict : strict A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hsat1 : sat 1 A := by
    refine ⟨1, 1, A, ?_, by simp, by simp, hAstrict, ?_, by simp⟩
    · intro i j hij
      simp [Matrix.one_apply, ne_of_gt hij]
    · simpa using hAstrict
  intro hstein
  have hsw := hstein A hsat1
  rcases hsw with ⟨g, h, N, _, _, _, hN, hNw, hA⟩
  have h01 : N 0 1 = 0 := by
    have hh := hNw 1 0 (by simp)
    simpa using hh
  have hNz : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hN 0 0 (by simp)
    · simpa using h01
    · simpa using hN 1 0 (by simp)
    · simpa using hN 1 1 (by simp)
  have hA0 : A = 0 := by
    simpa [hNz] using hA
  have hcontra : (1 : ℂ) = 0 := by
    have hh := congrFun (congrFun hA0 (0 : Fin 2)) (1 : Fin 2)
    simpa [A] using hh
  exact one_ne_zero hcontra

theorem OMA.solution : type_of% @OMA.S_mo_53534.main := by
  intro hmain
  have hste : Stein (Equiv.swap (0 : Fin 2) 1) 1 :=
    (hmain (Equiv.swap (0 : Fin 2) 1) 1).mp (mo_53534_kl_to_one _)
  exact mo_53534_not_stein hste
