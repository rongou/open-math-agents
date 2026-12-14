import OMAStatements.S_mo_225872

open OMA.S_mo_225872

private noncomputable def pt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y, 0]

private noncomputable def P : Fin 4 → Point
  | 0 => pt 0 0 | 1 => pt 0 1 | 2 => pt 1 4 | 3 => pt 5 0

private noncomputable def Q : Fin 4 → Point
  | 0 => pt 0 0 | 1 => pt 0 1 | 2 => pt 1 5 | 3 => pt 4 4

@[simp] private lemma sd (a b c d : ℝ) :
    squaredDistance (pt a b) (pt c d) = (a - c) ^ 2 + (b - d) ^ 2 := by
  simp [squaredDistance, Fin.sum_univ_three, pt]

private lemma pt_inj {a b c d : ℝ} (h : pt a b = pt c d) : a = c ∧ b = d :=
  ⟨congrArg (· 0) h, congrArg (· 1) h⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225872.main) := by
  intro h
  obtain ⟨σ, R, t, _, hrt⟩ := h 4 (by decide) P Q
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | (have := pt_inj h; norm_num at this))
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | (have := pt_inj h; norm_num at this))
    (by
      have hr : edgeIndices 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
      rw [distanceData, distanceData, hr]
      norm_num [P, Q]
      have hp : ([1, 17, 25, 10, 26, 32] : List ℕ).Perm [1, 26, 32, 17, 25, 10] := by decide
      simpa using hp.map (Nat.cast : ℕ → ℝ))
  have hsd (x y : Point) : squaredDistance x y = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hd (i j) : squaredDistance (Q (σ i)) (Q (σ j)) = squaredDistance (P i) (P j) := by
    rw [hsd, hsd, hrt, hrt, add_sub_add_right_eq_sub, ← map_sub, R.norm_map]
  have h1 := hd 0 1; have h2 := hd 1 2
  generalize σ 0 = i at h1; generalize σ 1 = j at h1 h2; generalize σ 2 = k at h2
  fin_cases j <;> fin_cases i <;> norm_num [P, Q] at h1
  all_goals fin_cases k <;> norm_num [P, Q] at h2
