import OMAStatements.S_mo_466406

open OMA.S_mo_466406

theorem OMA.solution : type_of% @OMA.S_mo_466406.main := by
  classical
  intro X A _ _ G rigid u hu hnc hpres
  let d : X → X → ℝ := fun x y =>
    if x = y then 0 else if G.Adj x y then 1 else 2
  have d_nonneg (x y : X) : 0 ≤ d x y := by
    simp only [d]
    split_ifs <;> norm_num
  have d_le_two (x y : X) : d x y ≤ 2 := by
    simp only [d]
    split_ifs <;> norm_num
  have one_le_d (x y : X) (hxy : x ≠ y) : 1 ≤ d x y := by
    simp only [d, if_neg hxy]
    split_ifs <;> norm_num
  let m : MetricSpace X :=
    { dist := d
      dist_self := by
        intro x
        simp [d]
      eq_of_dist_eq_zero := by
        intro x y hxy
        by_contra hne
        have hpos := one_le_d x y hne
        change d x y = 0 at hxy
        linarith
      dist_comm := by
        intro x y
        change d x y = d y x
        by_cases hxy : x = y
        · subst y
          rfl
        · have hyx : y ≠ x := Ne.symm hxy
          by_cases hadj : G.Adj x y
          · have hadj' : G.Adj y x := hadj.symm
            simp [d, hxy, hyx, hadj, hadj']
          · have hadj' : ¬G.Adj y x := by
              intro hyxadj
              exact hadj hyxadj.symm
            simp [d, hxy, hyx, hadj, hadj']
      dist_triangle := by
        intro x y z
        change d x z ≤ d x y + d y z
        by_cases hxz : x = z
        · subst z
          have hxx : d x x = 0 := by simp [d]
          have h1 := d_nonneg x y
          have h2 := d_nonneg y x
          rw [hxx]
          linarith
        by_cases hxy : x = y
        · subst y
          have hxx : d x x = 0 := by simp [d]
          rw [hxx, zero_add]
        by_cases hyz : y = z
        · subst z
          have hyy : d y y = 0 := by simp [d]
          rw [hyy, add_zero]
        have h1 := one_le_d x y hxy
        have h2 := one_le_d y z hyz
        have h3 := d_le_two x z
        linarith }
  refine ⟨m, ?_, u, hu, hnc, ?_⟩
  · let _ := m
    intro f x
    have adj_iff (a b : X) : G.Adj a b ↔ d a b = (1 : ℝ) := by
      by_cases hab : a = b
      · subst b
        simp [d]
      · by_cases hadj : G.Adj a b
        · simp [d, hab, hadj]
        · simp [d, hab, hadj]
    let g : G ≃g G :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          have hdist : d (f.toEquiv a) (f.toEquiv b) = d a b := by
            exact f.isometry.dist_eq a b
          rw [adj_iff a b, adj_iff (f.toEquiv a) (f.toEquiv b), hdist] }
    exact rigid g x
  · intro i j k l hdist
    change d i k ≠ d j l at hdist
    by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        exact (hdist (by simp [d])).elim
      · exact hu.rowOrth i j l hjl
    · by_cases hjl : j = l
      · subst l
        exact hu.colOrth i k j hik
      · have hadj : G.Adj i k ≠ G.Adj j l := by
          intro heq
          apply hdist
          simp only [d, if_neg hik, if_neg hjl]
          rw [heq]
        exact hpres i j k l hadj
