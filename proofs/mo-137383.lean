import OMAStatements.S_mo_137383
open OMA.S_mo_137383

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137383.main) := by
  classical
  intro h
  obtain ⟨C, X, hC, hX, hb⟩ := h (1/2 : ℝ) (by norm_num)
  let x : ℝ := max X (Real.exp (Real.exp 2))
  have hXx : X ≤ x := le_max_left _ _
  have hx : Real.exp (Real.exp 2) ≤ x := le_max_right _ _
  have hlog : Real.exp 2 ≤ Real.log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).2 hx
  have hloglog : 2 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog)).2 hlog
  let d : Fin (1+1) → ℤ := fun i => (i.val : ℤ) + 2
  have hd : StrictMono d := by
    intro i j hij
    change (i.val : ℤ) + 2 < (j.val : ℤ) + 2
    have hij' : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
    omega
  have hk : (1 : ℝ) + 1 ≤ (Real.log (Real.log x)) ^ ((1/2 : ℝ) + (1/2 : ℝ)) := by
    rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    norm_num
    exact hloglog
  obtain ⟨S, hS, hbound⟩ := hb x hXx 1 (by simpa using hk) d hd
  have himage : Finset.univ.image (fun i : Fin (1+1) => d i % (2 : ℤ)) = ({0, 1} : Finset ℤ) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      fin_cases i <;> decide
    · intro ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by decide⟩
  have hfactor : localFactor d 2 = 0 := by
    unfold localFactor
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, himage]
    norm_num
  have hevent : partialSeries d =ᶠ[Filter.atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
    unfold partialSeries
    apply Finset.prod_eq_zero (i := 2)
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by decide⟩
    · exact hfactor
  have hzero : S = 0 :=
    tendsto_nhds_unique hS (tendsto_const_nhds.congr' hevent.symm)
  have hcount : 0 < primeTupleCount x d := by
    unfold primeTupleCount
    apply Finset.card_pos.mpr
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, ?_⟩, ?_⟩⟩
    · exact Int.le_floor.mpr (by exact_mod_cast (show 0 ≤ x by linarith [hX, hXx]))
    · intro i
      fin_cases i <;> decide
  rw [hzero] at hbound
  simp at hbound
  exact (Nat.ne_of_gt hcount) hbound
