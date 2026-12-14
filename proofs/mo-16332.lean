import OMAStatements.S_mo_16332

open OMA.S_mo_16332

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16332.main) := by
  classical
  intro h
  let d : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hd : d ≠ 0 := by simp [d]
  let D : CY3Data 1 := {
    gw := fun _ _ => 1
    dt := fun n c => if n = 0 ∧ c = 0 then 1 else 0
    dt_boundedBelow := by
      intro c
      refine ⟨0, ?_⟩
      intro n hn
      simp [ne_of_lt hn]
    dt_zero_neg := by
      intro n hn
      simp [ne_of_lt hn]
    dt_zero_zero := by simp
  }
  have hdt : dtReducedSeries D d = 0 := by
    have hz : dtSeries D d = 0 := by
      ext n
      simp [dtSeries, D, hd]
    simp [dtReducedSeries, hz]
  have hdeg : d.sum (fun _ e => e) = 1 := by
    simp [d, Finsupp.sum_single_index]
  have hpot : MvPowerSeries.coeff d (gwPotential D) = gwConnectedSeries D d := by
    change (if d = 0 then 0 else gwConnectedSeries D d) = _
    rw [if_neg hd]
  have hgw : gwPartitionSeries D d = gwConnectedSeries D d := by
    rw [gwPartitionSeries, hdeg]
    simp [Finset.sum_range_succ, MvPowerSeries.coeff_one, hd, hpot]
  have hc : gwSeriesComplex D d ≠ 0 := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (0 : ℤ))
    change (algebraMap ℚ ℂ) ((gwPartitionSeries D d).coeff 0) ≠ 0
    rw [hgw]
    change (algebraMap ℚ ℂ) (gwCoeff D d 0) ≠ 0
    norm_num [gwCoeff, D]
  obtain ⟨r, P, Q, _, _, hQ, hq, hu⟩ := h 1 D d hd
  rw [hdt, zero_mul] at hq
  have hp : qPolySeries P = 0 :=
    (mul_eq_zero.mp hq.symm).resolve_left (HahnSeries.single_ne_zero one_ne_zero)
  have hp0 : P = 0 := by
    ext n
    have hn := congrArg (fun s : HahnSeries ℤ ℚ => s.coeff (n : ℤ)) hp
    change (if (0 : ℤ) ≤ (n : ℤ) then P.coeff (n : ℤ).toNat else 0) = 0 at hn
    simpa using hn
  have hzero : substPoly 0 = 0 := by simp [substPoly]
  rw [hp0, hzero, mul_zero] at hu
  exact (mul_eq_zero.mp hu).elim hc hQ
