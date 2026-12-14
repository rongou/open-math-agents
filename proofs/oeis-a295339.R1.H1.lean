import OMAReductions.R_oeis_a295339_R1

-- Credit: @longvvy

open OMA.S_oeis_a295339

private noncomputable def outer (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, alpha j

private lemma outer_succ (k : ℕ) : outer (k + 1) = outer k + alpha (k + 1) := by
  unfold outer
  exact Finset.sum_Icc_succ_top (f := alpha) (a := 1) (b := k) (by omega)

private lemma alpha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < alpha k := by
  unfold alpha
  exact Real.arctan_pos.mpr (by positivity)

private lemma alpha_lt (k : ℕ) : alpha k < Real.pi / 2 := Real.arctan_lt_pi_div_two _

private lemma alpha_decreasing {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    alpha j < alpha i := by
  unfold alpha
  apply Real.arctan_strictMono
  exact div_lt_div_of_pos_left one_pos (by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hij))

private lemma outer_bracket {k : ℕ} (hk : 1 ≤ k) :
    outer (k + 1) < phihat k ∧ phihat k < outer (k + 2) := by
  have hsets : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hs : outer k = outer (k - 1) + alpha k := by
    simpa only [Nat.sub_add_cancel hk] using outer_succ (k - 1)
  have hi : phihat k = outer k + alpha k := by
    unfold phihat
    rw [hsets, hs]
    change outer (k - 1) + 2 * alpha k = _
    ring
  have hdec := alpha_decreasing hk (Nat.lt_succ_self k)
  refine ⟨by rw [outer_succ, hi]; linarith, ?_⟩
  rw [show k + 2 = (k + 1) + 1 by omega, outer_succ, outer_succ k, hi]
  let u : ℝ := Real.sqrt k
  let v : ℝ := Real.sqrt (k + 2 : ℕ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hku : u ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hkv : v ^ 2 = (k : ℝ) + 2 := by
    dsimp [v]
    rw [Real.sq_sqrt (by positivity), Nat.cast_add]
    norm_num
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : 1 / u < 2 * (1 / v) := by
    have huv : v < 2 * u := by nlinarith [sq_nonneg (v - 2*u)]
    apply (div_lt_iff₀ hu).2
    rw [show 2 * (1 / v) * u = (2*u) / v by ring]
    exact (lt_div_iff₀ hv).2 (by linarith)
  have hy : 0 < 1 / v := by positivity
  have hy1 : 1 / v < 1 := (div_lt_one hv).2 (by nlinarith)
  have hy2 : (1 / v) * (1 / v) < 1 := by nlinarith
  have half : alpha k < 2 * alpha (k + 2) := by
    change Real.arctan (1 / u) < 2 * Real.arctan (1 / v)
    rw [two_mul, Real.arctan_add hy2]
    apply Real.arctan_strictMono
    apply hratio.trans
    apply (lt_div_iff₀ (sub_pos.mpr hy2)).2
    have hprod : 0 < (1 / v) * ((1 / v) * (1 / v)) := by positivity
    nlinarith only [hprod]
  have hlast := alpha_decreasing (by omega : 1 ≤ k + 1) (show k + 1 < k + 2 by omega)
  linarith

private lemma arctan_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  have h := intervalIntegral.integral_mono_on (a := 0) (b := t) h0
    (show IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 t by simp)
    (show IntervalIntegrable (fun x : ℝ => (1 + x ^ 2)⁻¹) MeasureTheory.volume 0 t by
      apply Continuous.intervalIntegrable
      exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => by
        change 1 + x ^ 2 ≠ 0
        positivity))
    (fun x hx => by
      have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr (hx.2.trans h1))]
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith)
  rw [integral_inv_one_add_sq, Real.arctan_zero] at h
  simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using h

private lemma outer_large (x : ℝ) : ∃ k : ℕ, x < outer k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * x + 1)
  let M := m + 1
  have hM : (0 : ℝ) < M := by positivity
  have hroot : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq hM.le]
  have hb : (1 / (M : ℝ)) / 2 ≤ alpha (M ^ 2) := by
    unfold alpha
    rw [hroot]
    apply arctan_lower (by positivity)
    apply (div_le_one hM).2
    exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hsum : (∑ _j ∈ Finset.Icc 1 (M ^ 2), (1 / (M : ℝ)) / 2) ≤ outer (M ^ 2) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply hb.trans
    rcases eq_or_lt_of_le hj'.2 with he | hl
    · rw [he]
    · exact (alpha_decreasing hj'.1 hl).le
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hsum
  simp only [Nat.add_sub_cancel, Nat.cast_pow] at hsum
  have he : (M : ℝ)^2 * ((1 / (M : ℝ)) / 2) = (M : ℝ) / 2 := by
    field_simp
  rw [he] at hsum
  refine ⟨_, lt_of_lt_of_le ?_ hsum⟩
  push_cast [M]
  linarith

theorem OMA.solution : OMA.R_oeis_a295339_R1.H1 := by
  intro n hn
  let x : ℝ := 2 * (n : ℝ) * Real.pi
  let T := theodorus n
  have hx : 2 * Real.pi ≤ x := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') Real.pi_pos.le]
  have ht : x < outer T := Nat.sInf_mem (outer_large x)
  have hmin {k : ℕ} (hk : x < outer k) : T ≤ k := Nat.sInf_le hk
  have hbefore {k : ℕ} (hk : k < T) : outer k ≤ x :=
    le_of_not_gt (fun h => (not_le_of_gt hk) (hmin h))
  have ht3 : 3 ≤ T := by
    by_contra! h
    interval_cases T <;>
      simp [outer, Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1)] at ht <;>
      linarith [Real.pi_pos, alpha_lt 1, alpha_lt 2]
  have htstep : T - 1 + 1 = T := by omega
  have htstep' : T - 1 + 2 = T + 1 := by omega
  have hb := outer_bracket (k := T - 1) (by omega)
  rw [htstep, htstep'] at hb
  have hreach : 1 ≤ T - 1 ∧ Khat (T - 1) = n := by
    refine ⟨by omega, Int.floor_eq_iff.mpr ⟨?_, ?_⟩⟩
    · apply (le_div_iff₀ (by positivity)).2
      change (n : ℝ) * (2 * Real.pi) ≤ phihat (T - 1)
      linarith [ht.trans hb.1]
    · apply (div_lt_iff₀ (by positivity)).2
      have hp := hbefore (k := T - 1) (by omega)
      have he := outer_succ (T - 1)
      rw [htstep] at he
      rw [outer_succ T] at hb
      push_cast
      nlinarith [hb.2, alpha_lt T, alpha_lt (T + 1), Real.pi_pos]
  let k := sInf {k : ℕ | 1 ≤ k ∧ Khat k = n}
  have hnset : ({k : ℕ | 1 ≤ k ∧ Khat k = n} : Set ℕ).Nonempty := ⟨T - 1, hreach⟩
  have hk : 1 ≤ k ∧ Khat k = n := Nat.sInf_mem hnset
  have hkle : k ≤ T - 1 := Nat.sInf_le hreach
  have hax : x ≤ phihat k := by
    have h := (Int.floor_eq_iff.mp hk.2).1
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h
    dsimp [x]
    push_cast at hh
    linarith
  have hTk := hmin (hax.trans_lt (outer_bracket hk.1).2)
  change (k - 1 + 1) + 1 ≤ T ∧ T ≤ (k - 1 + 1) + 2 ∧
    (T = (k - 1 + 1) + 2 → outer ((k - 1 + 1) + 1) ≤ x ∧
      x < outer ((k - 1 + 1) + 2) ∧ x ≤ phihat (k - 1 + 1))
  rw [Nat.sub_add_cancel hk.1]
  refine ⟨by omega, hTk, ?_⟩
  intro h
  rw [h] at ht
  exact ⟨hbefore (by omega), ht, hax⟩

