import OMAStatements.S_mo_433512
import Mathlib

theorem OMA.S_mo_433512.zeta_lim :
    Filter.Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) Filter.atTop (nhds 1) := by
  have h1 := LSeries.tendsto_atTop (f := 1)
    (by rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_top 1)
  have h2 : Filter.Tendsto (fun s : ℝ => riemannZeta (s : ℂ)) Filter.atTop (nhds 1) := by
    refine (h1.congr' ?_).trans (by simp)
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    exact LSeries_one_eq_riemannZeta (by simpa using hx)
  have h3 := (Complex.continuous_re.tendsto 1).comp h2
  rw [Complex.one_re] at h3
  exact h3

theorem OMA.S_mo_433512.term_eq (i q : ℕ) (hi : 0 < i) (s : ℝ) :
    1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2 =
      (1 / (i : ℝ)) ^ s - 2 * ((q : ℝ) ^ ((1 : ℝ) / 2) / i) ^ s + ((q : ℝ) / i) ^ s := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have ha : (0 : ℝ) < (i : ℝ) ^ s := Real.rpow_pos_of_pos hi' s
  rw [Real.div_rpow zero_le_one hi'.le, Real.one_rpow,
    Real.div_rpow (Real.rpow_nonneg hq _) hi'.le, Real.div_rpow hq hi'.le,
    ← Real.rpow_mul hq]
  have hb : ((q : ℝ) ^ (s / 2)) ^ 2 = (q : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  rw [show (1 : ℝ) / 2 * s = s / 2 by ring, ← hb]
  field_simp
  ring

theorem OMA.S_mo_433512.term_lim (n i : ℕ) (hi : 2 ≤ i) :
    Filter.Tendsto
      (fun s : ℝ => 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i))
      Filter.atTop (nhds (if i.Prime then 1 else 0)) := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hpos : (0 : ℝ) < i := by linarith
  have L0 : ∀ b : ℝ, 0 ≤ b → b < 1 → Filter.Tendsto (fun s : ℝ => b ^ s) Filter.atTop (nhds 0) :=
    fun b hb0 hb1 => tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1
  have hinv : Filter.Tendsto (fun s : ℝ => (1 / (i : ℝ)) ^ s) Filter.atTop (nhds 0) :=
    L0 _ (by positivity) (by rw [div_lt_one hpos]; linarith)
  have hq : ∀ q ∈ i.primeFactors, Filter.Tendsto
      (fun s : ℝ => 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2) Filter.atTop
      (nhds (0 - 2 * 0 + if q = i then 1 else 0)) := by
    intro q hqm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hqi : q ≤ i := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hqi' : (q : ℝ) ≤ i := by exact_mod_cast hqi
    simp_rw [OMA.S_mo_433512.term_eq i q (by omega)]
    refine (hinv.sub (Filter.Tendsto.const_mul 2 (L0 _ (by positivity) ?_))).add ?_
    · rw [div_lt_one hpos]
      calc (q : ℝ) ^ ((1 : ℝ) / 2) < (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num)
        _ ≤ i := by rw [Real.rpow_one]; exact hqi'
    · split_ifs with h
      · subst h
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun s => ?_)
        simp [div_self hpos.ne']
      · have : q < i := lt_of_le_of_ne hqi h
        have : (q : ℝ) < i := by exact_mod_cast this
        exact L0 _ (by positivity) (by rw [div_lt_one hpos]; exact this)
  have hsum := tendsto_finsetSum _ hq
  have hpc : Filter.Tendsto (fun s : ℝ => (Nat.primeCounting (n / i) : ℝ) * (1 / (i : ℝ)) ^ s)
      Filter.atTop (nhds ((Nat.primeCounting (n / i) : ℝ) * 0)) := hinv.const_mul _
  have key := hpc.add hsum
  have lim : (Nat.primeCounting (n / i) : ℝ) * 0 +
      ∑ q ∈ i.primeFactors, (0 - 2 * 0 + if q = i then (1 : ℝ) else 0) =
        if i.Prime then 1 else 0 := by
    simp only [mul_zero, zero_add, sub_zero, Finset.sum_ite_eq', Nat.mem_primeFactors]
    by_cases hp : i.Prime
    · simp [hp, hp.ne_zero]
    · simp [hp]
  rw [lim] at key
  refine key.congr' (Filter.Eventually.of_forall fun s => ?_)
  simp only [OMA.S_mo_433512.e, mul_add, Finset.mul_sum]
  rw [Real.div_rpow zero_le_one hpos.le, Real.one_rpow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hs := tendsto_finsetSum (Finset.Icc 2 n)
    (fun i hi => OMA.S_mo_433512.term_lim n i (Finset.mem_Icc.mp hi).1)
  have hz := ((OMA.S_mo_433512.zeta_lim.const_mul 2).sub_const 1).inv₀ (by norm_num)
  have := hz.mul hs
  have hval : ((2 : ℝ) * 1 - 1)⁻¹ * ∑ i ∈ Finset.Icc 2 n, (if i.Prime then (1 : ℝ) else 0) =
      (Nat.primeCounting n : ℝ) := by
    have hc : Finset.filter Nat.Prime (Finset.Icc 2 n) =
        Finset.filter Nat.Prime (Finset.range (n + 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · intro h; exact ⟨⟨h.2.two_le, by omega⟩, h.2⟩
    rw [Finset.sum_boole, hc, ← Nat.count_eq_card_filter_range]
    simp [Nat.primeCounting, Nat.primeCounting']
    norm_num
  rw [hval] at this
  refine this.congr' (Filter.Eventually.of_forall fun s => ?_)
  simp only [one_div]
