import OMAStatements.S_arxiv_2405_09741

open scoped ENNReal NNReal

namespace OMA.S_arxiv_2405_09741

theorem stepApplyOne (μ : PMF ℕ) :
    binaryStep μ 1 = μ 0 * μ 2 + μ 1 * μ 1 + μ 2 * μ 0 := by
  have hmap (x : ℕ) :
      (μ.map fun y => x + y - 1) 1 = if x ≤ 2 then μ (2 - x) else 0 := by
    rw [PMF.map_apply]
    by_cases hx : x ≤ 2
    · rw [if_pos hx, tsum_eq_single (2 - x)]
      · rw [if_pos (by omega)]
      · intro y hy
        exact if_neg (by omega)
    · rw [if_neg hx]
      calc
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro y
          exact if_neg (by omega)
        _ = 0 := tsum_zero
  unfold binaryStep
  rw [PMF.bind_apply]
  simp only [hmap]
  rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
  · norm_num [Finset.sum_insert, add_assoc]
  · intro x hx
    have h : ¬ x ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      omega
    simp [h]

theorem threeMassSumLeOne (μ : PMF ℕ) :
    mass μ 0 + mass μ 1 + mass μ 2 ≤ 1 := by
  have h := ENNReal.sum_le_tsum (f := μ) ({0, 1, 2} : Finset ℕ)
  rw [μ.tsum_coe] at h
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum (fun k _ => μ.apply_ne_top k)] at hr
  simpa [mass, Finset.sum_insert, add_assoc] using hr

theorem stepMassOneBound (μ : PMF ℕ) :
    mass (binaryStep μ) 1 ≤ mass μ 1 ^ 2 + (1 - mass μ 1) ^ 2 / 2 := by
  have ha : 0 ≤ mass μ 0 := ENNReal.toReal_nonneg
  have hb : 0 ≤ mass μ 2 := ENNReal.toReal_nonneg
  have hs := threeMassSumLeOne μ
  have hsq : (mass μ 0 + mass μ 2) ^ 2 ≤ (1 - mass μ 1) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) 2
  have hstep : mass (binaryStep μ) 1 =
      mass μ 0 * mass μ 2 + mass μ 1 * mass μ 1 + mass μ 2 * mass μ 0 := by
    unfold mass
    rw [stepApplyOne]
    have hmul (i j : ℕ) : μ i * μ j ≠ ∞ :=
      ENNReal.mul_ne_top (μ.apply_ne_top i) (μ.apply_ne_top j)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmul 0 2, hmul 1 1⟩) (hmul 2 0),
      ENNReal.toReal_add (hmul 0 2) (hmul 1 1)]
    simp only [ENNReal.toReal_mul]
  rw [hstep]
  nlinarith [sq_nonneg (mass μ 0 - mass μ 2)]

theorem initialDeficit
    (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (hν : ν 0 = 0) :
    tailMass ν ≤ 1 - mass (initial ν p hp) 1 := by
  have hinit : initial ν p hp 1 = (p : ℝ≥0∞) * ν 1 := by
    unfold initial
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [PMF.pure_apply]
  have hmass : mass (initial ν p hp) 1 ≤ mass ν 1 := by
    have hp' : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
    unfold mass
    rw [hinit]
    apply ENNReal.toReal_mono (ν.apply_ne_top 1)
    simpa only [one_mul] using mul_le_mul_left hp' (ν 1)
  let s : Finset ℕ := {0, 1}
  have hcompl : Set.Ici (2 : ℕ) = (s : Set ℕ)ᶜ := by
    ext k
    simp [s]
    omega
  have hs : ν.toMeasure (s : Set ℕ) = ν 1 := by
    rw [ν.toMeasure_apply_finset]
    simp [s, hν]
  have hsne : ν.toMeasure (s : Set ℕ) ≠ ∞ := by
    rw [hs]
    exact ν.apply_ne_top 1
  rw [tailMass, hcompl, MeasureTheory.measure_compl s.finite_toSet.measurableSet hsne,
    MeasureTheory.measure_univ, hs, ENNReal.toReal_sub_of_le (ν.coe_le_one 1) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  exact sub_le_sub_left hmass 1

theorem iterateMassOneBound (μ : PMF ℕ) (c : ℝ)
    (hc : c ≤ 1 - mass μ 1) (n : ℕ) :
    mass (binaryStep^[n] μ) 1 ≤ 1 / 2 ∨
      (5 / 4 : ℝ) ^ n * c ≤ 1 - mass (binaryStep^[n] μ) 1 := by
  induction n with
  | zero => exact Or.inr (by simpa using hc)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let μn := binaryStep^[n] μ
    let q := mass μn 1
    have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hqle : q ≤ 1 := by
      simpa [q, mass] using ENNReal.toReal_mono ENNReal.one_ne_top (μn.coe_le_one 1)
    have hs : mass (binaryStep μn) 1 ≤ q ^ 2 + (1 - q) ^ 2 / 2 :=
      stepMassOneBound μn
    by_cases h : q ≤ 1 / 2
    · left
      have hh : 0 ≤ 1 - 3 * q / 2 := by linarith
      nlinarith [mul_nonneg hq hh]
    · right
      have hg : (5 / 4 : ℝ) * (1 - q) ≤ 1 - mass (binaryStep μn) 1 := by
        have hh : 0 ≤ q - 1 / 2 := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hqle) hh]
      have hn : (5 / 4 : ℝ) ^ n * c ≤ 1 - q := ih.resolve_left h
      calc
        (5 / 4 : ℝ) ^ n.succ * c = (5 / 4) * ((5 / 4) ^ n * c) := by
          rw [pow_succ]
          ring
        _ ≤ (5 / 4) * (1 - q) := mul_le_mul_of_nonneg_left hn (by norm_num)
        _ ≤ 1 - mass (binaryStep μn) 1 := hg

end OMA.S_arxiv_2405_09741

open OMA.S_arxiv_2405_09741

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp hν hc n hn
  have hlog : Real.logb (5 / 4) (1 / tailMass ν) < (n : ℝ) := calc
    _ < (⌊Real.logb (5 / 4) (1 / tailMass ν)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    _ ≤ _ := by exact_mod_cast hn
  have hpow := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 5 / 4)
    (one_div_pos.mpr hc)).mp hlog
  rw [Real.rpow_natCast] at hpow
  have hlarge : 1 < (5 / 4 : ℝ) ^ n * tailMass ν := (div_lt_iff₀ hc).mp hpow
  rcases iterateMassOneBound (initial ν p hp) (tailMass ν)
      (initialDeficit ν p hp hν) n with h | h
  · exact h
  · have hnonneg : 0 ≤ mass (binaryStep^[n] (initial ν p hp)) 1 := ENNReal.toReal_nonneg
    linarith
