import OMAStatements.S_mo_157597

open OMA.S_mo_157597
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace OMA.P_mo_157597

lemma interval_bound (s : ℝ≥0) (hs : 0 < s) (r : ℝ) (hr : 0 ≤ r) :
    gaussianReal 0 (s ^ 2) (Icc (-8*r) (8*r)) ≤ ENNReal.ofReal (16*r / (s : ℝ)) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hv : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hd (x : ℝ) : gaussianPDF 0 (s ^ 2) x ≤ ENNReal.ofReal ((s : ℝ)⁻¹) := by
    unfold gaussianPDF gaussianPDFReal
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have hsq : (s : ℝ) ≤ Real.sqrt (2 * Real.pi * (s : ℝ)^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.pi_gt_three, sq_nonneg (s : ℝ),
        mul_nonneg (show 0 ≤ 2 * Real.pi - 1 by linarith [Real.pi_gt_three]) (sq_nonneg (s : ℝ))]
    have hex : Real.exp (-(x - 0)^2 / (2 * (s : ℝ)^2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * (s : ℝ)^2))⁻¹ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact inv_anti₀ hs' hsq
  rw [gaussianReal_apply _ hv]
  calc
    _ ≤ ∫⁻ _ in Icc (-8*r) (8*r), ENNReal.ofReal ((s : ℝ)⁻¹) := lintegral_mono hd
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

lemma rect_volume {d : ℕ} (a b c e : ℝ) (C : Set (Fin d → ℝ)) :
    volume ((Icc a b ×ˢ Icc c e) ×ˢ C) =
      ENNReal.ofReal (b-a) * ENNReal.ofReal (e-c) * volume C := by
  change ((volume.prod volume).prod volume) ((Icc a b ×ˢ Icc c e) ×ˢ C) = _
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

end OMA.P_mo_157597

open OMA.P_mo_157597

theorem OMA.solution : type_of% @OMA.S_mo_157597.main := by
  intro d s hs hs1 g hg hg1
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  let r : ℝ := (s : ℝ) * g / 32
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/32 := by dsimp [r]; nlinarith [mul_nonneg (sub_nonneg.mpr hs1') (sub_nonneg.mpr hg1)]
  let μ := gaussianReal 0 (s ^ 2)
  obtain ⟨T, hT, htail⟩ := exists_isCompact_closure_measure_compl_lt μ
    (ENNReal.ofReal (g/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨t, ht⟩ := hT.bddBelow
  let L : ℝ := max 2 ((|t|+1)/r)
  have hL : 2 ≤ L := le_max_left _ _
  have hLp : 0 < L := by linarith
  have hLt : |t|+1 ≤ L*r := (div_le_iff₀ hr).mp (le_max_right _ _)
  have htail' : μ (Iio (-L*r)) < ENNReal.ofReal (g/2) := by
    apply lt_of_le_of_lt (measure_mono ?_) htail
    intro x hx hxt
    have h := ht (subset_closure hxt)
    have := neg_abs_le t
    change x < -L*r at hx
    linarith
  let C : Set (Fin d → ℝ) := Icc (fun _ => -1) (fun _ => 1)
  let H : Set (ℝ × ℝ) := {x | |x.1| + L/2 * |x.2| ≤ L}
  let K : Set (Ambient d) := H ×ˢ C
  let B : Set (Ambient d) := (Icc (-L) L ×ˢ Icc (-2) 2) ×ˢ C
  let R : Set (Ambient d) := (Icc (L*(1-2*r)) (L*(1-r)) ×ˢ Icc (-2*r) (2*r)) ×ˢ C
  have hKB : K ⊆ B := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨h,hz⟩
    change |x| + L/2 * |y| ≤ L at h
    have hx : |x| ≤ L := by nlinarith [abs_nonneg y]
    have hy : |y| ≤ 2 := by nlinarith [abs_nonneg x]
    exact ⟨⟨abs_le.mp hx, abs_le.mp hy⟩, hz⟩
  have hRK : R ⊆ K := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨hx,hy⟩,hz⟩
    change L*(1-2*r) ≤ x ∧ x ≤ L*(1-r) at hx
    have hx0 : 0 ≤ x := le_trans (mul_nonneg hLp.le (by linarith)) hx.1
    have hy' : |y| ≤ 2*r := abs_le.mpr (by simpa only [neg_mul, mem_Icc] using hy)
    refine ⟨?_,hz⟩
    change |x| + L/2 * |y| ≤ L
    rw [abs_of_nonneg hx0]
    nlinarith [mul_le_mul_of_nonneg_left hy' (show 0 ≤ L/2 by positivity)]
  have hKc : IsCompact K := by
    apply IsCompact.of_isClosed_subset (s := B)
    · exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    · apply IsClosed.prod
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_Icc
    · exact hKB
  have hKv : Convex ℝ K := by
    apply Convex.prod _ (convex_Icc _ _)
    intro x hx y hy a b ha hb hab
    change |x.1| + L/2 * |x.2| ≤ L at hx
    change |y.1| + L/2 * |y.2| ≤ L at hy
    change |a*x.1+b*y.1| + L/2 * |a*x.2+b*y.2| ≤ L
    have h1 := abs_add_le (a*x.1) (b*y.1)
    have h2 := abs_add_le (a*x.2) (b*y.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ L/2 by positivity), congrArg (L * ·) hab]
  have hball : {x : Ambient d | euclideanSq (x - 0) ≤ 1} ⊆ K := by
    rintro ⟨⟨x,y⟩,z⟩ h
    simp only [mem_setOf_eq, sub_zero] at h
    change x^2 + y^2 + ∑ i : Fin d, z i ^ 2 ≤ 1 at h
    have hz0 : 0 ≤ ∑ i : Fin d, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hx : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have hy : |y| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    refine ⟨?_, ?_⟩
    · change |x| + L/2 * |y| ≤ L
      nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ L/2 by positivity)]
    · constructor <;> intro i
      all_goals
        have hi : z i ^ 2 ≤ ∑ j : Fin d, z j ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin d => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hh : |z i| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x, sq_nonneg y]) (by norm_num)
      · exact (abs_le.mp hh).1
      · exact (abs_le.mp hh).2
  have hsym : ∀ x ∈ K, (2 : ℝ) • (0 : Ambient d) - x ∈ K := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨h,hz⟩
    simp only [smul_zero, zero_sub]
    refine ⟨?_, ?_⟩
    · simpa [H] using h
    · rcases hz with ⟨h1,h2⟩
      exact ⟨fun i => by simpa using neg_le_neg (h2 i), fun i => by simpa using neg_le_neg (h1 i)⟩
  have hCV : volume C = ENNReal.ofReal 2 ^ d := by
    norm_num [C, Real.volume_Icc_pi, Finset.prod_const]
  have hRV : volume R = ENNReal.ofReal (L*r) * ENNReal.ofReal (4*r) * volume C := by
    change volume ((Icc (L*(1-2*r)) (L*(1-r)) ×ˢ Icc (-2*r) (2*r)) ×ˢ C) = _
    rw [rect_volume, show L*(1-r)-L*(1-2*r) = L*r by ring, show 2*r-(-2*r) = 4*r by ring]
  have hBV : volume B = ENNReal.ofReal (2*L) * ENNReal.ofReal 4 * volume C := by
    change volume ((Icc (-L) L ×ˢ Icc (-2) 2) ×ˢ C) = _
    rw [rect_volume, show L-(-L) = 2*L by ring, show (2:ℝ)-(-2) = 4 by norm_num]
  have hBad : R ⊆ {y ∈ K | localMass s K y < ENNReal.ofReal g} := by
    intro y hy
    refine ⟨hRK hy, ?_⟩
    let U : Set (Ambient d) := (Iio (-L*r) ×ˢ univ) ×ˢ univ
    let V : Set (Ambient d) := (univ ×ˢ Icc (-8*r) (8*r)) ×ˢ univ
    have hsub : {e | y+e ∈ K} ⊆ U ∪ V := by
      intro e he
      by_cases hx : e.1.1 < -L*r
      · exact Or.inl ⟨⟨hx, trivial⟩, trivial⟩
      · apply Or.inr
        have hyx : L*(1-2*r) ≤ y.1.1 := hy.1.1.1
        have hyy : |y.1.2| ≤ 2*r := abs_le.mpr (by simpa only [neg_mul, mem_Icc] using hy.1.2)
        have hh := he.1
        change |y.1.1+e.1.1| + L/2 * |y.1.2+e.1.2| ≤ L at hh
        have hh' := le_abs_self (y.1.1+e.1.1)
        have hbound : |y.1.2+e.1.2| ≤ 6*r := by
          by_contra! hn
          nlinarith [mul_lt_mul_of_pos_left hn (show 0 < L/2 by positivity)]
        have habs : |e.1.2| ≤ 8*r := by
          have h := abs_add_le (y.1.2+e.1.2) (-y.1.2)
          rw [abs_neg, show y.1.2+e.1.2 + -y.1.2 = e.1.2 by ring] at h
          linarith
        exact ⟨⟨trivial, by simpa only [neg_mul, mem_Icc] using abs_le.mp habs⟩, trivial⟩
    have hU : noise d s U = μ (Iio (-L*r)) := by simp [noise, U, μ]
    have hV : noise d s V = μ (Icc (-8*r) (8*r)) := by simp [noise, V, μ]
    have hsmall := interval_bound s hs r hr.le
    have hval : 16*r/(s : ℝ) = g/2 := by dsimp [r]; field_simp; ring
    rw [hval] at hsmall
    calc
      localMass s K y ≤ noise d s (U ∪ V) := measure_mono hsub
      _ ≤ noise d s U + noise d s V := measure_union_le _ _
      _ < ENNReal.ofReal g := by
        rw [hU,hV, ← show g/2 + g/2 = g by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) htail' (by simpa only [neg_mul] using hsmall)
  refine ⟨K,hKc,hKv,⟨0,hball,hsym⟩, ?_,hKc.measure_lt_top, ?_⟩
  · apply lt_of_lt_of_le _ (measure_mono hRK)
    rw [hRV,hCV]
    positivity
  · calc
      _ ≤ ENNReal.ofReal (r^2/4) * volume B := mul_le_mul_right (measure_mono hKB) _
      _ ≤ volume R := by
        rw [hBV,hRV]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg hLp.le (sq_nonneg r)]
      _ ≤ _ := measure_mono hBad
