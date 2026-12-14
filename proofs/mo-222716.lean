import OMAStatements.S_mo_222716

open Complex Set Filter Function Metric
open scoped Topology BigOperators Real ContDiff ComplexConjugate

namespace OMA.S_mo_222716

private noncomputable def q0 (a : ℝ) : Domain →L[ℝ] Domain :=
  ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    ((ContinuousLinearMap.mul ℝ ℂ ((a : ℂ) * Complex.I)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private theorem q1 (a : ℝ) : HasTemperateGrowth (rotationField a) :=
  (q0 a).hasTemperateGrowth

private noncomputable def q2 (a : ℝ) : Schwartz →L[ℝ] Schwartz :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ ℂ).flip (q1 a)).comp
    (SchwartzMap.fderivCLM ℝ Domain ℂ)

private theorem q3 (a : ℝ) (f : Schwartz) (z : Domain) :
    q2 a f z = fderiv ℝ (f : Domain → ℂ) z (rotationField a z) := by
  simp [q2]

private noncomputable def q4 (n : ℕ) : ℝ := n + 1

private noncomputable def q5 (n : ℕ) : ℝ := 2 * q4 n ^ 2

private theorem q6 (n : ℕ) : 0 < q4 n := by unfold q4; positivity

private theorem q7 (n : ℕ) : 1 ≤ q4 n := by
  unfold q4
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem q8 {n m : ℕ} (h : n < m) : q5 n + 4 ≤ q5 m := by
  have hr : q4 n + 1 ≤ q4 m := by
    unfold q4
    have hn : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith
  have hpow : (q4 n + 1) ^ 2 ≤ q4 m ^ 2 := by gcongr; exact (q6 n).le.trans (by linarith)
  unfold q5
  nlinarith [q7 n]

private noncomputable def q9 (z : Domain) : ℝ := normSq z.1 + normSq z.2

private theorem q10 : ContDiff ℝ ∞ q9 := by
  have hre : ContDiff ℝ ∞ (re : ℂ → ℝ) := reCLM.contDiff
  have him : ContDiff ℝ ∞ (im : ℂ → ℝ) := imCLM.contDiff
  have hnorm : ContDiff ℝ ∞ normSq := (hre.mul hre).add (him.mul him)
  exact (hnorm.comp contDiff_fst).add (hnorm.comp contDiff_snd)

private theorem q11 (z : Domain) : ‖z‖ ^ 2 ≤ q9 z := by
  rw [q9, normSq_eq_norm_sq, normSq_eq_norm_sq, Prod.norm_def]
  obtain h | h := le_total ‖z.1‖ ‖z.2‖
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖z.2‖]

private noncomputable def q12 (n : ℕ) : ContDiffBump (q5 n) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def q13 (n p q : ℕ) (z : Domain) : ℂ :=
  (q12 n (q9 z) : ℂ) * (z.1 ^ p * (conj z.2) ^ q)

private theorem q14 (n p q : ℕ) : ContDiff ℝ ∞ (q13 n p q) := by
  have hc : ContDiff ℝ ∞ (fun z => q12 n (q9 z)) := (q12 n).contDiff.comp q10
  have hconj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := conjCLE.contDiff
  have hofReal : ContDiff ℝ ∞ (ofReal : ℝ → ℂ) := ofRealCLM.contDiff
  exact (hofReal.comp hc).mul (contDiff_fst.pow p |>.mul ((hconj.comp contDiff_snd).pow q))

private theorem q15 (n p q : ℕ) (z : Domain)
    (hz : 1 / 2 ≤ dist (q9 z) (q5 n)) : q13 n p q z = 0 := by
  have hc : q12 n (q9 z) = 0 := by
    by_contra hc
    have hm : q9 z ∈ support (q12 n : ℝ → ℝ) := hc
    rw [(q12 n).support_eq] at hm
    exact not_lt_of_ge hz hm
  simp [q13, hc]

private theorem q16 (n p q : ℕ) : HasCompactSupport (q13 n p q) := by
  apply (isCompact_closedBall (0 : Domain) (q5 n + 2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hd : dist (q9 z) (q5 n) < 1 / 2 := by
    by_contra! h
    exact hz (q15 n p q z h)
  rw [Real.dist_eq] at hd
  have henergy : q9 z < q5 n + 1 / 2 := by linarith [le_abs_self (q9 z - q5 n)]
  rw [mem_closedBall, dist_zero_right]
  nlinarith [(q11 z), sq_nonneg (‖z‖ - 1 / 2)]

private noncomputable def q17 (n p q : ℕ) : Schwartz :=
  (q16 n p q).toSchwartzMap (q14 n p q)

private noncomputable def q18 (v t : ℝ) : ℂ := exp ((v * t : ℝ) * I)

private theorem q19 (v t : ℝ) : ‖q18 v t‖ = 1 := norm_exp_ofReal_mul_I _

private theorem q20 (v t : ℝ) :
    HasDerivAt (q18 v) (((v : ℂ) * I) * q18 v t) t := by
  have hreal := (hasDerivAt_id t).const_mul v
  have hcomplex := hreal.ofReal_comp.mul_const I
  change HasDerivAt (fun s : ℝ => exp ((↑(v * s) : ℂ) * I)) _ t
  simpa [id, q18, mul_comm] using hcomplex.cexp

private noncomputable def q21 (a : ℝ) (z : Domain) (t : ℝ) : Domain :=
  (q18 1 t * z.1, q18 a t * z.2)

private theorem q22 (a : ℝ) (z : Domain) : q21 a z 0 = z := by simp [q21, q18]

private theorem q23 (a : ℝ) (z : Domain) (t : ℝ) :
    HasDerivAt (q21 a z) (rotationField a (q21 a z t)) t := by
  change HasDerivAt (fun s => (q18 1 s * z.1, q18 a s * z.2)) _ t
  simpa only [rotationField, q21, ofReal_one, one_mul, mul_assoc] using
    ((q20 1 t).mul_const z.1).prodMk ((q20 a t).mul_const z.2)

private theorem q24 (a : ℝ) (z : Domain) (t : ℝ) : ‖q21 a z t‖ = ‖z‖ := by
  simp [Prod.norm_def, q21, q19]

private theorem q25 (a : ℝ) (z : Domain) (t : ℝ) : q9 (q21 a z t) = q9 z := by
  simp [q9, q21, normSq_eq_norm_sq, q19]

private noncomputable def q26 (a : ℝ) (p q : ℕ) : ℝ := (p : ℝ) - a * (q : ℝ)

private theorem q27 (v w t : ℝ) : q18 (v + w) t = q18 v t * q18 w t := by
  unfold q18
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem q28 (v t : ℝ) (n : ℕ) : q18 v t ^ n = q18 ((n : ℝ) * v) t := by
  unfold q18
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem q29 (v t : ℝ) : conj (q18 v t) = q18 (-v) t := by
  unfold q18
  rw [← exp_conj]
  simp

private theorem q30 (a : ℝ) (n p q : ℕ) (z : Domain) (t : ℝ) :
    q17 n p q (q21 a z t) = q18 (q26 a p q) t * q17 n p q z := by
  change q13 n p q (q21 a z t) = q18 (q26 a p q) t * q13 n p q z
  simp only [q13, q25]
  simp only [q21, mul_pow, map_mul, q29, q28]
  have heq : (p : ℝ) * 1 + (q : ℝ) * -a = q26 a p q := by unfold q26; ring
  rw [← heq, q27]
  ac_rfl

private theorem q31 (a : ℝ) (f : Schwartz) (z : Domain) (t : ℝ) :
    HasDerivAt (fun s => f (q21 a z s)) (q2 a f (q21 a z t)) t := by
  rw [q3]
  exact (f.hasFDerivAt _).comp_hasDerivAt t (q23 a z t)

private theorem q32 (a : ℝ) (n p q : ℕ) :
    q2 a (q17 n p q) = (((q26 a p q : ℝ) : ℂ) * I) • q17 n p q := by
  ext z
  have h := q31 a (q17 n p q) z 0
  have h' := (q20 (q26 a p q) 0).mul_const (q17 n p q z)
  simp only [q18, mul_zero, ofReal_zero, zero_mul, exp_zero, mul_one] at h'
  have heq : (fun t => q17 n p q (q21 a z t)) = fun t => q18 (q26 a p q) t * q17 n p q z :=
    funext (q30 a n p q z)
  rw [heq, q22] at h
  exact h.unique h'

private theorem q33 (a : ℝ) (n p q : ℕ) (x : Domain)
    (hx : 1 / 2 ≤ dist (q9 x) (q5 n)) : q2 a (q17 n p q) x = 0 := by
  rw [q32]
  change (_ : ℂ) * q13 n p q x = 0
  rw [q15 n p q x hx, mul_zero]

private def q34 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).product (Finset.range (n + 1))

private noncomputable def q35 (n p q : ℕ) : ℝ :=
  1 + ∑ ij ∈ q34 n, SchwartzMap.seminorm ℂ ij.1 ij.2 (q17 n p q)

private theorem q36 {n p q k j : ℕ} (hk : k ≤ n) (hj : j ≤ n) :
    SchwartzMap.seminorm ℂ k j (q17 n p q) ≤ q35 n p q := by
  have hm : (k, j) ∈ q34 n := by simp [q34, hk, hj]
  have hs := Finset.single_le_sum (f := fun ij : ℕ × ℕ => SchwartzMap.seminorm ℂ ij.1 ij.2 (q17 n p q))
    (fun _ _ => apply_nonneg _ _) hm
  unfold q35
  linarith

private noncomputable def q37 (n : ℕ) : ℝ := (q4 n)⁻¹

private theorem q38 (n : ℕ) : 0 < q37 n := inv_pos.mpr (q6 n)

private noncomputable def q39 (n p q : ℕ) : Set ℝ :=
  {a | q26 a p q ≠ 0 ∧ |q26 a p q| * q35 n p q < q37 n}

private theorem q40 (p q : ℕ) : Continuous fun a => q26 a p q := by
  unfold q26
  fun_prop

private theorem q41 (n p q : ℕ) : IsOpen (q39 n p q) := by
  have hf := q40 p q
  exact (isOpen_ne_fun hf continuous_const).inter (isOpen_lt (hf.abs.mul continuous_const) continuous_const)

private noncomputable def q42 (n : ℕ) : Set ℝ := Iio 0 ∪ ⋃ p : ℕ, ⋃ q : ℕ, q39 n p q

private theorem q43 (n : ℕ) : IsOpen (q42 n) :=
  isOpen_Iio.union (isOpen_iUnion fun p => isOpen_iUnion fun q => q41 n p q)

private theorem q44 (n p q : ℕ) (hq : q ≠ 0) {r : ℝ}
    (hr : q26 r p q = 0) : r ∈ closure (q39 n p q) := by
  have hb : |q26 r p q| * q35 n p q < q37 n := by simpa [hr] using q38 n
  have hn : ∀ᶠ a in 𝓝 r, |q26 a p q| * q35 n p q < q37 n :=
    ((q40 p q).abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const hb
  have he : ∀ᶠ a in 𝓝[≠] r, a ∈ q39 n p q := by
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha har
    refine ⟨fun hf => har ?_, ha⟩
    apply mem_singleton_iff.mpr
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    apply mul_right_cancel₀ hq'
    dsimp [q26] at hr hf
    linarith
  exact mem_closure_iff_frequently.mpr ((frequently_nhdsWithin_iff.mp he.frequently).mono fun _ h => h.1)

private theorem q45 (n : ℕ) : Dense (q42 n) := by
  suffices hd : Dense (closure (q42 n)) from fun x => by simpa only [closure_closure] using hd x
  apply (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).mono
  rintro _ ⟨r, rfl⟩
  by_cases hr : (r : ℝ) < 0
  · exact subset_closure (Or.inl hr)
  · have hr₀ : 0 ≤ r := by exact_mod_cast le_of_not_gt hr
    have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr₀
    have hnumcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt r.den_pos)
    have hfreq : q26 (r : ℝ) r.num.toNat r.den = 0 := by
      rw [q26, hnumcast, Rat.cast_def, div_mul_cancel₀ _ hden, sub_self]
    refine closure_mono ?_ (q44 n _ _ (Nat.ne_of_gt r.den_pos) hfreq)
    intro a ha
    exact Or.inr (mem_iUnion.2 ⟨r.num.toNat, mem_iUnion.2 ⟨r.den, ha⟩⟩)

private theorem q46 : ∃ a : ℝ, 0 < a ∧ Irrational a ∧ ∀ n, ∃ p q, a ∈ q39 n p q := by
  let G : Option ℕ → Set ℝ := fun
    | none => {a | Irrational a}
    | some n => q42 n
  have hGδ : ∀ i, IsGδ (G i) := by
    rintro (_ | n)
    · exact IsGδ.setOfPred_irrational
    · exact (q43 n).isGδ
  have hGdense : ∀ i, Dense (G i) := by
    rintro (_ | n)
    · exact dense_irrational
    · exact q45 n
  obtain ⟨a, ha, ha₀⟩ := (dense_iInter_of_Gδ hGδ hGdense).exists_mem_open (U := Ioi (0 : ℝ)) isOpen_Ioi
    ⟨1, mem_Ioi.mpr zero_lt_one⟩
  refine ⟨a, ha₀, mem_iInter.mp ha none, ?_⟩
  intro n
  have hn : a ∈ q42 n := mem_iInter.mp ha (some n)
  rcases hn with (hn | hn)
  · exact (not_lt_of_ge (mem_Ioi.mp ha₀).le (mem_Iio.mp hn)).elim
  · simpa only [mem_iUnion] using hn

private theorem q47 {a : ℝ} {n p q k j : ℕ} (h : a ∈ q39 n p q)
    (hk : k ≤ n) (hj : j ≤ n) :
    SchwartzMap.seminorm ℂ k j (q2 a (q17 n p q)) ≤ q37 n := by
  rw [q32, map_smul_eq_mul]
  simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (q36 hk hj) (abs_nonneg _)).trans h.2.le

private theorem q48 {i j : ℕ} (h : i ≠ j) : 4 ≤ dist (q5 i) (q5 j) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [q8 hlt])]
    linarith [q8 hlt]
  · rw [Real.dist_eq, abs_of_nonneg (by linarith [q8 hgt])]
    linarith [q8 hgt]

private theorem q49 (x : Domain) :
    ∃ i : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≠ i, 1 / 2 ≤ dist (q9 y) (q5 j) := by
  have ht : ∀ᶠ y in 𝓝 x, dist (q9 y) (q9 x) < 1 :=
    q10.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  have hindex : ∃ i : ℕ, ∀ j ≠ i, 2 ≤ dist (q9 x) (q5 j) := by
    by_cases h : ∃ i : ℕ, dist (q9 x) (q5 i) < 2
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji => ?_⟩
      by_contra! hj
      have hd := dist_triangle (q5 j) (q9 x) (q5 i)
      rw [dist_comm (q5 j) (q9 x)] at hd
      linarith [q48 hji]
    · exact ⟨0, fun j _ => le_of_not_gt (fun hj => h ⟨j, hj⟩)⟩
  obtain ⟨i, hi⟩ := hindex
  refine ⟨i, ht.mono fun y hy j hji => ?_⟩
  have hd := dist_triangle (q9 x) (q9 y) (q5 j)
  rw [dist_comm (q9 x) (q9 y)] at hd
  linarith [hi j hji]

private noncomputable def q50 (g : ℕ → Schwartz) (x : Domain) : ℂ := ∑' i, g i x

private noncomputable def q51 (g : ℕ → Schwartz) (N : ℕ) : Schwartz :=
  ∑ i ∈ Finset.range N, g i

private theorem q52 (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (q9 x) (q5 i) → g i x = 0) (x : Domain) :
    ∃ i, q50 g =ᶠ[𝓝 x] (g i : Domain → ℂ) ∧
      ∀ N, (q51 g N : Domain → ℂ) =ᶠ[𝓝 x]
        fun y => if i < N then g i y else 0 := by
  obtain ⟨i, hi⟩ := q49 x
  refine ⟨i, hi.mono fun y hy => tsum_eq_single i (fun j hji => hzero j y (hy j hji)), ?_⟩
  intro N
  refine hi.mono fun y hy => ?_
  change (∑ j ∈ Finset.range N, g j) y = _
  rw [sum_apply]
  change _ = if i < N then g i y else 0
  by_cases h : i < N
  · rw [if_pos h]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h) (fun j _ hji => hzero j y (hy j hji))
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j hj => hzero j y (hy j (fun e => h (e ▸ Finset.mem_range.mp hj))))

private theorem q53 (n : ℕ) : q37 n ≤ 1 := by
  unfold q37
  exact inv_le_one_of_one_le₀ (q7 n)

private noncomputable def q54 (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (q9 x) (q5 i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ q37 i) : Schwartz where
  toFun := q50 g
  smooth' := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨i, hi, _⟩ := q52 g hzero x
    exact (g i).smooth'.contDiffAt.congr_of_eventuallyEq hi
  decay' k j := by
    let B := 1 + ∑ i ∈ Finset.range (max k j), SchwartzMap.seminorm ℂ k j (g i)
    refine ⟨B, fun x => ?_⟩
    obtain ⟨i, hi, _⟩ := q52 g hzero x
    rw [(hi.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (SchwartzMap.le_seminorm ℂ k j (g i) x).trans ?_
    by_cases hm : i < max k j
    · have hb := Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℂ k j (g i))
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr hm)
      dsimp [B]
      linarith
    · have hle := le_of_not_gt hm
      have h₁ := hsmall i k j ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle)
      have h₂ := q53 i
      have hB : 1 ≤ B := by
        dsimp [B]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => apply_nonneg _ _))
      exact h₁.trans (h₂.trans hB)

private theorem q55 : Antitone q37 := by
  intro n m h
  unfold q37
  have hnm : q4 n ≤ q4 m := by
    unfold q4
    gcongr
  exact inv_anti₀ (q6 n) hnm

private theorem q56 (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (q9 x) (q5 i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ q37 i)
    {N k j : ℕ} (hk : k ≤ N) (hj : j ≤ N) :
    SchwartzMap.seminorm ℂ k j (q51 g N - q54 g hzero hsmall) ≤ q37 N := by
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (q38 N).le
  intro x
  obtain ⟨i, hi, hp⟩ := q52 g hzero x
  have he : ((q51 g N - q54 g hzero hsmall : Schwartz) : Domain → ℂ) =ᶠ[𝓝 x]
      fun y => (if i < N then g i y else 0) - g i y := by
    filter_upwards [hi, hp N] with y hy hy'
    change q51 g N y - q50 g y = _
    rw [hy, hy']
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases h : i < N
  · simpa only [if_pos h, sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      using (q38 N).le
  · simp only [if_neg h, zero_sub]
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (-(g i : Domain → ℂ)) x‖ ≤ q37 N
    rw [iteratedFDeriv_neg_apply, norm_neg]
    have hNi := le_of_not_gt h
    exact (SchwartzMap.le_seminorm ℂ k j (g i) x).trans
      ((hsmall i k j (hk.trans hNi) (hj.trans hNi)).trans (q55 hNi))

private theorem q57 (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (q9 x) (q5 i) → g i x = 0)
    (hsmall : ∀ i k j, k ≤ i → j ≤ i → SchwartzMap.seminorm ℂ k j (g i) ≤ q37 i) :
    Tendsto (q51 g) atTop (𝓝 (q54 g hzero hsmall)) := by
  apply ((schwartz_withSeminorms ℂ Domain ℂ).tendsto_nhds _ _).2
  rintro ⟨k, j⟩ ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (ε⁻¹)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop j, eventually_ge_atTop L] with N hk hj hLN
  change SchwartzMap.seminorm ℂ k j (q51 g N - q54 g hzero hsmall) < ε
  refine (q56 g hzero hsmall hk hj).trans_lt ?_
  have hNR : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
  unfold q37 q4
  exact (inv_lt_comm₀ (by positivity) hε).2 (by linarith)

private noncomputable def q58 (n : ℕ) : Domain := ((q4 n : ℂ), (q4 n : ℂ))

private theorem q59 (n : ℕ) : ‖(q4 n : ℂ)‖ = q4 n := by
  simp [abs_of_pos (q6 n)]

private theorem q60 (n : ℕ) : ‖q58 n‖ = q4 n := by
  change max ‖(q4 n : ℂ)‖ ‖(q4 n : ℂ)‖ = q4 n
  rw [q59, max_self]

private theorem q61 (n : ℕ) : q9 (q58 n) = q5 n := by
  simp only [q9, q58, normSq_eq_norm_sq, q59, q5]
  ring

private theorem q62 (n p q : ℕ) : 1 ≤ ‖q17 n p q (q58 n)‖ := by
  have hb : q12 n (q5 n) = 1 := (q12 n).one_of_mem_closedBall
    (by simp [mem_closedBall, q12])
  change 1 ≤ ‖q13 n p q (q58 n)‖
  unfold q13
  rw [q61, hb, ofReal_one, one_mul]
  simp only [q58, conj_ofReal, norm_mul, norm_pow, q59]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (q7 n)) (one_le_pow₀ (q7 n))

private theorem q63 (g : ℕ → Schwartz)
    (hzero : ∀ i x, 1 / 2 ≤ dist (q9 x) (q5 i) → g i x = 0)
    {n : ℕ} {x : Domain} (hx : q9 x = q5 n) : q50 g x = g n x := by
  refine tsum_eq_single n (fun j hj => hzero j x ?_)
  rw [hx, dist_comm]
  linarith [q48 hj]

private theorem q64 {v : ℝ} (hv : v ≠ 0) : q18 v (Real.pi / v) = -1 := by
  unfold q18
  rw [mul_div_cancel₀ _ hv, exp_pi_mul_I]

private theorem q65 (a : ℝ) (p q : ℕ → ℕ) (hf : ∀ n, a ∈ q39 n (p n) (q n))
    (u : Schwartz) (hu : ∀ x, q2 a u x = q50 (fun n => q2 a (q17 n (p n) (q n))) x) :
    False := by
  let g : ℕ → Schwartz := fun n => q2 a (q17 n (p n) (q n))
  have hzero (n : ℕ) (x : Domain) (hx : 1 / 2 ≤ dist (q9 x) (q5 n)) : g n x = 0 :=
    q33 a n (p n) (q n) x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (SchwartzMap.seminorm ℂ 1 0 u)
  have hn' : SchwartzMap.seminorm ℂ 1 0 u < q4 n := by dsimp [q4]; linarith
  let w := q17 n (p n) (q n)
  let γ := q21 a (q58 n)
  have hg (t : ℝ) : q2 a u (γ t) = q2 a w (γ t) := by
    exact (hu (γ t)).trans (q63 g hzero ((q25 a (q58 n) t).trans (q61 n)))
  have hd (t : ℝ) : HasDerivAt (fun s => u (γ s) - w (γ s)) 0 t := by
    change HasDerivAt ((fun s => u (γ s)) - fun s => w (γ s)) 0 t
    have h := (q31 a u (q58 n) t).sub (q31 a w (q58 n) t)
    change HasDerivAt _ (q2 a u (γ t) - q2 a w (γ t)) t at h
    rwa [hg t, sub_self] at h
  let T := Real.pi / q26 a (p n) (q n)
  have hconst : u (γ T) - w (γ T) = u (γ 0) - w (γ 0) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) T 0
  have hwT : w (γ T) = -w (q58 n) := by
    dsimp [w, γ, T]
    rw [q30, q64 (hf n).1, neg_one_mul]
  have hz₀ : γ 0 = q58 n := q22 a (q58 n)
  have hdifference : u (γ T) - u (γ 0) = -(w (q58 n) + w (q58 n)) := by
    rw [hwT, hz₀] at hconst
    rw [hz₀]
    linear_combination hconst
  have hnorm (t : ℝ) : ‖u (γ t)‖ < 1 := by
    have hb := SchwartzMap.norm_pow_mul_le_seminorm ℂ u 1 (γ t)
    have hr : ‖γ t‖ = q4 n := (q24 a (q58 n) t).trans (q60 n)
    rw [pow_one, hr] at hb
    by_contra! h
    have hbound := mul_le_mul_of_nonneg_left h (q6 n).le
    rw [mul_one] at hbound
    exact (not_le_of_gt hn') (hbound.trans hb)
  have hlarge : 2 ≤ ‖u (γ T) - u (γ 0)‖ := by
    have hbase : 1 ≤ ‖w (q58 n)‖ := q62 n (p n) (q n)
    rw [hdifference, norm_neg, ← two_mul, norm_mul]
    norm_num
    linarith
  linarith [norm_sub_le (u (γ T)) (u (γ 0)), hnorm T, hnorm 0]

private theorem q66 (a : ℝ) (p q : ℕ → ℕ) (hf : ∀ n, a ∈ q39 n (p n) (q n)) :
    ¬ IsClosed (range (q2 a)) := by
  let g : ℕ → Schwartz := fun n => q2 a (q17 n (p n) (q n))
  have hzero (n : ℕ) (x : Domain) (hx : 1 / 2 ≤ dist (q9 x) (q5 n)) : g n x = 0 :=
    q33 a n (p n) (q n) x hx
  have hsmall : ∀ n k j, k ≤ n → j ≤ n → SchwartzMap.seminorm ℂ k j (g n) ≤ q37 n :=
    fun n k j hk hj => q47 (hf n) hk hj
  have hm : ∀ N, q51 g N ∈ range (q2 a) := by
    intro N
    refine ⟨∑ n ∈ Finset.range N, q17 n (p n) (q n), ?_⟩
    rw [map_sum]
    rfl
  have hclosure : q54 g hzero hsmall ∈ closure (range (q2 a)) :=
    mem_closure_of_tendsto (q57 g hzero hsmall) (Eventually.of_forall hm)
  intro hclosed
  rw [hclosed.closure_eq] at hclosure
  obtain ⟨u, hu⟩ := hclosure
  exact q65 a p q hf u (fun x => DFunLike.congr_fun hu x)

end OMA.S_mo_222716

open OMA.S_mo_222716

theorem OMA.solution : type_of% @OMA.S_mo_222716.main := by
  obtain ⟨a, ha, hairr, hgood⟩ := q46
  choose p q hpq using hgood
  exact ⟨a, ha, hairr, q2 a, q3 a, q66 a p q hpq⟩
