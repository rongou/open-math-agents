import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1

/-! Effective integration of the logarithmic Mahler measure by finite rational moments. -/

section

open MeasureTheory Set intervalIntegral

private noncomputable def mahlerSine (q x : ℝ) := |Real.sin (2 * Real.pi * x)| ^ (-q)

private theorem mahlerSine_period (q : ℝ) : Function.Periodic (mahlerSine q) (1/2) := by
  intro x
  simp only [mahlerSine, show 2 * Real.pi * (x + 1/2) = 2 * Real.pi * x + Real.pi by ring,
    Real.sin_add_pi, abs_neg]

private theorem mahlerSine_even (q x : ℝ) : mahlerSine q (-x) = mahlerSine q x := by
  simp [mahlerSine]

private theorem mahlerSine_quarter {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1/2) :
    IntervalIntegrable (mahlerSine q) volume 0 (1/4) ∧
    (∫ x in (0 : ℝ)..1/4, mahlerSine q x) ≤ 1/2 := by
  let g := fun x : ℝ ↦ (4*x) ^ (-q)
  have hi : IntervalIntegrable (fun y : ℝ ↦ y ^ (-q)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hgi : IntervalIntegrable g volume 0 (1/4) := by
    simpa [g] using hi.comp_mul_left (c := 4)
  have hbound (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/4) : mahlerSine q x ≤ g x := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4*x) _ (by linarith)
    have hb := Real.mul_le_sin (x := 2 * Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
    have he : 2 / Real.pi * (2 * Real.pi * x) = 4*x := by field_simp; ring
    rw [he] at hb
    exact hb.trans (le_abs_self _)
  have hsi : IntervalIntegrable (mahlerSine q) volume 0 (1/4) := by
    apply hgi.mono_fun'
    · unfold mahlerSine; apply Measurable.aestronglyMeasurable; fun_prop
    · rw [Set.uIoc_of_le (by norm_num)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ mahlerSine q x from Real.rpow_nonneg (abs_nonneg _) _)]
      exact hbound x hx.1 hx.2
  refine ⟨hsi, (integral_mono_on_of_le_Ioo (by norm_num) hsi hgi
    (fun x hx ↦ hbound x hx.1 hx.2.le)).trans ?_⟩
  change (∫ x in (0:ℝ)..1/4, (4*x)^(-q)) ≤ 1/2
  rw [integral_comp_mul_left (fun y : ℝ ↦ y ^ (-q)) (by norm_num : (4:ℝ) ≠ 0)]
  norm_num only [mul_zero, show (4:ℝ)*(1/4)=1 by norm_num, smul_eq_mul]
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : -q + 1 ≠ 0),
      Real.one_rpow, sub_zero]
  rw [mul_one_div]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

private theorem mahlerSine_full {q : ℝ} (hq : 0 < q) (hhalf : q ≤ 1/2) (a : ℝ) :
    IntervalIntegrable (mahlerSine q) volume a (a+1) ∧
    (∫ x in a..a+1, mahlerSine q x) ≤ 2 := by
  have hp := mahlerSine_period q
  obtain ⟨hi,hb⟩ := mahlerSine_quarter hq hhalf
  have hneg : IntervalIntegrable (mahlerSine q) volume (-(1/4)) 0 := by
    simpa [mahlerSine_even] using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hi).symm
  have hiAll := hp.intervalIntegrable (by norm_num : (1/2:ℝ) ≠ 0) (t := -(1/4))
    (by norm_num; exact hneg.trans hi)
  have hval : (∫ x in (-(1/4):ℝ)..0, mahlerSine q x) = ∫ x in (0:ℝ)..1/4, mahlerSine q x := by
    simpa [mahlerSine_even] using (integral_comp_neg (mahlerSine q) (a := (0:ℝ)) (b := 1/4)).symm
  have hshort (b : ℝ) : (∫ x in b..b+1/2, mahlerSine q x) ≤ 1 := by
    rw [hp.intervalIntegral_add_eq b (-(1/4))]
    norm_num only [show (-(1/4):ℝ)+1/2=1/4 by norm_num]
    rw [← integral_add_adjacent_intervals hneg hi, hval]
    linarith
  refine ⟨hiAll _ _, ?_⟩
  have hs := integral_add_adjacent_intervals (hiAll a (a+1/2)) (hiAll (a+1/2) (a+1))
  have hb' := hshort (a+1/2)
  rw [show a + 1/2 + 1/2 = a+1 by ring] at hb'
  linarith [hshort a]

private lemma mahler_root_aux (c : ℂ) :
    ∃ a : ℝ, (∀ x : ℝ, |Real.sin (2 * Real.pi * (x+a))| ≤
      ‖Complex.exp (2 * Real.pi * x * Complex.I) - c‖) ∧
      (∀ᵐ x : ℝ, Real.sin (2 * Real.pi * (x+a)) ≠ 0) := by
  let a := -c.arg / (2*Real.pi)
  have ha (x : ℝ) : 2 * Real.pi * (x+a) + c.arg = 2 * Real.pi * x := by
    dsimp [a]; field_simp; ring
  have hrotate (x : ℝ) :
      |Real.sin (2 * Real.pi * (x+a))| ≤ ‖Complex.exp (2 * Real.pi * x * Complex.I) - c‖ := by
    let y := 2 * Real.pi * (x+a)
    have he : (Complex.exp ((y : ℂ) * Complex.I) - (‖c‖ : ℂ)) *
        Complex.exp ((c.arg : ℂ) * Complex.I) = Complex.exp (2 * Real.pi * x * Complex.I) - c := by
      rw [sub_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        Complex.norm_mul_exp_arg_mul_I, ha, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.exp_ofReal_mul_I_im] using
      Complex.abs_im_le_norm (Complex.exp ((y : ℂ)*Complex.I) - (‖c‖ : ℂ))
  have hs : ∀ᵐ x : ℝ, Real.sin (2 * Real.pi * (x+a)) ≠ 0 := by
    have hcount : ∀ᵐ x : ℝ, ∀ n : ℤ, x ≠ (n : ℝ)/2 - a :=
      ae_all_iff.mpr fun n ↦ volume.ae_ne _
    filter_upwards [hcount] with x hx
    intro he
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp he
    apply hx n
    have hpi := Real.pi_pos.ne'
    have hmul : Real.pi * ((n : ℝ) - 2*(x+a)) = 0 := by linarith only [hn]
    rcases mul_eq_zero.mp hmul with h | h
    · contradiction
    · linarith
  exact ⟨a,hrotate,hs⟩

theorem mahler_root_ae (c : ℂ) :
    ∀ᵐ x : ℝ, Complex.exp (2 * Real.pi * x * Complex.I) - c ≠ 0 := by
  obtain ⟨a,hr,hs⟩ := mahler_root_aux c
  filter_upwards [hs] with x hx
  exact norm_pos_iff.mp ((abs_pos.mpr hx).trans_le (hr x))

theorem mahler_root_moment (c : ℂ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) :
    IntegrableOn (fun x : ℝ ↦ ‖Complex.exp (2 * Real.pi * x * Complex.I) - c‖ ^ (-q))
      (Set.Icc 0 1) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, ‖Complex.exp (2 * Real.pi * x * Complex.I) - c‖ ^ (-q)) ≤ 2 := by
  obtain ⟨a,hrotate,hs⟩ := mahler_root_aux c
  let f := fun x : ℝ ↦ ‖Complex.exp (2 * Real.pi * x * Complex.I) - c‖ ^ (-q)
  have hle : ∀ᵐ x : ℝ, f x ≤ mahlerSine q (x+a) := by
    filter_upwards [hs] with x hx
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx) (hrotate x) (by linarith)
  obtain ⟨hi, hb⟩ := mahlerSine_full hq hq' a
  have hgi : IntervalIntegrable (fun x ↦ mahlerSine q (x+a)) volume 0 1 := by
    apply (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr
    simpa [add_comm] using hi
  have hfi : IntervalIntegrable f volume 0 1 := by
    apply hgi.mono_fun'
    · dsimp [f]; apply Measurable.aestronglyMeasurable; fun_prop
    · filter_upwards [ae_restrict_of_ae hle] with x hx
      simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hfi, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one]
  apply (integral_mono_ae zero_le_one hfi hgi hle).trans
  rw [integral_comp_add_right]
  simpa [add_comm] using hb
end
section

open MeasureTheory MvPolynomial
open scoped ENNReal

private abbrev mahlerInterval := Set.Icc (0 : ℝ) 1
private noncomputable abbrev mahlerLine := volume.restrict mahlerInterval
private noncomputable abbrev mahlerCube (d : ℕ) := volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)
private noncomputable abbrev mahlerPhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)
private noncomputable abbrev mahlerEV {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (x : Fin n → ℝ) :=
  eval (torusPoint x) (map (Int.castRingHom ℂ) P)

private lemma mahler_cube_pi (d : ℕ) : mahlerCube d = Measure.pi fun _ : Fin d => mahlerLine := by
  rw [mahlerCube, ← Set.pi_univ_Icc]
  exact Measure.restrict_pi_pi (fun _ => volume) (fun _ => mahlerInterval)

private lemma mahler_ev_cont {d : ℕ} (P : MvPolynomial (Fin d) ℤ) : Continuous (mahlerEV P) := by
  exact (map (Int.castRingHom ℂ) P).continuous_eval.comp (continuous_pi fun i => by
    unfold torusPoint; fun_prop)

private noncomputable def mahlerSlice {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (y : Fin d → ℝ) := (finSuccEquiv ℤ d P).map ((eval (torusPoint y)).comp (map (Int.castRingHom ℂ)))

private lemma mahler_slice_eval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ)
    (y : Fin d → ℝ) (t : ℝ) :
    (mahlerSlice P y).eval (mahlerPhase t) = mahlerEV P (Fin.cons t y) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [mahlerSlice]
    exact (map_intCast (eval₂Hom (Int.castRingHom ℂ) (torusPoint (Fin.cons t y))) c).symm
  | add p q hp hq =>
    simpa [mahlerSlice, map_add, Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | mul_X p i hp =>
    cases i using Fin.cases with
    | zero => simpa [mahlerSlice, finSuccEquiv_X_zero, torusPoint] using
                congrArg (· * mahlerPhase t) hp
    | succ j => simpa [mahlerSlice, finSuccEquiv_X_succ, torusPoint] using
                congrArg (· * mahlerPhase (y j)) hp

private lemma mahler_moment_from_uni {D : ℕ} (hD : 0 < D) (uni :
    ∀ f : Polynomial ℂ, f ≠ 0 → f.natDegree ≤ D →
      (∀ᵐ t ∂mahlerLine, f.eval (mahlerPhase t) ≠ 0) ∧
      Integrable (fun t ↦ ‖f.eval (mahlerPhase t)‖ ^ (-(1 / (2 * D : ℝ)))) mahlerLine ∧
      (∫ t, ‖f.eval (mahlerPhase t)‖ ^ (-(1 / (2 * D : ℝ))) ∂mahlerLine) ≤
        2 * ‖f.leadingCoeff‖ ^ (-(1 / (2 * D : ℝ)))):
    ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℤ), P ≠ 0 → P.totalDegree ≤ D →
      (∀ᵐ x ∂mahlerCube d, mahlerEV P x ≠ 0) ∧
      Integrable (fun x ↦ ‖mahlerEV P x‖ ^ (-(1 / (2 * D : ℝ)))) (mahlerCube d) ∧
      (∫ x, ‖mahlerEV P x‖ ^ (-(1 / (2 * D : ℝ))) ∂mahlerCube d) ≤ 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro P hP _
    obtain ⟨c, rfl⟩ := (isEmptyAlgEquiv ℤ (Fin 0)).symm.surjective P
    simp only [isEmptyAlgEquiv_symm_apply, ne_eq, C_eq_zero] at hP ⊢
    have hc : (1 : ℝ) ≤ ‖(c : ℂ)‖ := by
      simpa [Complex.norm_intCast, Int.cast_abs] using (show (1 : ℝ) ≤ |(c : ℝ)| by
        exact_mod_cast Int.one_le_abs hP)
    have hmc : Integrable (fun _ : Fin 0 → ℝ ↦ ‖(c : ℂ)‖ ^ (-(1 / (2 * D : ℝ)))) (mahlerCube 0) :=
      integrable_const _
    refine ⟨by simp [mahlerEV, hP], by simpa [mahlerEV] using hmc, ?_⟩
    simpa [mahlerEV, Measure.real, Real.volume_Icc_pi] using
      (Real.rpow_le_one_of_one_le_of_nonpos hc (neg_nonpos.mpr (by positivity) : -(1 / (2 * D : ℝ)) ≤ 0))
  | succ d ih =>
    intro P hP hPD
    let a : ℝ := -(1 / (2 * D : ℝ))
    let p := finSuccEquiv ℤ d P
    let L := p.leadingCoeff
    have hp : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℤ d).injective).2 hP
    have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hdeg := totalDegree_coeff_finSuccEquiv_add_le P p.natDegree hL
    obtain ⟨haeL, hintL, hboundL⟩ := ih L hL (by change L.totalDegree + p.natDegree ≤ _ at hdeg; omega)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
    have hme : MeasurePreserving e (mahlerCube (d+1)) (mahlerLine.prod (mahlerCube d)) := by
      simp_rw [mahler_cube_pi]
      exact measurePreserving_piFinSuccAbove (fun _ => mahlerLine) 0
    let G (z : ℝ × (Fin d → ℝ)) := mahlerEV P (e.symm z)
    let F (z : ℝ × (Fin d → ℝ)) := ‖G z‖ ^ a
    have hG : Measurable G := (mahler_ev_cont P).measurable.comp e.symm.measurable
    have hF : Measurable F := hG.norm.pow_const a
    have he (s : ℝ) (y : Fin d → ℝ) : G (s,y) = (mahlerSlice P y).eval (mahlerPhase s) := by
      rw [mahler_slice_eval]
      change mahlerEV P (Fin.insertNth 0 s y) = _
      rw [Fin.insertNth_zero']
    have hes : ∀ᵐ y ∂mahlerCube d, (∀ᵐ t ∂mahlerLine, G (t,y) ≠ 0) ∧
        Integrable (fun t ↦ F (t,y)) mahlerLine ∧
        (∫ t, F (t,y) ∂mahlerLine) ≤ 2 * ‖mahlerEV L y‖ ^ a := by
      filter_upwards [haeL] with y hy
      let φ := (eval (torusPoint y)).comp (map (Int.castRingHom ℂ))
      have hφ : φ p.leadingCoeff ≠ 0 := hy
      have hg : (mahlerSlice P y).leadingCoeff = mahlerEV L y :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hφ
      have hg' : mahlerSlice P y ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hg ▸ hy)
      have hgd : (mahlerSlice P y).natDegree ≤ D :=
        (Polynomial.natDegree_map_le (p := p) (f := φ)).trans (by change L.totalDegree + p.natDegree ≤ _ at hdeg; omega)
      simpa only [F, he, ← hg, a] using uni (mahlerSlice P y) hg' hgd
    have hset : MeasurableSet {z | G z ≠ 0} := hG (measurableSet_singleton 0).compl
    have haeG : ∀ᵐ z ∂mahlerLine.prod (mahlerCube d), G z ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 (hes.mono fun _ h => h.1))
    have Fpos (z) : 0 ≤ F z := Real.rpow_nonneg (norm_nonneg _) _
    have hnorm (z) : ‖F z‖ = F z := Real.norm_of_nonneg (Fpos _)
    have hJ : Integrable (fun y => ∫ t, F (t,y) ∂mahlerLine) (mahlerCube d) := by
      apply (hintL.const_mul 2).mono' hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      filter_upwards [hes] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun t => Fpos (t,y))]
      exact hy.2.2
    have hIF : Integrable F (mahlerLine.prod (mahlerCube d)) := by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).2
      exact ⟨hes.mono fun _ hy => hy.2.1, by simpa only [hnorm] using hJ⟩
    have hA : ∀ᵐ x ∂mahlerCube (d+1), G (e x) ≠ 0 := hme.quasiMeasurePreserving.tendsto_ae haeG
    have hI := hme.integrable_comp_of_integrable hIF
    refine ⟨by simpa [G] using hA, by simpa [F, G, Function.comp_def, a] using hI, ?_⟩
    calc
      _ = ∫ z, F z ∂mahlerLine.prod (mahlerCube d) := by
        simpa [F, G, a] using hme.integral_comp' F
      _ = ∫ y, ∫ t, F (t,y) ∂mahlerLine ∂mahlerCube d := integral_prod_symm F hIF
      _ ≤ ∫ y, 2 * ‖mahlerEV L y‖ ^ a ∂mahlerCube d :=
        integral_mono_ae hJ (hintL.const_mul 2) (hes.mono fun _ h => h.2.2)
      _ ≤ 2 ^ (d + 1) := by rw [integral_const_mul, pow_succ']; linarith
private lemma mahler_uni_moment
    (hroot0 : ∀ c : ℂ, ∀ᵐ x : ℝ, mahlerPhase x - c ≠ 0)
    (hroot : ∀ (c : ℂ) {q : ℝ}, 0 < q → q ≤ 1/2 →
      Integrable (fun x ↦ ‖mahlerPhase x - c‖ ^ (-q)) mahlerLine ∧
      (∫ x, ‖mahlerPhase x - c‖ ^ (-q) ∂mahlerLine) ≤ 2)
    {D : ℕ} (hD : 0 < D) (f : Polynomial ℂ) (hf : f ≠ 0) (hfD : f.natDegree ≤ D) :
      (∀ᵐ t ∂mahlerLine, f.eval (mahlerPhase t) ≠ 0) ∧
      Integrable (fun t ↦ ‖f.eval (mahlerPhase t)‖ ^ (-(1 / (2 * D : ℝ)))) mahlerLine ∧
      (∫ t, ‖f.eval (mahlerPhase t)‖ ^ (-(1 / (2 * D : ℝ))) ∂mahlerLine) ≤
        2 * ‖f.leadingCoeff‖ ^ (-(1 / (2 * D : ℝ))) := by
  classical
  let a : ℝ := 1 / (2 * D : ℝ)
  let C := ‖f.leadingCoeff‖ ^ (-a)
  let F (t : ℝ) := ‖f.eval (mahlerPhase t)‖ ^ (-a)
  let s := f.roots.toFinset
  have hs (t : ℝ) : f.eval (mahlerPhase t) = f.leadingCoeff *
      ∏ c ∈ s, (mahlerPhase t - c) ^ f.roots.count c := by
    rw [(IsAlgClosed.splits f).eval_eq_prod_roots, Finset.prod_multiset_map_count]
  have haez : ∀ᵐ t ∂mahlerLine, ∀ c ∈ s, mahlerPhase t - c ≠ 0 :=
    (Filter.eventually_all_finset s).2 (fun c _ => ae_restrict_of_ae (hroot0 c))
  refine ⟨?_, ?_⟩
  · filter_upwards [haez] with t ht
    rw [hs]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (Finset.prod_ne_zero_iff.mpr (fun c hc => pow_ne_zero _ (ht c hc)))
  by_cases hn : f.natDegree = 0
  · have hconst := Polynomial.eq_C_of_natDegree_eq_zero hn
    rw [hconst]
    simp only [Polynomial.eval_C, Polynomial.leadingCoeff_C]
    refine ⟨integrable_const _, ?_⟩
    simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_smul]
    nlinarith [Real.rpow_nonneg (norm_nonneg (f.coeff 0)) (-(1/(2*D : ℝ)))]
  let N := (f.natDegree : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.pos_of_ne_zero hn
  let w (c : ℂ) := (f.roots.count c : ℝ) / N
  let Z (c : ℂ) (t : ℝ) := ‖mahlerPhase t - c‖ ^ (-(N*a))
  have hw c : 0 ≤ w c := div_nonneg (Nat.cast_nonneg _) hN.le
  have hws : ∑ c ∈ s, w c = 1 := by
    simp only [w, ← Finset.sum_div, ← Nat.cast_sum, s, Multiset.toFinset_sum_count_eq,
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots, N]
    exact div_self hN.ne'
  have hNa : 0 < N*a := mul_pos hN (by dsimp [a]; positivity)
  have hNa' : N*a ≤ 1/2 := by
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    have hND : N ≤ D := by dsimp [N]; exact_mod_cast hfD
    dsimp [a]
    field_simp
    linarith
  have hZI c : Integrable (Z c) mahlerLine := (hroot c hNa hNa').1
  have hZb c : (∫ t, Z c t ∂mahlerLine) ≤ 2 := (hroot c hNa hNa').2
  have hC : 0 ≤ C := Real.rpow_nonneg (norm_nonneg _) _
  have hI : Integrable (fun t => C * ∑ c ∈ s, w c * Z c t) mahlerLine :=
    (integrable_finsetSum s fun c _ => (hZI c).const_mul _).const_mul _
  have hle (t : ℝ) : F t ≤ C * ∑ c ∈ s, w c * Z c t := by
    have hz c : 0 ≤ Z c t := Real.rpow_nonneg (norm_nonneg _) _
    have hgm := Real.geom_mean_le_arith_mean_weighted s w (fun c => Z c t)
      (fun c _ => hw c) hws (fun c _ => hz c)
    apply le_trans _ (mul_le_mul_of_nonneg_left hgm hC)
    apply le_of_eq
    dsimp only [F]
    rw [hs, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_prod]
    congr 1
    simp_rw [norm_pow]
    rw [← Real.finsetProd_rpow _ _ (fun c _ => pow_nonneg (norm_nonneg _) _)]
    apply Finset.prod_congr rfl
    intro c _
    dsimp only [Z, w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp
  have hIF : Integrable F mahlerLine := by
    apply hI.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · dsimp only [F, mahlerPhase]
      apply Measurable.aestronglyMeasurable; fun_prop
    · simpa [F, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hle t
  refine ⟨hIF, (integral_mono hIF hI hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum s (fun c _ => (hZI c).const_mul _)]
  simp only [integral_const_mul]
  calc
    _ ≤ C * ∑ c ∈ s, w c * 2 := by
      gcongr with c
      exact hZb _
    _ = 2 * C := by rw [← Finset.sum_mul, hws]; ring

theorem mahler_moment {d D : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P ≠ 0)
    (hD : 0 < D) (hPD : P.totalDegree ≤ D) :
    (∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin d → ℝ) 1),
      eval (torusPoint x) (map (Int.castRingHom ℂ) P) ≠ 0) ∧
    IntegrableOn (fun x ↦ ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖ ^ (-(1 / (2 * D : ℝ))))
      (Set.Icc (0 : Fin d → ℝ) 1) ∧
    (∫ x in Set.Icc (0 : Fin d → ℝ) 1,
      ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖ ^ (-(1 / (2 * D : ℝ)))) ≤ 2 ^ d :=
  mahler_moment_from_uni hD (mahler_uni_moment mahler_root_ae mahler_root_moment hD) P hP hPD
end

/-! Parseval on the unit torus and the finite binomial approximation. The character
expansion and cube parametrization follow the desk proof of Lawton’s limit theorem. -/

noncomputable section
namespace MahlerFourier

open MvPolynomial MeasureTheory UnitAddTorus Set
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def evaluate {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  eval (fun i => fourier 1 (z i)) P

def freq {n : ℕ} (m : Fin n →₀ ℕ) : Fin n → ℤ := fun i => (m i : ℤ)

theorem freq_injective (n : ℕ) : Function.Injective (freq (n := n)) := by
  intro a b h
  ext i
  have hv : (a i : ℤ) = (b i : ℤ) := congrFun h i
  exact_mod_cast hv

private theorem fourier_pow (k : ℕ) (z : UnitAddCircle) :
    fourier (k : ℤ) z = (fourier 1 z)^k := by
  induction k with
  | zero => simp only [Nat.cast_zero, fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem eval_characters {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : UnitAddTorus (Fin n)) :
    evaluate P z = ∑ m ∈ P.support, P.coeff m * mFourier (freq m) z := by
  unfold evaluate
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mFourier, ContinuousMap.coe_mk, freq, fourier_pow]

theorem eval_coe {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (θ : Fin n → ℝ) :
    evaluate P (fun i => (θ i : UnitAddCircle)) = eval (torusPoint θ) P := by
  unfold evaluate
  congr 2
  ext i
  rw [fourier_coe_apply]
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, torusPoint]
  congr 1
  ring

theorem integral_cube {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ) :
    (∫ θ in Icc (0 : Fin n → ℝ) 1, f (fun j => (θ j : UnitAddCircle))) =
      ∫ z : UnitAddTorus (Fin n), f z := by
  have h := UnitAddTorus.integral_preimage f (0 : Fin n → ℝ)
  simp only [Pi.zero_apply, zero_add] at h
  rw [volume_pi, ← setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc, ← volume_pi]
  have hSet : univ.pi (fun i : Fin n => Ioc ((0 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i)) =
      {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp only [mem_univ_pi, Pi.zero_apply, Pi.one_apply, Set.mem_ofPred_eq]
  simpa only [hSet] using h.symm

theorem continuous_eval_torus {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun x : Fin d → ℝ => eval (torusPoint x) P) := by
  exact (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => by unfold torusPoint; fun_prop)

theorem parseval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    (∫ x in Icc (0 : Fin d → ℝ) 1, ‖eval (torusPoint x) P‖ ^ 2) =
      ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 := by
  classical
  let F : C(UnitAddTorus (Fin d), ℂ) := ∑ m ∈ P.support, P.coeff m • mFourier (freq m)
  have hF (z) : F z = evaluate P z := by
    rw [eval_characters]
    simp [F, ContinuousMap.sum_apply]
  have h := ((orthonormal_mFourier (d := Fin d)).comp freq (freq_injective d)).inner_sum
    (fun m => P.coeff m) (fun m => P.coeff m) P.support
  change inner ℂ
    (∑ m ∈ P.support, P.coeff m • ContinuousMap.toLp 2 volume ℂ (mFourier (freq m)))
    (∑ m ∈ P.support, P.coeff m • ContinuousMap.toLp 2 volume ℂ (mFourier (freq m))) = _ at h
  have hLp : ContinuousMap.toLp 2 volume ℂ F =
      ∑ m ∈ P.support, P.coeff m • ContinuousMap.toLp 2 volume ℂ (mFourier (freq m)) := by
    simp [F]
  rw [← hLp, ContinuousMap.inner_toLp] at h
  simp_rw [Complex.mul_conj', Complex.conj_mul', ← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  rw [← Complex.ofReal_sum] at h
  simp_rw [← eval_coe, ← hF]
  rw [integral_cube (fun z => ‖F z‖ ^ 2)]
  exact_mod_cast h

theorem norm_le {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (x : Fin d → ℝ) :
    ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖ ≤
      (∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) := by
  classical
  rw [← eval_coe, eval_characters, support_map_of_injective P (Int.cast_injective (α := ℂ))]
  refine (norm_sum_le _ _).trans ?_
  push_cast
  apply Finset.sum_le_sum
  intro a ha
  have hn (z : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ‖mFourier k z‖ = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
      Finset.prod_const_one]
  simp [coeff_map, hn, Complex.norm_intCast, ← Int.cast_abs]

theorem approx_integral {d : ℕ} (P : MvPolynomial (Fin d) ℤ) (B K : ℕ) :
    ((∑ j ∈ Finset.range K, (1 / (j + 1 : ℚ)) *
      ∑ h ∈ Finset.range (j + 2),
        ((j + 1).choose h : ℚ) * (-1 : ℚ) ^ h / (B : ℚ) ^ (2 * h) *
          ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) =
      ∫ x in Icc (0 : Fin d → ℝ) 1,
        ∑ j ∈ Finset.range K, (1 / (j + 1 : ℝ)) *
          (1 - ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖ ^ 2 / (B : ℝ)^2)^(j+1) := by
  classical
  let F (x : Fin d → ℝ) := ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖
  have hc : Continuous F := (continuous_eval_torus _).norm
  have hm (h : ℕ) : (∫ x in Icc (0 : Fin d → ℝ) 1, F x ^ (2*h)) =
      ∑ a ∈ (P ^ h).support, (((P ^ h).coeff a : ℤ) : ℝ) ^ 2 := by
    have hh := parseval (map (Int.castRingHom ℂ) (P ^ h))
    rw [support_map_of_injective _ (Int.cast_injective (α := ℂ))] at hh
    simp only [coeff_map, Int.coe_castRingHom, Complex.norm_intCast, sq_abs] at hh
    simpa only [map_pow, norm_pow, ← pow_mul, Nat.mul_comm h 2, coeff_map,
      Int.coe_castRingHom, Complex.norm_intCast, sq_abs, F] using hh
  let c (j h : ℕ) : ℝ := ((j + 1).choose h : ℝ) * (-1 : ℝ)^h / (B : ℝ)^(2*h)
  have bin (x : Fin d → ℝ) (j : ℕ) : (1 - F x ^ 2 / (B : ℝ)^2)^(j+1) =
      ∑ h ∈ Finset.range (j+2), c j h * F x^(2*h) := by
    rw [show 1 - F x ^ 2 / (B : ℝ)^2 = (-1) * (F x ^ 2 / (B : ℝ)^2) + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro h _
    simp only [mul_pow, div_pow, ← pow_mul, one_pow, mul_one, c]
    ring
  push_cast
  change _ = ∫ x in Icc (0 : Fin d → ℝ) 1,
    ∑ j ∈ Finset.range K, (1 / (j+1 : ℝ)) * (1 - F x ^ 2 / (B : ℝ)^2)^(j+1)
  simp_rw [bin]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro h hh
      rw [integral_const_mul, hm]
    · intro h _
      exact ((continuous_const.mul (hc.pow _)).continuousOn.integrableOn_compact isCompact_Icc)
  · intro j _
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (continuous_const.mul (continuous_finsetSum _ (fun h _ => continuous_const.mul (hc.pow _)))).continuousOn

end MahlerFourier
end

open Finset Set

namespace MahlerTail

noncomputable def poly (K : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ range K, q ^ (j+1) / (j+1 : ℝ)

private theorem power_bound (K : ℕ) (hK : 0 < K) {q a : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (ha : 0 < a) (ha' : a ≤ 1) :
    q ^ K ≤ (K : ℝ) ^ (-a) * (1-q) ^ (-a) := by
  have h : 0 < (K : ℝ) * (1-q) := mul_pos (by exact_mod_cast hK) (sub_pos.mpr hq')
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (sub_nonneg.mpr hq'.le)]
  rcases le_total ((K : ℝ) * (1-q)) 1 with hk | hk
  · exact (pow_le_one₀ hq hq'.le).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h hk (by linarith))
  have hsum : (K : ℝ) * q ^ K ≤ ∑ i ∈ range K, q ^ i := by
    simpa using (sum_le_sum (s := range K) (f := fun _ => q ^ K)
      fun i hi => pow_le_pow_of_le_one hq hq'.le (mem_range.mp hi).le)
  have hgeom := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hq'.le)
  rw [geom_sum_mul_neg] at hgeom
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hk (show (-1 : ℝ) ≤ -a by linarith))
  rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ h]
  nlinarith [pow_nonneg hq K]

private theorem deriv_poly (K : ℕ) (x : ℝ) :
    HasDerivAt (poly K) (∑ j ∈ range K, x ^ j) x := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro j _
  convert! (hasDerivAt_pow (j+1) x).div_const ((j : ℝ)+1) using 1
  simp [Nat.cast_succ, mul_div_cancel_left₀ _ (Nat.cast_add_one_pos (α := ℝ) j).ne']

theorem error (K : ℕ) (hK : 0 < K) {u a : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ -Real.log u - poly K (1-u) ∧
    -Real.log u - poly K (1-u) ≤ (K : ℝ)^(-a) / a * u^(-a) := by
  let q := 1-u
  have hq : 0 ≤ q := sub_nonneg.mpr hu'
  have hq' : q < 1 := by dsimp [q]; linarith
  have huq : 1-q = u := by dsimp [q]; ring
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rwa [abs_of_nonneg hq])
  have hs' := sum_le_hasSum (range K) (fun j _ => by positivity) hs
  change poly K q ≤ -Real.log (1-q) at hs'
  rw [huq] at hs'
  refine ⟨by linarith, ?_⟩
  let c := (K : ℝ)^(-a)
  let F (y : ℝ) := c / a * (1-y)^(-a) + Real.log (1-y) + poly K y
  have der (y : ℝ) (hy : y < 1) : HasDerivAt F
      ((c * (1-y)^(-a) - y^K) / (1-y)) y := by
    have hn := (sub_pos.mpr hy).ne'
    have hw := (hasDerivAt_id y).const_sub 1
    have hw' := (hw.rpow_const (p := -a) (Or.inl hn)).const_mul (c/a)
    convert! (hw'.add (hw.log hn)).add (deriv_poly K y) using 1
    try dsimp
    rw [Real.rpow_sub_one hn]
    field_simp [hn, ha.ne']
    nlinarith [geom_sum_mul_neg y K]
  have cm : ContinuousOn F (Icc 0 q) := fun y hy =>
    (der y (hy.2.trans_lt hq')).continuousAt.continuousWithinAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 q) cm
    (fun y hy => (der y ((interior_subset hy).2.trans_lt hq')).hasDerivWithinAt)
    (fun y hy => div_nonneg
      (sub_nonneg.mpr (power_bound K hK (interior_subset hy).1
        ((interior_subset hy).2.trans_lt hq') ha ha'))
      (sub_nonneg.mpr ((interior_subset hy).2.trans hq'.le)))
  have hh := mono (left_mem_Icc.mpr hq) (right_mem_Icc.mpr hq) hq
  change F 0 ≤ F q at hh
  have hzero : poly K 0 = 0 := by simp [poly]
  simp only [F, sub_zero, Real.one_rpow, mul_one, Real.log_one, hzero, add_zero, huq] at hh
  have hc : 0 ≤ c/a := by dsimp [c]; positivity
  linarith

end MahlerTail

open MeasureTheory Set Finset
open scoped BigOperators

namespace MahlerTail

private theorem estimate {B D t : ℕ} (hB : 0 < B) (hD : 0 < D) (ht : 0 < t)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ B) :
    let K := t^(4*D)
    let S := poly K (1 - v^2 / (B : ℝ)^2)
    0 ≤ 2*(Real.log B - Real.log v) - S ∧
    2*(Real.log B - Real.log v) - S ≤
      (4 * D * B / t : ℝ) * v^(-(1 / (2*D : ℝ))) := by
  dsimp only
  let a : ℝ := 1/(4*D)
  let p : ℝ := 1/(2*D)
  have bpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have dpos : 0 < (D : ℝ) := by exact_mod_cast hD
  have tpos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one (by positivity)]; linarith
  have hq : v^2 / (B : ℝ)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    gcongr
  have h := error (t^(4*D)) (pow_pos ht _) (by positivity : 0 < v^2 / (B : ℝ)^2) hq ha ha1
  have heq : -Real.log (v^2/(B:ℝ)^2) = 2*(Real.log B-Real.log v) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [heq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hk : ((t^(4*D) : ℕ) : ℝ)^(-a) = (t : ℝ)⁻¹ := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul tpos.le]
    convert Real.rpow_neg_one (t : ℝ) using 2
    push_cast
    dsimp [a]
    field_simp
  have htwo : (2:ℝ)*(-a) = -p := by dsimp [a,p]; ring
  have hpow : (v^2/(B:ℝ)^2)^(-a) = v^(-p) * (B:ℝ)^p := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hv.le, ← Real.rpow_natCast_mul bpos.le]
    norm_num only [Nat.cast_ofNat]
    rw [htwo, Real.rpow_neg bpos.le, div_inv_eq_mul]
  have hbpow : (B : ℝ)^p ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ B by exact_mod_cast hB) hp1
  rw [hk, hpow]
  calc
    _ ≤ (t:ℝ)⁻¹ / a * (v ^ (-p) * B) := by gcongr
    _ = _ := by
      rw [div_eq_mul_inv _ a, show a⁻¹ = 4*(D:ℝ) by simp [a, one_div]]
      dsimp [p]
      ring

theorem integrated {d B D t : ℕ} (hB : 0 < B) (hD : 0 < D) (ht : 0 < t)
    (v : (Fin d → ℝ) → ℝ) (hv : Continuous v) (hb : ∀ x, v x ≤ B)
    (hn : ∀ᵐ x ∂volume.restrict (Icc (0 : Fin d → ℝ) 1), 0 < v x)
    (hi : IntegrableOn (fun x => (v x)^(-(1/(2*D : ℝ)))) (Icc (0 : Fin d → ℝ) 1))
    (hm : (∫ x in Icc (0 : Fin d → ℝ) 1, (v x)^(-(1/(2*D : ℝ)))) ≤ (2:ℝ)^d) :
    |(∫ x in Icc (0 : Fin d → ℝ) 1, poly (t^(4*D)) (1-(v x)^2/(B:ℝ)^2)) -
      2*(Real.log B - ∫ x in Icc (0 : Fin d → ℝ) 1, Real.log (v x))| ≤
      (4*D*2^d*B/t : ℝ) := by
  let s := Icc (0 : Fin d → ℝ) 1
  let μ := volume.restrict s
  have hvμ : μ univ = 1 := by simp [μ, s, Real.volume_Icc_pi]
  letI : IsProbabilityMeasure μ := ⟨hvμ⟩
  let S (x : Fin d → ℝ) := poly (t^(4*D)) (1 - (v x)^2/(B:ℝ)^2)
  let L (x : Fin d → ℝ) := 2*(Real.log B - Real.log (v x))
  let c : ℝ := 4*D*B/t
  let m (x : Fin d → ℝ) := (v x)^(-(1/(2*D : ℝ)))
  have hm' : Integrable m μ := hi
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hS : Continuous S := by dsimp [S, poly]; fun_prop
  have hSi : Integrable S μ := hS.continuousOn.integrableOn_compact isCompact_Icc
  have hR : ∀ᵐ x ∂μ, 0 ≤ L x-S x ∧ L x-S x ≤ c*m x :=
    hn.mono fun x hx => estimate hB hD ht hx (hb x)
  have hRi : Integrable (fun x => L x-S x) μ := (hm'.const_mul c).mono_nonneg
    (by dsimp [L]; exact ((hv.measurable.log.const_sub _).const_mul _ |>.sub hS.measurable).aestronglyMeasurable)
    (hR.mono fun _ h => h.1) (hR.mono fun _ h => h.2)
  have hLi : Integrable L μ := by
    apply (hRi.add hSi).congr
    exact Filter.Eventually.of_forall (fun x => sub_add_cancel (L x) (S x))
  have hlog : Integrable (fun x => Real.log (v x)) μ := by
    convert (integrable_const (μ := μ) (Real.log B)).sub (hLi.const_mul (1/2)) using 1
    ext x
    dsimp [L]
    ring
  have hLint : (∫ x, L x ∂μ) = 2*(Real.log B - ∫ x, Real.log (v x) ∂μ) := by
    simp [L, integral_const_mul, integral_sub (integrable_const _) hlog]
  have he := integral_mono_ae hRi (hm'.const_mul c) (hR.mono fun _ h => h.2)
  have he0 := integral_nonneg_of_ae (hR.mono fun _ h => h.1)
  rw [integral_sub hLi hSi, hLint] at he0 he
  rw [integral_const_mul] at he
  change |(∫ x, S x ∂μ) - 2*(Real.log B - ∫ x, Real.log (v x) ∂μ)| ≤ _
  rw [abs_of_nonpos (by linarith)]
  calc
    _ ≤ c * ∫ x, m x ∂μ := by linarith
    _ ≤ c * 2^d := mul_le_mul_of_nonneg_left hm hc
    _ = _ := by dsimp [c]; ring

end MahlerTail

open MeasureTheory MvPolynomial

theorem OMA.solution : OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R1.H1 := by
  intro d P B D t hP hPB hB hPD hD ht
  rw [MahlerFourier.approx_integral]
  let v (x : Fin d → ℝ) := ‖eval (torusPoint x) (map (Int.castRingHom ℂ) P)‖
  obtain ⟨hzero, hint, hmoment⟩ := mahler_moment P hP hD hPD
  have hv : Continuous v := (MahlerFourier.continuous_eval_torus _).norm
  have hb (x) : v x ≤ B := (MahlerFourier.norm_le P x).trans (by exact_mod_cast hPB)
  have hn := hzero.mono (fun _ h => norm_pos_iff.mpr h)
  have he := MahlerTail.integrated hB hD ht v hv hb hn hint hmoment
  simpa only [MahlerTail.poly, logMahlerMeasure, v, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_inv, mul_one, Rat.cast_natCast, Rat.cast_ofNat, one_div, div_eq_inv_mul] using he
