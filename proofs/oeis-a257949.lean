import OMAStatements.S_oeis_a257949

open scoped BigOperators Topology MatrixGroups
open Filter UpperHalfPlane

namespace OMA.S_oeis_a257949

noncomputable def summand (j : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℂ)^j / (j + 1 : ℂ)) * (4 * z^(3*(j+1)) / (1-z^(2*(j+1)))^3)

lemma oma_power_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {a b : ℕ} (h : a ≤ b) :
    r ^ b ≤ r ^ a := pow_le_pow_of_le_one hr hr' h

lemma oma_summand_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖summand j z‖ ≤ (4 / (1-r)^3) * r^j := by
  have hpow (e : ℕ) (he : 1 ≤ e) : ‖z‖^e ≤ r := by
    calc
      ‖z‖^e ≤ r^e := pow_le_pow_left₀ (norm_nonneg _) hz _
      _ ≤ r := by simpa using oma_power_le hr hr'.le he
  have hden : 1-r ≤ ‖1-z^(2*(j+1))‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z^(2*(j+1)))
    rw [norm_one, norm_pow] at h
    linarith [hpow (2*(j+1)) (by omega)]
  have hnum : ‖z‖^(3*(j+1)) ≤ r^j :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (oma_power_le hr hr'.le (by omega))
  have hlead : (1 : ℝ) / ((j : ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfrac : 4 * ‖z‖^(3*(j+1)) / ‖1-z^(2*(j+1))‖^3 ≤ (4/(1-r)^3)*r^j := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity [sub_pos.mpr hr'])
      (pow_le_pow_left₀ (by linarith) hden _)
  have hn : ‖((j:ℂ)+1)‖ = (j:ℝ)+1 := by rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  simp only [summand, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_ofNat, hn]
  simpa using mul_le_mul hlead hfrac (by positivity) zero_le_one

lemma oma_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ seriesQ z := by
  let r := (‖z‖+1)/2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; linarith
  have hz' : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hs : Summable (fun j : ℕ => (4 / (1-r)^3) * r^j) :=
    (summable_geometric_of_lt_one hr hr').mul_left _
  have ha (j : ℕ) : DifferentiableOn ℂ (summand j) (Metric.ball 0 r) := by
    intro w hw
    have hw' : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hne : 1 - w^(2*(j+1)) ≠ 0 := by
      intro he
      have hn := congrArg norm (sub_eq_zero.mp he).symm
      rw [norm_pow, norm_one] at hn
      have hh : ‖w‖^(2*(j+1)) ≤ ‖w‖ := by
        simpa using oma_power_le (norm_nonneg w) (hw'.le.trans hr'.le) (show 1 ≤ 2*(j+1) by omega)
      linarith
    have hne' : (1 - w^(2*(j+1)))^3 ≠ 0 := pow_ne_zero _ hne
    apply DifferentiableAt.differentiableWithinAt
    unfold summand
    fun_prop (disch := assumption)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hs ha Metric.isOpen_ball
    (fun j w hw => oma_summand_bound hr hr' j w (by
      rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le))
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).cexp

noncomputable def realBase (x : ℝ) (j : ℕ) : ℝ := 4*x^(3*(j+1))/(1-x^(2*(j+1)))^3

noncomputable def realTerm (x : ℝ) (j : ℕ) : ℝ := 1/((j:ℝ)+1) * realBase x j

lemma oma_base_denom {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (j : ℕ) :
    0 < 1-x^(2*(j+1)) := by
  have h : x^(2*(j+1)) ≤ x := by
    simpa using oma_power_le hx hx'.le (show 1 ≤ 2*(j+1) by omega)
  linarith

lemma oma_base_nn {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (j : ℕ) : 0 ≤ realBase x j :=
  div_nonneg (by positivity) (pow_nonneg (oma_base_denom hx hx' j).le _)

lemma oma_base_anti {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : Antitone (realBase x) := by
  intro i j hij
  unfold realBase
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (oma_power_le hx hx'.le (by omega)) (by norm_num))
    (pow_pos (oma_base_denom hx hx' i) _)
  exact pow_le_pow_left₀ (oma_base_denom hx hx' i).le (sub_le_sub_left (oma_power_le hx hx'.le (by omega)) _) _

lemma oma_term_anti {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : Antitone (realTerm x) := by
  intro i j hij
  unfold realTerm
  exact mul_le_mul (div_le_div₀ zero_le_one le_rfl (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
    (oma_base_anti hx hx' hij) (oma_base_nn hx hx' _) (by positivity)

lemma oma_cast_term (x : ℝ) (j : ℕ) : summand j (x : ℂ) = (((-1 : ℝ)^j * realTerm x j : ℝ) : ℂ) := by
  push_cast [realTerm, realBase, summand]
  ring

lemma oma_exp_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    realBase x 0 / 2 ≤ (exponentSeries (x : ℂ)).re := by
  have hn (j : ℕ) : 0 ≤ realTerm x j := by unfold realTerm; positivity [oma_base_nn hx hx' j]
  have hb (j : ℕ) : realTerm x j ≤ (4/(1-x)^3)*x^j := by
    have h := oma_summand_bound hx hx' j (x : ℂ) (by simp [Real.norm_of_nonneg hx])
    rwa [oma_cast_term, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Real.norm_of_nonneg (hn j)] at h
  have hs : Summable (realTerm x) := Summable.of_nonneg_of_le hn hb ((summable_geometric_of_lt_one hx hx').mul_left _)
  have hsig : Summable (fun j => (-1 : ℝ)^j * realTerm x j) := by
    apply Summable.of_norm_bounded hs
    intro j
    simp [norm_mul, norm_pow, Real.norm_of_nonneg (hn j)]
  have he : (∑' j, (-1 : ℝ)^j * realTerm x j) = (exponentSeries (x : ℂ)).re := by
    have h := hsig.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    have h' : HasSum (fun j => summand j (x : ℂ)) (↑(∑' j, (-1 : ℝ)^j * realTerm x j) : ℂ) := by
      simp only [oma_cast_term]
      exact h
    change _ = (∑' j, summand j (x : ℂ)).re
    simpa only [Complex.ofReal_re] using congrArg Complex.re h'.tsum_eq.symm
  have h := (oma_term_anti hx hx').alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 1
  norm_num [Finset.sum_range_succ] at h
  rw [← he]
  have h1 := oma_base_anti hx hx' (show 0 ≤ 1 by omega)
  norm_num [realTerm] at h ⊢
  change realBase x 1 ≤ realBase x 0 at h1
  linarith

noncomputable def imagAxis (y : ℝ) : ℍ :=
  ⟨(↑(max 1 y) : ℂ) * Complex.I, by simp⟩

lemma imagAxis_large {y : ℝ} (hy : 1 ≤ y) : (imagAxis y : ℂ) = (y : ℂ) * Complex.I := by
  simp [imagAxis, max_eq_right hy]

lemma axis_bound {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic] {k : ℤ}
    (f : ModularForm G k) (D : ℕ) (hk : k ≤ (D : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℝ in atTop,
      ‖f (ModularGroup.S • imagAxis y)‖ ≤ C * y ^ D := by
  have hb := ModularFormClass.bdd_at_infty_slash f ModularGroup.S
  obtain ⟨C, hC⟩ := hb.isBoundedUnder_le
  change ∀ᶠ z : ℍ in atImInfty, ‖SlashAction.map k ModularGroup.S (f : ℍ → ℂ) z‖ ≤ C at hC
  change ∀ᶠ z : ℍ in comap im atTop, _ at hC
  rw [eventually_comap] at hC
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with y hyp hy
  have him : (imagAxis y).im = y := by
    rw [← coe_im, imagAxis_large hy]
    simp
  have hz := hyp (imagAxis y) him
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, norm_mul, norm_zpow, imagAxis_large hy,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ y), Complex.norm_I,
    mul_one, zpow_neg] at hz
  have hynn : 0 < y := by linarith
  have hmain := (div_le_iff₀ (zpow_pos hynn k)).mp (by simpa only [div_eq_mul_inv] using hz)
  refine hmain.trans ?_
  exact mul_le_mul (le_max_right _ _) (by exact_mod_cast zpow_le_zpow_right₀ hy hk)
    (zpow_nonneg hynn.le k) (le_max_left _ _)

lemma axis_S_complex {y : ℝ} (hy : 1 ≤ y) :
    ((ModularGroup.S • imagAxis y : ℍ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) * Complex.I := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by linarith)
  rw [UpperHalfPlane.modular_S_smul, coe_mk, imagAxis_large hy, Complex.ofReal_inv]
  apply inv_eq_of_mul_eq_one_left
  calc
    (↑y : ℂ)⁻¹ * Complex.I * (-(↑y * Complex.I)) = -((↑y : ℂ)⁻¹ * ↑y * Complex.I ^ 2) := by ring
    _ = 1 := by simp [hy0, Complex.I_sq]

noncomputable def omaQ (y : ℝ) : ℝ := Real.exp (-(2*Real.pi)/y)

lemma oma_q_axis {y : ℝ} (hy : 1 ≤ y) :
    Complex.exp (2 * Real.pi * Complex.I * ((ModularGroup.S • imagAxis y : ℍ) : ℂ)) =
      (omaQ y : ℂ) := by
  rw [axis_S_complex hy, omaQ, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((↑y : ℂ)⁻¹ * Complex.I)) =
    2 * (Real.pi : ℂ) * (↑y : ℂ)⁻¹ * Complex.I ^ 2 by ring, Complex.I_sq]
  ring

lemma axis_sum_bound {G : Subgroup (GL (Fin 2) ℝ)} {r : ℕ}
    (k : Fin r → ℤ) (c : Fin r → ℂ) (f : (i : Fin r) → ModularForm G (k i))
    (z : ℝ → ℍ) (D : ℕ)
    (hb : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℝ in atTop, ‖f i (z y)‖ ≤ C * y ^ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℝ in atTop, ‖∑ i, c i * f i (z y)‖ ≤ C * y ^ D := by
  choose C hc he using hb
  have he' : ∀ᶠ y : ℝ in atTop, ∀ i, ‖f i (z y)‖ ≤ C i * y ^ D := eventually_all.mpr he
  refine ⟨∑ i, ‖c i‖ * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hc i)), ?_⟩
  filter_upwards [he'] with y hy
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)

lemma oma_q_pos (y : ℝ) : 0 < omaQ y := Real.exp_pos _

lemma oma_q_lt {y : ℝ} (hy : 0 < y) : omaQ y < 1 := by
  unfold omaQ
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy

lemma oma_q_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt omaQ (omaQ y * (2*Real.pi/y^2)) y := by
  have h := ((hasDerivAt_const y (-(2*Real.pi))).div (hasDerivAt_id y) hy.ne').exp
  change HasDerivAt omaQ (omaQ y * ((0*y - -(2*Real.pi)*1)/y^2)) y at h
  simpa using h

lemma oma_primitive_bound (D : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ y : ℝ in atTop, ‖fermionicQSeries (omaQ y : ℂ)‖ ≤ C*y^D) :
    ∃ B : ℝ, ∀ᶠ y : ℝ in atTop, ‖seriesQ (omaQ y : ℂ)‖ ≤ B*y^(D+1) := by
  let F := fun t : ℝ => seriesQ (omaQ t : ℂ)
  let F' := fun t : ℝ => (2*Real.pi/t^2) • fermionicQSeries (omaQ t : ℂ)
  have hh (t : ℝ) (ht : 1 ≤ t) : HasDerivAt F (F' t) t := by
    have ht0 : 0 < t := by linarith
    have hq := oma_q_pos t
    have hd' := (oma_diff (z := (omaQ t : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]; exact oma_q_lt ht0)).hasDerivAt
    have hs := hd'.comp_ofReal.scomp t (oma_q_deriv ht0)
    change HasDerivAt F ((omaQ t * (2*Real.pi/t^2)) • deriv seriesQ (omaQ t : ℂ)) t at hs
    rw [show F' t = (omaQ t * (2*Real.pi/t^2)) • deriv seriesQ (omaQ t : ℂ) by
      simp only [F', fermionicQSeries, Complex.real_smul, Complex.ofReal_mul]
      ring]
    exact hs
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hb
  let Y := max 1 Y₀
  have hY1 : 1 ≤ Y := le_max_left _ _
  refine ⟨‖F Y‖ + 2*Real.pi*C, ?_⟩
  filter_upwards [eventually_ge_atTop Y] with y hy
  have hy1 : 1 ≤ y := hY1.trans hy
  have hM : 0 ≤ 2*Real.pi*C := by positivity [Real.pi_pos]
  have hB (t : ℝ) (ht : t ∈ Set.Icc Y y) : ‖F' t‖ ≤ 2*Real.pi*C*y^D := by
    have ht1 : 1 ≤ t := hY1.trans ht.1
    have ht0 : 0 < t := by linarith
    have hquot : 2*Real.pi/t^2 ≤ 2*Real.pi := by
      apply (div_le_iff₀ (by positivity)).2
      have ht2 : 1 ≤ t^2 := one_le_pow₀ ht1
      exact le_mul_of_one_le_right (by positivity [Real.pi_pos]) ht2
    have htb := hY₀ t ((le_max_right _ _).trans ht.1)
    rw [show F' t = (2*Real.pi/t^2) • fermionicQSeries (omaQ t : ℂ) from rfl,
      norm_smul, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    calc
      _ ≤ (2*Real.pi)*(C*t^D) := mul_le_mul hquot htb (norm_nonneg _) (by positivity [Real.pi_pos])
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht.2 _) hM
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Set.Icc Y y) => (hh t (hY1.trans ht.1)).hasDerivWithinAt) hB
    (convex_Icc Y y) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩
  have hdiff : ‖y-Y‖ ≤ y := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hy)]; linarith
  change ‖F y‖ ≤ _
  calc
    ‖F y‖ ≤ ‖F y-F Y‖ + ‖F Y‖ := by simpa using (norm_add_le (F y-F Y) (F Y))
    _ ≤ (2*Real.pi*C*y^D) * y + ‖F Y‖ :=
      add_le_add (hm.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))) le_rfl
    _ ≤ _ := by
      rw [add_mul, pow_succ y, mul_assoc (2 * Real.pi * C)]
      have ha : ‖F Y‖ ≤ ‖F Y‖ * (y^D*y) :=
        le_mul_of_one_le_right (norm_nonneg _) (by rw [← pow_succ]; exact one_le_pow₀ hy1)
      linarith

lemma oma_large_base {y : ℝ} (hy : 1 ≤ y) :
    (2*(Real.exp (-(2*Real.pi)))^3/(4*Real.pi))*y ≤ realBase (omaQ y) 0 / 2 := by
  have hp := Real.pi_pos
  have hy0 : 0 < y := by linarith
  have hq0 := oma_q_pos y
  have hq1 := oma_q_lt hy0
  have hqt : Real.exp (-(2*Real.pi)) ≤ omaQ y := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hy0).2
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hy)]
  have hqt3 := pow_le_pow_left₀ (Real.exp_pos (-(2*Real.pi))).le hqt 3
  have hden : 0 < 1 - omaQ y ^ 2 := by
    have := pow_lt_one₀ hq0.le hq1 (show 2 ≠ 0 by omega)
    linarith
  have hden1 : 1 - omaQ y ^ 2 ≤ 1 := by linarith only [sq_nonneg (omaQ y)]
  have hden' : 1 - omaQ y ^ 2 ≤ 4*Real.pi / y := by
    unfold omaQ
    rw [← Real.exp_nat_mul]
    have h := Real.add_one_le_exp ((2:ℝ) * (-(2*Real.pi)/y))
    norm_num at h ⊢
    have hh : (2:ℝ) * (-(2*Real.pi)/y) = -(4*Real.pi/y) := by ring
    rw [hh] at h ⊢
    linarith
  have hdenc : (1 - omaQ y ^ 2)^3 ≤ 4*Real.pi / y := by
    apply le_trans _ hden'
    simpa using (pow_le_pow_of_le_one hden.le hden1 (show 1 ≤ 3 by omega))
  have H : 4*(Real.exp (-(2*Real.pi)))^3/(4*Real.pi/y) ≤
      4*(omaQ y)^3/(1-(omaQ y)^2)^3 :=
    div_le_div₀ (by positivity) (by gcongr) (pow_pos hden 3) hdenc
  norm_num [realBase]
  rw [show (2*(Real.exp (-(2*Real.pi)))^3/(4*Real.pi))*y =
    (4*(Real.exp (-(2*Real.pi)))^3/(4*Real.pi/y))/2 by field_simp <;> ring]
  linarith

lemma oma_exponential_contra (D : ℕ) {B b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ y : ℝ in atTop, Real.exp (b*y) ≤ B*y^D) : False := by
  have ht : Tendsto (fun y : ℝ => Real.exp (b*y) / y^D) atTop atTop := by
    simpa only [Real.rpow_natCast] using tendsto_exp_mul_div_rpow_atTop (D : ℝ) b hb
  have H := ht.eventually (eventually_gt_atTop B)
  obtain ⟨y, hy, h1, h2⟩ := (show ∀ᶠ y : ℝ in atTop,
      1 ≤ y ∧ Real.exp (b*y) ≤ B*y^D ∧ B < Real.exp (b*y) / y^D from
        by filter_upwards [eventually_ge_atTop (1 : ℝ), h, H] with y hy hh hh'; exact ⟨hy, hh, hh'⟩).exists
  exact (not_lt_of_ge ((div_le_iff₀ (pow_pos (by linarith) _)).2 h1)) h2

end OMA.S_oeis_a257949

open OMA.S_oeis_a257949

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257949.main) := by
  rintro ⟨Γ, hΓ, r, k, f, c, he⟩
  let G := Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.FiniteIndex := hΓ.finiteIndex
  have : G.IsArithmetic := inferInstanceAs ((Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).IsArithmetic)
  let D := ∑ i, (k i).toNat
  have hk (i : Fin r) : k i ≤ (D : ℤ) := by
    have hDi : (k i).toNat ≤ D := Finset.single_le_sum (fun j _ => Nat.zero_le (k j).toNat) (Finset.mem_univ i)
    omega
  obtain ⟨C, hC0, hC⟩ := axis_sum_bound k c f (fun y => ModularGroup.S • imagAxis y) D
    (fun i => axis_bound (G := G) (f i) D (hk i))
  have hbound : ∀ᶠ y : ℝ in atTop, ‖fermionicQSeries (omaQ y : ℂ)‖ ≤ C*y^D := by
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with y h hy
    rw [← oma_q_axis hy, he]
    exact h
  obtain ⟨B, hB⟩ := oma_primitive_bound D hC0 hbound
  let b := 2*(Real.exp (-(2*Real.pi)))^3/(4*Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity [Real.pi_pos]
  apply oma_exponential_contra (D+1) hb
  filter_upwards [hB, eventually_ge_atTop (1 : ℝ)] with y hyB hy
  have h := (oma_large_base hy).trans (oma_exp_lower (oma_q_pos y).le (oma_q_lt (by linarith)))
  rw [seriesQ, Complex.norm_exp] at hyB
  exact (Real.exp_le_exp.mpr h).trans hyB
