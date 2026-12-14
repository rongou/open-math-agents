import OMAStatements.S_mo_369813

/-!
p-variation bound for dyadic convolutions: for every partition, each increment of g = f * phi_k is
bounded by an integral of |f| against a weight W_j; a weighted Hoelder inequality and the bounded
total variation of phi (the sum of the weights is at most 2^k V) give the bound.
-/

open MeasureTheory

namespace OMA.S_mo_369813

/-- Weighted Hoelder inequality in ENNReal. -/
theorem pf_jensen (p : ℝ) (hp : 1 < p) (F w : ℝ → ENNReal) (hF : AEMeasurable F)
    (hw : AEMeasurable w) :
    (∫⁻ y, F y * w y) ^ p ≤ (∫⁻ y, w y) ^ (p - 1) * ∫⁻ y, F y ^ p * w y := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpne : p ≠ 0 := ne_of_gt hp0
  have ha : 0 ≤ 1 / p := le_of_lt (one_div_pos.mpr hp0)
  have hb : 0 ≤ 1 - 1 / p := by
    have h : 1 / p ≤ 1 := (div_le_iff₀ hp0).2 (by linarith)
    linarith
  have hab : 1 / p + (1 - 1 / p) = 1 := by ring
  have hmul : p * (1 / p) = 1 := by field_simp
  have hmul' : (1 / p) * p = 1 := by field_simp
  have hexp : (1 - 1 / p) * p = p - 1 := by
    rw [sub_mul, one_mul, hmul']
  have heq (y : ℝ) : (F y ^ p * w y) ^ (1 / p) * w y ^ (1 - 1 / p) =
      F y * w y := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, hmul,
      ENNReal.rpow_one, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ ha hb,
      hab, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_norm_pow_le ((hF.pow_const p).mul hw) hw ha hb hab
  have hbound : (∫⁻ y, F y * w y) ≤
      (∫⁻ y, F y ^ p * w y) ^ (1 / p) * (∫⁻ y, w y) ^ (1 - 1 / p) := by
    simpa only [Pi.mul_apply, heq] using h
  have hpow := ENNReal.rpow_le_rpow hbound hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hmul', hexp, ENNReal.rpow_one] at hpow
  simpa only [mul_comm] using hpow

/-- A Schwartz function on the line has finite total variation. -/
theorem pf_tv (φ : SchwartzMap ℝ ℂ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ (J : ℕ) (s : Fin (J + 1) → ℝ),
    Monotone s → ∑ j : Fin J, ‖φ (s j.succ) - φ (s j.castSucc)‖ ≤ V := by
  have hd : Integrable (deriv (⇑φ)) := by
    have he : deriv (⇑φ) = ⇑(SchwartzMap.derivCLM ℝ ℂ φ) := by
      rfl
    rw [he]
    exact (SchwartzMap.derivCLM ℝ ℂ φ).integrable
  have hn : Integrable (fun x => ‖deriv (⇑φ) x‖) := hd.norm
  have hpiece (a b : ℝ) (hab : a ≤ b) :
      ‖φ b - φ a‖ ≤ ∫ x in a..b, ‖deriv (⇑φ) x‖ := by
    rw [← intervalIntegral.integral_deriv_eq_sub
      (fun x _ => φ.differentiableAt) (hd.intervalIntegrable)]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hsum : ∀ (J : ℕ) (s : Fin (J + 1) → ℝ), Monotone s →
      ∑ j : Fin J, ‖φ (s j.succ) - φ (s j.castSucc)‖ ≤
        ∫ x in s 0..s (Fin.last J), ‖deriv (⇑φ) x‖ := by
    intro J
    induction J with
    | zero =>
      intro s hs
      simp
    | succ J ih =>
      intro s hs
      have ht : Monotone (fun j : Fin (J + 1) => s j.castSucc) := by
        intro i j hij
        exact hs (by simpa using hij)
      have hi := ih (fun j => s j.castSucc) ht
      have hp := hpiece (s (Fin.last J).castSucc) (s (Fin.last (J + 1)))
        (hs (Fin.le_last _))
      rw [Fin.sum_univ_castSucc]
      calc
        _ ≤ (∫ x in s 0..s (Fin.last J).castSucc, ‖deriv (⇑φ) x‖) +
            ∫ x in s (Fin.last J).castSucc..s (Fin.last (J + 1)),
              ‖deriv (⇑φ) x‖ := by
          apply add_le_add
          · simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using hi
          · simpa using hp
        _ = _ := intervalIntegral.integral_add_adjacent_intervals
          hn.intervalIntegrable hn.intervalIntegrable
  refine ⟨∫ x, ‖deriv (⇑φ) x‖, integral_nonneg (fun x => norm_nonneg _), ?_⟩
  intro J s hs
  apply (hsum J s hs).trans
  rw [intervalIntegral.integral_of_le (hs (Fin.zero_le _))]
  exact setIntegral_le_integral hn (Filter.Eventually.of_forall (fun x => norm_nonneg _))

theorem pf_dyad_cont (φ : SchwartzMap ℝ ℂ) (k : ℤ) : Continuous (dyad (⇑φ) k) := by
  unfold dyad
  exact continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))

theorem pf_lint_phi (φ : SchwartzMap ℝ ℂ) : ∫⁻ x, ‖φ x‖ₑ < ⊤ := by
  exact φ.integrable.hasFiniteIntegral

theorem pf_lint_dyad (φ : SchwartzMap ℝ ℂ) (k : ℤ) (t : ℝ) :
    ∫⁻ y, ‖dyad (⇑φ) k (t - y)‖ₑ = ∫⁻ x, ‖φ x‖ₑ := by
  rw [lintegral_sub_left_eq_self (fun x => ‖dyad (⇑φ) k x‖ₑ) t]
  have hc : (0:ℝ) < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  have hm : Measurable (fun x : ℝ => ‖φ x‖ₑ) := (continuous_enorm.comp φ.continuous).measurable
  have h1 : ∫⁻ x, ‖φ ((2:ℝ) ^ k * x)‖ₑ = ENNReal.ofReal |((2:ℝ) ^ k)⁻¹| * ∫⁻ x, ‖φ x‖ₑ := by
    calc ∫⁻ x, ‖φ ((2:ℝ) ^ k * x)‖ₑ
        = ∫⁻ y, ‖φ y‖ₑ ∂(Measure.map (fun x => (2:ℝ) ^ k * x) volume) :=
          (lintegral_map hm (measurable_const_mul _)).symm
      _ = ∫⁻ y, ‖φ y‖ₑ ∂(ENNReal.ofReal |((2:ℝ) ^ k)⁻¹| • volume) := by
          rw [Real.map_volume_mul_left hc.ne']
      _ = ENNReal.ofReal |((2:ℝ) ^ k)⁻¹| * ∫⁻ y, ‖φ y‖ₑ := lintegral_smul_measure _ _
  have h2 : ‖((((2:ℝ) ^ k : ℝ)) : ℂ)‖ₑ = ENNReal.ofReal ((2:ℝ) ^ k) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]
  unfold dyad
  simp_rw [enorm_mul]
  rw [lintegral_const_mul' _ _ (by rw [h2]; exact ENNReal.ofReal_ne_top), h1, h2, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

theorem pf_dyad_bdd (φ : SchwartzMap ℝ ℂ) (k : ℤ) :
    ∃ B : ENNReal, B < ⊤ ∧ ∀ x, ‖dyad (⇑φ) k x‖ₑ ≤ B := by
  have hc : (0:ℝ) < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  refine ⟨ENNReal.ofReal ((2:ℝ) ^ k * SchwartzMap.seminorm ℝ 0 0 φ), ENNReal.ofReal_lt_top,
    fun x => ?_⟩
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold dyad
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) hc.le

theorem pf_integrable (p : ℝ) (hp : 1 < p) (φ : SchwartzMap ℝ ℂ) (k : ℤ) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal p)) (t : ℝ) :
    Integrable (fun y => f y * dyad (⇑φ) k (t - y)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hc : Continuous (fun y => dyad (⇑φ) k (t - y)) :=
    (pf_dyad_cont φ k).comp (continuous_const.sub continuous_id)
  refine ⟨hf.1.mul hc.aestronglyMeasurable, ?_⟩
  have hF : AEMeasurable (fun y => ‖f y‖ₑ) := hf.1.aemeasurable.enorm
  have hw : AEMeasurable (fun y => ‖dyad (⇑φ) k (t - y)‖ₑ) :=
    hc.aemeasurable.enorm
  have hI : (∫⁻ y, ‖f y‖ₑ ^ p) < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hf.2
    simpa only [ENNReal.toReal_ofReal hp0.le] using h
  obtain ⟨B, hB, hbound⟩ := pf_dyad_bdd φ k
  have hW : (∫⁻ y, ‖dyad (⇑φ) k (t - y)‖ₑ) < ⊤ := by
    rw [pf_lint_dyad φ k t]
    exact pf_lint_phi φ
  have hIW : (∫⁻ y, ‖f y‖ₑ ^ p * ‖dyad (⇑φ) k (t - y)‖ₑ) < ⊤ := by
    calc
      (∫⁻ y, ‖f y‖ₑ ^ p * ‖dyad (⇑φ) k (t - y)‖ₑ) ≤
          ∫⁻ y, ‖f y‖ₑ ^ p * B :=
        lintegral_mono fun y => mul_le_mul' le_rfl (hbound (t - y))
      _ = (∫⁻ y, ‖f y‖ₑ ^ p) * B := lintegral_mul_const' B _ hB.ne
      _ < ⊤ := ENNReal.mul_lt_top hI hB
  have hJ := pf_jensen p hp (fun y => ‖f y‖ₑ)
    (fun y => ‖dyad (⇑φ) k (t - y)‖ₑ) hF hw
  have hfin : (∫⁻ y, ‖f y‖ₑ * ‖dyad (⇑φ) k (t - y)‖ₑ) ^ p < ⊤ :=
    lt_of_le_of_lt hJ (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hW.ne) hIW)
  have hfin' := (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hfin
  simpa only [HasFiniteIntegral, enorm_mul] using hfin' 

theorem pf_diff (p : ℝ) (hp : 1 < p) (φ : SchwartzMap ℝ ℂ) (k : ℤ) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal p)) (a b : ℝ) :
    ‖conv f (dyad (⇑φ) k) b - conv f (dyad (⇑φ) k) a‖ₑ ≤
      ∫⁻ y, ‖f y‖ₑ * ‖dyad (⇑φ) k (b - y) - dyad (⇑φ) k (a - y)‖ₑ := by
  unfold conv
  rw [← integral_sub (pf_integrable p hp φ k f hf b) (pf_integrable p hp φ k f hf a)]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [← mul_sub, enorm_mul]

theorem pf_sumW (φ : SchwartzMap ℝ ℂ) (V : ℝ) (hV0 : 0 ≤ V)
    (hV : ∀ (J : ℕ) (s : Fin (J + 1) → ℝ), Monotone s →
      ∑ j : Fin J, ‖φ (s j.succ) - φ (s j.castSucc)‖ ≤ V)
    (k : ℤ) (J : ℕ) (t : Fin (J + 1) → ℝ) (ht : StrictMono t) (y : ℝ) :
    ∑ j : Fin J, ‖dyad (⇑φ) k (t j.succ - y) - dyad (⇑φ) k (t j.castSucc - y)‖ₑ ≤
      ENNReal.ofReal V * ENNReal.ofReal ((2 : ℝ) ^ k) := by
  have hc : 0 ≤ (2 : ℝ) ^ k := le_of_lt (zpow_pos (by norm_num) k)
  have hs : Monotone (fun i : Fin (J + 1) => (2 : ℝ) ^ k * (t i - y)) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (ht.monotone hab) y) hc
  have hv := hV J (fun i => (2 : ℝ) ^ k * (t i - y)) hs
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_mul hV0]
  apply ENNReal.ofReal_le_ofReal
  unfold dyad
  simp_rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hc]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hv hc).trans_eq (mul_comm _ _)

theorem pf_Wlint (φ : SchwartzMap ℝ ℂ) (k : ℤ) (a b : ℝ) :
    ∫⁻ y, ‖dyad (⇑φ) k (b - y) - dyad (⇑φ) k (a - y)‖ₑ ≤ 2 * ∫⁻ x, ‖φ x‖ₑ := by
  have hmeas : ∀ c : ℝ, Measurable (fun y : ℝ => ‖dyad (⇑φ) k (c - y)‖ₑ) := fun c =>
    (continuous_enorm.comp ((pf_dyad_cont φ k).comp (continuous_const.sub continuous_id))).measurable
  calc ∫⁻ y, ‖dyad (⇑φ) k (b - y) - dyad (⇑φ) k (a - y)‖ₑ
      ≤ ∫⁻ y, (‖dyad (⇑φ) k (b - y)‖ₑ + ‖dyad (⇑φ) k (a - y)‖ₑ) :=
        lintegral_mono fun y => enorm_sub_le
    _ = (∫⁻ y, ‖dyad (⇑φ) k (b - y)‖ₑ) + ∫⁻ y, ‖dyad (⇑φ) k (a - y)‖ₑ :=
        lintegral_add_left (hmeas b) _
    _ = 2 * ∫⁻ x, ‖φ x‖ₑ := by rw [pf_lint_dyad, pf_lint_dyad, two_mul]

theorem pf_sum (p : ℝ) (hp : 1 < p) (φ : SchwartzMap ℝ ℂ) (V : ℝ) (hV0 : 0 ≤ V)
    (hV : ∀ (J : ℕ) (s : Fin (J + 1) → ℝ), Monotone s →
      ∑ j : Fin J, ‖φ (s j.succ) - φ (s j.castSucc)‖ ≤ V)
    (k : ℤ) (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal p))
    (J : ℕ) (t : Fin (J + 1) → ℝ) (ht : StrictMono t) :
    ∑ j : Fin J, ENNReal.ofReal
        (‖conv f (dyad (⇑φ) k) (t j.succ) - conv f (dyad (⇑φ) k) (t j.castSucc)‖ ^ p) ≤
      (2 * ∫⁻ x, ‖φ x‖ₑ) ^ (p - 1) * ENNReal.ofReal V * ENNReal.ofReal ((2 : ℝ) ^ k) *
        ∫⁻ y, ‖f y‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  let F : ℝ → ENNReal := fun y => ‖f y‖ₑ
  let W : Fin J → ℝ → ENNReal := fun j y =>
    ‖dyad (⇑φ) k (t j.succ - y) - dyad (⇑φ) k (t j.castSucc - y)‖ₑ
  let C : ENNReal := (2 * ∫⁻ x, ‖φ x‖ₑ) ^ (p - 1)
  let D : ENNReal := ENNReal.ofReal V * ENNReal.ofReal ((2 : ℝ) ^ k)
  have hF : AEMeasurable F := hf.aestronglyMeasurable.enorm
  have hW (j : Fin J) : AEMeasurable (W j) := by
    exact (((pf_dyad_cont φ k).comp (continuous_const.sub continuous_id)).sub
      ((pf_dyad_cont φ k).comp (continuous_const.sub continuous_id))).enorm.measurable.aemeasurable
  have hterm (j : Fin J) : ENNReal.ofReal
      (‖conv f (dyad (⇑φ) k) (t j.succ) -
        conv f (dyad (⇑φ) k) (t j.castSucc)‖ ^ p) ≤
      C * ∫⁻ y, F y ^ p * W j y := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, ofReal_norm_eq_enorm]
    calc
      _ ≤ (∫⁻ y, F y * W j y) ^ p :=
        ENNReal.rpow_le_rpow (pf_diff p hp φ k f hf (t j.castSucc) (t j.succ)) hp0
      _ ≤ (∫⁻ y, W j y) ^ (p - 1) * ∫⁻ y, F y ^ p * W j y :=
        pf_jensen p hp F (W j) hF (hW j)
      _ ≤ C * ∫⁻ y, F y ^ p * W j y := by
        exact mul_le_mul_left (ENNReal.rpow_le_rpow
          (pf_Wlint φ k (t j.castSucc) (t j.succ)) hp1) _
  have hsum : (∑ j : Fin J, ∫⁻ y, F y ^ p * W j y) ≤
      (∫⁻ y, F y ^ p) * D := by
    calc
      _ = ∫⁻ y, ∑ j : Fin J, F y ^ p * W j y := by
        symm
        exact lintegral_finsetSum' Finset.univ (fun j _ => (hF.pow_const p).mul (hW j))
      _ = ∫⁻ y, F y ^ p * ∑ j : Fin J, W j y := by
        simp only [Finset.mul_sum]
      _ ≤ ∫⁻ y, F y ^ p * D := by
        apply lintegral_mono
        intro y
        exact mul_le_mul_right (pf_sumW φ V hV0 hV k J t ht y) _
      _ = (∫⁻ y, F y ^ p) * D := lintegral_mul_const'' D (hF.pow_const p)
  calc
    _ ≤ ∑ j : Fin J, C * ∫⁻ y, F y ^ p * W j y :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = C * ∑ j : Fin J, ∫⁻ y, F y ^ p * W j y := (Finset.mul_sum _ _ _).symm
    _ ≤ C * ((∫⁻ y, F y ^ p) * D) := mul_le_mul_right hsum C
    _ = _ := by dsimp [C, D, F]; ac_rfl

theorem pf_final (p : ℝ) (hp : 1 < p) (S I K : ENNReal) (hK : K < ⊤) (k : ℤ)
    (hS : S ≤ K * ENNReal.ofReal ((2 : ℝ) ^ k) * I) :
    S ^ (1 / p) ≤ ENNReal.ofReal ((K.toReal + 1) ^ (1 / p) * (2 : ℝ) ^ ((k : ℝ) / p)) *
      I ^ (1 / p) := by
  have hp0 : (0:ℝ) ≤ 1 / p := by
    have : (0:ℝ) < p := by linarith
    positivity
  have h2pos : (0:ℝ) < (2:ℝ) ^ k := zpow_pos (by norm_num) k
  refine (ENNReal.rpow_le_rpow hS hp0).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  gcongr
  · calc K ^ (1 / p) = ENNReal.ofReal (K.toReal ^ (1 / p)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0,
            ENNReal.ofReal_toReal hK.ne]
      _ ≤ ENNReal.ofReal ((K.toReal + 1) ^ (1 / p)) :=
          ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith) hp0)
  · rw [ENNReal.ofReal_rpow_of_nonneg h2pos.le hp0]
    apply le_of_eq
    congr 1
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_one_div]

theorem pf_eLp (p : ℝ) (hp : 1 < p) (f : ℝ → ℂ) :
    eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]

end OMA.S_mo_369813

theorem OMA.solution : type_of% @OMA.S_mo_369813.main := by
  intro p hp φ _hsupp
  obtain ⟨V, hV0, hV⟩ := OMA.S_mo_369813.pf_tv φ
  have hL := OMA.S_mo_369813.pf_lint_phi φ
  have hK : (2 * ∫⁻ x, ‖φ x‖ₑ) ^ (p - 1) * ENNReal.ofReal V < ⊤ := by
    apply ENNReal.mul_lt_top _ ENNReal.ofReal_lt_top
    apply ENNReal.rpow_lt_top_of_nonneg (by linarith)
    exact (ENNReal.mul_lt_top (by norm_num) hL).ne
  refine ⟨(((2 * ∫⁻ x, ‖φ x‖ₑ) ^ (p - 1) * ENNReal.ofReal V).toReal + 1) ^ (1 / p),
    by positivity, ?_⟩
  intro k f hf
  rw [OMA.S_mo_369813.pf_eLp p hp f]
  unfold OMA.S_mo_369813.pVar
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  exact OMA.S_mo_369813.pf_final p hp _ _ _ hK k
    (OMA.S_mo_369813.pf_sum p hp φ V hV0 hV k f hf J t ht)
