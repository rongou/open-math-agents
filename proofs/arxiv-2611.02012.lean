import OMAStatements.S_arxiv_2611_02012

open OMA.S_arxiv_2611_02012 Filter MeasureTheory ProbabilityTheory
open scoped Topology

private noncomputable def av (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, f i) / n

private lemma lower {f g : ℕ → ℝ} {q a : ℝ} (hf : Tendsto (av f) atTop (𝓝 q))
    (h : ∀ᶠ i in atTop, f i ≤ g i) (ha : a < q) : ∀ᶠ n in atTop, a < av g n := by
  let d i := min (g i - f i) 0
  have hd : Tendsto (av d) atTop (𝓝 0) :=
    (tendsto_const_nhds.congr' (h.mono fun i hi =>
      (min_eq_right (sub_nonneg.2 hi)).symm)).cesaro.congr fun n => by
      dsimp [av]; rw [div_eq_mul_inv, mul_comm]
  have hq : Tendsto (fun n => av f n + av d n) atTop (𝓝 q) := by simpa using hf.add hd
  filter_upwards [hq.eventually_const_lt ha] with n hn
  refine hn.trans_le ?_
  simp only [av, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => by linarith [min_le_left (g i - f i) (0 : ℝ)]) (Nat.cast_nonneg _)

private lemma upper {f g : ℕ → ℝ} {q a : ℝ} (hf : Tendsto (av f) atTop (𝓝 q))
    (h : ∀ᶠ i in atTop, g i ≤ f i) (ha : q < a) : ∀ᶠ n in atTop, av g n < a := by
  have nv (v : ℕ → ℝ) : av (fun i => -v i) = fun n => -av v n := funext fun n => by simp [av, neg_div]
  filter_upwards [lower (g := fun i => -g i) (by simpa [nv] using hf.neg)
    (h.mono fun _ => neg_le_neg) (neg_lt_neg ha)] with n hn
  simpa [nv] using hn

private lemma grows {N : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (h : ∀ᶠ n : ℕ in atTop, a < (N n : ℝ) / n) :
    Tendsto N atTop atTop := tendsto_atTop.2 fun b => by
  filter_upwards [h, ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop).eventually_ge_atTop (b : ℝ),
    eventually_gt_atTop 0] with n hn hb hp
  exact_mod_cast hb.trans ((lt_div_iff₀ (Nat.cast_pos.2 hp)).1 hn).le

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02012.main := by
  intro Ω _ μ _ U M θ G m N _ _ mono inside cont law means count
  have uu : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 < q → q < 1 → Tendsto (av fun i => hit (U i ω) q) atTop (𝓝 (q : ℝ)) := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 < q ∧ q < 1
    · obtain ⟨hi, hp, hd, he⟩ := law q hq.1 hq.2
      exact (he ▸ strong_law_ae_real _ hi hp hd).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ a b => (hq ⟨a, b⟩).elim
  filter_upwards [uu, means, count] with ω hu hm hc
  let p i := G (M true (m + N true i ω) ω - M false (m + N false i ω) ω)
  let sel i := hit (U i ω) (p i)
  have hs n : av sel n = (N true n ω : ℝ) / n := congrArg (· / (n : ℝ)) (hc n).1.symm
  have hh {a b u : ℝ} (h : a ≤ b) : hit u a ≤ hit u b := by simp only [hit]; split_ifs <;> grind
  obtain ⟨L, hL⟩ := (hm true).bddBelow_range; obtain ⟨H, hH⟩ := (hm false).bddAbove_range
  obtain ⟨L', hL'⟩ := (hm false).bddBelow_range; obtain ⟨H', hH'⟩ := (hm true).bddAbove_range
  obtain ⟨lo, h0, hlo⟩ := exists_rat_btwn (inside (L - H)).1
  obtain ⟨hi, hhi, h1⟩ := exists_rat_btwn (inside (H' - L')).2
  have tA : Tendsto (fun n => N true n ω) atTop atTop := by
    have h1' := lower (hu lo (by exact_mod_cast h0) (by exact_mod_cast hlo.trans (inside _).2))
      (g := sel) (Eventually.of_forall fun i => hh (hlo.le.trans (mono (sub_le_sub (hL ⟨_, rfl⟩) (hH ⟨_, rfl⟩)))))
      (a := (lo : ℝ) / 2) (by linarith)
    exact grows (a := (lo : ℝ) / 2) (by linarith) (by simpa [hs] using h1')
  have tB : Tendsto (fun n => N false n ω) atTop atTop := by
    have h2' := upper (hu hi (by exact_mod_cast (inside _).1.trans hhi) (by exact_mod_cast h1))
      (g := sel) (Eventually.of_forall fun i => hh ((mono (sub_le_sub (hH' ⟨_, rfl⟩) (hL' ⟨_, rfl⟩))).trans hhi.le))
      (a := ((hi : ℝ) + 1) / 2) (by linarith)
    refine grows (a := (1 - (hi : ℝ)) / 2) (by linarith) ?_
    filter_upwards [h2', eventually_gt_atTop 0] with n hn hn0
    have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hcn : (N true n ω : ℝ) + N false n ω = n := by exact_mod_cast (hc n).2
    rw [hs, div_lt_iff₀ pos] at hn; exact (lt_div_iff₀ pos).2 (by linarith)
  have plim : Tendsto p atTop (𝓝 (G (θ true - θ false))) := cont.tendsto.comp
    (((hm true).comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tA)).sub
      ((hm false).comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tB)))
  have gl := inside (θ true - θ false)
  have l : Tendsto (av sel) atTop (𝓝 (G (θ true - θ false))) := tendsto_order.2 ⟨fun a ha => by
    obtain ⟨q, hq, qg⟩ := exists_rat_btwn (max_lt ha gl.1)
    exact lower (hu q (by exact_mod_cast (max_lt_iff.1 hq).2) (by exact_mod_cast qg.trans gl.2))
      ((plim.eventually_const_lt qg).mono fun _ h => hh h.le) (max_lt_iff.1 hq).1, fun a ha => by
    obtain ⟨q, gq, hq⟩ := exists_rat_btwn (lt_min ha gl.2)
    exact upper (hu q (by exact_mod_cast gl.1.trans gq) (by exact_mod_cast (lt_min_iff.1 hq).2))
      ((plim.eventually_lt_const gq).mono fun _ h => hh h.le) (lt_min_iff.1 hq).1⟩
  refine ⟨l.congr hs, (tendsto_const_nhds.sub l).congr' ?_, by linarith⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hcn : (N true n ω : ℝ) + N false n ω = n := by exact_mod_cast (hc n).2
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [hs]; field_simp; linarith
