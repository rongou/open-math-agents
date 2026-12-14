import OMAStatements.S_arxiv_2206_10180

-- Problem: $L_p$-norm spherical copulas
-- Upstream: formal-conjectures statements/arxiv-2206.10180.lean:0 (declaration OMA.S_arxiv_2206_10180.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

-- Proof idea: rho p = 4 g (1/p) - 3 with g t = Γ(2t)² / (Γ(t) Γ(3t)). By Euler's limit formula,
-- g t is the limit of the products ∏_{j ≤ n} (t+j)(3t+j)/(2t+j)², whose factors decrease in t
-- (strictly for j = 1), so g is strictly decreasing and rho strictly increasing on [1, ∞).
-- The limit at 1 is continuity of Γ (Γ 1 = Γ 2 = 1, Γ 3 = 2). For p → ∞ use Γ(x+1) = x Γ(x):
-- rho p = 3 Γ(2/p+1)² / (Γ(1/p+1) Γ(3/p+1)) - 3 → 0.

namespace WGCopula

open OMA.S_arxiv_2206_10180 Real Filter Topology Finset

/-- `g t = Γ(2t)² / (Γ(t) Γ(3t))`, so that `rho p = 4 g (1/p) - 3`. -/
noncomputable def g (t : ℝ) : ℝ := Gamma (2 * t) ^ 2 / (Gamma t * Gamma (3 * t))

/-- The factors of the Euler product of `g`. -/
noncomputable def f (j : ℕ) (t : ℝ) : ℝ := (t + j) * (3 * t + j) / (2 * t + j) ^ 2

theorem rho_eq (p : ℝ) : rho p = 4 * g (1 / p) - 3 := by
  unfold rho g
  have h2 : 2 / p = 2 * (1 / p) := by ring
  have h3 : 3 / p = 3 * (1 / p) := by ring
  rw [h2, h3]
  ring

theorem f_pos (j : ℕ) (t : ℝ) (ht : 0 < t) : 0 < f j t := by
  unfold f; positivity

theorem f_anti (j : ℕ) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : f j t ≤ f j s := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  unfold f
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ (j : ℝ) * (t - s) * (4 * s * t + j * (t + s)) := by
    apply mul_nonneg (mul_nonneg hj (by linarith)); positivity
  nlinarith [key]

theorem f_one_strict (s t : ℝ) (hs : 0 < s) (hst : s < t) : f 1 t < f 1 s := by
  have ht : 0 < t := hs.trans hst
  unfold f
  simp only [Nat.cast_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : 0 < (t - s) * (4 * s * t + (t + s)) := by
    apply mul_pos (by linarith); positivity
  nlinarith [key]

theorem ratio_eq (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 1 ≤ n) :
    GammaSeq (2 * t) n ^ 2 / (GammaSeq t n * GammaSeq (3 * t) n) =
      ∏ j ∈ range (n + 1), f j t := by
  unfold GammaSeq f
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA1 : 0 < ∏ j ∈ range (n + 1), (t + (j : ℝ)) := by
    apply prod_pos; intro j _; positivity
  have hA2 : 0 < ∏ j ∈ range (n + 1), (2 * t + (j : ℝ)) := by
    apply prod_pos; intro j _; positivity
  have hA3 : 0 < ∏ j ∈ range (n + 1), (3 * t + (j : ℝ)) := by
    apply prod_pos; intro j _; positivity
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp1 : (0 : ℝ) < (n : ℝ) ^ t := rpow_pos_of_pos hn' t
  have hp3 : (0 : ℝ) < (n : ℝ) ^ (3 * t) := rpow_pos_of_pos hn' _
  have hr : ((n : ℝ) ^ (2 * t)) ^ 2 = (n : ℝ) ^ t * (n : ℝ) ^ (3 * t) := by
    rw [← rpow_natCast, ← rpow_mul hn'.le, ← rpow_add hn']
    congr 1; push_cast; ring
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, div_pow, mul_pow, hr]
  field_simp

theorem tendsto_prod (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∏ j ∈ range (n + 1), f j t) atTop (𝓝 (g t)) := by
  have h := ((GammaSeq_tendsto_Gamma (2 * t)).pow 2).div
    ((GammaSeq_tendsto_Gamma t).mul (GammaSeq_tendsto_Gamma (3 * t)))
    (mul_pos (Gamma_pos_of_pos ht) (Gamma_pos_of_pos (by linarith))).ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ratio_eq t ht n hn

theorem g_pos (s : ℝ) (hs : 0 < s) : 0 < g s := by
  unfold g
  have h1 := Gamma_pos_of_pos hs
  have h2 := Gamma_pos_of_pos (show 0 < 2 * s by linarith)
  have h3 := Gamma_pos_of_pos (show 0 < 3 * s by linarith)
  positivity

theorem g_strictAnti (s t : ℝ) (hs : 0 < s) (hst : s < t) : g t < g s := by
  have ht : 0 < t := hs.trans hst
  have hf1s := f_pos 1 s hs
  have hf1t := f_pos 1 t ht
  have hr1 : f 1 t / f 1 s < 1 := by
    rw [div_lt_one hf1s]; exact f_one_strict s t hs hst
  have hle : ∀ n : ℕ, 1 ≤ n →
      ∏ j ∈ range (n + 1), f j t ≤ f 1 t / f 1 s * ∏ j ∈ range (n + 1), f j s := by
    intro n hn
    have hmem : 1 ∈ range (n + 1) := by simp only [mem_range]; omega
    rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem]
    have hR : ∏ j ∈ (range (n + 1)).erase 1, f j t ≤ ∏ j ∈ (range (n + 1)).erase 1, f j s :=
      prod_le_prod (fun j _ => (f_pos j t ht).le) (fun j _ => f_anti j s t hs hst.le)
    calc f 1 t * ∏ j ∈ (range (n + 1)).erase 1, f j t
        ≤ f 1 t * ∏ j ∈ (range (n + 1)).erase 1, f j s :=
          mul_le_mul_of_nonneg_left hR hf1t.le
      _ = f 1 t / f 1 s * (f 1 s * ∏ j ∈ (range (n + 1)).erase 1, f j s) := by
          field_simp
  have hlim : g t ≤ f 1 t / f 1 s * g s := by
    apply le_of_tendsto_of_tendsto (tendsto_prod t ht) ((tendsto_prod s hs).const_mul _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hle n hn
  have hgs := g_pos s hs
  calc g t ≤ f 1 t / f 1 s * g s := hlim
    _ < 1 * g s := mul_lt_mul_of_pos_right hr1 hgs
    _ = g s := one_mul _

theorem mono : StrictMonoOn rho (Set.Ici 1) := by
  intro p hp q hq hpq
  simp only [Set.mem_Ici] at hp hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [rho_eq p, rho_eq q]
  have h1 : 0 < 1 / q := by positivity
  have h2 : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
  have := g_strictAnti (1 / q) (1 / p) h1 h2
  linarith

theorem tendsto_Gamma_div (a : ℝ) (ha : 0 < a) :
    Tendsto (fun p : ℝ => Gamma (a / p)) (𝓝 1) (𝓝 (Gamma a)) := by
  have h1 : Tendsto (fun p : ℝ => a / p) (𝓝 1) (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).div (tendsto_id (x := (𝓝 (1 : ℝ)))) one_ne_zero
    rw [div_one] at this
    exact this
  have h2 : ContinuousAt Gamma a := by
    apply (Real.differentiableAt_Gamma _).continuousAt
    intro m hm
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact h2.tendsto.comp h1

theorem part1 : Tendsto rho (𝓝[>] 1) (𝓝 (-1)) := by
  have h2 := tendsto_Gamma_div 2 (by norm_num)
  have h1 := tendsto_Gamma_div 1 (by norm_num)
  have h3 := tendsto_Gamma_div 3 (by norm_num)
  have hG3 : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hlim : Tendsto rho (𝓝 1) (𝓝 (4 * Gamma 2 ^ 2 / (Gamma 1 * Gamma 3) - 3)) := by
    unfold rho
    exact (((h2.pow 2).const_mul 4).div (h1.mul h3)
      (by rw [hG3, Real.Gamma_one]; norm_num)).sub_const 3
  rw [hG3, Real.Gamma_one, Real.Gamma_two] at hlim
  norm_num at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

theorem rho_eq' (p : ℝ) (hp : 0 < p) :
    rho p = 3 * Gamma (2 / p + 1) ^ 2 / (Gamma (1 / p + 1) * Gamma (3 / p + 1)) - 3 := by
  unfold rho
  rw [Real.Gamma_add_one (s := 2 / p) (by positivity), Real.Gamma_add_one (s := 1 / p) (by positivity),
    Real.Gamma_add_one (s := 3 / p) (by positivity)]
  have h1 := Gamma_pos_of_pos (show 0 < 1 / p by positivity)
  have h2 := Gamma_pos_of_pos (show 0 < 2 / p by positivity)
  have h3 := Gamma_pos_of_pos (show 0 < 3 / p by positivity)
  field_simp
  ring

theorem tendsto_Gamma_div_add_one (a : ℝ) :
    Tendsto (fun p : ℝ => Gamma (a / p + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun p : ℝ => a / p + 1) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := a)).div_atTop tendsto_id).add_const 1
    simpa using this
  have h2 : ContinuousAt Gamma 1 := by
    apply (Real.differentiableAt_Gamma _).continuousAt
    intro m hm
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have := h2.tendsto.comp h1
  rwa [Real.Gamma_one] at this

theorem part2 : Tendsto rho atTop (𝓝 0) := by
  have h := (((tendsto_Gamma_div_add_one 2).pow 2).const_mul 3).div
    ((tendsto_Gamma_div_add_one 1).mul (tendsto_Gamma_div_add_one 3)) (by norm_num)
  have h' : Tendsto (fun p : ℝ =>
      3 * Gamma (2 / p + 1) ^ 2 / (Gamma (1 / p + 1) * Gamma (3 / p + 1)) - 3) atTop
      (𝓝 (3 * 1 ^ 2 / (1 * 1) - 3)) := h.sub_const 3
  rw [show (3 : ℝ) * 1 ^ 2 / (1 * 1) - 3 = 0 by norm_num] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact (rho_eq' p hp).symm

end WGCopula

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180.main :=
  ⟨WGCopula.part1, WGCopula.part2, WGCopula.mono⟩
