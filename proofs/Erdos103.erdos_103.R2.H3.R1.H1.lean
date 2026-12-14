import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1

-- Step Erdos103.erdos_103.R2.H3.R1.H1: hypothesis H1 of reduction Erdos103.erdos_103.R2.H3.R1
-- Credit: @NickPlaysCrypto
-- H1 := ∀ (n : ℕ) (A : Finset ℝ²), IsMinimiser n A → ∀ v : ℝ² → ℝ²,     (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y)) →     (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) →     (∃ x ∈ A, ∃ y ∈ A, v x ≠ v y) → ∀ m : ℕ, (m : ℕ∞) ≤ h n

/-!
# Perturbation family of diameter minimisers

A feasible velocity `v` with two distinct vertex velocities generates a one-parameter family
`x ↦ x + t • v x` of diameter minimisers for all sufficiently small `t > 0`. The total squared
pairwise distance is a strictly convex quadratic in `t`, hence injective on a small positive
interval, giving arbitrarily many pairwise incongruent minimisers.
-/

open Erdos103 EuclideanGeometry Finset Filter
open scoped Classical Topology

private theorem pair_energy_congr {X Y : Finset ℝ²} (hXY : Congruent X Y) :
    ∑ u ∈ X, ∑ w ∈ X, dist u w ^ 2 = ∑ u ∈ Y, ∑ w ∈ Y, dist u w ^ 2 := by
  obtain ⟨e, he⟩ := hXY
  have hY : Y = X.image e := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact he.symm
  subst hY
  rw [sum_image (fun a _ b _ hab => e.injective hab)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_image (fun a _ b _ hab => e.injective hab)]
  refine sum_congr rfl fun w _ => ?_
  rw [e.isometry.dist_eq]

private theorem dist_move_sq (x y vx vy : ℝ²) (t : ℝ) :
    dist (x + t • vx) (y + t • vy) ^ 2 =
      dist x y ^ 2 + 2 * t * inner ℝ (x - y) (vx - vy) + t ^ 2 * ‖vx - vy‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (x + t • vx) - (y + t • vy) = (x - y) + t • (vx - vy) := by
    rw [smul_sub]
    abel
  rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2_H3_R1.H1 := by
  intro n A hA v hu hd hv m
  let D : ℝ := Metric.diam (A : Set ℝ²)
  let f : ℝ → ℝ² → ℝ² := fun t x => x + t • v x
  have hsepA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    have h1 := hA.1.2 hx hy hxy
    simpa [edist_dist, ENNReal.one_le_coe_iff] using h1
  have hcont : ∀ x y : ℝ², Continuous fun t : ℝ => dist (f t x) (f t y) := fun x y => by
    have h1 : Continuous fun t : ℝ => f t x := continuous_const.add (continuous_id.smul continuous_const)
    have h2 : Continuous fun t : ℝ => f t y := continuous_const.add (continuous_id.smul continuous_const)
    exact h1.dist h2
  have hEvStrictSep : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ A, ∀ y ∈ A, 1 < dist x y → 1 < dist (f t x) (f t y) := by
    rw [Finset.eventually_all]
    intro x _
    rw [Finset.eventually_all]
    intro y _
    by_cases hgt : 1 < dist x y
    · have h0 : dist (f 0 x) (f 0 y) = dist x y := by simp [f]
      have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), 1 < dist (f t x) (f t y) :=
        ((hcont x y).continuousAt.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (by simpa [h0] using hgt)))
      exact hopen.mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (hgt h).elim
  have hEvStrictDiam : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ A, ∀ y ∈ A, dist x y < D → dist (f t x) (f t y) < D := by
    rw [Finset.eventually_all]
    intro x _
    rw [Finset.eventually_all]
    intro y _
    by_cases hlt : dist x y < D
    · have h0 : dist (f 0 x) (f 0 y) = dist x y := by simp [f]
      have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), dist (f t x) (f t y) < D :=
        ((hcont x y).continuousAt.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa [h0] using hlt)))
      exact hopen.mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (hlt h).elim
  have hEv := hEvStrictSep.and hEvStrictDiam
  rw [Metric.eventually_nhds_iff] at hEv
  obtain ⟨ε, hεpos, hε⟩ := hEv
  let c0 : ℝ := ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2
  let c1 : ℝ := 2 * ∑ x ∈ A, ∑ y ∈ A, inner ℝ (x - y) (v x - v y)
  let c2 : ℝ := ∑ x ∈ A, ∑ y ∈ A, ‖v x - v y‖ ^ 2
  have hc2pos : 0 < c2 := by
    obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := hv
    have hterm : 0 < ‖v x0 - v y0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy0))
    have hinner : 0 < ∑ y ∈ A, ‖v x0 - v y‖ ^ 2 :=
      Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨y0, hy0, hterm⟩
    exact Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) ⟨x0, hx0, hinner⟩
  have hE : ∀ t : ℝ, ∑ x ∈ A, ∑ y ∈ A, dist (f t x) (f t y) ^ 2 = c0 + c1 * t + c2 * t ^ 2 := by
    intro t
    calc ∑ x ∈ A, ∑ y ∈ A, dist (f t x) (f t y) ^ 2
        = ∑ x ∈ A, ∑ y ∈ A, (dist x y ^ 2 + 2 * t * inner ℝ (x - y) (v x - v y) + t ^ 2 * ‖v x - v y‖ ^ 2) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => dist_move_sq x y (v x) (v y) t
      _ = (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) +
          (∑ x ∈ A, ∑ y ∈ A, 2 * t * inner ℝ (x - y) (v x - v y)) +
          (∑ x ∈ A, ∑ y ∈ A, t ^ 2 * ‖v x - v y‖ ^ 2) := by
            simp only [sum_add_distrib]
      _ = c0 + c1 * t + c2 * t ^ 2 := by
            simp only [c0, c1, c2, ← mul_sum]
            ring
  let δ : ℝ := if c1 < 0 then min ε (-c1 / (2 * c2)) else ε
  have hδpos : 0 < δ := by
    dsimp [δ]
    split_ifs with hc1
    · exact lt_min hεpos (div_pos (by linarith) (by linarith))
    · exact hεpos
  have hδle : δ ≤ ε := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hE_inj : ∀ s t : ℝ, 0 < s → s < δ → 0 < t → t < δ →
      ∑ x ∈ A, ∑ y ∈ A, dist (f s x) (f s y) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, dist (f t x) (f t y) ^ 2 → s = t := by
    intro s t hs0 hsδ ht0 htδ hEq
    rw [hE s, hE t] at hEq
    have hfac : (t - s) * (c1 + c2 * (t + s)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hts | hsum
    · linarith
    · exfalso
      by_cases hc1 : c1 < 0
      · have hδle2 : δ ≤ -c1 / (2 * c2) := by
          dsimp [δ]
          rw [if_pos hc1]
          exact min_le_right _ _
        have hhalf : 2 * (-c1 / (2 * c2)) = -c1 / c2 := by field_simp
        have hts_lt : t + s < -c1 / c2 := by linarith
        have hmul : c2 * (t + s) < c2 * (-c1 / c2) := mul_lt_mul_of_pos_left hts_lt hc2pos
        have hsimp : c2 * (-c1 / c2) = -c1 := mul_div_cancel₀ (-c1) hc2pos.ne'
        linarith
      · have hc1ge : 0 ≤ c1 := le_of_not_gt hc1
        have hpos : 0 < c2 * (t + s) := mul_pos hc2pos (by linarith)
        linarith
  have hgood : ∀ t : ℝ, 0 < t → t < δ →
      Set.InjOn (f t) (A : Set ℝ²) ∧ IsMinimiser n (A.image (f t)) := by
    intro t ht0 htδ
    have htε : dist t (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htδ.trans_le hδle
    obtain ⟨hsep_gt, hdiam_lt⟩ := hε htε
    have hpair_ge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist (f t x) (f t y) := by
      intro x hx y hy hxy
      have h1 : 1 ≤ dist x y := hsepA x hx y hy hxy
      rcases eq_or_lt_of_le h1 with h1eq | h1lt
      · have hsq : 1 ^ 2 ≤ dist (f t x) (f t y) ^ 2 := by
          rw [dist_move_sq, ← h1eq]
          have hinner : 0 ≤ inner ℝ (x - y) (v x - v y) := hu x hx y hy h1eq.symm
          have hterm1 : 0 ≤ 2 * t * inner ℝ (x - y) (v x - v y) := by positivity
          have hterm2 : 0 ≤ t ^ 2 * ‖v x - v y‖ ^ 2 := by positivity
          linarith
        nlinarith [dist_nonneg (x := f t x) (y := f t y)]
      · exact (hsep_gt x hx y hy h1lt).le
    have hinj : Set.InjOn (f t) (A : Set ℝ²) := by
      intro x hx y hy hxy
      by_contra hne
      have hge := hpair_ge x hx y hy hne
      rw [hxy, dist_self] at hge
      linarith
    refine ⟨hinj, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, hA.1.1]
    · intro u hu' v' hv' huv
      rw [Finset.coe_image] at hu' hv'
      obtain ⟨x, hx, rfl⟩ := hu'
      obtain ⟨y, hy, rfl⟩ := hv'
      have hne : x ≠ y := fun h => huv (congrArg (f t) h)
      have hge := hpair_ge x hx y hy hne
      simpa [edist_dist, ENNReal.one_le_coe_iff] using hge
    · intro C hC
      have hdiam_le : Metric.diam ((A.image (f t) : Finset ℝ²) : Set ℝ²) ≤ D := by
        apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
        intro u hu' w hw'
        rw [Finset.coe_image] at hu' hw'
        obtain ⟨x, hx, rfl⟩ := hu'
        obtain ⟨y, hy, rfl⟩ := hw'
        have hleD : dist x y ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
        rcases eq_or_lt_of_le hleD with hDeq | hDlt
        · have hvxy : v x = v y := hd x hx y hy hDeq
          have hsub : f t x - f t y = x - y := by simp [f, hvxy]
          rw [dist_eq_norm, hsub, ← dist_eq_norm, hDeq]
        · exact (hdiam_lt x hx y hy hDlt).le
      exact hdiam_le.trans (hA.2 hC)
  let ts : ℕ → ℝ := fun k => δ * ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hts_pos : ∀ k < m, 0 < ts k := fun k _ => by
    dsimp [ts]
    positivity
  have hts_lt : ∀ k < m, ts k < δ := fun k hk => by
    dsimp [ts]
    have hnum : ((k + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hk
    have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  have hts_inj : ∀ j < m, ∀ k < m, ts j = ts k → j = k := by
    intro j _ k _ hjk
    dsimp [ts] at hjk
    have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : δ * ((j + 1 : ℕ) : ℝ) = δ * ((k + 1 : ℕ) : ℝ) := by
      have hmul := congrArg (· * ((m + 1 : ℕ) : ℝ)) hjk
      rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
    have h2 : ((j + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := mul_left_cancel₀ hδpos.ne' h1
    have h3 : j + 1 = k + 1 := by exact_mod_cast h2
    omega
  let S : Finset (Finset ℝ²) := (Finset.range m).image fun k => A.image (f (ts k))
  have hE_img : ∀ k < m,
      ∑ u ∈ A.image (f (ts k)), ∑ w ∈ A.image (f (ts k)), dist u w ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, dist (f (ts k) x) (f (ts k) y) ^ 2 := by
    intro k hk
    have hinj := (hgood (ts k) (hts_pos k hk) (hts_lt k hk)).1
    rw [sum_image (fun a ha b hb hab => hinj ha hb hab)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_image (fun a ha b hb hab => hinj ha hb hab)]
  have hS_inj : Set.InjOn (fun k => A.image (f (ts k))) (Finset.range m : Set ℕ) := by
    intro j hj k hk hjk
    have hj' : j < m := Finset.mem_range.mp hj
    have hk' : k < m := Finset.mem_range.mp hk
    have hEeq : ∑ x ∈ A, ∑ y ∈ A, dist (f (ts j) x) (f (ts j) y) ^ 2 =
        ∑ x ∈ A, ∑ y ∈ A, dist (f (ts k) x) (f (ts k) y) ^ 2 := by
      dsimp only at hjk
      rw [← hE_img j hj', ← hE_img k hk', hjk]
    exact hts_inj j hj' k hk' (hE_inj (ts j) (ts k) (hts_pos j hj') (hts_lt j hj') (hts_pos k hk') (hts_lt k hk') hEeq)
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  have hS : (∀ X ∈ S, IsMinimiser n X) ∧ ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → ¬ Congruent X Y := by
    constructor
    · intro X hX
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hX
      have hk' := Finset.mem_range.mp hk
      exact (hgood (ts k) (hts_pos k hk') (hts_lt k hk')).2
    · intro X hX Y hY hne hXY
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hY
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      have hEeq : ∑ x ∈ A, ∑ y ∈ A, dist (f (ts j) x) (f (ts j) y) ^ 2 =
          ∑ x ∈ A, ∑ y ∈ A, dist (f (ts k) x) (f (ts k) y) ^ 2 := by
        rw [← hE_img j hj', ← hE_img k hk']
        exact pair_energy_congr hXY
      have hjk : j = k :=
        hts_inj j hj' k hk' (hE_inj (ts j) (ts k) (hts_pos j hj') (hts_lt j hj') (hts_pos k hk') (hts_lt k hk') hEeq)
      exact hne (by subst hjk; rfl)
  have hm : (m : ℕ∞) ≤ (S.card : ℕ∞) := by exact_mod_cast hScard.ge
  unfold h
  exact le_iSup_of_le S (le_iSup_of_le hS hm)
