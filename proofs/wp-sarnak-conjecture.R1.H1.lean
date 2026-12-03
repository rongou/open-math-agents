import OMAReductions.R_wp_sarnak_conjecture_R1

-- Credit: @Oceanswave

/-!
Proves `wp-sarnak-conjecture.R1.H1`: drops the `n = 0` term using `moebius 0 = 0`, normalizes
any continuous real observable on compact `X` by `M = max C 1 > 0` to unit supremum bound,
deduces real Möbius orthogonality from the discrete `1 / (m + 1)` Cesàro bound, and reassembles
complex observables via `Complex.re_add_im`.
-/

open Filter Topology ArithmeticFunction

private lemma sum_range_succ_moebius_eq_Icc (h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * h n =
      ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * h n := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp),
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree not_squarefree_zero]
  simp

private lemma real_sarnak_of_unit_bound {X : Type} [MetricSpace X] [CompactSpace X]
    (T : X → X)
    (hunit : ∀ (g : X → ℝ), Continuous g → (∀ y : X, |g y| ≤ 1) → ∀ x : X,
      ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1))
    (g : X → ℝ) (hg : Continuous g) (x : X) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * g (T^[n] x))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM_le : ∀ y : X, |g y| ≤ M := fun y =>
    (Real.norm_eq_abs (g y) ▸ hC y (Set.mem_univ y)).trans (le_max_left C 1)
  let g₁ : X → ℝ := fun y => g y / M
  have hg₁_cont : Continuous g₁ := hg.div_const M
  have hg₁_bdd : ∀ y : X, |g₁ y| ≤ 1 := fun y => by
    simp only [g₁, abs_div, abs_of_pos hM_pos]
    exact (div_le_one hM_pos).mpr (hM_le y)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hM_pos)
  obtain ⟨N₀, hN₀⟩ := hunit g₁ hg₁_cont hg₁_bdd x m
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, sum_range_succ_moebius_eq_Icc]
  have hscale : ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x) =
      M * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g₁ (T^[n] x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [g₁]
    field_simp [hM_pos.ne']
  rw [hscale, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (N : ℝ) by positivity),
    abs_of_pos hM_pos]
  have hS := hN₀ N hN0
  have hle : (1 / (N : ℝ)) * (M * |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g₁ (T^[n] x)|) ≤
      M * (1 / ((m : ℝ) + 1)) := by
    have hmul : M * |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g₁ (T^[n] x)| ≤
        M * ((N : ℝ) / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hS hM_pos.le
    calc (1 / (N : ℝ)) * (M * |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g₁ (T^[n] x)|)
        ≤ (1 / (N : ℝ)) * (M * ((N : ℝ) / ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = M * (1 / ((m : ℝ) + 1)) := by
          field_simp [hNpos.ne']
  have hlt : M * (1 / ((m : ℝ) + 1)) < ε := by
    have h1 := mul_lt_mul_of_pos_left hm hM_pos
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at h1
  exact hle.trans_lt hlt

theorem OMA.solution : OMA.R_wp_sarnak_conjecture_R1.H1 := by
  intro h2 X _ _ T hT hent f hf x
  have hunit := h2 X T hT hent
  have hre := real_sarnak_of_unit_bound T hunit (fun y => (f y).re)
    (Complex.continuous_re.comp hf) x
  have him := real_sarnak_of_unit_bound T hunit (fun y => (f y).im)
    (Complex.continuous_im.comp hf) x
  have hcomb : Tendsto (fun N : ℕ =>
      (((1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).re : ℝ) : ℂ) +
      (((1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).im : ℝ) : ℂ) *
        Complex.I) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hre
    have h2' := ((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I
    have h3 := h1.add h2'
    simpa using h3
  refine hcomb.congr fun N => ?_
  have hsum : ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x) =
      ((∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).re : ℝ) : ℂ) +
      ((∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).im : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    set z : ℂ := f (T^[n] x)
    calc (moebius n : ℂ) * z
        = (moebius n : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = (((moebius n : ℝ) * z.re : ℝ) : ℂ) + (((moebius n : ℝ) * z.im : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
  set Sr : ℝ := ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).re
  set Si : ℝ := ∑ n ∈ Finset.range (N + 1), (moebius n : ℝ) * (f (T^[n] x)).im
  rw [hsum]
  push_cast
  ring
