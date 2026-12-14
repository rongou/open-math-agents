import OMAStatements.S_arxiv_2503_00579

open Filter
open scoped BigOperators Topology

namespace OMA.S_arxiv_2503_00579

theorem q1 (t : ℝ) (ht : 0 ≤ t) : |t - Real.log (1 + t)| ≤ t ^ 2 := by
  have hp : 0 < 1 + t := by positivity
  have z21 := Real.log_le_sub_one_of_pos hp
  have z19 := Real.one_sub_inv_le_log_of_pos hp
  rw [abs_of_nonneg (by linarith)]
  have z13 : t ^ 2 / (1 + t) ≤ t ^ 2 := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (sq_nonneg t) ht]
  have z12 : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by
    field_simp
    ring
  linarith

theorem q2 (u : ℕ → ℝ) (c a : ℝ)
    (hc : |c| = 1) (ha : 0 < a)
    (hbound : ∀ n : ℕ, a * ((n : ℝ) + 1) ≤ u n)
    (hinc : ∀ n, 0 ≤ 1 + c / u n)
    (hnext : ∀ n, u (n + 1) = u n + 1 + c / u n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => u n - (n : ℝ) - c * Real.log (n : ℝ)) atTop (𝓝 L) := by
  have hu (n : ℕ) : 0 < u n := lt_of_lt_of_le (mul_pos ha (by positivity)) (hbound n)
  have z17 (n : ℕ) : a ≤ u n := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [hbound n, mul_nonneg ha.le hn]
  have z3 : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono hbound
    exact tendsto_atTop_add_const_right _ a (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
      |>.congr (fun _ => by ring)
  let F := fun n : ℕ => u n - (n : ℝ) - c * Real.log (u n)
  let K := (1 + a⁻¹) ^ 2 + 1
  have z7 : c ≤ 1 := hc ▸ le_abs_self c
  have z9 (n : ℕ) : dist (F n) (F (n + 1)) ≤ K / (u n) ^ 2 := by
    let t := (1 + c / u n) / u n
    have z5 : 1 + t = u (n + 1) / u n := by
      rw [hnext]
      dsimp [t]
      field_simp [(hu n).ne']
      <;> ring
    have z1 : Real.log (u (n + 1)) - Real.log (u n) = Real.log (1 + t) := by
      rw [z5, Real.log_div (hu (n + 1)).ne' (hu n).ne']
    have z8 : F (n + 1) - F n = c * ((u n)⁻¹ - Real.log (1 + t)) := by
      dsimp [F]
      rw [Nat.cast_add, Nat.cast_one]
      have z6 := hnext n
      rw [div_eq_mul_inv] at z6
      linear_combination z6 - c * z1
    have z2 : t ≤ (1 + a⁻¹) / u n := by
      apply div_le_div_of_nonneg_right _ (hu n).le
      gcongr
      calc
        c / u n ≤ 1 / u n := div_le_div_of_nonneg_right z7 (hu n).le
        _ ≤ a⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ha (z17 n)
    have z10 : |t - Real.log (1 + t)| ≤ K / (u n)^2 - (u n)⁻¹ ^ 2 := by
      have ht : 0 ≤ t := div_nonneg (hinc n) (hu n).le
      have z13 : t ^ 2 ≤ ((1 + a⁻¹) / u n) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr z2) (add_nonneg ht
          (le_trans ht z2))]
      refine (q1 t ht).trans (z13.trans_eq ?_)
      dsimp [K]
      rw [div_pow]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    rw [Real.dist_eq, abs_sub_comm, z8, abs_mul, hc, one_mul]
    have z20 : |(u n)⁻¹ - t| = (u n)⁻¹ ^ 2 := by
      have z18 : (u n)⁻¹ - t = -c * ((u n)⁻¹ ^ 2) := by
        dsimp [t]
        field_simp
        <;> ring
      rw [z18, abs_mul, abs_neg, hc, abs_of_nonneg (sq_nonneg _), one_mul]
    linarith [abs_sub_le ((u n)⁻¹) t (Real.log (1 + t))]
  have z15 : Summable (fun n : ℕ => K / a ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹) := by
    apply Summable.mul_left
    simpa [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)))
  have z0 : Summable (fun n : ℕ => dist (F n) (F (n + 1))) := by
    apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ z15
    intro n
    refine (z9 n).trans ?_
    calc
      K / (u n)^2 ≤ K / (a * ((n : ℝ) + 1))^2 := by
        have z22 : 0 < a * ((n : ℝ) + 1) := by positivity
        have z14 : (a * ((n : ℝ) + 1)) ^ 2 ≤ (u n)^2 := by
          gcongr
          exact hbound n
        exact div_le_div_of_nonneg_left (by dsimp [K]; positivity) (by positivity) z14
      _ = _ := by simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist z0)
  have z4 : Tendsto (fun n : ℕ => u (n + 1) - u n) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      ((tendsto_inv_atTop_zero.comp z3).const_mul c)
    simpa [mul_zero, add_zero] using h.congr (fun n => by rw [hnext, div_eq_mul_inv]; simp only [Function.comp_apply]; ring)
  have z16 (n : ℕ) : (∑ i ∈ Finset.range n, (u (i + 1) - u i)) = u n - u 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have z11 : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 1) := by
    have h := z4.cesaro.add ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (u 0))
    simpa only [add_zero, zero_mul] using h.congr (fun n => by rw [z16]; simp [div_eq_mul_inv]; ring)
  have z1 : Tendsto (fun n : ℕ => Real.log (u n) - Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp z11
    rw [Real.log_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.log_div (hu n).ne' (by exact_mod_cast (by omega : n ≠ 0))
  have h := hL.add (z1.const_mul c)
  refine ⟨L, ?_⟩
  simpa only [mul_zero, add_zero] using h.congr (fun n => by dsimp [F]; ring)

theorem q3 (u : ℕ → ℝ) (f : ℝ → ℝ) (x k : ℝ) (hx : x = (u 0 + k)⁻¹)
    (h : ∀ n, f ((u n + k)⁻¹) = (u (n + 1) + k)⁻¹) (n : ℕ) :
    f^[n] x = (u n + k)⁻¹ := by
  induction n with
  | zero => simpa using hx
  | succ n ih => simpa only [Function.iterate_succ_apply', ih] using h n

theorem q4 (u : ℕ → ℝ) (f : ℝ → ℝ) (x c k L : ℝ)
    (hx : x = (u 0 + k)⁻¹)
    (h : ∀ n, f ((u n + k)⁻¹) = (u (n + 1) + k)⁻¹)
    (hL : Tendsto (fun n : ℕ => u n - (n : ℝ) - c * Real.log (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (normalizedOrbit f c x) atTop (𝓝 (L + k)) := by
  refine (hL.add_const k).congr fun n => ?_
  rw [normalizedOrbit, q3 u f x k hx h, inv_inv]
  ring

noncomputable def q5 (c b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => q5 c b n + 1 + c / q5 c b n

theorem q6 (c b a : ℝ) (ha : 0 < a)
    (hinc : ∀ z : ℝ, b ≤ z → a ≤ 1 + c / z) (n : ℕ) :
    b + a * (n : ℝ) ≤ q5 c b n := by
  induction n with
  | zero => simp [q5]
  | succ n ih =>
    have hb : b ≤ q5 c b n := by
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [mul_nonneg ha.le hn]
    rw [q5, Nat.cast_succ]
    linarith [hinc _ hb]

end OMA.S_arxiv_2503_00579

open OMA.S_arxiv_2503_00579

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00579.main := by
  intro x hx
  let b := x⁻¹
  let u := q5 1 b
  let v := q5 (-1) (b + 1)
  let a := min b 1
  let d := 1 - (b + 1)⁻¹
  have hb : 0 < b := inv_pos.mpr hx
  have ha : 0 < a := lt_min hb one_pos
  have hd : 0 < d := by
    dsimp [d]
    rw [sub_pos, inv_lt_one₀ (by positivity : 0 < b + 1)]
    linarith
  have hB (n : ℕ) : b + a * (n : ℝ) ≤ u n := by
    apply q6 1 b a ha
    intro z hz
    linarith [min_le_right b 1, one_div_nonneg.mpr (le_trans hb.le hz)]
  have hJ (n : ℕ) : b + 1 + d * (n : ℝ) ≤ v n := by
    apply q6 (-1) (b + 1) d hd
    intro z hz
    dsimp [d]
    rw [neg_div, one_div]
    linarith [inv_anti₀ (by positivity : 0 < b + 1) hz]
  have hu (n : ℕ) : 0 < u n := hb.trans_le (by
    calc
      b ≤ b + a * (n : ℝ) := le_add_of_nonneg_right (by positivity)
      _ ≤ u n := hB n)
  have hv (n : ℕ) : 1 < v n := by
    have z4 : 0 ≤ d * (n : ℝ) := by positivity
    linarith [hJ n]
  obtain ⟨B, hlimB⟩ := q2 u 1 a (abs_one) ha
    (fun n => by linarith [hB n, min_le_left b 1]) (fun n => add_nonneg zero_le_one (one_div_nonneg.mpr (hu n).le)) (fun _ => rfl)
  have z2 : d ≤ b + 1 := by dsimp [d]; linarith [inv_pos.mpr (show 0 < b + 1 by positivity)]
  obtain ⟨L, hlimJ⟩ := q2 v (-1) d (by norm_num) hd
    (fun n => by linarith [hJ n, z2]) (fun n => by
      have h := inv_lt_one_of_one_lt₀ (hv n)
      rw [neg_div, one_div]
      linarith) (fun _ => rfl)
  refine ⟨B, L - 1, ?_, ?_, ?_, ?_⟩
  · simpa using q4 u mapB x 1 0 B (by simp [u, q5, b]) (fun n => by
      change mapB ((u n + 0)⁻¹) = (u n + 1 + 1 / u n + 0)⁻¹
      simp only [add_zero, mapB]
      field_simp [ne_of_gt (hu n)]
      <;> ring) hlimB
  · apply q4 u mapA (changeCoordinate x) 1 1 B _ _ hlimB
    · dsimp [changeCoordinate, u, q5, b]
      field_simp
      <;> ring
    · intro n
      change mapA ((u n + 1)⁻¹) = (u n + 1 + 1 / u n + 1)⁻¹
      have hp : 0 < u n + 1 := add_pos (hu n) one_pos
      have z0 : u n + 1 + 1 / u n + 1 = (u n + 1)^2 / u n := by
        field_simp [ne_of_gt (hu n)]
        <;> ring
      rw [mapA, z0, inv_div]
      field_simp [hp.ne']
      <;> ring
  · simpa [sub_eq_add_neg] using q4 v mapJ x (-1) (-1) L
      (by simp [v, q5, b]) (fun n => by
        change mapJ ((v n + -1)⁻¹) = (v n + 1 + (-1) / v n + -1)⁻¹
        dsimp [mapJ]
        have z1 : 0 < v n := by linarith [hv n]
        have z3 : 0 < v n + -1 := by linarith [hv n]
        have z0 : v n + 1 + (-1) / v n + -1 = (v n ^ 2 - 1) / v n := by
          field_simp [z1.ne']
          <;> ring
        have hs : 0 < v n ^ 2 - 1 := by nlinarith [hv n, sq_nonneg (v n - 1)]
        have ht : 0 < 1 + 2 * (v n + -1)⁻¹ := by positivity
        rw [z0, inv_div]
        field_simp [z1.ne', z3.ne', hs.ne', ht.ne']
        <;> ring) hlimJ
  · have h := q4 v mapI (changeCoordinate x) (-1) 0 L
      (by
        dsimp [changeCoordinate, v, q5, b]
        field_simp
        <;> ring) (fun n => by
          change mapI ((v n + 0)⁻¹) = (v n + 1 + (-1) / v n + 0)⁻¹
          simp only [add_zero, mapI]
          have z1 : 0 < v n := by linarith [hv n]
          field_simp [ne_of_gt z1]
          <;> ring) hlimJ
    simpa using h
