import OMAStatements.S_mo_482640
import Mathlib

open Filter Topology

/-- The conjugacy is `h = id + φ` with `φ x = ∑ₙ g (Fⁿ x) / 2ⁿ⁺¹`, where `g x = F x - 2 x`
is continuous and `1`-periodic, hence bounded. Then `φ x = (g x + φ (F x)) / 2`, so
`h (F x) = 2 h x`; `h` is injective because `F` expands distances, and a continuous injective
map within bounded distance of the identity is an increasing bijection of `ℝ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_482640.main := by
  intro F hF hdeg ⟨l, hl, hexp⟩
  set g : ℝ → ℝ := fun x => F x - 2 * x with hg_def
  have hgc : Continuous g := hF.sub (continuous_const.mul continuous_id)
  have hgp : Function.Periodic g 1 := by
    intro x; simp only [hg_def, hdeg]; ring
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |g x| ≤ B := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      (hgp.isBounded_of_continuous one_ne_zero hgc)
    refine ⟨B, fun x => ?_⟩
    have := hB ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- F (x + m) = F x + 2 m
  have hFnat : ∀ (m : ℕ) x, F (x + m) = F x + 2 * m := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih => intro x; push_cast; rw [← add_assoc, hdeg, ih]; ring
  have hiter : ∀ (n : ℕ) x, F^[n] (x + 1) = F^[n] x + (2 ^ n : ℕ) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hFnat]
      push_cast; ring
  have hexpn : ∀ (n : ℕ) x y, l ^ n * |x - y| ≤ |F^[n] x - F^[n] y| := by
    intro n; induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      calc l ^ n * l * |x - y| = l * (l ^ n * |x - y|) := by ring
        _ ≤ l * |F^[n] x - F^[n] y| :=
          mul_le_mul_of_nonneg_left (ih x y) (by linarith)
        _ ≤ _ := hexp _ _
  -- the series
  set u : ℕ → ℝ := fun n => B * (1 / 2) ^ (n + 1) with hu_def
  have hu : Summable u := by
    simp only [hu_def]
    exact (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left B |>.congr
      (fun n => by simp [Function.comp, one_div])
  set f : ℕ → ℝ → ℝ := fun n x => g (F^[n] x) * (1 / 2) ^ (n + 1) with hf_def
  have hfu : ∀ n x, ‖f n x‖ ≤ u n := by
    intro n x
    simp only [hf_def, hu_def, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ (n + 1))]
    exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  have hfs : ∀ x, Summable (fun n => f n x) := fun x =>
    Summable.of_norm_bounded hu (fun n => hfu n x)
  set φ : ℝ → ℝ := fun x => ∑' n, f n x with hφ_def
  have hφc : Continuous φ := by
    refine continuous_tsum (fun n => ?_) hu hfu
    exact (hgc.comp (hF.iterate n)).mul continuous_const
  have hφB : ∀ x, |φ x| ≤ B := by
    intro x
    have h1 : ‖φ x‖ ≤ ∑' n, u n := tsum_of_norm_bounded hu.hasSum (fun n => hfu n x)
    have h2 : ∑' n, u n = B := by
      simp only [hu_def]
      rw [tsum_mul_left]
      have : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
        simp only [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [this, mul_one]
    simpa [Real.norm_eq_abs, h2] using h1
  have hφp : ∀ x, φ (x + 1) = φ x := by
    intro x
    simp only [hφ_def, hf_def]
    congr 1; ext n
    rw [hiter]
    congr 1
    have := (hgp.nat_mul (2 ^ n)) (F^[n] x)
    simpa using this
  have hφF : ∀ x, φ (F x) = 2 * φ x - g x := by
    intro x
    have hs := (hfs x).tsum_eq_zero_add
    have : φ x = g x / 2 + φ (F x) / 2 := by
      simp only [hφ_def]
      rw [hs]
      simp only [hf_def, Function.iterate_zero, id, zero_add, pow_one]
      rw [← tsum_div_const]
      congr 1
      · ring
      · congr 1; ext n
        rw [Function.iterate_succ_apply, pow_succ]
        ring
    linarith
  set h : ℝ → ℝ := fun x => x + φ x with hh_def
  have hhc : Continuous h := continuous_id.add hφc
  have hh1 : ∀ x, h (x + 1) = h x + 1 := by
    intro x; simp only [hh_def, hφp]; ring
  have hhF : ∀ x, h (F x) = 2 * h x := by
    intro x; simp only [hh_def, hφF, hg_def]; ring
  have hhB : ∀ x, |h x - x| ≤ B := by
    intro x; simpa [hh_def] using hφB x
  have hhFn : ∀ (n : ℕ) x, h (F^[n] x) = 2 ^ n * h x := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Function.iterate_succ_apply', hhF, ih]; ring
  have hinj : Function.Injective h := by
    intro x y hxy
    have hle : ∀ n : ℕ, l ^ n * |x - y| ≤ 2 * B := by
      intro n
      have e : h (F^[n] x) = h (F^[n] y) := by rw [hhFn, hhFn, hxy]
      have h1 := hhB (F^[n] x)
      have h2 := hhB (F^[n] y)
      have : |F^[n] x - F^[n] y| ≤ 2 * B := by
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      exact (hexpn n x y).trans this
    by_contra hne
    have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * B / |x - y|) hl
    have := hle n
    rw [div_lt_iff₀ hpos] at hn
    linarith
  have htop : Tendsto h atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-B) tendsto_id)
    have := hhB x; rw [abs_le] at this; simp; linarith
  have hbot : Tendsto h atBot atBot := by
    refine tendsto_atBot_mono (fun x => ?_) (tendsto_atBot_add_const_right _ B tendsto_id)
    have := hhB x; rw [abs_le] at this; simp; linarith
  have hsurj : Function.Surjective h := hhc.surjective htop hbot
  have hmono : StrictMono h := by
    rcases hhc.strictMono_of_inj hinj with hm | hm
    · exact hm
    · exfalso
      have := hm (show (0 : ℝ) < 0 + 1 by norm_num)
      rw [hh1] at this; linarith
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hmono hsurj
  refine ⟨e.toHomeomorph, ?_, ?_, ⟨B, ?_⟩⟩
  · intro x; exact hh1 x
  · intro x; exact hhF x
  · intro x; exact hhB x
