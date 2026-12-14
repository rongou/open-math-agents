import OMAStatements.S_mo_336405

open OMA.S_mo_336405

namespace OMA.P_mo_336405

lemma radius_zero : radius 0 = 0 := by simp [radius]

lemma radius_succ (n : ℕ) : radius (n + 1) = (1 / 2 : ℝ) ^ n := by simp [radius]

lemma height_zero : height 0 = 0 := by simp [height, radius]

lemma height_succ (n : ℕ) : height (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := by
  simp [height, radius]

lemma mass_zero : mass 0 = 1 := by simp [mass]

lemma mass_succ (n : ℕ) : mass (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := by
  simp [mass, height, radius]

lemma radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  cases n with
  | zero => rw [radius_zero]
  | succ k => rw [radius_succ]; positivity

lemma radius_le_one (n : ℕ) : radius n ≤ 1 := by
  cases n with
  | zero => rw [radius_zero]; norm_num
  | succ k =>
    rw [radius_succ]
    exact pow_le_one₀ (by norm_num) (by norm_num)

lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  cases n with
  | zero => rw [mass_zero]; norm_num
  | succ k => rw [mass_succ]; positivity

lemma mass_summable : Summable mass := by
  refine (summable_nat_add_iff 1).mp ?_
  have h : (fun n : ℕ => mass (n + 1)) = fun n : ℕ => ((1 / 4 : ℝ)) ^ n := by
    funext n
    rw [mass_succ, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma abs_sub_le_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _)]
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have h2 : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb), sq]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

lemma part1 : InHajlasz (fun n m => Real.sqrt |height n - height m|) radius := by
  refine ⟨?_, fun _ => 1 / 2, fun _ => by norm_num, ?_, fun n m => ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg n) (sq_nonneg _))
      (fun n => ?_) mass_summable
    have h1 : radius n ^ 2 ≤ 1 := pow_le_one₀ (radius_nonneg n) (radius_le_one n)
    calc mass n * radius n ^ 2 ≤ mass n * 1 := mul_le_mul_of_nonneg_left h1 (mass_nonneg n)
      _ = mass n := mul_one _
  · exact mass_summable.mul_right _
  · show |radius n - radius m| ≤ Real.sqrt |height n - height m| * (1 / 2 + 1 / 2)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, mul_one]
    exact abs_sub_le_sqrt _ _ (radius_nonneg n) (radius_nonneg m)

lemma part2 (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : DifferentiableAt ℝ γ 0) :
    ¬ InHajlasz (fun n m => dist (γ (height n)) (γ (height m))) radius := by
  rintro ⟨-, g, hg0, hgs, hineq⟩
  obtain ⟨c, hc⟩ := hγ.hasFDerivAt.isBigO_sub.bound
  have hr : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) Filter.atTop (nhds 0) := by
    have h := hr.pow 2
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at h
    exact h
  have hev := hh.eventually hc
  have hs : Filter.Tendsto (fun n : ℕ => mass (n + 1) * g (n + 1) ^ 2) Filter.atTop (nhds 0) :=
    (hgs.tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat 1)
  have hs2 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * g (n + 1)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hs
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    show Real.sqrt (mass (n + 1) * g (n + 1) ^ 2) = (1 / 2 : ℝ) ^ n * g (n + 1)
    rw [mass_succ, ← mul_pow, Real.sqrt_sq (mul_nonneg (by positivity) (hg0 _))]
  have hlim : Filter.Tendsto
      (fun n : ℕ => (|c| + 1) * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0))
      Filter.atTop (nhds 0) := by
    have h := (hs2.add (hr.mul_const (g 0))).const_mul (|c| + 1)
    rw [show (|c| + 1) * (0 + 0 * g 0) = (0 : ℝ) by ring] at h
    exact h
  have hlt := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (hev.and hlt).exists
  have hn2' : (|c| + 1) * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0) < 1 := hn2
  have hn1' : ‖γ (((1 / 2 : ℝ) ^ n) ^ 2) - γ 0‖ ≤ c * ‖((1 / 2 : ℝ) ^ n) ^ 2 - 0‖ := hn1
  have hrpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have h := hineq (n + 1) 0
  have h' : |radius (n + 1) - radius 0|
      ≤ dist (γ (height (n + 1))) (γ (height 0)) * (g (n + 1) + g 0) := h
  rw [radius_succ, radius_zero, height_succ, height_zero, sub_zero, abs_of_pos hrpos,
    dist_eq_norm] at h'
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hn1'
  have hc1 : c * ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (|c| + 1) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [le_abs_self c]
  have hD : ‖γ (((1 / 2 : ℝ) ^ n) ^ 2) - γ 0‖ ≤ (|c| + 1) * ((1 / 2 : ℝ) ^ n) ^ 2 :=
    le_trans hn1' hc1
  have hG : 0 ≤ g (n + 1) + g 0 := add_nonneg (hg0 _) (hg0 _)
  have key : (1 / 2 : ℝ) ^ n ≤ (|c| + 1) * ((1 / 2 : ℝ) ^ n) ^ 2 * (g (n + 1) + g 0) :=
    le_trans h' (mul_le_mul_of_nonneg_right hD hG)
  have hm : (|c| + 1) * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0) * (1 / 2 : ℝ) ^ n
      < 1 * (1 / 2 : ℝ) ^ n := mul_lt_mul_of_pos_right hn2' hrpos
  have e : (|c| + 1) * ((1 / 2 : ℝ) ^ n) ^ 2 * (g (n + 1) + g 0)
      = (|c| + 1) * ((1 / 2 : ℝ) ^ n * g (n + 1) + (1 / 2 : ℝ) ^ n * g 0) * (1 / 2 : ℝ) ^ n := by
    ring
  linarith

end OMA.P_mo_336405

theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  exact ⟨OMA.P_mo_336405.part1, fun γ hγ => OMA.P_mo_336405.part2 γ hγ⟩
