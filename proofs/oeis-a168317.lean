import OMAStatements.S_oeis_a168317
import Mathlib.Data.List.GetD

open Filter Finset
open scoped Topology BigOperators

namespace A168317Proof
open OMA.S_oeis_a168317

lemma tab_length (m : ℕ) : (tab m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, List.length_append, ih]

lemma tab_agrees {m k : ℕ} (hk : k ≤ m) : (tab m).getD k 0 = a k := by
  induction m with
  | zero =>
    have he : k=0 := by omega
    subst k
    rfl
  | succ m ih =>
    by_cases hh : k ≤ m
    · rw [tab, List.getD_append _ _ _ _ (by simpa [tab_length] using Nat.lt_succ_of_le hh)]
      exact ih hh
    · have he : k=m+1 := by omega
      subst k
      rfl

lemma a_rec (m : ℕ) : a (m+1) = ∑ j ∈ range (m+1), T m j*a j := by
  conv_lhs =>
    unfold a
    rw [tab, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length, Nat.sub_self]
    simp
  apply sum_congr rfl
  intro j hj
  change T m j * (tab m).getD j 0 = _
  rw [tab_agrees (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma coefficient (m j : ℕ) : T m j = min m (2*j)+1 - max ((m+1)/2) j := by
  let condition (k : ℕ) := ((m+1)/2 ≤ k ∧ k ≤ m) ∧ ((k+1)/2 ≤ j ∧ j ≤ k)
  have hset : ((range (m+1)).filter condition) =
        Icc (max ((m+1)/2) j) (min m (2*j)) := by
    ext k
    simp only [mem_filter, mem_range, mem_Icc, max_le_iff, le_min_iff, condition]
    omega
  calc
    T m j = ∑ k ∈ range (m+1), if condition k then 1 else 0 := by
      unfold T
      apply sum_congr rfl
      intro k _
      by_cases h1 : (m+1)/2 ≤ k ∧ k ≤ m <;>
        by_cases h2 : (k+1)/2 ≤ j ∧ j ≤ k <;> simp [B, condition, h1, h2]
    _ = min m (2*j)+1 - max ((m+1)/2) j := by
      rw [← sum_filter, hset]
      simp [Nat.card_Icc]

lemma coefficient_le (m j : ℕ) : T m j ≤ m+1-j := by
  rw [coefficient]
  have ha := min_le_left m (2*j)
  have hb := le_max_right ((m+1)/2) j
  omega

lemma coefficient_eq (m j : ℕ) (hj : m ≤ 2*j) : T m j = m+1-j := by
  rw [coefficient, min_eq_left hj, max_eq_right (by omega)]

lemma a_step (n : ℕ) : a n ≤ a (n+1) := by
  rw [a_rec, sum_range_succ, coefficient_eq n n (by omega)]
  simp

lemma a_mono : Monotone a := monotone_nat_of_le_succ a_step

lemma a_pos (n : ℕ) : 0 < a n := by
  have h := a_mono (Nat.zero_le n)
  change 1 ≤ a n at h
  exact h

lemma a_growth (n : ℕ) (hn : 1 ≤ n) : 3 * a n ≤ a (n+2) := by
  rw [show n+2 = (n+1)+1 by omega, a_rec, sum_range_succ, sum_range_succ,
    coefficient_eq (n+1) (n+1) (by omega), coefficient_eq (n+1) n (by omega)]
  rw [show n+1+1-n = 2 by omega, show n+1+1-(n+1) = 1 by omega, one_mul]
  have := a_step n
  omega

lemma growth_pow (k m : ℕ) (hk : 1 ≤ k) : 3^m * a k ≤ a (k+2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, show k+2*(m+1) = (k+2*m)+2 by omega]
    exact (Nat.mul_le_mul_left 3 ih).trans (a_growth _ (by omega))

noncomputable def envelope (n : ℕ) : ℝ := ∑ k ∈ range (n+1), ((n:ℝ)+1-k) * a k

noncomputable def defect (n : ℕ) : ℝ := envelope n - a (n+1)

lemma defect_sum (n : ℕ) : defect n =
    ∑ k ∈ range (n+1), ((n:ℝ)+1-k-T n k) * a k := by
  rw [defect, a_rec n, envelope]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  ring

lemma coeff_real (n k : ℕ) (hk : k < n+1) :
    ((n+1-k : ℕ) : ℝ) = (n:ℝ)+1-k := by
  rw [Nat.cast_sub (Nat.le_of_lt hk), Nat.cast_add, Nat.cast_one]

lemma defect_nonneg (n : ℕ) : 0 ≤ defect n := by
  rw [defect_sum n]
  apply sum_nonneg
  intro k hk
  have h' : (T n k : ℝ) ≤ (n:ℝ)+1-k := by
    rw [← coeff_real n k (mem_range.mp hk)]
    exact_mod_cast coefficient_le n k
  exact mul_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg _)

lemma defect_bound (n : ℕ) : defect n ≤ ((n:ℝ)+1)^2 * a (n/2) := by
  rw [defect_sum n]
  calc
    _ ≤ ∑ k ∈ range (n+1), ((n:ℝ)+1) * a (n/2) := by
      apply sum_le_sum
      intro k hk
      by_cases h : n ≤ 2*k
      · rw [coefficient_eq n k h, coeff_real n k (mem_range.mp hk), sub_self, zero_mul]
        positivity
      · have hm : (a k : ℝ) ≤ a (n/2) := by
          exact_mod_cast a_mono (by omega : k ≤ n/2)
        have hw : (n:ℝ)+1-k-T n k ≤ (n:ℝ)+1 := by
          linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (T n k)]
        exact mul_le_mul hw hm (Nat.cast_nonneg _) (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

lemma envelope_step (n : ℕ) : envelope (n+1) = envelope n + ∑ k ∈ range (n+2), (a k : ℝ) := by
  rw [envelope, sum_range_succ, sum_range_succ (f := fun k => (a k : ℝ)), envelope, ← add_assoc, ← sum_add_distrib]
  push_cast
  have h : (∑ k ∈ range (n+1), (((n:ℝ)+1+1-k)*a k)) =
      ∑ k ∈ range (n+1), (((n:ℝ)+1-k)*a k + a k) := by
    apply sum_congr rfl
    intro k hk
    ring
  rw [h]
  ring

lemma linear_step (n : ℕ) : (a (n+3) : ℝ) =
    3 * (a (n+2) : ℝ) - (a (n+1) : ℝ) + (2 * defect (n+1) - defect n - defect (n+2)) := by
  have h₀ := envelope_step n
  have h₁ := envelope_step (n+1)
  rw [sum_range_succ] at h₁
  unfold defect
  linarith

lemma scale_bound (n i : ℕ) (hn : 4 ≤ n) (hi : i ≤ 2) :
    defect (n+i) / (a (n+2) : ℝ) ≤ 100 * ((↑(n/4) : ℝ)^2 / 3^(n/4)) := by
  have hp : (0:ℝ) < a (n+2) := by exact_mod_cast a_pos (n+2)
  have hg : (3:ℝ)^(n/4) * a ((n+i)/2) ≤ a (n+2) := by
    exact_mod_cast (growth_pow ((n+i)/2) (n/4) (by omega)).trans
      (a_mono (by omega : (n+i)/2+2*(n/4) ≤ n+2))
  have hs : ((n+i:ℕ):ℝ)+1 ≤ 10 * (↑(n/4):ℝ) := by
    exact_mod_cast (show n+i+1 ≤ 10*(n/4) by omega)
  have hs' : (((n+i:ℕ):ℝ)+1)^2 ≤ (10 * (↑(n/4):ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) hs 2
  have hr : (a ((n+i)/2) : ℝ) / a (n+2) ≤ 1 / 3^(n/4) := by
    apply (div_le_div_iff₀ hp (by positivity)).2
    simpa [mul_comm] using hg
  calc
    _ ≤ (((n+i:ℕ):ℝ)+1)^2 * (a ((n+i)/2) : ℝ) / a (n+2) := by
      exact div_le_div_of_nonneg_right (defect_bound (n+i)) hp.le
    _ ≤ (10 * (↑(n/4):ℝ))^2 * (1 / 3^(n/4)) := by
      rw [mul_div_assoc]
      exact mul_le_mul hs' hr (by positivity) (by positivity)
    _ = _ := by ring

lemma scale_tendsto (i : ℕ) (hi : i ≤ 2) :
    Tendsto (fun n : ℕ => defect (n+i) / (a (n+2) : ℝ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    refine tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨4*k, ?_⟩)
    intro n hn
    change k ≤ n/4
    omega
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 3)).comp hd
  have hlim : Tendsto (fun n : ℕ => 100 * ((↑(n/4) : ℝ)^2 / 3^(n/4))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ht.const_mul (100:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (defect_nonneg (n+i)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    exact scale_bound n i hn hi

noncomputable def err (n : ℕ) : ℝ := (2 * defect (n+1) - defect n - defect (n+2)) / a (n+2)

lemma err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h := (((scale_tendsto 1 (by omega)).const_mul (2:ℝ)).sub
    (scale_tendsto 0 (by omega))).sub (scale_tendsto 2 (by omega))
  change Tendsto (fun n : ℕ => (2 * defect (n+1) - defect n - defect (n+2)) / (a (n+2) : ℝ)) atTop (𝓝 0)
  simpa [sub_div, mul_div_assoc] using h

noncomputable def rat (n : ℕ) : ℝ := (a (n+2) : ℝ) / a (n+1)

lemma rat_ge (n : ℕ) : 1 ≤ rat n := by
  have hp : (0:ℝ) < a (n+1) := by exact_mod_cast a_pos (n+1)
  apply (le_div_iff₀ hp).2
  rw [one_mul]
  exact_mod_cast a_step (n+1)

lemma rat_step (n : ℕ) : rat (n+1) = 3 - 1 / rat n + err n := by
  have hp : (a (n+1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast a_pos (n+1))
  have hq : (a (n+2) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast a_pos (n+2))
  unfold rat err
  change (a (n+3) : ℝ) / a (n+2) = _
  conv_lhs => rw [linear_step n]
  field_simp <;> ring

noncomputable def limval : ℝ := ((1 + Real.sqrt 5) / 2)^2

lemma limval_eq : limval = (3 + Real.sqrt 5) / 2 := by
  unfold limval
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma limval_ge : 2 ≤ limval := by
  rw [limval_eq]
  have hs : 1 ≤ Real.sqrt 5 := by
    by_contra! hh
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  linarith

lemma limval_fixed : 3 - 1 / limval = limval := by
  have hp : limval ≠ 0 := by linarith [limval_ge]
  field_simp
  rw [limval_eq]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma rat_contract (n : ℕ) : |rat (n+1) - limval| ≤ |rat n - limval| / 2 + |err n| := by
  have hp : 0 < rat n := by linarith [rat_ge n]
  have hq : 0 < limval := by linarith [limval_ge]
  have hd : 3 - 1 / rat n - limval = (rat n - limval) / (rat n * limval) := by
    calc
      _ = (3 - 1 / rat n) - (3 - 1 / limval) := by rw [limval_fixed]
      _ = _ := by field_simp <;> ring
  rw [rat_step, show 3 - 1 / rat n + err n - limval = (3 - 1 / rat n - limval) + err n by ring, hd]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div, abs_of_pos (mul_pos hp hq)]
  have hmul : 2 ≤ rat n * limval := by
    simpa using mul_le_mul (rat_ge n) limval_ge (by norm_num : (0:ℝ) ≤ 2) hp.le
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hmul

lemma rat_tendsto : Tendsto rat atTop (𝓝 limval) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 err_tendsto (ε/4) (by positivity)
  have he (m : ℕ) : |rat (N+m) - limval| ≤ ε/2 + |rat N - limval| * (1/2:ℝ)^m := by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hsmall := hN (N+m) (by omega)
      rw [Real.dist_eq, sub_zero] at hsmall
      have hstep := rat_contract (N+m)
      rw [show N+(m+1) = (N+m)+1 by omega, pow_succ]
      linarith
  have hg : Tendsto (fun m : ℕ => |rat N - limval| * (1/2:ℝ)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul |rat N - limval|
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hg (ε/2) (by positivity)
  refine ⟨N+M, ?_⟩
  intro n hn
  let m := n - N
  have hm : N+m=n := by dsimp [m]; omega
  have hm' : M ≤ m := by dsimp [m]; omega
  have hc := hM m hm'
  rw [Real.dist_eq, sub_zero] at hc
  have hc' := (le_abs_self _).trans_lt hc
  have hd := he m
  rw [hm] at hd
  rw [Real.dist_eq]
  linarith

end A168317Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 A168317Proof.rat_tendsto ε hε
  refine ⟨N+1, ?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  exact hN m (by omega)
