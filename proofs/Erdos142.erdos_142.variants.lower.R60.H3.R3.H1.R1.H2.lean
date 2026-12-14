import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1
import Mathlib

/-! A dyadic bound for the sum of logarithmic increments. -/
open Real Finset

private lemma increment (a x L : ℝ) (ha : 0 < a) (hx : 1 ≤ x)
    (hL : log (x + 1) ≤ L) :
    log (x + 1) ^ (1 + a) - log x ^ (1 + a) ≤ (1 + a) * L ^ a / x := by
  have hx' : 0 < x := by linarith
  have hab : log x < log (x+1) := log_lt_log hx' (by linarith)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t ^ (1+a)) (fun t => (1+a)*t^((1+a)-1)) hab
    (continuous_rpow_const (by linarith)).continuousOn
    (fun t _ => hasDerivAt_rpow_const (Or.inr (by linarith)))
  have hc0 := (log_nonneg hx).trans hc.1.le
  have hd : log (x+1) - log x ≤ 1 / x := by
    rw [← log_div (by positivity) hx'.ne']
    have h := log_le_sub_one_of_pos (div_pos (by positivity : 0 < x+1) hx')
    convert h using 1
    field_simp
    ring
  rw [eq_div_iff (sub_pos.mpr hab).ne', add_sub_cancel_left] at he
  have hL0 := hc0.trans (hc.2.le.trans hL)
  rw [← he, div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hc0 (hc.2.le.trans hL) ha.le)
    (by linarith)) hd (sub_nonneg.mpr hab.le) (by positivity)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1.H2 := by
  intro δ D hδ hD
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  let p := 1 + a
  have hp : 0 < p := by dsimp [p]; linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  let K := 3 * D * p / log 2 ^ p
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let g := fun j : ℕ => K * (1 / ((j+1 : ℕ) : ℝ)^p)
  have hs : Summable g := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).2 (summable_one_div_nat_rpow.mpr (show 1 < p by dsimp [p]; linarith))
  refine ⟨∑' j, g j, ?_⟩
  intro B hB
  let idx := fun n : ℕ => Nat.log 2 (n+1)
  rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem idx hn)]
  apply le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum _ (fun j _ => by dsimp [g]; positivity))
  intro j _
  let N : ℕ := 2^(j+1)
  let T := B.filter (fun n => idx n = j)
  let L := log ((N:ℝ)+2)
  have hN : (N:ℝ) = 2*(2:ℝ)^j := by simp [N,pow_succ,mul_comm]
  have hL : 0 < L := log_pos (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  have hu (n : ℕ) (hn : n ∈ T) : n+1 < N := by
    have e := (mem_filter.mp hn).2
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).trans_le (by change 2^(idx n + 1) ≤ 2^(j+1); rw [e])
  have hcard : (T.card : ℝ) ≤ D*((N:ℝ)+1)/L^(1+δ) := by
    apply le_trans _ (hB N)
    exact_mod_cast card_le_card (show T ⊆ B ∩ range N from fun n hn =>
      mem_inter.mpr ⟨(mem_filter.mp hn).1, mem_range.mpr (by have := hu n hn; omega)⟩)
  let w := p * L^a / (2:ℝ)^j
  have hw : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ ≤ ∑ _n ∈ T, w := by
      apply sum_le_sum
      intro n hn
      have e := (mem_filter.mp hn).2
      have hb : (2:ℝ)^j ≤ (n:ℝ)+1 := by
        exact_mod_cast (show 2^j ≤ n+1 by rw [← e]; exact Nat.pow_log_le_self _ (by omega))
      have ht : (n:ℝ)+1 < (N:ℝ) := by exact_mod_cast hu n hn
      have hi := increment a ((n:ℝ)+1) L ha (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
        (log_le_log (by positivity) (by linarith : (n:ℝ)+1+1 ≤ (N:ℝ)+2))
      rw [show (n:ℝ)+1+1 = n+2 by ring] at hi
      exact hi.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hb)
    _ = (T.card : ℝ)*w := by simp
    _ ≤ (D*((N:ℝ)+1)/L^(1+δ))*w := mul_le_mul_of_nonneg_right hcard hw
    _ ≤ 3*D*p/L^p := by
      have he : 1+δ = p+a := by dsimp [p,a]; ring
      rw [he, rpow_add hL]
      dsimp only [w]
      field_simp [ne_of_gt (rpow_pos_of_pos hL p), ne_of_gt (rpow_pos_of_pos hL a)]
      have htwo : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      rw [hN]
      nlinarith [mul_nonneg (mul_nonneg hD.le hp.le) (sub_nonneg.mpr htwo)]
    _ ≤ g j := by
      have hlog : ((j+1:ℕ):ℝ)*log 2 ≤ L := by
        rw [← log_pow]
        apply log_le_log (by positivity)
        dsimp [N]
        push_cast
        linarith
      have hr := rpow_le_rpow (by positivity) hlog hp.le
      rw [mul_rpow (by positivity) hl.le] at hr
      dsimp only [g,K]
      rw [div_mul_div_comm, mul_one]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
