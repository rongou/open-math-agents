import OMAStatements.S_mo_259754
import Mathlib

-- Problem: mo-259754
-- Upstream: https://mathoverflow.net/questions/259754
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology


namespace OMA.Aux_mo_259754
open OMA.S_mo_259754

lemma fac_pos (n : ℕ) : 0 < (n.factorial : ℝ) := by positivity

lemma fac_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := (fac_pos n).ne'

lemma wz_step (m k : ℕ) :
    wzF (m+1) (k+1) - wzF (m+1) k = wzG (m+1) k - wzG m k := by
  unfold wzF wzG
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have bb : 2 * (m+1) + k = (2*m+k+1)+1 := by omega
  have cc : 2 * (m+1) + (k+1) = (2*m+k+1)+2 := by omega
  rw [cc, bb]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    pow_succ]
  field_simp [fac_ne, show (m : ℝ) + 1 ≠ 0 by positivity,
    show (m : ℝ) + 1 + (k + 1) ≠ 0 by positivity,
    show (m : ℝ) + 1 + k ≠ 0 by positivity,
    show (m : ℝ) + 1 + k + 1 ≠ 0 by positivity,
    show (m : ℝ) + k + 1 ≠ 0 by positivity,
    show (2 * (m : ℝ) + k + 1 + 1) ≠ 0 by positivity,
    show (2 * (m : ℝ) + k + 1 + 2) ≠ 0 by positivity] ; ring

lemma choose_real (a b : ℕ) (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a-b).factorial : ℝ)) := by
  have H := Nat.choose_mul_factorial_mul_factorial h
  have H' : (a.choose b : ℝ) * (b.factorial : ℝ) * ((a-b).factorial : ℝ) = (a.factorial : ℝ) := by
    exact_mod_cast H
  apply (eq_div_iff (by positivity)).2
  linarith only [H']

lemma binom_eq (t n : ℕ) :
    (binomDenom (t+1) n : ℝ) =
      (((t+2)*n).factorial : ℝ) / ((n.factorial : ℝ)^2 * ((t*n).factorial : ℝ)) := by
  unfold binomDenom
  push_cast
  rw [choose_real, choose_real]
  · have h1 : (t+1+1)*n-n = (t+1)*n := by rw [Nat.add_mul]; omega
    have h2 : (t+1)*n-n = t*n := by rw [Nat.add_mul]; omega
    rw [h1,h2]
    field_simp [fac_ne]
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.le_mul_of_pos_left _ (by omega)

lemma explicit1 (m : ℕ) : wzAccelTerm 1 (m+1) =
      (5 / 2 : ℝ) * ((-1 : ℝ) ^ m) / ((binomDenom 1 (m+1) : ℝ) * ((m+1 : ℕ) : ℝ) ^ 3) := by
  have h := binom_eq 0 (m+1)
  norm_num at h
  rw [h]
  simp [wzAccelTerm, wzF, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul]
  field_simp [fac_ne]

lemma explicit2 (m : ℕ) : wzAccelTerm 2 (m+1) =
        (1 / 4 : ℝ) * ((-1 : ℝ) ^ m) / ((binomDenom 2 (m+1) : ℝ) * ((m+1 : ℕ) : ℝ) ^ 3) *
          ((56 * ((m+1 : ℕ) : ℝ) ^ 2 - 32 * ((m+1 : ℕ) : ℝ) + 5) / ((2 * ((m+1 : ℕ) : ℝ) - 1) ^ 2)) := by
  have h := binom_eq 1 (m+1)
  norm_num at h
  rw [h]
  simp only [wzAccelTerm, wzF, wzG, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false,
    show 2-1=1 by decide, Nat.one_mul, Finset.sum_range_one, Nat.add_zero]
  rw [show 3 * (m+1) = (2*(m+1)+m)+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (-1 : ℝ) ^ (m+1) = (-1)^m * (-1) from pow_succ _ _]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  field_simp (disch := first | positivity | linarith)
  ring

lemma explicit3 (m : ℕ) : wzAccelTerm 3 (m+1) =
        (1 / 18 : ℝ) * ((-1 : ℝ) ^ m) / ((binomDenom 3 (m+1) : ℝ) * ((m+1 : ℕ) : ℝ) ^ 3) *
          ((5265 * ((m+1 : ℕ) : ℝ) ^ 4 - 7182 * ((m+1 : ℕ) : ℝ) ^ 3 + 3717 * ((m+1 : ℕ) : ℝ) ^ 2 - 828 * ((m+1 : ℕ) : ℝ) + 68) /
            (((3 * ((m+1 : ℕ) : ℝ) - 1) ^ 2) * ((3 * ((m+1 : ℕ) : ℝ) - 2) ^ 2))) := by
  have h := binom_eq 2 (m+1)
  norm_num at h
  rw [h]
  simp only [wzAccelTerm, wzF, wzG, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false,
    show 3-1=2 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
  rw [show 4 * (m+1) = (2*(m+1)+2*m)+1+1 by omega]
  rw [show 2 * (m+1) + (2*m+1) + 1 = (2*(m+1)+2*m)+1+1 by omega]
  rw [show ((2 * (m+1)).factorial : ℝ) = ((2*m+1+1).factorial : ℝ) by congr 2]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (-1 : ℝ) ^ (m+1) = (-1)^m * (-1) from pow_succ _ _]
  have hm := Nat.cast_nonneg (α:=ℝ) m
  field_simp (disch := first | positivity | linarith)
  ring

lemma fac_scale (c n j : ℕ) (hn : 0 < n) :
    (((c*n+j).factorial : ℕ) : ℝ) = ( (c*n).factorial : ℝ) *
      (n:ℝ)^j * ∏ i ∈ Finset.range j, ((c:ℝ) + ((i:ℝ)+1)/(n:ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show c*n+(j+1) = c*n+j+1 by omega, Nat.factorial_succ, Nat.cast_mul, ih,
      pow_succ, Finset.prod_range_succ]
    push_cast
    field_simp
    ring

noncomputable def scaled (c n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range c, ((c:ℝ) + ((i:ℝ)+1)/(n:ℝ))

lemma scaled_pos (c n : ℕ) (hn : 0 < n) : 0 < scaled c n := by
  unfold scaled
  apply Finset.prod_pos
  intro i hi
  positivity

lemma fac_scale_main (c n : ℕ) (hn : 0 < n) :
    ((c*(n+1)).factorial : ℝ) = ((c*n).factorial : ℝ) * (n:ℝ)^c * scaled c n := by
  rw [Nat.mul_add, Nat.mul_one]
  exact fac_scale c n c hn

lemma ratio_eq (t n : ℕ) (hn : 0 < n) :
    (binomDenom (t+1) (n+1) : ℝ) / (binomDenom (t+1) n : ℝ) =
      scaled (t+2) n / (scaled 1 n ^ 2 * scaled t n) := by
  rw [binom_eq, binom_eq, fac_scale_main _ _ hn, fac_scale_main _ _ hn,
    ← Nat.one_mul (n+1), fac_scale_main 1 n hn]
  simp only [Nat.one_mul, pow_one, pow_add]
  have h1 := scaled_pos (t+2) n hn
  have h2 := scaled_pos 1 n hn
  have h3 := scaled_pos t n hn
  field_simp

lemma scaled_limit (c : ℕ) : Tendsto (scaled c) atTop (nhds ((c:ℝ)^c)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H : ∀ i : ℕ, Tendsto (fun n : ℕ => (c:ℝ) + ((i:ℝ)+1)/(n:ℝ)) atTop (nhds (c:ℝ)) := by
    intro i
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul h :
      Tendsto (fun n : ℕ => ((i:ℝ)+1)*(n:ℝ)⁻¹) atTop (nhds (((i:ℝ)+1)*0)))
  change Tendsto (fun n : ℕ => ∏ i ∈ Finset.range c, ((c:ℝ) + ((i:ℝ)+1)/(n:ℝ))) _ _
  simpa using tendsto_finsetProd (Finset.range c) (fun i _ => H i)

lemma base_eq (t : ℕ) : convBase (t+1) = ((t+2:ℕ):ℝ)^(t+2) / (t:ℝ)^t := by
  cases t with
  | zero => norm_num [convBase]
  | succ t =>
    unfold convBase
    rw [if_neg (by omega)]
    push_cast
    congr 2 <;> ring

lemma ratio_limit (t : ℕ) :
    Tendsto (fun n : ℕ => (binomDenom (t+1) (n+1) : ℝ) / (binomDenom (t+1) n : ℝ))
      atTop (nhds (convBase (t+1))) := by
  have ht : (t:ℝ)^t ≠ 0 := by cases t <;> simp; positivity
  have H := (scaled_limit (t+2)).div (((scaled_limit 1).pow 2).mul (scaled_limit t))
      (by simpa only [Nat.cast_one, one_pow, one_mul] using ht)
  change Tendsto (fun n : ℕ => scaled (t+2) n / (scaled 1 n ^ 2 * scaled t n)) _ _ at H
  rw [base_eq]
  apply (show Tendsto (fun n : ℕ => scaled (t+2) n / (scaled 1 n ^ 2 * scaled t n))
      atTop (nhds (((t+2:ℕ):ℝ)^(t+2) / (t:ℝ)^t)) by simpa using H).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ratio_eq t n hn).symm

lemma root_from_ratio (a : ℕ → ℝ) (L : ℝ) (ha : ∀ n, 0 < a n) (hL : 0 < L)
    (h : Tendsto (fun n => a (n+1) / a n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => a n ^ (n:ℝ)⁻¹) atTop (nhds L) := by
  have loglim : Tendsto (fun n => Real.log (a (n+1)) - Real.log (a n)) atTop (nhds (Real.log L)) := by
    have H := (Real.continuousAt_log hL.ne').tendsto.comp h
    exact H.congr (fun n => Real.log_div (ha (n+1)).ne' (ha n).ne')
  have av := loglim.cesaro
  change Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Real.log (a (i+1)) - Real.log (a i))) _ _ at av
  simp only [Finset.sum_range_sub (fun i => Real.log (a i))] at av
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * Real.log (a 0)) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (Real.log (a 0))
  have hav : Tendsto (fun n : ℕ => Real.log (a n) * (n:ℝ)⁻¹) atTop (nhds (Real.log L)) := by
    simpa only [add_zero] using (av.add h0).congr (fun n => by ring)
  simpa only [Function.comp_def, ← Real.rpow_def_of_pos (ha _), Real.exp_log hL] using Real.continuous_exp.continuousAt.tendsto.comp hav

lemma base_pos (t : ℕ) : 0 < convBase (t+1) := by
  rw [base_eq]
  cases t <;> positivity

lemma denom_pos (t n : ℕ) : 0 < (binomDenom (t+1) n : ℝ) := by
  rw [binom_eq]
  positivity

lemma root_limit (t : ℕ) :
    Tendsto (fun n : ℕ => ((binomDenom (t+1) n : ℝ)) ^ ((n : ℝ)⁻¹))
        atTop (nhds (convBase (t+1))) :=
  root_from_ratio _ _ (denom_pos t) (base_pos t) (ratio_limit t)


lemma normalize_base (t : ℕ) (ht : 0 < t) :
    convBase (t+1) / (((t+1:ℕ):ℝ)+1)^2 = (1+2/(t:ℝ))^t := by
  rw [base_eq, pow_add]
  push_cast
  have H : (1+2/(t:ℝ)) = ((t:ℝ)+2)/(t:ℝ) := by field_simp
  rw [H, div_pow]
  field_simp
  ring

lemma base_bounds (s : ℕ) (hs : 2 ≤ s) :
    3 * ((s+1:ℝ)^2) ≤ convBase s ∧ convBase s < Real.exp 2 * ((s+1:ℝ)^2) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t+1 := ⟨s-1, by omega⟩
  have ht : 0 < t := by omega
  have h := normalize_base t ht
  have hl := one_add_mul_le_pow (R:=ℝ) (a:=2/(t:ℝ)) (by linarith [show 0 ≤ 2/(t:ℝ) by positivity]) t
  have hv : 1+(t:ℝ)*(2/(t:ℝ)) = 3 := by field_simp; norm_num
  have hl' : 3 ≤ (1+2/(t:ℝ))^t := by rwa [← hv]
  have he : (1+2/(t:ℝ))^t < Real.exp 2 := by
    have hh := Real.log_lt_sub_one_of_pos (x:=1+2/(t:ℝ)) (by positivity) (by
      have hp : 0 < 2/(t:ℝ) := by positivity
      linarith)
    rw [← Real.exp_log (show 0 < 1+2/(t:ℝ) by positivity), ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    have hp : 0 < (t:ℝ) := by positivity
    calc
      (t:ℝ)*Real.log (1+2/(t:ℝ)) < (t:ℝ)*((1+2/(t:ℝ))-1) := mul_lt_mul_of_pos_left hh hp
      _ = 2 := by field_simp; ring
  rw [← h] at hl' he
  exact ⟨(le_div_iff₀ (by positivity)).mp hl', (div_lt_iff₀ (by positivity)).mp he⟩

lemma normalized_limit :
    Tendsto (fun s : ℕ => convBase s / ((s + 1 : ℝ) ^ 2)) atTop (nhds (Real.exp 2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (Real.tendsto_one_add_div_pow_exp 2).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (normalize_base t ht).symm

lemma nat_log_atTop : Tendsto (fun s : ℕ => Real.log (s:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma inv_nat_limit : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

lemma log_shift_ratio :
    Tendsto (fun s : ℕ => Real.log ((s:ℝ)+1) / Real.log (s:ℝ)) atTop (nhds 1) := by
  have H : Tendsto (fun s : ℕ => Real.log (1 + (s:ℝ)⁻¹)) atTop (nhds 0) := by
    have h : Tendsto (fun s : ℕ => 1 + (s:ℝ)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add inv_nat_limit
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp h
  have K := H.div_atTop nat_log_atTop
  have K' : Tendsto (fun s : ℕ => 1 + Real.log (1 + (s:ℝ)⁻¹) / Real.log (s:ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add K
  apply K'.congr'
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hp : 0 < (s:ℝ) := by positivity
  have hlog : Real.log (s:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<s by omega))).ne'
  rw [show (s:ℝ)+1 = (s:ℝ)*(1+(s:ℝ)⁻¹) by field_simp]
  rw [Real.log_mul hp.ne' (by positivity)]
  field_simp

lemma log_base_ratio :
    Tendsto (fun s : ℕ => Real.log (convBase s) / Real.log (s : ℝ)) atTop (nhds 2) := by
  have H := (Real.continuousAt_log (Real.exp_pos 2).ne').tendsto.comp normalized_limit
  have H' : Tendsto (fun s : ℕ => Real.log (convBase s / ((s:ℝ)+1)^2)) atTop (nhds 2) := by
    simpa [Function.comp_def] using H
  have K := H'.div_atTop nat_log_atTop
  have K' : Tendsto (fun s : ℕ => 2 * (Real.log ((s:ℝ)+1) / Real.log (s:ℝ)) +
      Real.log (convBase s / ((s:ℝ)+1)^2)/Real.log (s:ℝ)) atTop (nhds 2) := by
    simpa using (log_shift_ratio.const_mul 2).add K
  apply K'.congr'
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hb : 0 < convBase s := by
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, s=t+1 := ⟨s-1,by omega⟩
    exact base_pos t
  rw [Real.log_div hb.ne' (by positivity), Real.log_pow]
  ring

lemma log_div_nat_limit :
    Tendsto (fun s : ℕ => Real.log (convBase s) / (s : ℝ)) atTop (nhds 0) := by
  have H : Tendsto (fun s : ℕ => Real.log (s:ℝ) / (s:ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have K : Tendsto (fun s : ℕ => (Real.log (convBase s)/Real.log (s:ℝ))*
      (Real.log (s:ℝ)/(s:ℝ))) atTop (nhds 0) := by simpa using log_base_ratio.mul H
  apply K.congr'
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hlog : Real.log (s:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<s by omega))).ne'
  field_simp

lemma cost_limit : Tendsto (fun s : ℕ => (s : ℝ) / Real.log (convBase s)) atTop atTop := by
  have H : Tendsto (fun s : ℕ => Real.log (convBase s) / (s:ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨log_div_nat_limit, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with s hs
    have hb := (base_bounds s hs).1
    have hp : 1 < convBase s := by
      have hh : 2 ≤ (s:ℝ) := by exact_mod_cast hs
      nlinarith
    exact div_pos (Real.log_pos hp) (by positivity)
  have K := H.inv_tendsto_nhdsGT_zero
  exact K.congr (fun s => by simp [div_eq_mul_inv, mul_comm])

lemma cost_limit2 :
    Tendsto (fun s : ℕ => (2 * ((s : ℝ) - 1)) / Real.log (convBase s)) atTop atTop := by
  have H : Tendsto (fun s : ℕ => 2*(1-(s:ℝ)⁻¹)) atTop (nhds 2) := by
    simpa using ((tendsto_const_nhds (x:=1)).sub inv_nat_limit).const_mul (2:ℝ)
  apply (cost_limit.atTop_mul_pos (by norm_num : (0:ℝ)<2) H).congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp


lemma fac_mul_le (a b : ℕ) :
    (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ((a+b).factorial : ℝ) := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

lemma fac_triple (n k : ℕ) :
    (n.factorial : ℝ)^2 * (k.factorial : ℝ) ≤ ((2*n+k).factorial : ℝ) := by
  rw [pow_two, two_mul]
  exact (mul_le_mul_of_nonneg_right (fac_mul_le n n) (by positivity)).trans (fac_mul_le (n+n) k)

lemma absG (n k : ℕ) : |wzG n k| ≤ ((n+k+1 : ℝ)^3)⁻¹ := by
  unfold wzG
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← one_div]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have H := fac_triple n k
  have hk : (n:ℝ)+k+1 ≤ 2*(n:ℝ)+k+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ = ((n.factorial:ℝ)^2 * k.factorial) * ((n:ℝ)+k+1) * ((n:ℝ)+k+1)^2 := by ring
    _ ≤ ((2*n+k).factorial:ℝ) * (2*(n:ℝ)+k+1) * ((n:ℝ)+k+1)^2 := by gcongr
    _ = _ := by ring

lemma absF_bound (m k : ℕ) (a : ℝ) (ha : 0 < a)
    (h : a * ((m.factorial:ℝ)^2 * k.factorial) ≤ ((2*(m+1)+k).factorial:ℝ)) :
    |wzF (m+1) k| ≤ 5/(2*((m:ℝ)+1)*a) := by
  unfold wzF
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  repeat rw [abs_of_nonneg (show 0 ≤ (_:ℝ) by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hp : 5*((m:ℝ)+1)^2+4*((m:ℝ)+1)*k+(k:ℝ)^2 ≤ 5*((m:ℝ)+1+k)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) k)]
  calc
    _ ≤ ((m.factorial:ℝ)^2 * k.factorial * (5*((m:ℝ)+1+k)^2)) * (2*((m:ℝ)+1)*a) := by gcongr
    _ = (a * ((m.factorial:ℝ)^2*k.factorial)) * (5*(2*((m:ℝ)+1))*((m:ℝ)+1+k)^2) := by ring
    _ ≤ ((2*(m+1)+k).factorial:ℝ) * (5*(2*((m:ℝ)+1))*((m:ℝ)+1+k)^2) := by gcongr
    _ = _ := by ring

lemma absF (m k : ℕ) : |wzF (m+1) k| ≤ 5/2 * (((m:ℝ)+1)^3)⁻¹ := by
  have H := fac_triple (m+1) k
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at H
  have H' : ((m:ℝ)+1)^2 * ((m.factorial:ℝ)^2 * k.factorial) ≤ ((2*(m+1)+k).factorial:ℝ) := by
    convert H using 1
    ring
  calc
    _ ≤ 5/(2*((m:ℝ)+1)*((m:ℝ)+1)^2) := absF_bound m k _ (by positivity) H'
    _ = _ := by field_simp

lemma F_tendsto (m : ℕ) : Tendsto (wzF (m+1)) atTop (nhds 0) := by
  have H : ∀ k : ℕ, |wzF (m+1) k| ≤ (5*(m.factorial:ℝ)^2/(2*((m:ℝ)+1)))/((k:ℝ)+1) := by
    intro k
    have H := Nat.factorial_le (show k+1 ≤ 2*(m+1)+k by omega)
    have H' : ((k:ℝ)+1)*(k.factorial:ℝ) ≤ ((2*(m+1)+k).factorial:ℝ) := by
      rw [Nat.factorial_succ] at H
      exact_mod_cast H
    have H'' : (((k:ℝ)+1)/(m.factorial:ℝ)^2) * ((m.factorial:ℝ)^2*k.factorial) ≤
        ((2*(m+1)+k).factorial:ℝ) := by
      convert H' using 1
      field_simp
    calc
      _ ≤ 5/(2*((m:ℝ)+1)*(((k:ℝ)+1)/(m.factorial:ℝ)^2)) := absF_bound m k _ (by positivity) H''
      _ = _ := by field_simp
  have h : Tendsto (fun k : ℕ => ((k:ℝ)+1)) atTop atTop :=
    by simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun k : ℕ => (5*(m.factorial:ℝ)^2/(2*((m:ℝ)+1)))/((k:ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h
  have Hlim := squeeze_zero (fun k => abs_nonneg (wzF (m+1) k)) H h'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using Hlim)


noncomputable def pterm (k : ℕ) : ℝ := (((k:ℝ)+1)^3)⁻¹

lemma pterm_sum : Summable pterm := by
  have H := Real.summable_one_div_nat_pow.mpr (show 1 < (3:ℕ) by decide)
  have H' := (summable_nat_add_iff 1).mpr H
  change Summable (fun k : ℕ => (((k:ℝ)+1)^3)⁻¹)
  simpa [one_div] using H'

lemma pterm_pos (k : ℕ) : 0 ≤ pterm k := by unfold pterm; positivity

lemma pterm_mono {a b : ℕ} (hab : a ≤ b) : pterm b ≤ pterm a := by
  unfold pterm
  have H : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  apply inv_anti₀ (by positivity)
  gcongr

lemma absG_le (n k : ℕ) : |wzG n k| ≤ pterm (n+k) := by
  simpa [pterm] using absG n k

lemma G_shift_summable (n k : ℕ) : Summable (fun i : ℕ => wzG n (k+i)) := by
  apply Summable.of_norm_bounded pterm_sum
  intro i
  rw [Real.norm_eq_abs]
  exact (absG_le n (k+i)).trans (pterm_mono (by omega))

noncomputable def tailG (n k : ℕ) : ℝ := ∑' i : ℕ, wzG n (k+i)

lemma tailG_step (m k : ℕ) : tailG m k = wzF (m+1) k + tailG (m+1) k := by
  have H : ∀ N : ℕ, (∑ i ∈ Finset.range N, wzG m (k+i)) -
      (∑ i ∈ Finset.range N, wzG (m+1) (k+i)) =
      wzF (m+1) k - wzF (m+1) (k+N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h := wz_step m (k+N)
      rw [← Nat.add_assoc]
      linarith only [ih,h]
  have h1 := (G_shift_summable m k).tendsto_sum_tsum_nat
  have h2 := (G_shift_summable (m+1) k).tendsto_sum_tsum_nat
  have h3 : Tendsto (fun N : ℕ => wzF (m+1) (k+N)) atTop (nhds 0) := by
    simpa only [Nat.add_comm k, Function.comp_def] using (F_tendsto m).comp (tendsto_add_atTop_nat k)
  have h4 := (tendsto_const_nhds (x:=wzF (m+1) k)).sub h3
  have h5 := tendsto_nhds_unique ((h1.sub h2).congr H) h4
  unfold tailG
  linarith only [h5]

lemma tailG_shift (n k t : ℕ) :
    tailG n k = (∑ j ∈ Finset.range t, wzG n (k+j)) + tailG n (k+t) := by
  have H := (G_shift_summable n k).sum_add_tsum_nat_add t
  unfold tailG
  rw [← H]
  congr 1
  apply tsum_congr
  intro i
  congr 1
  omega

lemma tailG_bound (n k : ℕ) :
    |tailG n k| ≤ ∑' i : ℕ, pterm (i+n) := by
  have H : Summable (fun i : ℕ => pterm (i+n)) := (summable_nat_add_iff n).mpr pterm_sum
  have H' : Summable (fun i : ℕ => ‖wzG n (k+i)‖) := (G_shift_summable n k).norm
  have H'' : ∀ i : ℕ, ‖wzG n (k+i)‖ ≤ pterm (i+n) := by
    intro i
    rw [Real.norm_eq_abs]
    exact (absG_le n (k+i)).trans (pterm_mono (by omega))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm H').trans (H'.tsum_le_tsum H'' H)

lemma ptail_limit : Tendsto (fun n : ℕ => ∑' i : ℕ, pterm (i+n)) atTop (nhds 0) := by
  have H := (tendsto_const_nhds (x:=∑' i : ℕ, pterm i)).sub pterm_sum.tendsto_sum_tsum_nat
  have he : ∀ n : ℕ, (∑' i : ℕ, pterm i) - (∑ i ∈ Finset.range n, pterm i) =
      ∑' i : ℕ, pterm (i+n) := by
    intro n
    linarith only [pterm_sum.sum_add_tsum_nat_add n]
  simpa only [sub_self] using H.congr he

lemma residual_limit (t : ℕ) : Tendsto (fun n : ℕ => tailG n (t*n)) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => tailG_bound n (t*n)) ptail_limit

lemma accel_summable (t : ℕ) : Summable (fun n : ℕ => wzAccelTerm (t+1) (n+1)) := by
  apply Summable.of_norm_bounded (pterm_sum.mul_left (5/2 + (t:ℝ)))
  intro n
  rw [Real.norm_eq_abs]
  simp only [wzAccelTerm, Nat.add_sub_cancel]
  calc
    _ ≤ |wzF (n+1) (t*n)| + |∑ j ∈ Finset.range t, wzG (n+1) (t*n+j)| := abs_add_le _ _
    _ ≤ 5/2 * pterm n + ∑ j ∈ Finset.range t, |wzG (n+1) (t*n+j)| := by
      exact add_le_add (absF n (t*n)) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 5/2 * pterm n + ∑ _j ∈ Finset.range t, pterm n := by
      gcongr with j hj
      exact (absG_le (n+1) (t*n+j)).trans (pterm_mono (by omega))
    _ = _ := by simp; ring

lemma accel_path (t n : ℕ) :
    (∑ i ∈ Finset.range n, wzAccelTerm (t+1) (i+1)) + tailG n (t*n) = tailG 0 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := tailG_step n (t*n)
    have h2 := tailG_shift (n+1) (t*n) t
    simp only [wzAccelTerm, Nat.add_sub_cancel, Nat.mul_succ] at ih ⊢
    linarith only [ih, h1, h2]

lemma initial_tail : tailG 0 0 = ∑' k : ℕ, ((k+1:ℝ)^3)⁻¹ := by
  unfold tailG
  apply tsum_congr
  intro k
  simp [wzG, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul]
  field_simp [fac_ne]

lemma accel_hasSum (t : ℕ) :
    HasSum (fun n : ℕ => wzAccelTerm (t+1) (n+1)) (∑' k : ℕ, ((k+1:ℝ)^3)⁻¹) := by
  have H := accel_summable t
  have h := H.tendsto_sum_tsum_nat.add (residual_limit t)
  have h' := h.congr (accel_path t)
  have h'' := tendsto_nhds_unique h' tendsto_const_nhds
  rw [add_zero, initial_tail] at h''
  rw [← h'']
  exact H.hasSum

end OMA.Aux_mo_259754

open OMA.Aux_mo_259754 OMA.S_mo_259754 in
theorem OMA.solution : type_of% @OMA.S_mo_259754.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, normalized_limit, log_base_ratio⟩,
    cost_limit, cost_limit2⟩
  · intro n hn k
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1,by omega⟩
    simpa only [Nat.add_sub_cancel] using wz_step m k
  · intro s hs
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t+1 := ⟨s-1,by omega⟩
    exact accel_hasSum t
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1,by omega⟩
    simpa only [Nat.add_sub_cancel] using explicit1 m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1,by omega⟩
    simpa only [Nat.add_sub_cancel] using explicit2 m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1,by omega⟩
    simpa only [Nat.add_sub_cancel] using explicit3 m
  · intro s hs
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, s=t+1 := ⟨s-1,by omega⟩
    exact ratio_limit t
  · intro s hs
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, s=t+1 := ⟨s-1,by omega⟩
    exact root_limit t
  · norm_num [convBase]
  · exact base_bounds
