import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A constant-width endpoint window for long A230718 suffixes. The
geometric ratio uses the actual endpoint, not a shifted endpoint. A
second-order error bound and its geometric second moment keep the total
error O(1/n), which suffices for a bounded number of integer endpoints. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R10

open Finset

private noncomputable def step (N : ℕ) : ℝ := ((N:ℝ)-1)/N
private noncomputable def ratio (N j : ℕ) : ℝ := ((N:ℝ)-j)/N

private theorem ratio_nonneg {N j : ℕ} (hj : j ≤ N) : 0 ≤ ratio N j := by
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)

private theorem step_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ step N := by
  simpa [ratio,step] using (ratio_nonneg (j := 1) hN)

private theorem step_pos {N : ℕ} (hN : 2 ≤ N) : 0 < step N := by
  unfold step
  exact div_pos (sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))) (by positivity)

private theorem step_lt_one {N : ℕ} (hN : 0 < N) : step N < 1 := by
  unfold step
  apply (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  linarith

private theorem ratio_gap (N M j : ℕ) (hN : 0 < N) (hM : 0 < M) :
    ratio N (j+1) - ratio N j * step M = ((N:ℝ)-j-M)/((N:ℝ)*M) := by
  unfold ratio step
  push_cast
  field_simp
  ring

private theorem ratio_upper {N : ℕ} (hN : 0 < N) (j : ℕ) : ratio N j ≤ step N ^ j := by
  induction j with
  | zero => simp [ratio, Nat.ne_of_gt hN]
  | succ j ih =>
    rw [pow_succ]
    have hg := ratio_gap N N j hN hN
    have hh : ((N:ℝ)-j-N)/((N:ℝ)*N) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact (by linarith : ratio N (j+1) ≤ ratio N j * step N).trans
      (mul_le_mul_of_nonneg_right ih (step_nonneg hN))

private theorem geom_identity (r : ℝ) (L : ℕ) :
    (1-r)*(∑ j ∈ range L, r^(j+1)) = r-r^(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ r (L+1)]
    ring

private theorem normalized_sum {n k N : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ j ∈ range (N-k), ratio N (j+1)^n) = 1 := by
  have hnz : (N:ℝ)^n ≠ 0 := by positivity
  have hsR : (∑ i ∈ Ico k N, (i:ℝ)^n) = (N:ℝ)^n := by exact_mod_cast hs
  have hrev : (∑ j ∈ range (N-k), ((N:ℝ)-(j+1:ℕ))^n) = (N:ℝ)^n := by
    rw [← hsR, sum_Ico_eq_sum_range, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    have he : N-(N-k-1-j+1) = k+j := by omega
    congr 1
    rw [← Nat.cast_sub (by omega : N-k-1-j+1 ≤ N), he]
  unfold ratio
  simp only [div_pow, ← sum_div, hrev, div_self hnz]

/-- An endpoint crosses the half-power threshold when its final summand
exceeds half the endpoint power. -/
private def Crosses (n N : ℕ) : Prop := 2*(N-1)^n > N^n

private theorem crosses_iff {n N : ℕ} (hN : 0 < N) :
    Crosses n N ↔ 1 < 2*step N^n := by
  have hNp : 0 < (N:ℝ)^n := by positivity
  unfold Crosses step
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hNp, one_mul]
  have hval : ((N:ℝ)-1) = ((N-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hval]
  exact_mod_cast (show N^n < 2*(N-1)^n ↔ N^n < 2*(N-1)^n from Iff.rfl)

/-- Every solution lies above the half-power threshold, independently of
the exponent's parity or any congruence restrictions. -/
private theorem crosses_of_eq {n k N : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : Crosses n N := by
  let r := step N^n
  have hr : 0 < r := pow_pos (step_pos hN) _
  have hrle : r ≤ 1 := pow_le_one₀ (step_pos hN).le (step_lt_one (by omega)).le
  have hsum : 1 ≤ ∑ j ∈ range (N-k), r^(j+1) := by
    rw [← normalized_sum (by omega) hk hs]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    have hu := pow_le_pow_left₀ (ratio_nonneg (show j+1 ≤ N by omega))
      (ratio_upper (by omega : 0 < N) (j+1)) n
    simpa [r, ← pow_mul, Nat.mul_comm] using hu
  have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hrle)
  rw [geom_identity, mul_one] at hh
  have hpos := pow_pos hr (N-k+1)
  exact (crosses_iff (by omega)).mpr (by change 1 < 2*r; linarith)

/-- The universal lower bound N > n / log 2, without a length hypothesis. -/
private theorem logarithmic_endpoint_lower {n k N : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (n:ℝ) < (N:ℝ)*Real.log 2 := by
  have hc := (crosses_iff (by omega)).mp (crosses_of_eq hN hk hs)
  have he : step N ≤ Real.exp (-(1/(N:ℝ))) := by
    have hh := Real.add_one_le_exp (-(1/(N:ℝ)))
    have hh' : step N = 1-1/(N:ℝ) := by
      unfold step
      field_simp
    linarith
  have hh := pow_le_pow_left₀ (step_pos hN).le he n
  rw [← Real.exp_nat_mul] at hh
  have hhalf : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  have hl := Real.exp_lt_exp.mp (show Real.exp (-Real.log 2) <
      Real.exp ((n:ℝ)*(-(1/(N:ℝ)))) from by rw [hhalf]; linarith)
  have hl' : (n:ℝ)/(N:ℝ) < Real.log 2 := by rw [mul_neg, mul_one_div] at hl; linarith
  simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mp hl'

private theorem step_pow_le_three_fourths {n M : ℕ}
    (hM : 2 ≤ M) (hbound : M ≤ 3*n) : step M^n ≤ 3/4 := by
  have hden : 0 < (M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
  have hr : 0 < step M^n := pow_pos (step_pos hM) _
  have h1 : (1:ℝ)/3 ≤ (n:ℝ)/((M:ℝ)-1) := by
    apply (le_div_iff₀ hden).mpr
    have hm : (M:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hbound
    linarith
  have hnon : 0 ≤ (1:ℝ)/((M:ℝ)-1) := by positivity
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1/((M:ℝ)-1)) n
  rw [show (1:ℝ)+1/((M:ℝ)-1) = (step M)⁻¹ by
    unfold step; rw [inv_div]; field_simp; ring, inv_pow] at hb
  have hfac : (4:ℝ)/3 ≤ 1+(n:ℝ)*(1/((M:ℝ)-1)) := by rwa [mul_one_div, show (4:ℝ)/3 = 1+1/3 by norm_num, add_le_add_iff_left]
  have hh := (le_inv_mul_iff₀ hr).mp (by simpa [one_div] using hfac.trans hb :
    (4:ℝ)/3 ≤ (step M^n)⁻¹ * 1)
  linarith

private theorem threshold_growth {n B M : ℕ}
    (hn : 0 < n) (hB : 2 ≤ B) (hBM : B < M) (hMn : M ≤ 3*n)
    (hcross : Crosses n B) : ((M:ℝ)-B)/(9*(n:ℝ)) < 2*step M^n-1 := by
  let z : ℝ := ((M:ℝ)-B)/((M:ℝ)*((B:ℝ)-1))
  have hB1 : 0 < (B:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < B by omega))
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hn0 : 0 < (n:ℝ) := by positivity
  have hz0 : 0 ≤ z := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hBM.le)) (mul_nonneg hM0.le hB1.le)
  have hz : step M = step B * (1+z) := by
    dsimp [step,z]
    field_simp
    ring
  have hB' := (crosses_iff (by omega)).mp hcross
  have hbern := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ z) n
  have hpos : 0 < (1+z)^n := pow_pos (by linarith) _
  have hmul := mul_lt_mul_of_pos_right hB' hpos
  have hgap : (n:ℝ)*z < 2*step M^n-1 := by
    rw [hz,mul_pow]
    nlinarith only [hbern, hmul]
  have hden : (M:ℝ)*((B:ℝ)-1) ≤ (3*(n:ℝ))*(3*(n:ℝ)) := by
    have hm : (M:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hMn
    have hb : (B:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast (show B ≤ 3*n by omega)
    exact mul_le_mul hm (by linarith) hB1.le (by positivity)
  have hcore : ((M:ℝ)-B)/(9*(n:ℝ)) ≤ (n:ℝ)*z := by
    dsimp [z]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (mul_pos hM0 hB1)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 9*(n:ℝ))).mpr
    have hh := mul_le_mul_of_nonneg_left hden
      (sub_nonneg.mpr (by exact_mod_cast hBM.le : (B:ℝ) ≤ M))
    nlinarith only [hh]
  exact hcore.trans_lt hgap

/-- A sufficient length, logarithmic in the exponent, for the explicit window. -/
private def windowSize (n : ℕ) : ℕ := 3*(Nat.log 2 (9*n)+1)

private theorem small_at_windowSize {n : ℕ} (hn : 0 < n) :
    (3/4:ℝ)^(windowSize n+1) ≤ 1/(9*(n:ℝ)) := by
  let v := Nat.log 2 (9*n)+1
  have hv : (9:ℝ)*n < (2:ℝ)^v := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (9*n))
  have h₁ : (3/4:ℝ)^(windowSize n+1) ≤ (3/4:ℝ)^(3*v) := by
    rw [show windowSize n = 3*v by rfl, pow_succ]
    nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (3*v)]
  have h₂ : (3/4:ℝ)^(3*v) ≤ (1/2:ℝ)^v := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (1/2:ℝ)^v ≤ 1/(9*(n:ℝ)) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hv.le
  exact h₁.trans (h₂.trans h₃)

private theorem bernoulli_step {N j : ℕ} (hN : 0 < N) : ratio N j ≤ step N^j := ratio_upper hN j

private theorem ratio_quad {N : ℕ} (hN : 0 < N) (j : ℕ) :
    step N^j - ratio N j ≤ (j:ℝ)*((j:ℝ)-1)/(2*(N:ℝ)^2) := by
  let x : ℝ := 1/(N:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : step N = 1-x := by dsimp [step,x]; field_simp
  have hb (j : ℕ) : ratio N j = 1-(j:ℝ)*x := by
    dsimp [ratio,x]
    field_simp
  rw [ha,hb]
  have hcoef : 1/(2*(N:ℝ)^2) = x^2/2 := by dsimp [x]; field_simp
  rw [div_eq_mul_inv, ← one_div, hcoef]
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : 0 ≤ 1-x := ha ▸ step_nonneg hN
    have hmul := mul_le_mul_of_nonneg_right ih h₀
    have hj : 0 ≤ (j:ℝ)*((j:ℝ)-1) := by
      by_cases hjz : j = 0
      · simp [hjz]
      · exact mul_nonneg (by positivity)
          (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ j by omega)))
    have hh := mul_nonneg hj (pow_nonneg hx 3)
    push_cast
    rw [pow_succ]
    nlinarith only [hmul,hh]

private theorem step_pow_ge_quarter {N j : ℕ} (hN : 2 ≤ N) (hj : j < N) :
    1/4 ≤ step N^j := by
  have hhalf (m : ℕ) (hm : 2*m ≤ N) : 1/2 ≤ step N^m := by
    refine le_trans ?_ (bernoulli_step (by omega))
    unfold ratio
    apply (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    have hh : 2*(m:ℝ) ≤ N := by exact_mod_cast hm
    linarith
  have h₁ := hhalf (j/2) (by omega)
  have h₂ := hhalf (j-j/2) (by omega)
  have hh := mul_le_mul h₁ h₂ (by norm_num : (0:ℝ)≤1/2) (pow_nonneg (step_nonneg (by omega)) _)
  rw [← pow_add, show j/2+(j-j/2)=j by omega] at hh
  norm_num at hh ⊢
  exact hh

private theorem pow_error {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    b^(m+1)-a^(m+1) ≤ (m+1:ℕ)*(b-a)*b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (ha.trans hab)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (m+1))
      (sub_nonneg.mpr hab)
    calc
      _ = b*(b^(m+1)-a^(m+1))+(b-a)*a^(m+1) := by
        rw [pow_succ b (m+1), pow_succ a (m+1)]
        ring
      _ ≤ b*((m+1:ℕ)*(b-a)*b^m)+(b-a)*b^(m+1) := add_le_add h₁ h₂
      _ = _ := by
        push_cast
        rw [pow_succ b m]
        ring

private theorem weighted_term_error {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j < N) :
    (step N^n)^j - ratio N j^n ≤
      (2*(n:ℝ)/(N:ℝ)^2)*((j:ℝ)*((j:ℝ)-1)*(step N^n)^j) := by
  let a := ratio N j
  let b := step N^j
  have hab : a ≤ b := ratio_upper (by omega) _
  have ha : 0 ≤ a := ratio_nonneg hj.le
  have hb : 1/4 ≤ b := step_pow_ge_quarter hN hj
  have hc := ratio_quad (by omega : 0 < N) j
  change b-a ≤ _ at hc
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp := pow_error ha hab m
  have hm : b^m ≤ 4*b^(m+1) := by
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg (ha.trans hab) m)
    linarith only [hmul]
  have hcn : 0 ≤ (j:ℝ)*((j:ℝ)-1)/(2*(N:ℝ)^2) := (sub_nonneg.mpr hab).trans hc
  have ht := mul_le_mul hc hm (pow_nonneg (ha.trans hab) m) hcn
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ ((m+1:ℕ):ℝ) by positivity)
  have hr : (step N^(m+1))^j = b^(m+1) := by
    dsimp [b]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hr]
  change b^(m+1)-a^(m+1) ≤ _
  rw [← mul_assoc] at ht'
  refine hp.trans (ht'.trans_eq ?_)
  push_cast
  ring

private noncomputable def geom0 (r : ℝ) (J : ℕ) : ℝ := ∑ j ∈ range J, r^j
private noncomputable def geom1 (r : ℝ) (J : ℕ) : ℝ := ∑ j ∈ range J, (j:ℝ)*r^j
private noncomputable def geom2 (r : ℝ) (J : ℕ) : ℝ := ∑ j ∈ range J, (j:ℝ)*((j:ℝ)-1)*r^j

private theorem geom0_eq (r : ℝ) (J : ℕ) : (1-r)*geom0 r J = 1-r^J := by
  induction J with
  | zero => simp [geom0]
  | succ J ih =>
    rw [show geom0 r (J+1) = geom0 r J+r^J by simp [geom0,sum_range_succ], mul_add, ih, pow_succ]
    ring

private theorem geom1_eq (r : ℝ) (J : ℕ) :
    (1-r)*geom1 r J = r*geom0 r J-(J:ℝ)*r^J := by
  induction J with
  | zero => simp [geom0,geom1]
  | succ J ih =>
    rw [show geom1 r (J+1) = geom1 r J+(J:ℝ)*r^J by simp [geom1,sum_range_succ],
      show geom0 r (J+1) = geom0 r J+r^J by simp [geom0,sum_range_succ], mul_add, ih, pow_succ]
    push_cast
    ring

private theorem geom2_eq (r : ℝ) (J : ℕ) :
    (1-r)*geom2 r J = 2*r*geom1 r J-(J:ℝ)*((J:ℝ)-1)*r^J := by
  induction J with
  | zero => simp [geom1,geom2]
  | succ J ih =>
    rw [show geom2 r (J+1) = geom2 r J+(J:ℝ)*((J:ℝ)-1)*r^J by simp [geom2,sum_range_succ],
      show geom1 r (J+1) = geom1 r J+(J:ℝ)*r^J by simp [geom1,sum_range_succ], mul_add, ih, pow_succ]
    push_cast
    ring

private theorem geom2_bound {r : ℝ} (hr : 0 ≤ r) (hrlt : r < 1) (J : ℕ) :
    (1-r)*geom2 r J ≤ 2*(r/(1-r))^2 := by
  have hd : 0 < 1-r := sub_pos.mpr hrlt
  have h₀ : geom0 r J ≤ 1/(1-r) := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm, geom0_eq]
    linarith [pow_nonneg hr J]
  have h₁ : geom1 r J ≤ r/(1-r)^2 := by
    apply (le_div_iff₀ (pow_pos hd 2)).mpr
    rw [pow_two, ← mul_assoc, mul_comm (geom1 r J) (1-r), geom1_eq]
    have h := mul_le_mul_of_nonneg_left h₀ hr
    have h' : (J:ℝ)*r^J ≥ 0 := by positivity
    have h'' : r*geom0 r J-(J:ℝ)*r^J ≤ r/(1-r) := by rw [mul_one_div] at h; linarith
    have hh := mul_le_mul_of_nonneg_right h'' hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at hh
  rw [geom2_eq]
  have hcoef : 0 ≤ (J:ℝ)*((J:ℝ)-1) := by
    by_cases h : J = 0
    · simp [h]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ J by omega)))
  have ht := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*r by positivity)
  have hh : 2*r*(r/(1-r)^2) = 2*(r/(1-r))^2 := by rw [div_pow]; ring
  rw [hh] at ht
  linarith [mul_nonneg hcoef (pow_nonneg hr J)]

private theorem weighted_geo_bound {n k N J : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (hk : 1 ≤ k) (hkN : k ≤ N) (hJ : J ≤ N-k) (hp : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    2*step N^n-1 ≤ (step N^n)^(J+1) +
      (4*(n:ℝ)/(N:ℝ)^2)*(step N^n/(1-step N^n))^2 := by
  let r := step N^n
  change 2*r-1 ≤ r^(J+1) + _
  have hr : 0 ≤ r := pow_nonneg (step_nonneg (by omega)) _
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hn (by omega) hp
  have hu : r ≤ 3/4 := step_pow_le_three_fourths (by omega) hbound
  have hrlt : r < 1 := by linarith
  let c : ℝ := 2*(n:ℝ)/(N:ℝ)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnorm := normalized_sum (by omega) hkN hs
  have hsubs : (∑ j ∈ range J, ratio N (j+1)^n) ≤ 1 := by
    rw [← hnorm]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hJ)
      (fun j hj _ => pow_nonneg (ratio_nonneg (by have := mem_range.mp hj; omega)) _)
  have hErr : (∑ j ∈ range J, (r^(j+1) - ratio N (j+1)^n)) ≤ c*geom2 r (J+1) := by
    rw [geom2, mul_sum, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    exact weighted_term_error (by omega) hn (by omega : j+1 < N)
  have hg : (∑ j ∈ range J, r^(j+1)) ≤ 1+c*geom2 r (J+1) := by
    rw [sum_sub_distrib] at hErr
    linarith
  have hgm := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hrlt.le)
  rw [geom_identity] at hgm
  have ho := mul_le_mul_of_nonneg_left (geom2_bound hr hrlt (J+1)) hc
  change 2*r-1 ≤ r^(J+1)+(4*(n:ℝ)/(N:ℝ)^2)*(r/(1-r))^2
  have hh : r-r^(J+1) ≤ (1-r)+c*((1-r)*geom2 r (J+1)) :=
    hgm.trans_eq (by ring)
  have hh' := hh.trans (add_le_add (le_refl (1-r)) ho)
  have heq : c*(2*(r/(1-r))^2) = (4*(n:ℝ)/(N:ℝ)^2)*(r/(1-r))^2 := by
    dsimp [c]
    ring
  rw [heq] at hh'
  linarith only [hh']

/-- Long witnesses lie in a fixed endpoint window. Its width is at most
28 once the exponent reaches 200. -/
theorem constant_endpoint_window {n k N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (hk : 1 ≤ k) (hkN : k ≤ N) (hp : (N-1)^n+(N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+160 ∧ (200 ≤ n → N < B+28)) := by
  classical
  have hc := crosses_of_eq (by omega) hkN hs
  let ex : ∃ B, Crosses n B := ⟨N,hc⟩
  let B := Nat.find ex
  have hb : Crosses n B := Nat.find_spec ex
  have hB : 2 ≤ B := by
    by_contra! hl
    have h : B = 0 ∨ B = 1 := by omega
    rcases h with hz|ho
    · simp [Crosses,hz,zero_pow hn.ne'] at hb
    · simp [Crosses,ho,zero_pow hn.ne'] at hb
  refine ⟨B,Nat.find_min' ex hc,hb,fun b h => Nat.find_min ex h,fun h => ?_⟩
  let r := step N^n
  have hNb := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hn (by omega) hp
  have hu : r ≤ 3/4 := step_pow_le_three_fourths (by omega : 2 ≤ N) hNb
  have hr : 0 ≤ r := pow_nonneg (step_nonneg (by omega)) _
  have hrD : 0 < 1-r := by linarith
  have hpow := weighted_geo_bound hn hN hk hkN h hp hs
  change 2*r-1 ≤ r^(windowSize n+1)+(4*(n:ℝ)/(N:ℝ)^2)*(r/(1-r))^2 at hpow
  have ht := (pow_le_pow_left₀ hr hu (windowSize n+1)).trans (small_at_windowSize hn)
  have hnR : 0 < (n:ℝ) := by positivity
  have hN0 : 0 < (N:ℝ) := by positivity
  have hlo := logarithmic_endpoint_lower (by omega) hkN hs
  have hlog : Real.log 2 ≤ (7/10:ℝ) := by linarith [Real.log_two_lt_d9]
  have hlin : (n:ℝ) ≤ (7/10:ℝ)*N := (le_of_lt hlo).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hlog hN0.le)
  have hsq := pow_le_pow_left₀ hnR.le hlin 2
  have herror : 4*(n:ℝ)/(N:ℝ)^2 ≤ (49/25:ℝ)/n := by
    apply (div_le_div_iff₀ (pow_pos hN0 2) hnR).mpr
    nlinarith only [hsq]
  have hcut (z : ℝ) (hz : r/(1-r) ≤ z) :
      2*r-1 ≤ (1/9+(49/25)*z^2)/(n:ℝ) := by
    have hsq' := pow_le_pow_left₀ (div_nonneg hr hrD.le) hz 2
    have hm := mul_le_mul herror hsq' (sq_nonneg _) (by positivity : 0 ≤ (49/25:ℝ)/n)
    have htail' : r^(windowSize n+1) ≤ (1/9:ℝ)/(n:ℝ) := by
      simpa only [div_div] using ht
    calc
      _ ≤ (1/9:ℝ)/n + ((49/25:ℝ)/n)*z^2 := hpow.trans (add_le_add htail' hm)
      _ = _ := by ring
  have hg (C : ℕ) (hC : 0 < C) (htop : 2*r-1 < (C:ℝ)/(9*(n:ℝ))) : N < B+C := by
    by_contra! hbad
    have hg' := threshold_growth hn hB (by omega : B < N) hNb hb
    have hdelta : (C:ℝ) ≤ (N:ℝ)-B := by
      have hh : ((B+C:ℕ):ℝ) ≤ N := by exact_mod_cast hbad
      push_cast at hh
      linarith
    have hdl := div_le_div_of_nonneg_right hdelta (show 0 ≤ (9*(n:ℝ)) by positivity)
    exact (not_lt_of_ge (hdl.trans hg'.le)) htop
  have h160 : 2*r-1 < 160/(9*(n:ℝ)) := by
    have ht' := hcut 3 ((div_le_iff₀ hrD).mpr (by linarith))
    refine ht'.trans_lt ?_
    rw [← div_div]
    exact div_lt_div_of_pos_right (by norm_num) hnR
  refine ⟨hg 160 (by decide) h160,fun hn200 => ?_⟩
  have hn200R : (200:ℝ) ≤ n := by exact_mod_cast hn200
  have hu' : r ≤ (11/20:ℝ) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < (9:ℝ)*n)).mp h160
    by_contra! hbad
    have hf := mul_lt_mul_of_pos_right (show (1/10:ℝ) < 2*r-1 by linarith)
      (show 0 < (9:ℝ)*n by positivity)
    linarith only [hf,hh,hn200R]
  have ht' := hcut (11/9) ((div_le_iff₀ hrD).mpr (by linarith))
  refine hg 28 (by decide) (ht'.trans_lt ?_)
  rw [← div_div]
  exact div_lt_div_of_pos_right (by norm_num) hnR

private def WindowObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    (n:ℝ) < (N:ℝ)*Real.log 2 ∧
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+160 ∧ (200 ≤ n → N < B+28))

def H1 : Prop := WindowObstruction

theorem window_test : H1 := by
  intro n k N hn hN hk hp hs
  have hh := (mem_Icc.mp hk).2
  exact ⟨logarithmic_endpoint_lower (by omega) (by omega) hs,
    constant_endpoint_window (by omega) hN (mem_Icc.mp hk).1 (by omega) hp hs⟩

def H2 : Prop :=
  WindowObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (n:ℝ) < (N:ℝ)*Real.log 2 ∧
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+160 ∧ (200 ≤ n → N < B+28))

-- Parent endpoint bound and divisibility reduction: @ArtemCherbaev.
theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  intro htest hsearch
  obtain ⟨n,N,k,hn,hN,hk,hp,he,_⟩ := hsearch htest
  refine ⟨n,N,k,hn,hN,hk,hp,?_⟩
  intro p hmem
  obtain ⟨hp',_,hN0⟩ := Nat.mem_primeFactors.mp hmem
  rw [he]
  apply (hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hN0)).mpr
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- With the parent prefix bound, already proved separately, the restriction
does not discard any possible solution. -/
theorem restricted_witness_iff (hprefix : OMA.R_OeisA230718_conjecture_R1.H2) :
    H2 ↔ OMA.R_OeisA230718_conjecture_R1.H1 := by
  refine ⟨main window_test, ?_⟩
  rintro ⟨n,N,k,hn,hN,hk,hpair,hd⟩ htest
  let S := ∑ i ∈ Ico k N, i^n
  have ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < S := lt_of_lt_of_le (pow_pos (by omega : 0 < k) n)
    (single_le_sum (fun i _ => Nat.zero_le (i^n)) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hpre : S ≤ ∑ i ∈ range N, i^n := by
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => Nat.zero_le (i^n))
  have hslt := hpre.trans_lt (hprefix n N hn hN hbound hpair)
  have hdiv : N^n ∣ S := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero n (by omega)) hpos.ne').mp
    intro p hp
    by_cases hpd : p ∣ N
    · have h := hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
      simpa [Nat.factorization_pow,S] using (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro hh; simp [hh] at hq; omega
    have hh := Nat.mul_le_mul_left (N^n) (show 2 ≤ q by omega)
    rw [Nat.mul_comm (N^n) 2] at hh
    omega
  have he : S = N^n := by simpa [hq1] using hq
  exact ⟨n,N,k,hn,hN,hk,hpair,he,htest n k N hn hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R10
