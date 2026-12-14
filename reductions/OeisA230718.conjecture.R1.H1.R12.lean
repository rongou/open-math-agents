import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A shrinking endpoint window for long sums in A230718.
The centre n/log 2 + 3/2 is the one in the full-prefix asymptotic of
Gallot, Moree and Zudilin (arXiv:0907.1356). Here the error includes the
truncated suffix tail and is explicit. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R12

open Finset Real

private noncomputable def moment (m : ℕ) (r : ℝ) : ℝ :=
  ∑' j : ℕ, ((j:ℝ)+1)^m*r^(j+1)

private theorem summable_moment (m : ℕ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^m*r^(j+1)) := by
  have hh := (summable_nat_add_iff (G := ℝ) 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m (by simpa [Real.norm_eq_abs] using hr))
  simpa only [Nat.cast_add, Nat.cast_one] using hh

private theorem moment0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    moment 0 r = r/(1-r) := by
  simp only [moment,pow_zero,one_mul,pow_succ,tsum_mul_right]
  rw [tsum_geometric_of_lt_one h0 h1]
  ring

private theorem moment_step (m : ℕ) {r : ℝ} (hr : |r| < 1) :
    moment m r = r + r*(∑' j : ℕ, ((j:ℝ)+2)^m*r^(j+1)) := by
  have hh := (summable_moment m hr).sum_add_tsum_nat_add 1
  unfold moment
  rw [← hh]
  simp only [sum_range_one,Nat.cast_zero,zero_add,one_pow,pow_one,one_mul,Nat.cast_add,
    Nat.cast_one]
  rw [← tsum_mul_left]
  congr 1
  congr 1
  funext j
  rw [show (j:ℝ)+1+1 = (j:ℝ)+2 by ring, pow_succ r (j+1)]
  ring

private theorem moment1 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1-r)*moment 1 r = r*(1+moment 0 r) := by
  have hr : |r| < 1 := by simpa [abs_of_nonneg h0] using h1
  have h := moment_step 1 hr
  have he : (∑' j : ℕ, ((j:ℝ)+2)^1*r^(j+1)) = moment 1 r + moment 0 r := by
    unfold moment
    rw [← Summable.tsum_add (summable_moment 1 hr) (summable_moment 0 hr)]
    congr 1
    funext j
    ring
  rw [he] at h
  nlinarith only [h]

private theorem moment2 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1-r)*moment 2 r = r*(1+2*moment 1 r+moment 0 r) := by
  have hr : |r| < 1 := by simpa [abs_of_nonneg h0] using h1
  have h := moment_step 2 hr
  have he : (∑' j : ℕ, ((j:ℝ)+2)^2*r^(j+1)) = moment 2 r + 2*moment 1 r + moment 0 r := by
    unfold moment
    rw [← tsum_mul_left,
      ← Summable.tsum_add (summable_moment 2 hr) ((summable_moment 1 hr).mul_left 2),
      ← Summable.tsum_add ((summable_moment 2 hr).add ((summable_moment 1 hr).mul_left 2))
        (summable_moment 0 hr)]
    congr 1
    funext j
    ring
  rw [he] at h
  nlinarith only [h]

private theorem moment3 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1-r)*moment 3 r = r*(1+3*moment 2 r+3*moment 1 r+moment 0 r) := by
  have hr : |r| < 1 := by simpa [abs_of_nonneg h0] using h1
  have h := moment_step 3 hr
  have s₂ := (summable_moment 2 hr).mul_left (3:ℝ)
  have s₁ := (summable_moment 1 hr).mul_left (3:ℝ)
  have he : (∑' j : ℕ, ((j:ℝ)+2)^3*r^(j+1)) =
      moment 3 r + 3*moment 2 r + 3*moment 1 r + moment 0 r := by
    unfold moment
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (summable_moment 3 hr) s₂,
      ← Summable.tsum_add ((summable_moment 3 hr).add s₂) s₁,
      ← Summable.tsum_add (((summable_moment 3 hr).add s₂).add s₁) (summable_moment 0 hr)]
    congr 1
    funext j
    ring
  rw [he] at h
  nlinarith only [h]

private theorem moment4 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1-r)*moment 4 r = r*(1+4*moment 3 r+6*moment 2 r+4*moment 1 r+moment 0 r) := by
  have hr : |r| < 1 := by simpa [abs_of_nonneg h0] using h1
  have h := moment_step 4 hr
  have s₃ := (summable_moment 3 hr).mul_left (4:ℝ)
  have s₂ := (summable_moment 2 hr).mul_left (6:ℝ)
  have s₁ := (summable_moment 1 hr).mul_left (4:ℝ)
  have he : (∑' j : ℕ, ((j:ℝ)+2)^4*r^(j+1)) =
      moment 4 r + 4*moment 3 r + 6*moment 2 r + 4*moment 1 r + moment 0 r := by
    unfold moment
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (summable_moment 4 hr) s₃,
      ← Summable.tsum_add ((summable_moment 4 hr).add s₃) s₂,
      ← Summable.tsum_add (((summable_moment 4 hr).add s₃).add s₂) s₁,
      ← Summable.tsum_add ((((summable_moment 4 hr).add s₃).add s₂).add s₁)
        (summable_moment 0 hr)]
    congr 1
    funext j
    ring
  rw [he] at h
  nlinarith only [h]

private theorem moment_mono (m : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    moment m r ≤ moment m s := by
  have hrv : |r| < 1 := by rw [abs_of_nonneg hr]; exact hrs.trans_lt hs
  have hsv : |s| < 1 := by rwa [abs_of_nonneg (hr.trans hrs)]
  exact (summable_moment m hrv).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (by positivity))
    (summable_moment m hsv)

private theorem moment_half :
    moment 0 (1/2) = 1 ∧ moment 1 (1/2) = 2 ∧ moment 2 (1/2) = 6 := by
  have h0 := moment0 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have h1 := moment1 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have h2 := moment2 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  norm_num at h0 h1 h2 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem moment_bounds {r : ℝ} (hr : 0 ≤ r) (hhi : r ≤ 51/100) :
    moment 2 r < 7 ∧ moment 3 r < 30 ∧ moment 4 r < 180 := by
  have h0 := moment0 (by norm_num : (0:ℝ)≤51/100) (by norm_num : (51/100:ℝ)<1)
  have h1 := moment1 (by norm_num : (0:ℝ)≤51/100) (by norm_num : (51/100:ℝ)<1)
  have h2 := moment2 (by norm_num : (0:ℝ)≤51/100) (by norm_num : (51/100:ℝ)<1)
  have h3 := moment3 (by norm_num : (0:ℝ)≤51/100) (by norm_num : (51/100:ℝ)<1)
  have h4 := moment4 (by norm_num : (0:ℝ)≤51/100) (by norm_num : (51/100:ℝ)<1)
  norm_num at h0 h1 h2 h3 h4
  exact ⟨(moment_mono 2 hr hhi (by norm_num)).trans_lt (by linarith),
    (moment_mono 3 hr hhi (by norm_num)).trans_lt (by linarith),
    (moment_mono 4 hr hhi (by norm_num)).trans_lt (by linarith)⟩

private theorem exp_neg_upper {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2/2 := by
  let f (x : ℝ) := 1-x+x^2/2-exp (-x)
  have hder (x : ℝ) : HasDerivAt f (-1+x+exp (-x)) x := by
    have hex : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
      simpa only [Function.comp_def,mul_neg_one] using
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
    have hh := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub hex)
    dsimp [f]
    convert hh using 1
    all_goals first | rfl | norm_num
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ => (hder x).hasDerivWithinAt)
    (fun x _ => by linarith [Real.one_sub_le_exp_neg x])
  have hh := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp [f] at hh
  linarith

private theorem exp_taylor_relative {u : ℝ} (hu : 0 ≤ u) :
    exp u - 1 - u ≤ (u^2/2)*exp u := by
  let f (x : ℝ) := x^2/2-1+(1+x)*exp (-x)
  have hder (x : ℝ) : HasDerivAt f (x*(1-exp (-x))) x := by
    have hex : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
      simpa only [Function.comp_def,mul_neg_one] using
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
    dsimp [f]
    convert ((((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_const x (1:ℝ))).add
      (((hasDerivAt_id x).const_add 1).mul hex)) using 1
    all_goals first | rfl | (norm_num [id_eq]; ring)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ => (hder x).hasDerivWithinAt) (fun x hx => by
      have hx' : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hh : exp (-x) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
      exact mul_nonneg hx' (by linarith))
  have hh := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp [f] at hh
  have hmul := mul_le_mul_of_nonneg_right hh (exp_pos u).le
  have hex : exp (-u)*exp u = 1 := by rw [← exp_add]; simp
  calc
    _ = exp u-(1+u)*(exp (-u)*exp u) := by rw [hex]; ring
    _ ≤ _ := by nlinarith only [hmul]

private theorem log_remainder {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    let E := -log (1-z)-z-z^2/2
    0 ≤ E ∧ E ≤ z^3/(3*(1-z)) := by
  let f (j : ℕ) := z^(j+1)/((j:ℝ)+1)
  have hf : HasSum f (-log (1-z)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hz])
  have hh := hf.summable.sum_add_tsum_nat_add 2
  rw [hf.tsum_eq, sum_range_succ, sum_range_one] at hh
  have he : -log (1-z)-z-z^2/2 = ∑' j : ℕ, f (j+2) := by
    have hh' : z+z^2/2+(∑' j : ℕ, f (j+2)) = -log (1-z) := by
      norm_num [f] at hh ⊢
      exact hh
    linarith only [hh']
  rw [he]
  refine ⟨tsum_nonneg (fun j => by dsimp [f]; positivity), ?_⟩
  have hsum : Summable (fun j : ℕ => z^3/3*z^j) :=
    (summable_geometric_of_lt_one hz hz1).mul_left _
  have hab (j : ℕ) : f (j+2) ≤ z^3/3*z^j := by
    dsimp [f]
    push_cast
    rw [show j+2+1 = 3+j by omega, pow_add]
    calc
      _ ≤ z^3*z^j/3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        have : 0 ≤ (j:ℝ) := by positivity
        linarith
      _ = _ := by ring
  have h := ((summable_nat_add_iff (G := ℝ) 2).2 hf.summable).tsum_le_tsum hab hsum
  rw [tsum_mul_left,tsum_geometric_of_lt_one hz hz1] at h
  exact h.trans_eq (by field_simp [show 1-z ≠ 0 by linarith])

private noncomputable def clipped (n : ℕ) (X : ℝ) (j : ℕ) : ℝ :=
  (max 0 (1-((j:ℝ)+1)/X))^n

private noncomputable def suffix (n L : ℕ) (X : ℝ) : ℝ :=
  ∑ j ∈ range L, clipped n X j

private theorem suffix_mono (n L : ℕ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    suffix n L X ≤ suffix n L Y := by
  apply sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le_max_left
  linarith [div_le_div_of_nonneg_left (show 0 ≤ (j:ℝ)+1 by positivity) hX hXY]

private theorem suffix_at_witness {n k N : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : suffix n (N-k) N = 1 := by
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
  calc
    _ = ∑ j ∈ range (N-k), ((N:ℝ)-(j+1:ℕ))^n/(N:ℝ)^n := by
      apply sum_congr rfl
      intro j hj
      have hh := mem_range.mp hj
      have hN0 : (0:ℝ) < N := by positivity
      have he : 1-((j:ℝ)+1)/N = ((N:ℝ)-(j+1:ℕ))/N := by
        push_cast
        field_simp
      rw [clipped,he,max_eq_right,div_pow]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j+1 ≤ N by omega))) hN0.le
    _ = 1 := by rw [← sum_div,hrev,div_self hnz]

private theorem clipped_sandwich {n : ℕ} (hn : 100 ≤ n) {X : ℝ} (hX : 0 < X) (j : ℕ) :
    let a : ℝ := (j:ℝ)+1
    let r := exp (-(n:ℝ)/X)
    let B := (n:ℝ)/(2*X^2)
    let C := 2*(n:ℝ)/(3*X^3)
    let D := (n:ℝ)^2/(8*X^4)
    r^(j+1)*(1-B*a^2-C*a^3) ≤ clipped n X j ∧
    clipped n X j ≤ r^(j+1)*(1-B*a^2+D*a^4) := by
  let a : ℝ := (j:ℝ)+1
  let z := a/X
  let r := exp (-(n:ℝ)/X)
  let b := (n:ℝ)*z^2/2
  let c := 2*(n:ℝ)*z^3/3
  have hz : 0 ≤ z := by dsimp [z,a]; positivity
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hr : 0 ≤ r^(j+1) := by dsimp [r]; positivity
  have hpow : r^(j+1) = exp (-(n:ℝ)*z) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [z,a]
    push_cast
    ring
  have hb' : (n:ℝ)/(2*X^2)*a^2 = b := by dsimp [b,z]; field_simp
  have hc' : 2*(n:ℝ)/(3*X^3)*a^3 = c := by dsimp [c,z]; field_simp
  have hd' : (n:ℝ)^2/(8*X^4)*a^4 = b^2/2 := by dsimp [b,z]; field_simp; ring
  change r^(j+1)*(1-(n:ℝ)/(2*X^2)*a^2-2*(n:ℝ)/(3*X^3)*a^3) ≤ clipped n X j ∧
    clipped n X j ≤ r^(j+1)*(1-(n:ℝ)/(2*X^2)*a^2+(n:ℝ)^2/(8*X^4)*a^4)
  rw [hb',hc',hd']
  have big (hzbig : 1/2 < z) : 1-b-c ≤ 0 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hzbig.le 2
    have ht := mul_le_mul hnR hs (by norm_num : (0:ℝ)≤(1/2)^2) (by positivity : 0 ≤ (n:ℝ))
    dsimp [b]
    linarith only [ht,hc]
  by_cases hz1 : z < 1
  · have hclip : clipped n X j = exp ((n:ℝ)*log (1-z)) := by
      change (max 0 (1-z))^n = _
      rw [max_eq_right (by linarith),Real.exp_nat_mul,Real.exp_log (by linarith)]
    have ⟨hl,hu⟩ := log_remainder hz hz1
    have hhalf : (n:ℝ)*log (1-z) ≤ -(n:ℝ)*z-b := by
      have h := mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hl
      dsimp [b]
      nlinarith only [h]
    have hupper : clipped n X j ≤ r^(j+1)*(1-b+b^2/2) := by
      rw [hclip]
      have h := exp_le_exp.mpr hhalf
      rw [show -(n:ℝ)*z-b = -(n:ℝ)*z+(-b) by ring, exp_add, ← hpow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (exp_neg_upper hb) hr)
    refine ⟨?_,hupper⟩
    by_cases hzHalf : z ≤ 1/2
    · have he : z^3/(3*(1-z)) ≤ 2*z^3/3 := by
        apply (div_le_iff₀ (by linarith : 0 < 3*(1-z))).mpr
        have h := mul_nonneg (sub_nonneg.mpr hzHalf) (pow_nonneg hz 3)
        nlinarith only [h]
      have hmain : -(n:ℝ)*z-(b+c) ≤ (n:ℝ)*log (1-z) := by
        have h := mul_le_mul_of_nonneg_left (hu.trans he) (show 0 ≤ (n:ℝ) by positivity)
        dsimp [b,c]
        nlinarith only [h]
      have h := exp_le_exp.mpr hmain
      rw [show -(n:ℝ)*z-(b+c) = -(n:ℝ)*z+ (-(b+c)) by ring, exp_add, ← hpow, ← hclip] at h
      have hh := (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (b+c)) hr).trans h
      simpa only [sub_add_eq_sub_sub] using hh
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (big (lt_of_not_ge hzHalf))).trans (by
        unfold clipped
        positivity)
  · have hclip : clipped n X j = 0 := by
      change (max 0 (1-z))^n = 0
      rw [max_eq_left (by linarith), zero_pow (by omega)]
    rw [hclip]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hr (big (by linarith)),
      mul_nonneg hr (by nlinarith [sq_nonneg (b-1)])⟩

private theorem geometric_tail {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    moment 0 r = (∑ j ∈ range L, r^(j+1)) + r^(L+1)/(1-r) := by
  have hs := (summable_moment 0 (by rwa [abs_of_nonneg hr])).sum_add_tsum_nat_add L
  simp only [pow_zero,one_mul] at hs
  have hh : (∑' j : ℕ, r^(j+L+1)) = r^(L+1)/(1-r) := by
    simp only [show ∀ j : ℕ, j+L+1=j+(L+1) from fun j => by omega, pow_add,tsum_mul_right]
    rw [tsum_geometric_of_lt_one hr hr1]
    ring
  rw [hh] at hs
  simpa [moment] using hs.symm

private theorem suffix_approx {n L : ℕ} (hn : 100 ≤ n) {X : ℝ} (hX : 0 < X)
    (hXn : (n:ℝ) ≤ (7/10:ℝ)*X)
    (hr : exp (-(n:ℝ)/X) ≤ 51/100)
    (htail : (exp (-(n:ℝ)/X))^(L+1)/(1-exp (-(n:ℝ)/X)) ≤ 1/(n:ℝ)^2) :
    let r := exp (-(n:ℝ)/X)
    let B := (n:ℝ)/(2*X^2)
    |suffix n L X - (moment 0 r - B*moment 2 r)| ≤ 8/(n:ℝ)^2 := by
  let r := exp (-(n:ℝ)/X)
  let B := (n:ℝ)/(2*X^2)
  let C := 2*(n:ℝ)/(3*X^3)
  let D := (n:ℝ)^2/(8*X^4)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := hr.trans_lt (by norm_num)
  have habs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsumBounds (m : ℕ) :
      ∑ j ∈ range L, ((j:ℝ)+1)^m*r^(j+1) ≤ moment m r :=
    (summable_moment m habs).sum_le_tsum _ (fun j _ => by positivity)
  have hLow : moment 0 r-B*moment 2 r-C*moment 3 r-r^(L+1)/(1-r) ≤ suffix n L X := by
    have h := sum_le_sum (s := range L) (fun j _ => (clipped_sandwich hn hX j).1)
    have hsumEq : (∑ j ∈ range L, r^(j+1)*
        (1-B*((j:ℝ)+1)^2-C*((j:ℝ)+1)^3)) =
        (∑ j ∈ range L, r^(j+1)) -
        B*(∑ j ∈ range L, ((j:ℝ)+1)^2*r^(j+1)) -
        C*(∑ j ∈ range L, ((j:ℝ)+1)^3*r^(j+1)) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    change (∑ j ∈ range L, r^(j+1)*(1-B*((j:ℝ)+1)^2-C*((j:ℝ)+1)^3)) ≤ suffix n L X at h
    rw [hsumEq] at h
    rw [geometric_tail hr0 hr1 L]
    have h2 := mul_le_mul_of_nonneg_left (hsumBounds 2) hB
    have h3 := mul_le_mul_of_nonneg_left (hsumBounds 3) hC
    linarith only [h,h2,h3]
  have hHigh : suffix n L X ≤ moment 0 r-B*moment 2 r+D*moment 4 r := by
    refine (sum_le_sum (fun j _ => (clipped_sandwich hn hX j).2)).trans ?_
    have hsp (j : ℕ) : r^(j+1)*(1-B*((j:ℝ)+1)^2+D*((j:ℝ)+1)^4) =
        r^(j+1) - B*(((j:ℝ)+1)^2*r^(j+1)) + D*(((j:ℝ)+1)^4*r^(j+1)) := by ring
    have hsum : HasSum (fun j : ℕ => r^(j+1)*(1-B*((j:ℝ)+1)^2+D*((j:ℝ)+1)^4))
        (moment 0 r-B*moment 2 r+D*moment 4 r) := by
      refine HasSum.congr_fun
        (((summable_moment 0 habs).hasSum.sub ((summable_moment 2 habs).hasSum.mul_left B)).add
          ((summable_moment 4 habs).hasSum.mul_left D)) ?_
      intro j
      simpa only [pow_zero,one_mul] using (hsp j)
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun j _ =>
      ((clipped_sandwich hn hX j).2 : _).trans' (by unfold clipped; positivity))
  have hC' : C ≤ (2*(7/10:ℝ)^3/3)/(n:ℝ)^2 := by
    dsimp [C]
    apply (div_le_div_iff₀ (by positivity : 0 < 3*X^3) (pow_pos hnR 2)).mpr
    have h := pow_le_pow_left₀ hnR.le hXn 3
    nlinarith only [h]
  have hD' : D ≤ ((7/10:ℝ)^4/8)/(n:ℝ)^2 := by
    dsimp [D]
    apply (div_le_div_iff₀ (by positivity : 0 < 8*X^4) (pow_pos hnR 2)).mpr
    have h := pow_le_pow_left₀ hnR.le hXn 4
    nlinarith only [h]
  have ⟨_,h3,h4⟩ := moment_bounds hr0 hr
  have h3' := mul_le_mul hC' h3.le (tsum_nonneg (fun _ => by positivity) :
    0 ≤ moment 3 r) (by positivity : 0 ≤ (2*(7/10:ℝ)^3/3)/(n:ℝ)^2)
  have h4' := mul_le_mul hD' h4.le (tsum_nonneg (fun _ => by positivity) :
    0 ≤ moment 4 r) (by positivity : 0 ≤ ((7/10:ℝ)^4/8)/(n:ℝ)^2)
  have hh3 : C*moment 3 r ≤ 7/(n:ℝ)^2 := h3'.trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hh4 : D*moment 4 r ≤ 8/(n:ℝ)^2 := h4'.trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  change r^(L+1)/(1-r) ≤ 1/(n:ℝ)^2 at htail
  change |suffix n L X - (moment 0 r-B*moment 2 r)| ≤ _
  rw [abs_le]
  simp only [div_eq_mul_inv] at hLow hHigh hh3 hh4 htail ⊢
  constructor <;> linarith only [hLow,hHigh,hh3,hh4,htail]

private theorem exp_linear_relative (u : ℝ) :
    exp u - 1 ≤ u*exp u := by
  have hh := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg u) (exp_pos u).le
  rw [← exp_add] at hh
  simp at hh
  linarith

private theorem moment_variation {d r : ℝ} (hd : 0 ≤ d) (hr : r = exp d / 2)
    (hu : r ≤ 51/100) :
    (0 ≤ moment 0 r-1-2*d ∧ moment 0 r-1-2*d ≤ (d^2/2)*moment 2 r) ∧
    (0 ≤ moment 2 r-6 ∧ moment 2 r-6 ≤ d*moment 3 r) := by
  let G (j : ℕ) := (1/2:ℝ)^(j+1)
  let A (j : ℕ) := (j:ℝ)+1
  let R (j : ℕ) := r^(j+1)
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hu.trans_lt (by norm_num)
  have hR (j : ℕ) : R j = G j*exp (d*A j) := by
    change r^(j+1) = (1/2:ℝ)^(j+1)*exp (d*((j:ℝ)+1))
    rw [hr, show exp d/2 = (1/2:ℝ)*exp d by ring, mul_pow, ← Real.exp_nat_mul]
    rw [show ((j+1:ℕ):ℝ)*d = d*((j:ℝ)+1) by push_cast; ring]
  have hpos (j : ℕ) : 0 ≤ R j-G j-d*(A j*G j) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*A j))
      (show 0 ≤ G j by dsimp [G]; positivity)
    nlinarith only [h]
  have hrem (j : ℕ) :
      R j-G j-d*(A j*G j) ≤ (d^2/2)*(A j^2*R j) := by
    rw [hR]
    have hh := mul_le_mul_of_nonneg_left
      (exp_taylor_relative (mul_nonneg hd (by dsimp [A]; positivity) : 0 ≤ d*A j))
      (show 0 ≤ G j by dsimp [G]; positivity)
    nlinarith only [hh]
  have hvar (j : ℕ) : A j^2*R j-A j^2*G j ≤ d*(A j^3*R j) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_left (exp_linear_relative (d*A j))
      (show 0 ≤ A j^2*G j by dsimp [A,G]; positivity)
    nlinarith only [h]
  have h05 : |(1/2:ℝ)| < 1 := by norm_num
  have hL : HasSum (fun j => R j-G j-d*(A j*G j)) (moment 0 r-1-2*d) := by
    obtain ⟨h0,h1,_⟩ := moment_half
    have hh := ((summable_moment 0 hr1).hasSum.sub (summable_moment 0 h05).hasSum).sub
      ((summable_moment 1 h05).hasSum.mul_left d)
    rw [show (∑' j : ℕ, ((j:ℝ)+1)^0*(1/2:ℝ)^(j+1)) = 1 from h0,
      show (∑' j : ℕ, ((j:ℝ)+1)^1*(1/2:ℝ)^(j+1)) = 2 from h1] at hh
    simpa [R,G,A,moment,mul_comm d] using hh
  have hU : HasSum (fun j => (d^2/2)*(A j^2*R j)) ((d^2/2)*moment 2 r) :=
    (summable_moment 2 hr1).hasSum.mul_left _
  have hL2 : HasSum (fun j => A j^2*R j-A j^2*G j) (moment 2 r-6) := by
    have hh := (summable_moment 2 hr1).hasSum.sub (summable_moment 2 h05).hasSum
    rw [show (∑' j : ℕ, ((j:ℝ)+1)^2*(1/2:ℝ)^(j+1)) = 6 from moment_half.2.2] at hh
    exact hh
  have hU2 : HasSum (fun j => d*(A j^3*R j)) (d*moment 3 r) :=
    (summable_moment 3 hr1).hasSum.mul_left _
  refine ⟨⟨hL.nonneg hpos, hasSum_le hrem hL hU⟩, ⟨?_, hasSum_le hvar hL2 hU2⟩⟩
  apply hL2.nonneg
  intro j
  have he : 1 ≤ exp (d*A j) := by rw [← exp_zero]; exact exp_le_exp.mpr (by dsimp [A]; positivity)
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ A j^2*G j by dsimp [A,G]; positivity)
  rw [hR]
  nlinarith only [hh]

private def longLength (n : ℕ) : ℕ := 3*(Nat.log 2 (9*n)+1)

private theorem tail_small {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 51/100) {n L : ℕ}
    (hn : 0 < n) (hL : longLength n ≤ L) : r^(L+1)/(1-r) ≤ 1/(n:ℝ)^2 := by
  let v := Nat.log 2 (9*n)+1
  have hv : (9:ℝ)*n < (2:ℝ)^v := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (9*n))
  have hr1 : r < 1 := hu.trans_lt (by norm_num)
  have he : 3*v ≤ L+1 := by have : longLength n = 3*v := rfl; omega
  have hle : r^(L+1) ≤ (1/4:ℝ)^v := calc
    _ ≤ r^(3*v) := pow_le_pow_of_le_one hr hr1.le he
    _ = (r^3)^v := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hr _) ((pow_le_pow_left₀ hr hu 3).trans (by norm_num)) _
  have hs : (81:ℝ)*(n:ℝ)^2 ≤ ((2:ℝ)^v)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (9:ℝ)*n) hv.le 2
    nlinarith only [h]
  have hh : (1/4:ℝ)^v ≤ 1/(81*(n:ℝ)^2) := by
    have hq : (4:ℝ)^v = ((2:ℝ)^v)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [div_pow, one_pow, hq]
    exact one_div_le_one_div_of_le (by positivity) hs
  apply (div_le_iff₀ (sub_pos.mpr hr1)).mpr
  refine (hle.trans hh).trans ?_
  have hdn : 0 < (n:ℝ)^2 := by positivity
  rw [div_mul_eq_mul_div,one_mul]
  have : (1:ℝ)/81 ≤ 1-r := by linarith
  rw [← div_div]
  exact div_le_div_of_nonneg_right this hdn.le

private theorem trial_approx {n L : ℕ} (hn : 100 ≤ n) (hL : longLength n ≤ L)
    {t : ℝ} (ht0 : 6/5 ≤ t) (ht1 : t ≤ 9/5) :
    |suffix n L ((n:ℝ)/log 2+t) -
      (1+(log 2)^2*(2*t-3)/n)| ≤ 20/(n:ℝ)^2 := by
  let h := log (2:ℝ)
  let x := (n:ℝ)/h+t
  let q := (n:ℝ)/((n:ℝ)+h*t)
  let d := h-(n:ℝ)/x
  let r := exp (-(n:ℝ)/x)
  let B := (n:ℝ)/(2*x^2)
  have hh0 : (2/3:ℝ) < h := by dsimp [h]; linarith [Real.log_two_gt_d9]
  have hh1 : h ≤ (7/10:ℝ) := by dsimp [h]; linarith [Real.log_two_lt_d9]
  have hhP : 0 < h := by linarith
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have htP : 0 ≤ t := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hnp : (n:ℝ) ≤ (7/10:ℝ)*x := by
    have hxE : h*x = (n:ℝ)+h*t := by dsimp [x]; field_simp
    have hp := mul_le_mul_of_nonneg_right hh1 hx.le
    have ht := mul_nonneg hhP.le htP
    linarith only [hxE,hp,ht]
  have hnt : 0 < (n:ℝ)+h*t := by positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one hnt).mpr (by have := mul_nonneg hhP.le htP; linarith)
  have hqt : 1-q ≤ 2/(n:ℝ) := by
    have he : 1-q = (h*t)/((n:ℝ)+h*t) := by dsimp [q]; field_simp; ring
    rw [he]
    have hh := mul_le_mul hh1 ht1 htP (by norm_num : (0:ℝ)≤7/10)
    refine (div_le_div_of_nonneg_right (show h*t≤2 by linarith) hnt.le).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hn0 (by have := mul_nonneg hhP.le htP; linarith)
  have hdt : d = ((h^2*t)/n)*q := by
    dsimp [d,x,q]
    have hxE : (n:ℝ)/h+t ≠ 0 := hx.ne'
    field_simp
    ring
  have hdt0 : 0 ≤ h^2*t := by positivity
  have hdt1 : h^2*t ≤ 1 := by
    have hs := pow_le_pow_left₀ hhP.le hh1 2
    have hp := mul_le_mul hs ht1 htP (by norm_num : (0:ℝ)≤(7/10)^2)
    linarith only [hp]
  have hd0 : 0 ≤ d := by rw [hdt]; positivity
  have hd1 : d ≤ 1/(n:ℝ) := by
    rw [hdt]
    have hh := mul_le_mul (div_le_div_of_nonneg_right hdt1 hn0.le) hq1 hq0
      (show (0:ℝ)≤1/n by positivity)
    simpa using hh
  have hdErr0 : 0 ≤ h^2*t/n-d := by
    rw [hdt]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) hq1)
  have hdErr : h^2*t/n-d ≤ 2/(n:ℝ)^2 := by
    rw [hdt]
    calc
      _ = (h^2*t/n)*(1-q) := by ring
      _ ≤ (1/(n:ℝ))*(2/n) := mul_le_mul (div_le_div_of_nonneg_right hdt1 hn0.le) hqt
        (by linarith) (by positivity)
      _ = _ := by ring
  have hBq : B = (h^2/(2*(n:ℝ)))*q^2 := by
    dsimp [B,x,q]
    have hxE : (n:ℝ)/h+t ≠ 0 := hx.ne'
    field_simp
  have hBbase : h^2/(2*(n:ℝ)) ≤ 1/(4*(n:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(n:ℝ)) (by positivity : 0 < 4*(n:ℝ))).mpr
    have hs := pow_le_pow_left₀ hhP.le hh1 2
    have hm := mul_le_mul_of_nonneg_right hs hn0.le
    nlinarith only [hm,hn0]
  have hqSq : q^2 ≤ 1 := pow_le_one₀ hq0 hq1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : B ≤ 1/(4*(n:ℝ)) := by
    rw [hBq]
    exact (mul_le_of_le_one_right (by positivity) hqSq).trans hBbase
  have hBErr0 : 0 ≤ h^2/(2*(n:ℝ))-B := by
    rw [hBq]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) hqSq)
  have hBErr : h^2/(2*(n:ℝ))-B ≤ 1/(n:ℝ)^2 := by
    have hqDiff : 1-q^2 ≤ 4/(n:ℝ) := by
      calc
        _ = (1+q)*(1-q) := by ring
        _ ≤ 2*(1-q) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := by linarith only [hqt, show 2*(2/(n:ℝ)) = 4/n by ring]
    rw [hBq]
    calc
      _ = (h^2/(2*(n:ℝ)))*(1-q^2) := by ring
      _ ≤ (1/(4*(n:ℝ)))*(4/n) := mul_le_mul hBbase hqDiff (by linarith) (by positivity)
      _ = _ := by field_simp
  have hrEq : r = exp d/2 := by
    dsimp [r,d,h]
    rw [sub_eq_add_neg, exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    ring_nf
  have hdu : d ≤ 1/100 := hd1.trans (by
    apply (div_le_iff₀ hn0).mpr
    linarith)
  have hr1 : r ≤ 51/100 := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg d) (exp_pos d).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    have ht := mul_le_mul_of_nonneg_right (show (99/100:ℝ) ≤ 1-d by linarith) (exp_pos d).le
    rw [hrEq]
    linarith only [h,ht]
  have ⟨⟨hm0,hm0'⟩,⟨hm2,hm2'⟩⟩ := moment_variation hd0 hrEq hr1
  have hr0 : 0 ≤ r := (exp_pos _).le
  have ⟨hb2,hb3,_⟩ := moment_bounds hr0 hr1
  have h0err : moment 0 r-1-2*d ≤ 4/(n:ℝ)^2 := by
    have hp := pow_le_pow_left₀ hd0 hd1 2
    have hh := mul_le_mul (by linarith only [hp] : d^2/2 ≤ (1/(n:ℝ))^2/2)
      hb2.le (by linarith : 0 ≤ moment 2 r) (by positivity)
    refine hm0'.trans (hh.trans ?_)
    rw [div_pow,one_pow]
    simp only [div_eq_mul_inv]
    linarith [show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity]
  have h2err : B*(moment 2 r-6) ≤ 8/(n:ℝ)^2 := by
    have hm3 : 0 ≤ moment 3 r := tsum_nonneg (fun _ => by positivity)
    have hh := mul_le_mul hd1 hb3.le hm3 (by positivity : 0 ≤ (1:ℝ)/n)
    have hh' := mul_le_mul hB1 (hm2'.trans hh) hm2 (by positivity : 0 ≤ (1:ℝ)/(4*n))
    refine hh'.trans ?_
    have he : (1:ℝ)/(4*n)*(1/n*30) = (15/2:ℝ)/n^2 := by field_simp; norm_num
    rw [he]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have ht := tail_small hr0 hr1 (by omega : 0 < n) hL
  have ha := suffix_approx (by omega : 100 ≤ n) hx hnp hr1 ht
  change |suffix n L x - (moment 0 r-B*moment 2 r)| ≤ _ at ha
  change |suffix n L x - (1+h^2*(2*t-3)/n)| ≤ _
  rw [abs_le] at ha ⊢
  have hrewrite :
      moment 0 r-B*moment 2 r - (1+h^2*(2*t-3)/n) =
      (moment 0 r-1-2*d) - 2*(h^2*t/n-d) +
      6*(h^2/(2*(n:ℝ))-B)-B*(moment 2 r-6) := by ring
  have hdiff_lower : -(12/(n:ℝ)^2) ≤
      moment 0 r-B*moment 2 r - (1+h^2*(2*t-3)/n) := by
    rw [hrewrite]
    have hb2 := mul_nonneg hB0 hm2
    simp only [div_eq_mul_inv] at h2err hdErr hBErr0 ⊢
    nlinarith only [hm0,hdErr,hBErr0,h2err]
  have hdiff_upper :
      moment 0 r-B*moment 2 r - (1+h^2*(2*t-3)/n) ≤ 10/(n:ℝ)^2 := by
    rw [hrewrite]
    have hb2 := mul_nonneg hB0 hm2
    simp only [div_eq_mul_inv] at h0err hBErr hdErr0 ⊢
    nlinarith only [h0err,hdErr0,hBErr,hb2]
  have hh : 0 ≤ (1:ℝ)/(n:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at ha hdiff_lower hdiff_upper hh ⊢
  constructor <;> linarith only [ha.1,ha.2,hdiff_lower,hdiff_upper,hh]

/-- The window shrinks like 1/n, rather than having a fixed width. -/
theorem shrinking_endpoint_window {n k N : ℕ} (hn : 100 ≤ n)
    (hN : 0 < N) (hk : k ≤ N) (hL : longLength n ≤ N-k)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    |(N:ℝ) - (n:ℝ)/log 2 - 3/2| < 30/(n:ℝ) := by
  let L := N-k
  let h := log (2:ℝ)
  let tlo := (3/2:ℝ)-30/(n:ℝ)
  let thi := (3/2:ℝ)+30/(n:ℝ)
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hh : (2/3:ℝ) < h := by dsimp [h]; linarith [Real.log_two_gt_d9]
  have h30 : (30:ℝ)/n ≤ 3/10 := (div_le_iff₀ hn0).mpr (by linarith)
  have hl0 : (6/5:ℝ) ≤ tlo := by dsimp [tlo]; linarith
  have hh1 : thi ≤ 9/5 := by dsimp [thi]; linarith
  have h30p : (0:ℝ) ≤ 30/n := by positivity
  have hlow := trial_approx hn hL hl0 (by dsimp [tlo]; linarith)
  have hhigh := trial_approx hn hL (by dsimp [thi]; linarith) hh1
  change |suffix n L ((n:ℝ)/h+tlo)-(1+h^2*(2*tlo-3)/n)| ≤ _ at hlow
  change |suffix n L ((n:ℝ)/h+thi)-(1+h^2*(2*thi-3)/n)| ≤ _ at hhigh
  have hsquare := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hh.le 2
  have hgap : (20:ℝ)/n^2 < 60*h^2/n^2 :=
    div_lt_div_of_pos_right (by linarith only [hsquare]) (by positivity)
  have hlowE : h^2*(2*tlo-3)/n = -(60*h^2/n^2) := by
    dsimp [tlo]
    field_simp
    ring
  have hhighE : h^2*(2*thi-3)/n = 60*h^2/n^2 := by
    dsimp [thi]
    field_simp
    ring
  have hlo : suffix n L ((n:ℝ)/h+tlo) < 1 := by
    rw [hlowE,abs_le] at hlow
    linarith only [hlow.2,hgap]
  have hhi : 1 < suffix n L ((n:ℝ)/h+thi) := by
    rw [hhighE,abs_le] at hhigh
    linarith only [hhigh.1,hgap]
  have hw : suffix n L N = 1 := suffix_at_witness hN hk hs
  have heLo : (n:ℝ)/h+tlo < N := by
    by_contra! hbad
    have hc := suffix_mono n L (by positivity : 0 < (N:ℝ)) hbad
    linarith only [hc,hw,hlo]
  have heHi : (N:ℝ) < (n:ℝ)/h+thi := by
    by_contra! hbad
    have hpos : 0 < (n:ℝ)/h+thi := by dsimp [thi]; positivity
    have hc := suffix_mono n L hpos hbad
    linarith only [hc,hw,hhi]
  rw [abs_lt]
  dsimp [tlo] at heLo
  dsimp [thi] at heHi
  exact ⟨by linarith, by linarith⟩

/-- Two long sums with the same exponent must use the same endpoint. -/
theorem unique_long_endpoint {n k₁ k₂ N₁ N₂ : ℕ} (hn : 100 ≤ n)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hk₁ : k₁ ≤ N₁) (hk₂ : k₂ ≤ N₂)
    (hL₁ : longLength n ≤ N₁-k₁) (hL₂ : longLength n ≤ N₂-k₂)
    (h₁ : (∑ i ∈ Ico k₁ N₁, i^n) = N₁^n) (h₂ : (∑ i ∈ Ico k₂ N₂, i^n) = N₂^n) :
    N₁ = N₂ := by
  have hA := abs_lt.mp (shrinking_endpoint_window hn hN₁ hk₁ hL₁ h₁)
  have hB := abs_lt.mp (shrinking_endpoint_window hn hN₂ hk₂ hL₂ h₂)
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hbound : (30:ℝ)/n ≤ 3/10 := (div_le_iff₀ hn0).mpr (by linarith)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hh : ((N₁:ℝ)+1) ≤ N₂ := by exact_mod_cast h
    linarith only [hh,hA.1,hA.2,hB.1,hB.2,hbound]
  · have hh : ((N₂:ℝ)+1) ≤ N₁ := by exact_mod_cast h
    linarith only [hh,hA.1,hA.2,hB.1,hB.2,hbound]

private def ShrinkingWindow : Prop :=
  ∀ n k N : ℕ, 100 ≤ n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    longLength n ≤ N-k → |(N:ℝ) - (n:ℝ)/log 2 - 3/2| < 30/(n:ℝ)

def H1 : Prop := ShrinkingWindow

theorem window_test : H1 := by
  intro n k N hn hN hk _ hs hl
  have hh := (mem_Icc.mp hk).2
  exact shrinking_endpoint_window hn (by omega) (by omega) hl hs

def H2 : Prop :=
  ShrinkingWindow →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (100 ≤ n → longLength n ≤ N-k → |(N:ℝ) - (n:ℝ)/log 2 - 3/2| < 30/(n:ℝ))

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
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun h100 => htest n k N h100 hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R12
