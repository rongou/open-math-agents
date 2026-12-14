import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! One explicit endpoint candidate per suffix length. The geometric
centre now depends on the number of summands, so the estimate applies
to short as well as long sums. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R13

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

private theorem moment_bounds {r : ℝ} (hr : 0 ≤ r) (hhi : r ≤ 63/100) :
    moment 1 r < 5 ∧ moment 2 r < 22 ∧ moment 3 r < 140 ∧ moment 4 r < 1200 := by
  have h0 := moment0 (by norm_num : (0:ℝ)≤63/100) (by norm_num : (63/100:ℝ)<1)
  have h1 := moment1 (by norm_num : (0:ℝ)≤63/100) (by norm_num : (63/100:ℝ)<1)
  have h2 := moment2 (by norm_num : (0:ℝ)≤63/100) (by norm_num : (63/100:ℝ)<1)
  have h3 := moment3 (by norm_num : (0:ℝ)≤63/100) (by norm_num : (63/100:ℝ)<1)
  have h4 := moment4 (by norm_num : (0:ℝ)≤63/100) (by norm_num : (63/100:ℝ)<1)
  norm_num at h0 h1 h2 h3 h4
  exact ⟨(moment_mono 1 hr hhi (by norm_num)).trans_lt (by linarith),
    (moment_mono 2 hr hhi (by norm_num)).trans_lt (by linarith),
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


private theorem exp_linear_relative (u : ℝ) :
    exp u - 1 ≤ u*exp u := by
  have hh := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg u) (exp_pos u).le
  rw [← exp_add] at hh
  simp at hh
  linarith


private noncomputable def fm (m L : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ range L, ((j:ℝ)+1)^m*r^(j+1)

private theorem fm_nonneg (m L : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fm m L r :=
  sum_nonneg (fun _ _ => by positivity)

private theorem fm_le_moment (m L : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    fm m L r ≤ moment m r :=
  (summable_moment m (by rwa [abs_of_nonneg hr])).sum_le_tsum _ (fun _ _ => by positivity)

private theorem fm_bounds (L : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 63/100) :
    fm 1 L r ≤ 5 ∧ fm 2 L r ≤ 22 ∧ fm 3 L r ≤ 140 ∧ fm 4 L r ≤ 1200 := by
  have hh : r < 1 := hu.trans_lt (by norm_num)
  obtain ⟨ha,hb,hc,hd⟩ := moment_bounds hr hu
  exact ⟨(fm_le_moment 1 L hr hh).trans ha.le,(fm_le_moment 2 L hr hh).trans hb.le,
    (fm_le_moment 3 L hr hh).trans hc.le,(fm_le_moment 4 L hr hh).trans hd.le⟩

private theorem finite_variation (L : ℕ) {d r s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hr : r = s*exp d) :
    (0 ≤ fm 0 L r-fm 0 L s-d*fm 1 L s ∧
      fm 0 L r-fm 0 L s-d*fm 1 L s ≤ (d^2/2)*fm 2 L r) ∧
    (0 ≤ fm 2 L r-fm 2 L s ∧ fm 2 L r-fm 2 L s ≤ d*fm 3 L r) := by
  let A (j : ℕ) := (j:ℝ)+1
  let G (j : ℕ) := s^(j+1)
  let R (j : ℕ) := r^(j+1)
  have he (j : ℕ) : R j = G j*exp (d*A j) := by
    change r^(j+1) = s^(j+1)*exp (d*((j:ℝ)+1))
    rw [hr,mul_pow,← Real.exp_nat_mul]
    rw [show ((j+1:ℕ):ℝ)*d = d*((j:ℝ)+1) by push_cast; ring]
  have hg (j : ℕ) : 0 ≤ G j := pow_nonneg hs _
  have ha (j : ℕ) : 0 ≤ A j := by dsimp [A]; positivity
  have hpos (j : ℕ) : 0 ≤ R j-G j-d*(A j*G j) := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*A j)) (hg j)
    nlinarith only [hh]
  have hrem (j : ℕ) : R j-G j-d*(A j*G j) ≤ (d^2/2)*(A j^2*R j) := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (exp_taylor_relative (mul_nonneg hd (ha j))) (hg j)
    nlinarith only [hh]
  have hvar (j : ℕ) : A j^2*R j-A j^2*G j ≤ d*(A j^3*R j) := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (exp_linear_relative (d*A j))
      (mul_nonneg (sq_nonneg (A j)) (hg j))
    nlinarith only [hh]
  have hnon (j : ℕ) : 0 ≤ A j^2*R j-A j^2*G j := by
    rw [he]
    have hx : 1 ≤ exp (d*A j) := by rw [← exp_zero]; exact exp_le_exp.mpr (mul_nonneg hd (ha j))
    have hh := mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg (A j)) (hg j))
    nlinarith only [hh]
  have hsplit : (∑ j ∈ range L, (R j-G j-d*(A j*G j))) =
      fm 0 L r-fm 0 L s-d*fm 1 L s := by
    rw [sum_sub_distrib,sum_sub_distrib,fm,fm,fm,mul_sum]
    simp [A,G,R]
  have hsplit₂ : (∑ j ∈ range L, (A j^2*R j-A j^2*G j)) = fm 2 L r-fm 2 L s := by
    rw [sum_sub_distrib]
    rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [← hsplit]
    exact sum_nonneg (fun j _ => hpos j)
  · rw [← hsplit,fm,mul_sum]
    exact sum_le_sum (fun j _ => hrem j)
  · rw [← hsplit₂]
    exact sum_nonneg (fun j _ => hnon j)
  · rw [← hsplit₂,fm,mul_sum]
    exact sum_le_sum (fun j _ => hvar j)

private theorem finite_suffix_approx {n L : ℕ} (hn : 100 ≤ n) {X : ℝ} (hX : 0 < X)
    (hXn : (n:ℝ) ≤ (7/10:ℝ)*X) (hr : exp (-(n:ℝ)/X) ≤ 63/100) :
    let r := exp (-(n:ℝ)/X)
    let B := (n:ℝ)/(2*X^2)
    |suffix n L X - (fm 0 L r-B*fm 2 L r)| ≤ 40/(n:ℝ)^2 := by
  let r := exp (-(n:ℝ)/X)
  let B := (n:ℝ)/(2*X^2)
  let C := 2*(n:ℝ)/(3*X^3)
  let D := (n:ℝ)^2/(8*X^4)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hLow : fm 0 L r-B*fm 2 L r-C*fm 3 L r ≤ suffix n L X := by
    have h := sum_le_sum (s := range L) (fun j _ => (clipped_sandwich hn hX j).1)
    have hsumEq : (∑ j ∈ range L, r^(j+1)*
        (1-B*((j:ℝ)+1)^2-C*((j:ℝ)+1)^3)) =
        fm 0 L r-B*fm 2 L r-C*fm 3 L r := by
      rw [fm,fm,fm,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      simp only [pow_zero,one_mul]
      apply sum_congr rfl
      intro j _
      ring
    change (∑ j ∈ range L, r^(j+1)*(1-B*((j:ℝ)+1)^2-C*((j:ℝ)+1)^3)) ≤ suffix n L X at h
    rwa [hsumEq] at h
  have hHigh : suffix n L X ≤ fm 0 L r-B*fm 2 L r+D*fm 4 L r := by
    have h := sum_le_sum (s := range L) (fun j _ => (clipped_sandwich hn hX j).2)
    have hsumEq : (∑ j ∈ range L, r^(j+1)*
        (1-B*((j:ℝ)+1)^2+D*((j:ℝ)+1)^4)) =
        fm 0 L r-B*fm 2 L r+D*fm 4 L r := by
      rw [fm,fm,fm,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      simp only [pow_zero,one_mul]
      apply sum_congr rfl
      intro j _
      ring
    change suffix n L X ≤ (∑ j ∈ range L, r^(j+1)*(1-B*((j:ℝ)+1)^2+D*((j:ℝ)+1)^4)) at h
    rwa [hsumEq] at h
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
  have ⟨_,_,h3,h4⟩ := fm_bounds L hr0 hr
  have h3' := mul_le_mul hC' h3 (fm_nonneg _ _ hr0)
    (by positivity : 0 ≤ (2*(7/10:ℝ)^3/3)/(n:ℝ)^2)
  have h4' := mul_le_mul hD' h4 (fm_nonneg _ _ hr0)
    (by positivity : 0 ≤ ((7/10:ℝ)^4/8)/(n:ℝ)^2)
  have hh3 : C*fm 3 L r ≤ 40/(n:ℝ)^2 := h3'.trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hh4 : D*fm 4 L r ≤ 40/(n:ℝ)^2 := h4'.trans (by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  change |suffix n L X - (fm 0 L r-B*fm 2 L r)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hLow,hHigh,hh3,hh4]

private theorem root_exists (L : ℕ) (hL : 2 ≤ L) :
    ∃ s : ℝ, (1/2:ℝ) ≤ s ∧ s ≤ 31/50 ∧ fm 0 L s = 1 := by
  have hp : fm 0 L (1/2) ≤ 1 := (fm_le_moment 0 L (by norm_num) (by norm_num)).trans_eq moment_half.1
  have hq : 1 ≤ fm 0 L (31/50) := by
    have hh := sum_le_sum_of_subset_of_nonneg (range_mono hL)
      (f := fun j : ℕ => ((j:ℝ)+1)^0*(31/50:ℝ)^(j+1)) (fun _ _ _ => by positivity)
    have htwo : 1 ≤ fm 0 2 (31/50) := by norm_num [fm, sum_range_succ]
    exact htwo.trans hh
  have hcont : Continuous fun s : ℝ => fm 0 L s := by unfold fm; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ)≤31/50) hcont.continuousOn ⟨hp,hq⟩
  exact ⟨s,hs.1,hs.2,he⟩

private theorem fm1_ge_fm0 (L : ℕ) {s : ℝ} (h : 0 ≤ s) : fm 0 L s ≤ fm 1 L s := by
  apply sum_le_sum
  intro j _
  simp only [pow_zero,pow_one,one_mul]
  exact le_mul_of_one_le_left (pow_nonneg h _) (by linarith [show 0 ≤ (j:ℝ) by positivity])

private theorem fm2_ge_fm1 (L : ℕ) {s : ℝ} (h : 0 ≤ s) : fm 1 L s ≤ fm 2 L s := by
  apply sum_le_sum
  intro j _
  simp only [pow_one]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h _)
  nlinarith [show 0 ≤ (j:ℝ) by positivity,sq_nonneg (j:ℝ)]

private theorem fm2_rec (L : ℕ) (s : ℝ) :
    (1-s)*fm 2 L s = (1+s)*fm 1 L s - (L:ℝ)*((L:ℝ)+1)*s^(L+1) := by
  induction L with
  | zero => simp [fm]
  | succ L ih =>
    rw [show fm 2 (L+1) s = fm 2 L s+((L:ℝ)+1)^2*s^(L+1) by simp [fm,sum_range_succ],
      show fm 1 (L+1) s = fm 1 L s+((L:ℝ)+1)*s^(L+1) by simp [fm,sum_range_succ],
      mul_add,ih,pow_succ s (L+1)]
    push_cast
    ring

private noncomputable def correction (L : ℕ) (s : ℝ) : ℝ := fm 2 L s/(2*fm 1 L s)

private theorem correction_bounds {L : ℕ} {s : ℝ}
    (hs : (1/2:ℝ) ≤ s) (hu : s ≤ 31/50) (he : fm 0 L s = 1) :
    1 ≤ fm 1 L s ∧ (1/2:ℝ) ≤ correction L s ∧ correction L s ≤ 3 := by
  have hs0 : 0 ≤ s := by linarith
  have h1 : 1 ≤ fm 1 L s := he ▸ fm1_ge_fm0 L hs0
  have hp : 0 < 2*fm 1 L s := by linarith
  have hlo := fm2_ge_fm1 L hs0
  have hdiff : 0 ≤ (L:ℝ)*((L:ℝ)+1)*s^(L+1) := by positivity
  have hrec : (1-s)*fm 2 L s ≤ (1+s)*fm 1 L s := by linarith [fm2_rec L s]
  have hcoeff : 1+s ≤ 6*(1-s) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (fm_nonneg 1 L hs0)
  have hh : fm 2 L s ≤ 6*fm 1 L s := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1-s by linarith)).mp
    nlinarith only [hrec,hmul]
  exact ⟨h1,(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩


private theorem fixed_trial {n L : ℕ} (hn : 2500 ≤ n) {s t : ℝ}
    (hs : (1/2:ℝ) ≤ s) (hu : s ≤ 31/50) (he : fm 0 L s = 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 7/2) :
    let h := -log s
    |suffix n L ((n:ℝ)/h+t) -
      (1+h^2*fm 1 L s*(t-correction L s)/n)| ≤ 150/(n:ℝ)^2 := by
  let h := -log s
  let x := (n:ℝ)/h+t
  let q := (n:ℝ)/((n:ℝ)+h*t)
  let d := h-(n:ℝ)/x
  let r := exp (-(n:ℝ)/x)
  let B := (n:ℝ)/(2*x^2)
  have hh0 : (3/8:ℝ) ≤ h := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    dsimp [h]
    linarith
  have hh1 : h ≤ (7/10:ℝ) := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hs
    have he : log (1/2:ℝ) = -log 2 := by rw [one_div,Real.log_inv]
    dsimp [h]
    linarith [hl,he,Real.log_two_lt_d9]
  have hhP : 0 < h := by linarith
  have hnR : (2500:ℝ) ≤ n := by exact_mod_cast hn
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
  have hqt : 1-q ≤ 3/(n:ℝ) := by
    have he : 1-q = (h*t)/((n:ℝ)+h*t) := by dsimp [q]; field_simp; ring
    rw [he]
    have hh := mul_le_mul hh1 ht1 htP (by norm_num : (0:ℝ)≤7/10)
    refine (div_le_div_of_nonneg_right (show h*t≤3 by linarith) hnt.le).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hn0 (by have := mul_nonneg hhP.le htP; linarith)
  have hdt : d = ((h^2*t)/n)*q := by
    dsimp [d,x,q]
    have hxE : (n:ℝ)/h+t ≠ 0 := hx.ne'
    field_simp
    ring
  have hdt0 : 0 ≤ h^2*t := by positivity
  have hdt1 : h^2*t ≤ 2 := by
    have hs := pow_le_pow_left₀ hhP.le hh1 2
    have hp := mul_le_mul hs ht1 htP (by norm_num : (0:ℝ)≤(7/10)^2)
    linarith only [hp]
  have hd0 : 0 ≤ d := by rw [hdt]; positivity
  have hd1 : d ≤ 2/(n:ℝ) := by
    rw [hdt]
    have hh := mul_le_mul (div_le_div_of_nonneg_right hdt1 hn0.le) hq1 hq0
      (show (0:ℝ)≤2/n by positivity)
    simpa using hh
  have hdErr0 : 0 ≤ h^2*t/n-d := by
    rw [hdt]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) hq1)
  have hdErr : h^2*t/n-d ≤ 6/(n:ℝ)^2 := by
    rw [hdt]
    calc
      _ = (h^2*t/n)*(1-q) := by ring
      _ ≤ (2/(n:ℝ))*(3/n) := mul_le_mul (div_le_div_of_nonneg_right hdt1 hn0.le) hqt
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
  have hBErr : h^2/(2*(n:ℝ))-B ≤ 2/(n:ℝ)^2 := by
    have hqDiff : 1-q^2 ≤ 8/(n:ℝ) := by
      calc
        _ = (1+q)*(1-q) := by ring
        _ ≤ 2*(1-q) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := by linarith only [hqt, show 2*(3/(n:ℝ)) = 6/n by ring, show 0 ≤ (2:ℝ)/n by positivity, show 6/n+2/n = 8/(n:ℝ) by ring]
    rw [hBq]
    calc
      _ = (h^2/(2*(n:ℝ)))*(1-q^2) := by ring
      _ ≤ (1/(4*(n:ℝ)))*(8/n) := mul_le_mul hBbase hqDiff (by linarith) (by positivity)
      _ = _ := by field_simp; norm_num
  have hrEq : r = s*exp d := by
    have hs0 : 0 < s := by linarith
    dsimp [r,d,h]
    rw [show -log s - (n:ℝ)/x = -(n:ℝ)/x + (-log s) by ring, exp_add,
      exp_neg,exp_log hs0]
    field_simp
  have hdu : d ≤ 1/100 := hd1.trans (by
    apply (div_le_iff₀ hn0).mpr
    linarith)
  have hedu : exp d ≤ (100/99:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg d) (exp_pos d).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    have ht := mul_le_mul_of_nonneg_right (show (99/100:ℝ) ≤ 1-d by linarith) (exp_pos d).le
    linarith only [hh,ht]
  have hr1 : r ≤ 63/100 := by
    rw [hrEq]
    have hm := mul_le_mul hu hedu (exp_pos d).le (by norm_num : (0:ℝ)≤31/50)
    linarith only [hm]
  have ⟨⟨hm0,hm0'⟩,⟨hm2,hm2'⟩⟩ := finite_variation L hd0 (by linarith : 0 ≤ s) hrEq
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hs0 : 0 ≤ s := by linarith
  have ⟨_,hb2,hb3,_⟩ := fm_bounds L hr0 hr1
  have ⟨hs1,hs2,_,_⟩ := fm_bounds L hs0 (hu.trans (by norm_num))
  have h0err : fm 0 L r-fm 0 L s-d*fm 1 L s ≤ 44/(n:ℝ)^2 := by
    have hp := pow_le_pow_left₀ hd0 hd1 2
    have hh := mul_le_mul (by linarith only [hp] : d^2/2 ≤ (2/(n:ℝ))^2/2)
      hb2 (fm_nonneg _ _ hr0) (by positivity)
    refine hm0'.trans (hh.trans_eq ?_)
    field_simp
    <;> ring
  have h2err : B*(fm 2 L r-fm 2 L s) ≤ 70/(n:ℝ)^2 := by
    have hh := mul_le_mul hd1 hb3 (fm_nonneg _ _ hr0) (by positivity : 0 ≤ (2:ℝ)/n)
    have hh' := mul_le_mul hB1 (hm2'.trans hh) hm2 (by positivity : 0 ≤ (1:ℝ)/(4*n))
    refine hh'.trans_eq ?_
    field_simp
    <;> ring
  have hdE : (h^2*t/n-d)*fm 1 L s ≤ 30/(n:ℝ)^2 := by
    refine (mul_le_mul hdErr hs1 (fm_nonneg _ _ hs0) (by positivity)).trans_eq ?_
    ring
  have hBE : (h^2/(2*(n:ℝ))-B)*fm 2 L s ≤ 44/(n:ℝ)^2 := by
    refine (mul_le_mul hBErr hs2 (fm_nonneg _ _ hs0) (by positivity)).trans_eq ?_
    ring
  have hcor : fm 2 L s = 2*fm 1 L s*correction L s := by
    have hh := (correction_bounds hs hu he).1
    unfold correction
    field_simp [show fm 1 L s ≠ 0 by linarith]
  have ha := finite_suffix_approx (by omega : 100 ≤ n) (L := L) hx hnp hr1
  change |suffix n L x - (fm 0 L r-B*fm 2 L r)| ≤ _ at ha
  change |suffix n L x - (1+h^2*fm 1 L s*(t-correction L s)/n)| ≤ _
  rw [abs_le] at ha ⊢
  let U := fm 0 L r-fm 0 L s-d*fm 1 L s
  let V := (h^2*t/n-d)*fm 1 L s
  let W := (h^2/(2*(n:ℝ))-B)*fm 2 L s
  let Z := B*(fm 2 L r-fm 2 L s)
  have hrewrite :
      fm 0 L r-B*fm 2 L r - (1+h^2*fm 1 L s*(t-correction L s)/n) =
      U-V+W-Z := by
    dsimp [U,V,W,Z]
    rw [he,hcor]
    ring
  have hv : 0 ≤ V := mul_nonneg hdErr0 (fm_nonneg _ _ hs0)
  have hw : 0 ≤ W := mul_nonneg hBErr0 (fm_nonneg _ _ hs0)
  have hz : 0 ≤ Z := mul_nonneg hB0 hm2
  have hU₀ : 0 ≤ U := hm0
  have hU₁ : U ≤ 44/(n:ℝ)^2 := h0err
  have hV₁ : V ≤ 30/(n:ℝ)^2 := hdE
  have hW₁ : W ≤ 44/(n:ℝ)^2 := hBE
  have hZ₁ : Z ≤ 70/(n:ℝ)^2 := h2err
  have heq : suffix n L x - (1+h^2*fm 1 L s*(t-correction L s)/n) =
      (suffix n L x - (fm 0 L r-B*fm 2 L r)) + (U-V+W-Z) := by rw [← hrewrite]; ring
  rw [heq]
  have hh : 0 ≤ (1:ℝ)/(n:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at ha hU₁ hV₁ hW₁ hZ₁ hh ⊢
  constructor <;> linarith only [ha.1,ha.2,hU₀,hU₁,hv,hV₁,hw,hW₁,hz,hZ₁,hh]

/-- For every fixed suffix length at least two, a witness endpoint lies
in a window of radius 1100/n, with a centre computable from a finite
geometric polynomial. Unlike a full-prefix bound, no minimum growing
length is needed. -/
theorem fixed_length_endpoint {n k N : ℕ} (hn : 2500 ≤ n)
    (hN : 0 < N) (hk : k ≤ N) (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    {s : ℝ} (hs₀ : (1/2:ℝ) ≤ s) (hs₁ : s ≤ 31/50) (he : fm 0 (N-k) s = 1) :
    |(N:ℝ) - (n:ℝ)/(-log s) - correction (N-k) s| < 1100/(n:ℝ) := by
  let L := N-k
  let h := -log s
  let c := correction L s
  let lo := c-1100/(n:ℝ)
  let hi := c+1100/(n:ℝ)
  have hnR : (2500:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hh : (3/8:ℝ) ≤ h := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    dsimp [h]
    linarith
  have hh0 : 0 < h := by linarith
  have hp : (1100:ℝ)/n ≤ 11/25 := (div_le_iff₀ hn0).mpr (by linarith)
  have hpp : 0 ≤ (1100:ℝ)/n := by positivity
  have ⟨hm,hc0,hc1⟩ := correction_bounds hs₀ hs₁ he
  change (1/2:ℝ) ≤ c at hc0
  change c ≤ 3 at hc1
  have hlo := fixed_trial hn hs₀ hs₁ he (t := lo) (by dsimp [lo]; linarith)
    (by dsimp [lo]; linarith)
  have hhi := fixed_trial hn hs₀ hs₁ he (t := hi) (by dsimp [hi]; linarith)
    (by dsimp [hi]; linarith)
  change |suffix n L ((n:ℝ)/h+lo)-(1+h^2*fm 1 L s*(lo-c)/n)| ≤ _ at hlo
  change |suffix n L ((n:ℝ)/h+hi)-(1+h^2*fm 1 L s*(hi-c)/n)| ≤ _ at hhi
  have hcoef : (3/8:ℝ)^2 ≤ h^2*fm 1 L s := by
    simpa using mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) hh 2)
      hm (by norm_num : (0:ℝ)≤1) (sq_nonneg h)
  have hgap : (150:ℝ)/n^2 < 1100*h^2*fm 1 L s/n^2 :=
    div_lt_div_of_pos_right (by linarith only [hcoef]) (by positivity)
  have hloE : h^2*fm 1 L s*(lo-c)/n = -(1100*h^2*fm 1 L s/n^2) := by
    dsimp [lo]
    field_simp
    ring
  have hhiE : h^2*fm 1 L s*(hi-c)/n = 1100*h^2*fm 1 L s/n^2 := by
    dsimp [hi]
    field_simp
    ring
  have hLtest : suffix n L ((n:ℝ)/h+lo) < 1 := by
    rw [hloE,abs_le] at hlo
    linarith only [hlo.2,hgap]
  have hHtest : 1 < suffix n L ((n:ℝ)/h+hi) := by
    rw [hhiE,abs_le] at hhi
    linarith only [hhi.1,hgap]
  have hw : suffix n L N = 1 := suffix_at_witness hN hk hs
  have heLo : (n:ℝ)/h+lo < N := by
    by_contra! hbad
    have hc := suffix_mono n L (by positivity : 0 < (N:ℝ)) hbad
    linarith only [hc,hw,hLtest]
  have heHi : (N:ℝ) < (n:ℝ)/h+hi := by
    by_contra! hbad
    have hpos : 0 < (n:ℝ)/h+hi := by dsimp [hi]; positivity
    have hc := suffix_mono n L hpos hbad
    linarith only [hc,hw,hHtest]
  change |(N:ℝ)-(n:ℝ)/h-c| < 1100/(n:ℝ)
  rw [abs_lt]
  dsimp [lo] at heLo
  dsimp [hi] at heHi
  exact ⟨by linarith, by linarith⟩

/-- At each exponent at least 2500 and each given length at least two,
there is at most one possible integer endpoint. -/
theorem unique_endpoint_for_length {n k₁ k₂ N₁ N₂ : ℕ} (hn : 2500 ≤ n)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hk₁ : k₁+2 ≤ N₁) (hk₂ : k₂+2 ≤ N₂)
    (hL : N₁-k₁ = N₂-k₂)
    (h₁ : (∑ i ∈ Ico k₁ N₁, i^n) = N₁^n) (h₂ : (∑ i ∈ Ico k₂ N₂, i^n) = N₂^n) :
    N₁ = N₂ := by
  obtain ⟨s,hs₀,hs₁,he⟩ := root_exists (N₁-k₁) (by omega)
  have hA := abs_lt.mp (fixed_length_endpoint hn hN₁ (by omega) h₁ hs₀ hs₁ he)
  have hB := abs_lt.mp (fixed_length_endpoint hn hN₂ (by omega) h₂ hs₀ hs₁ (hL ▸ he))
  rw [← hL] at hB
  have hnR : (2500:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hbound : (1100:ℝ)/n ≤ 11/25 := (div_le_iff₀ hn0).mpr (by linarith)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hh : ((N₁:ℝ)+1) ≤ N₂ := by exact_mod_cast h
    linarith only [hh,hA.1,hA.2,hB.1,hB.2,hbound]
  · have hh : ((N₂:ℝ)+1) ≤ N₁ := by exact_mod_cast h
    linarith only [hh,hA.1,hA.2,hB.1,hB.2,hbound]

private def FixedLengthWindow : Prop :=
  ∀ n k N : ℕ, 2500 ≤ n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    ∃ s : ℝ, (1/2:ℝ) ≤ s ∧ s ≤ 31/50 ∧ fm 0 (N-k) s = 1 ∧
      |(N:ℝ) - (n:ℝ)/(-log s) - correction (N-k) s| < 1100/(n:ℝ)

def H1 : Prop := FixedLengthWindow

theorem window_test : H1 := by
  intro n k N hn hN hk _ hs
  have hh := (mem_Icc.mp hk).2
  obtain ⟨r,hr₀,hr₁,he⟩ := root_exists (N-k) (by omega)
  exact ⟨r,hr₀,hr₁,he,fixed_length_endpoint hn (by omega) (by omega) hs hr₀ hr₁ he⟩

def H2 : Prop :=
  FixedLengthWindow →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (2500 ≤ n → ∃ s : ℝ, (1/2:ℝ) ≤ s ∧ s ≤ 31/50 ∧ fm 0 (N-k) s = 1 ∧
      |(N:ℝ) - (n:ℝ)/(-log s) - correction (N-k) s| < 1100/(n:ℝ))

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
  exact ⟨n,N,k,hn,hN,hk,hpair,he,fun h2500 => htest n k N h2500 hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R13
