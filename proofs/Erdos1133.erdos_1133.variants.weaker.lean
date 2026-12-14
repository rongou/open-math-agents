import FormalConjectures.ErdosProblems.«1133»

/-!
Erdős 1133, weaker variant. Round the sampling angles to a common cosine grid.
A norming set would give bounded reconstruction rows. The cosine trace detects
the jump at degree n, with the error controlled by the excess sample dimension.
-/

noncomputable section

namespace Erdos1133.CosineGrid

open Filter Finset Real Polynomial Polynomial.Chebyshev
open scoped InnerProductSpace

def trig {n : ℕ} (a : Fin (n+1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k, a k * cos ((k.val : ℝ)*x)

def poly {n : ℕ} (a : Fin (n+1) → ℝ) : ℝ[X] :=
  ∑ k, Polynomial.C (a k) * T ℝ (k.val : ℤ)

lemma poly_cos {n : ℕ} (a : Fin (n+1) → ℝ) (x : ℝ) :
    (poly a).eval (cos x) = trig a x := by
  simp [poly, trig, eval_finsetSum, T_real_cos]

lemma poly_deg {n : ℕ} (a : Fin (n+1) → ℝ) : (poly a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le ..).trans (by simpa using Nat.le_of_lt_succ k.isLt)

lemma peak {n : ℕ} (a : Fin (n+1) → ℝ) :
    ∃ t, ∀ x, |trig a x| ≤ |trig a t| := by
  have hc : Continuous fun x => |(poly a).eval x| := (poly a).continuous.abs
  obtain ⟨u, hu, h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hc.continuousOn
  exact ⟨arccos u, fun x => by
    have hx : |(poly a).eval (cos x)| ≤ |(poly a).eval u| :=
      h ⟨neg_one_le_cos x, cos_le_one x⟩
    simpa only [← poly_cos, cos_arccos hu.1 hu.2] using hx⟩

-- Apply the endpoint Markov inequality to the square of the odd part.
lemma odd_endpoint {n : ℕ} (B : ℝ[X]) (hB : B.natDegree < n)
    {M : ℝ} (hM : 0 < M) (hb : ∀ t, |sin t * B.eval (cos t)| ≤ M) :
    |B.eval 1| ≤ (n:ℝ)*M := by
  let P : ℝ[X] := 1 - Polynomial.C (2/M^2) * (1-X^2) * B^2
  have hd : P.natDegree ≤ 2*n := by unfold P; compute_degree; omega
  have hM2 : 0 < M^2 := by positivity
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |P.eval x| ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hM.le).2 (hb (arccos x))
    have hs := sin_sq_add_cos_sq (arccos x)
    rw [cos_arccos hx.1 hx.2] at h hs
    rw [sq_abs, mul_pow, show sin (arccos x)^2 = 1-x^2 by linarith] at h
    have hx2 : 0 ≤ 1-x^2 := by nlinarith
    simp only [P, eval_sub, eval_mul, eval_C, eval_one, eval_pow, eval_X]
    apply abs_le.mpr
    constructor
    · field_simp [hM2.ne']; nlinarith
    · linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2/M^2) hx2) (sq_nonneg (B.eval x))]
  have h : P.derivative.eval 1 ≤ ((2*n:ℕ):ℝ)^2 := by
    simpa [derivative_T_eval_one] using
      (eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1)
        le_rfl (degree_le_of_natDegree_le hd) hp)
  have he : P.derivative.eval 1 = 4*(B.eval 1)^2/M^2 := by
    simp [P, derivative_mul, derivative_pow]
    ring
  rw [he, div_le_iff₀ hM2] at h
  push_cast at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith

lemma trig_lipschitz {n : ℕ} (a : Fin (n+1) → ℝ) {M : ℝ}
    (hM : 0 < M) (hb : ∀ x, |trig a x| ≤ M) (x y : ℝ) :
    |trig a x - trig a y| ≤ (n:ℝ)*M*|x-y| := by
  by_cases hn : n = 0
  · subst n; simp [trig]
  let d (k : Fin (n+1)) (s : ℝ) := a k * (-sin ((k.val : ℝ)*s)) * (k.val : ℝ)
  have hder (s : ℝ) : HasDerivAt (trig a) (∑ k, d k s) s := by
    unfold trig
    apply HasDerivAt.fun_sum
    intro k _
    simpa [d, Function.comp_def, mul_assoc] using
      (((hasDerivAt_cos ((k.val : ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (k.val:ℝ))).const_mul (a k))
  have bound (s : ℝ) : |deriv (trig a) s| ≤ (n:ℝ)*M := by
    let b (k : Fin n) := a k.succ * (-sin ((k.succ.val : ℝ)*s))
    let B := ∑ k : Fin n, Polynomial.C (b k) * U ℝ (k.val : ℤ)
    have hB : B.natDegree < n := by
      suffices B.natDegree ≤ n-1 by omega
      apply natDegree_sum_le_of_forall_le
      intro k _
      refine (natDegree_C_mul_le ..).trans ?_
      rw [natDegree_U_natCast]
      omega
    have odd (t : ℝ) : trig a (s+t) - trig a (s-t) = 2*(sin t * B.eval (cos t)) := by
      simp only [trig, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_mul, cos_zero,
        mul_one, add_sub_add_left_eq_sub, ← sum_sub_distrib, B, eval_finsetSum, eval_mul,
        eval_C, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [show 2 * (sin t * (b k * (U ℝ (k.val:ℤ)).eval (cos t))) =
        2 * b k * ((U ℝ (k.val:ℤ)).eval (cos t) * sin t) by ring, U_real_cos]
      simp only [b, Fin.val_succ, Int.cast_natCast, Nat.cast_succ, mul_add, mul_sub, cos_add, cos_sub]
      ring
    have hb' (t : ℝ) : |sin t * B.eval (cos t)| ≤ M := by grind
    rw [(hder s).deriv, show ∑ k, d k s = B.eval 1 by
      simp [Fin.sum_univ_succ, d, B, b, eval_finsetSum, U_eval_one]]
    exact odd_endpoint B hB hM hb'
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hder s).differentiableAt)
      (fun s _ => by simpa only [Real.norm_eq_abs] using bound s)
      (Set.mem_univ y) (Set.mem_univ x)

def angle (N t : ℕ) : ℝ := ((t : ℝ) + 1/2) * π / N
def mode (N k t : ℕ) : ℝ := cos ((k : ℝ) * angle N t)

lemma mode_zero {N k : ℕ} (hk : 0 < k) (hkn : k < 2*N) :
    ∑ t : Fin N, mode N k t = 0 := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkn' : (k:ℝ) < 2*(N:ℝ) := by exact_mod_cast hkn
  let a : ℝ := (k:ℝ)*π/N
  have ha : 0 < a/2 := by positivity
  have hap : a/2 < π := by
    dsimp [a]
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hkn' pi_pos]
  have hNa : (N:ℝ)*a/2 = (k:ℝ)*π/2 := by grind
  have hs := sin_mul_sum_cos N a (a/2)
  rw [show ((N:ℝ)-1)*a/2+a/2 = (N:ℝ)*a/2 by ring, hNa] at hs
  have hz : sin ((k:ℝ)*π/2) * cos ((k:ℝ)*π/2) = 0 := by
    have h := sin_two_mul ((k:ℝ)*π/2)
    rw [show 2*((k:ℝ)*π/2) = (k:ℝ)*π by ring, sin_nat_mul_pi] at h
    grind
  rw [hz] at hs
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [mode, angle, show ∀ t : ℕ, (k:ℝ)*((t+1/2)*π/N) = a*t+a/2 by
    intro t; dsimp [a]; ring] using
      (mul_eq_zero.mp hs).resolve_left (sin_pos_of_pos_of_lt_pi ha hap).ne'

lemma cos_product (r x y : ℝ) :
    2 * (cos (r*x) * cos (r*y)) = cos (r*(x+y)) + cos (r*(x-y)) := by
  rw [mul_add, mul_sub, cos_add, cos_sub]
  ring

lemma gram {N k l : ℕ} (hk : k < N) (hl : l < N) :
    ∑ t : Fin N, mode N k t * mode N l t =
      if k = l then (if k = 0 then (N:ℝ) else (N:ℝ)/2) else 0 := by
  have prod {k l : ℕ} (hle : l ≤ k) :
      2 * (∑ t : Fin N, mode N k t * mode N l t) =
        (∑ t : Fin N, mode N (k+l) t) + ∑ t : Fin N, mode N (k-l) t := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simpa [mode, Nat.cast_sub hle, ← add_mul, ← sub_mul] using
      cos_product 1 ((k:ℝ)*angle N t) ((l:ℝ)*angle N t)
  rcases lt_trichotomy k l with h | rfl | h
  · rw [if_neg h.ne]
    have hp := prod (k := l) h.le
    rw [mode_zero (by omega) (by omega), mode_zero (by omega) (by omega)] at hp
    simpa only [mul_comm (mode N l _), mul_eq_zero, OfNat.ofNat_ne_zero, false_or, add_zero] using hp
  · by_cases h : k = 0
    · simp [h, mode]
    have hp := prod (k := k) le_rfl
    rw [mode_zero (by omega) (by omega)] at hp
    simp [mode, h] at hp ⊢
    linarith
  · rw [if_neg h.ne']
    have hp := prod h.le
    rw [mode_zero (by omega) (by omega), mode_zero (by omega) (by omega)] at hp
    linarith

lemma angle_near {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    ∃ t : Fin N, |x - angle N t| ≤ π/N := by
  let u := x * N / π
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hx.1 (Nat.cast_nonneg _)) pi_pos.le
  have huN : u ≤ N := (div_le_iff₀ pi_pos).2
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg N))
  let k := min ⌊u⌋₊ (N-1)
  have hk : k < N := (min_le_right ..).trans_lt (by omega)
  have hlo : (k:ℝ) ≤ u := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hu)
  have hhi : u ≤ (k:ℝ)+1 := by
    rcases le_total ⌊u⌋₊ (N-1) with h | h
    · rw [show k = _ from min_eq_left h]
      exact (Nat.lt_floor_add_one u).le
    · aesop
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hxe : x = u*π/N := by grind
  refine ⟨⟨k,hk⟩, ?_⟩
  change |x-((k:ℝ)+1/2)*π/N| ≤ π/N
  rw [hxe, ← sub_div, ← sub_mul, abs_div, abs_of_pos hNR, abs_mul, abs_of_pos pi_pos]
  have hab : |u-((k:ℝ)+1/2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left pi_pos.le hab) hNR.le

-- The sine harmonic sums stay bounded even when their unsigned mass grows.
lemma abel_bound (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hm : ∀ i, f (i+1) ≤ f i) (hg : ∀ l, |∑ i ∈ range l, g i| ≤ 1) (m : ℕ) :
    |∑ i ∈ range m, f i * g i| ≤ f 0 := by
  have h := sum_range_by_parts f g m
  simp only [smul_eq_mul] at h
  rw [h]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_of_nonneg (hf _)]
  have ht : |∑ i ∈ range (m-1), (f (i+1) - f i) * ∑ j ∈ range (i+1), g j|
      ≤ f 0 - f (m-1) := calc
    _ ≤ ∑ i ∈ range (m-1), |(f (i+1) - f i) * ∑ j ∈ range (i+1), g j| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ range (m-1), (f i - f (i+1)) := sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hm i)), neg_sub]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hm i)) (hg _)
    _ = _ := by
      simp_rw [← neg_sub (f (_+1)), sum_neg_distrib, sum_range_sub, neg_sub]
  linarith [mul_le_of_le_one_right (hf (m-1)) (hg m)]

lemma sin_multiple (x : ℝ) (n : ℕ) : |sin ((n:ℝ)*x)| ≤ (n:ℝ)*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg (sin ((n:ℝ)*x))) (abs_cos_le_one x),
      mul_le_of_le_one_left (abs_nonneg (sin x)) (abs_cos_le_one ((n:ℝ)*x))]

def term (x : ℝ) (j : ℕ) := sin ((j:ℝ)*x)/(j:ℝ)

lemma term_le (x : ℝ) (j : ℕ) : |term x j| ≤ 2*|sin (x/2)| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [term]
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  rw [term, abs_div, abs_of_pos hj', div_le_iff₀ hj']
  have h := sin_multiple (x/2) (2*j)
  grind

lemma sine_tail (x : ℝ) {J : ℕ} (hJ : 0 < J) (m : ℕ)
    (hcut : 1 ≤ (J:ℝ)*|sin (x/2)|) :
    |∑ i ∈ range m, term x (J+i)| ≤ 1 := by
  let f (i : ℕ) := 1 / ((J:ℝ)+i)
  let g (i : ℕ) := sin (x/2) * sin (x*i+x*J)
  have hJR : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hg (l : ℕ) : |∑ i ∈ range l, g i| ≤ 1 := by
    simp only [g, ← mul_sum, sin_mul_sum_sin, abs_mul]
    exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  have hf (i : ℕ) : f (i+1) ≤ f i := by
    apply one_div_le_one_div_of_le (by positivity)
    simp
  have h := abel_bound f g (fun i => by dsimp [f]; positivity) hf hg m
  have eq (i : ℕ) : f i * g i = sin (x/2)*term x (J+i) := by
    simp only [f, g, term, Nat.cast_add, add_mul]
    ring
  simp_rw [eq] at h
  rw [← mul_sum, abs_mul] at h
  have hs : 0 < |sin (x/2)| := by nlinarith
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_one, mul_comm]
  exact (by simpa [f, mul_comm] using h : _ ≤ 1/(J:ℝ)).trans
    ((div_le_iff₀ hJR).2 (by rwa [mul_comm]))

lemma sine_prefix (x : ℝ) (L : ℕ) : |∑ j ∈ range L, term x j| ≤ 5 := by
  let s := |sin (x/2)|
  have small (m : ℕ) : |∑ j ∈ range m, term x j| ≤ (m:ℝ)*(2*s) := calc
    _ ≤ ∑ j ∈ range m, |term x j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ range m, 2*s := sum_le_sum fun j _ => term_le x j
    _ = _ := by simp
  rcases (abs_nonneg (sin (x/2))).eq_or_lt with hz | hs
  · have h := small L
    change 0 = s at hz
    rw [← hz] at h
    linarith
  change 0 < s at hs
  let M := ⌈1/s⌉₊
  have hlo : 1 ≤ (M:ℝ)*s := (div_le_iff₀ hs).1 (Nat.le_ceil _)
  have hhi : (M:ℝ)*s ≤ 2 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ 1/s by positivity)) hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
    linarith [abs_sin_le_one (x/2)]
  by_cases hLM : L ≤ M
  · have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLM) (show 0 ≤ s from hs.le)
    linarith [small L]
  have hML : M ≤ L := by omega
  rw [← sum_range_add_sum_Ico _ hML]
  refine (abs_add_le ..).trans ?_
  have ht : |∑ j ∈ Ico M L, term x j| ≤ 1 := by
    rw [sum_Ico_eq_sum_range]
    exact sine_tail x (Nat.ceil_pos.mpr (by positivity)) (L-M) hlo
  grind

lemma harmonic_kernel (n J L : ℕ) (x y : ℝ) (hJL : J ≤ L) :
    |∑ j ∈ Ico J L,
      (cos (((n:ℝ)-j)*x) * cos (((n:ℝ)-j)*y) -
       cos (((n:ℝ)+j)*x) * cos (((n:ℝ)+j)*y)) / (j:ℝ)| ≤ 20 := by
  have hb (z : ℝ) : |∑ j ∈ Ico J L, term z j| ≤ 10 := by
    rw [sum_Ico_eq_sub _ hJL]
    exact (abs_sub ..).trans (by linarith [sine_prefix z L, sine_prefix z J])
  have diff (a b z : ℝ) : cos ((a-b)*z) - cos ((a+b)*z) = 2*sin (a*z)*sin (b*z) := by grind [sub_mul, add_mul, cos_sub, cos_add]
  have eq (j : ℕ) :
      (cos (((n:ℝ)-j)*x) * cos (((n:ℝ)-j)*y) -
       cos (((n:ℝ)+j)*x) * cos (((n:ℝ)+j)*y)) / (j:ℝ) =
      sin (n*(x+y))*term (x+y) j + sin (n*(x-y))*term (x-y) j := by
    simp only [term, ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination (cos_product ((n:ℝ)-j) x y - cos_product ((n:ℝ)+j) x y +
      diff n j (x+y) + diff n j (x-y)) / 2
  simp_rw [eq]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have h (z : ℝ) : |sin (n*z)| * |∑ j ∈ Ico J L, term z j| ≤ 10 :=
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hb z)
  linarith [h (x+y), h (x-y)]

lemma dyadic_sum {J : ℕ} (hJ : 0 < J) (q : ℕ) :
    (q:ℝ)/2 ≤ ∑ j ∈ Ico J (2^q*J), 1/(j:ℝ) := by
  have block (L : ℕ) (hL : 0 < L) : (1:ℝ)/2 ≤ ∑ j ∈ Ico L (2*L), 1/(j:ℝ) := calc
    _ = ∑ _ ∈ Ico L (2*L), (1:ℝ)/(2*L) := by
      rw [sum_const, Nat.card_Ico, show 2*L-L = L by omega, nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum fun j hj => by
      have hj' := mem_Ico.mp hj
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (hL.trans_le hj'.1))
        (by exact_mod_cast hj'.2.le)
  induction q with
  | zero => simp
  | succ q ih =>
    have hstart : J ≤ 2^q*J := by
      simpa using Nat.mul_le_mul_right J (show 1 ≤ (2:ℕ)^q from Nat.pow_pos (by decide))
    have hstop : 2^q*J ≤ 2*(2^q*J) := by omega
    rw [show 2^(q+1)*J = 2*(2^q*J) by ring, ← sum_Ico_consecutive _ hstart hstop, Nat.cast_succ]
    linarith [block (2^q*J) (by positivity)]

lemma choose_band (q n : ℕ) (hn : 2*2^q ≤ n) :
    ∃ J : ℕ, 0 < J ∧ 2*(2^q*J) ≤ n ∧ n ≤ 4*(2^q*J) := by
  let d := 2*2^q
  let J := n/d
  have hd : 0 < d := by grind
  have hJ : 0 < J := Nat.div_pos hn hd
  have hlo : d*J ≤ n := Nat.mul_div_le n d
  have hrem := Nat.mod_lt n hd
  have he : n % d + d*J = n := Nat.mod_add_div n d
  have hle : d ≤ d*J := by nlinarith
  have hdJ : d*J = 2*(2^q*J) := Nat.mul_assoc ..
  refine ⟨J, hJ, by rwa [← hdJ], ?_⟩
  rw [← Nat.mul_assoc, show 4 * 2^q = 2*d by dsimp [d]; ring, Nat.mul_assoc]
  omega
-- Hahn–Banach extends evaluation on the range of the sampling map.
lemma weights {κ ι : Type} [Fintype κ] [Fintype ι] (v : κ → ι → ℝ) (p : κ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a : κ → ℝ, |∑ k, a k * p k| ≤ K * ‖fun i => ∑ k, a k * v k i‖) :
    ∃ w : ι → ℝ, (∑ i, |w i|) ≤ K ∧ ∀ k, (∑ i, w i * v k i) = p k := by
  classical
  let S : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun a i => ∑ k, a k * v k i
      map_add' := by intro a b; ext i; simp [add_mul, sum_add_distrib]
      map_smul' := by intro c a; ext i; simp [smul_eq_mul, mul_sum, mul_assoc] }
  let T : (κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑ k, a k * p k
      map_add' := by intro a b; simp [add_mul, sum_add_distrib]
      map_smul' := by intro c a; simp [smul_eq_mul, mul_sum, mul_assoc] }
  have hker : S.ker ≤ T.ker := by
    intro a ha
    change S a = 0 at ha
    change T a = 0
    have h : ‖T a‖ ≤ K * ‖S a‖ := hb a
    exact norm_le_zero_iff.mp (by simpa [ha] using h)
  let F := (S.ker.liftQ T hker).comp S.quotKerEquivRange.symm.toLinearMap
  have hF (a : κ → ℝ) : F ⟨S a, LinearMap.mem_range_self S a⟩ = T a :=
    congrArg (S.ker.liftQ T hker) (S.quotKerEquivRange_symm_apply_image a _)
  have hbound (x : S.range) : ‖F x‖ ≤ K * ‖x‖ := by
    rcases x with ⟨_, ⟨a, rfl⟩⟩
    rw [hF]
    exact hb a
  let f := F.mkContinuous K hbound
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq S.range f
  have hnK : ‖g‖ ≤ K := hn.trans_le (F.mkContinuous_norm_le hK hbound)
  let w (i : ι) := g (Pi.single i 1)
  have repr (b : ι → ℝ) : (∑ i, w i * b i) = g b := by
    have he : (∑ i, b i • Pi.single i (1:ℝ)) = b := by
      funext j
      simp [Pi.single_apply]
    calc
      _ = g (∑ i, b i • Pi.single i (1:ℝ)) := by simp [w, smul_eq_mul, mul_comm]
      _ = _ := congrArg g he
  let s (i : ι) : ℝ := if 0 ≤ w i then 1 else -1
  have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by aesop
  have sign (i : ι) : |w i| = w i * s i := by grind
  refine ⟨w, ?_, ?_⟩
  · rw [show (∑ i, |w i|) = g s by simp_rw [sign]; exact repr s]
    exact (le_abs_self _).trans ((g.le_opNorm s).trans
      (by simpa using mul_le_mul hnK hs (norm_nonneg _) hK))
  · intro k
    let a : κ → ℝ := fun j => if j = k then 1 else 0
    have h := (repr (S a)).trans ((hg ⟨S a, LinearMap.mem_range_self S a⟩).trans (hF a))
    simpa [S, T, a, ite_mul] using h

lemma grid_weights {n m N : ℕ} (hN : 0 < N) {A : ℝ} (hA : 0 < A)
    (hmesh : 2*A*((n:ℝ)*(π/N)) ≤ 1)
    (x : Fin m → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 π)
    (h : ∀ a : Fin (n+1) → ℝ, ∀ t, ∃ i, |trig a t| ≤ A*|trig a (x i)|) :
    ∃ (Y : Finset (Fin N)) (w : Fin N → Y → ℝ), Y.card ≤ m ∧
      (∀ t, (∑ i, |w t i|) ≤ 2*A) ∧
      ∀ k ≤ n, ∀ t, (∑ i, w t i * mode N k (i:Fin N)) = mode N k t := by
  classical
  choose f hf using fun i => angle_near hN (hx i)
  let Y := univ.image f
  have hb (a : Fin (n+1) → ℝ) (t : ℝ) :
      |trig a t| ≤ (2*A) * ‖fun i : Y => trig a (angle N (i:Fin N))‖ := by
    obtain ⟨z, hz⟩ := peak a
    refine (hz t).trans ?_
    rcases (abs_nonneg (trig a z)).eq_or_lt with h0 | hM
    · rw [← h0]; positivity
    obtain ⟨i, hi⟩ := h a z
    let j : Y := ⟨f i, mem_image_of_mem f (mem_univ i)⟩
    have hd := (trig_lipschitz a hM hz (x i) (angle N (f i))).trans
      (mul_le_mul_of_nonneg_left (hf i) (by positivity))
    have ht : |trig a (x i)| ≤
        |trig a (x i)-trig a (angle N (f i))| + |trig a (angle N (f i))| := by
      simpa using abs_add_le (trig a (x i)-trig a (angle N (f i))) (trig a (angle N (f i)))
    have hh := mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add hd le_rfl)) hA.le
    have hm := mul_le_mul_of_nonneg_right hmesh hM.le
    have hnorm := norm_le_pi_norm (fun i : Y => trig a (angle N (i:Fin N))) j
    change ‖trig a (angle N (f i))‖ ≤ _ at hnorm
    rw [Real.norm_eq_abs] at hnorm
    nlinarith only [hi, hh, hm, mul_le_mul_of_nonneg_left hnorm hA.le]
  have rows (t : Fin N) := weights
    (fun (k : Fin (n+1)) (i : Y) => mode N k (i:Fin N))
    (fun k => mode N k t) (by positivity : 0 ≤ 2*A) (fun a => hb a (angle N t))
  choose w hw hrep using rows
  exact ⟨Y, w, card_image_le.trans_eq (by simp), hw,
    fun k hk t => hrep t ⟨k, Nat.lt_succ_of_le hk⟩⟩

abbrev E (ι : Type) := EuclideanSpace ℝ ι

def vec {ι : Type} (x : ι → ℝ) : E ι := WithLp.toLp 2 x

lemma inner_vec {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    ⟪vec x, vec y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, vec, mul_comm]

def cosineVec (N k : ℕ) : E (Fin N) := vec fun t => mode N k t

lemma inner_cosine {N k l : ℕ} (hk : k < N) (hl : l < N) :
    ⟪cosineVec N k, cosineVec N l⟫_ℝ =
      if k = l then (if k = 0 then (N:ℝ) else (N:ℝ)/2) else 0 :=
  (inner_vec ..).trans (gram hk hl)

lemma cosine_bessel {κ : Type} [Fintype κ] {N : ℕ} (hN : 0 < N)
    (f : κ → ℕ) (hf : Function.Injective f) (hk : ∀ j, 0 < f j ∧ f j < N) (x : E (Fin N)) :
    ∑ j, ⟪cosineVec N (f j), x⟫_ℝ^2 ≤ (N:ℝ)*‖x‖^2 := by
  classical
  let c := √((N:ℝ)/2)
  have hp : (0:ℝ) < (N:ℝ)/2 := by positivity
  have hc : 0 < c := sqrt_pos.2 hp
  have hs : c^2 = (N:ℝ)/2 := sq_sqrt hp.le
  have ho : Orthonormal ℝ (fun j => c⁻¹ • cosineVec N (f j)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, inner_cosine (hk i).2 (hk j).2]
    grind
  have hh := ho.sum_inner_products_le (s := (univ : Finset κ)) x
  simp only [real_inner_smul_left, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_sum, inv_pow, hs] at hh
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hh
  exact hh.trans (by
    rw [mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

def rowTrace {N : ℕ} {Y : Finset (Fin N)} (w : Fin N → Y → ℝ) :
    (Fin N → Y → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ t, ∑ i, w t i * f t i) / N
  map_add' f g := by simp [mul_add, sum_add_distrib, add_div]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (w _ _) a, ← mul_sum]
    ring

def tensor {N : ℕ} (Y : Finset (Fin N)) (k : ℕ) (t : Fin N) (i : Y) : ℝ :=
  mode N k t * mode N k (i:Fin N)

def diagonal {N : ℕ} {Y : Finset (Fin N)} (w : Fin N → Y → ℝ) (k : ℕ) : ℝ :=
  rowTrace w (tensor Y k)

lemma diagonal_eq {N : ℕ} {Y : Finset (Fin N)} (w : Fin N → Y → ℝ) (k : ℕ) :
    diagonal w k = ⟪cosineVec N k, vec fun t => ∑ i, w t i * mode N k (i:Fin N)⟫_ℝ / N := by
  rw [diagonal, cosineVec, inner_vec]
  change (∑ t, ∑ i, w t i * tensor Y k t i) / N = _
  simp_rw [tensor, mul_sum, mul_left_comm (w _ _)]

-- Only the part of the reconstruction range orthogonal to the reproduced
-- modes contributes to the high diagonal. Bessel bounds the two factors.
lemma high_diagonal {N n : ℕ} (hN : 2*n < N)
    {Y : Finset (Fin N)} (w : Fin N → Y → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ t, ∑ i, |w t i| ≤ K)
    (hrep : ∀ k ≤ n, ∀ t : Fin N, (∑ i, w t i * mode N k (i:Fin N)) = mode N k t)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j ∧ j ≤ n) :
    ∃ r : ℕ, n+1+r ≤ Y.card ∧
      ∑ j ∈ s, |diagonal w (n+j)| ≤ K * √((N:ℝ)*r) := by
  classical
  let z := cosineVec N
  let W : (Y → ℝ) →ₗ[ℝ] E (Fin N) :=
    { toFun := fun x => vec fun t => ∑ i, w t i * x i
      map_add' := by intro x y; ext t; simp [vec, mul_add, sum_add_distrib]
      map_smul' := by
        intro a x
        ext t
        simp [vec, smul_eq_mul, mul_sum, mul_left_comm (w _ _)] }
  let A (k : ℕ) := W fun i => mode N k (i:Fin N)
  let u (k : Fin (n+1)) := z k
  let U := Submodule.span ℝ (Set.range u)
  let V := Uᗮ ⊓ W.range
  let r := Module.finrank ℝ V
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hU : U ≤ W.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨fun i => mode N k (i:Fin N), ?_⟩
    ext t
    exact hrep k (by omega) t
  have hdim : Module.finrank ℝ U = n+1 := by
    have hu (k l : Fin (n+1)) := inner_cosine (N := N) (k := k.val) (l := l.val) (by omega) (by omega)
    have hi : LinearIndependent ℝ u := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
      · intro k
        apply real_inner_self_pos.mp
        change 0 < ⟪z k, z k⟫_ℝ
        rw [hu k k, if_pos rfl]
        split <;> positivity
      · intro k l hkl
        change ⟪z k, z l⟫_ℝ = 0
        rw [hu k l, if_neg (fun h => hkl (Fin.ext h))]
    simpa [U] using finrank_span_eq_card hi
  have hr : n+1+r ≤ Y.card := by
    rw [← hdim, Submodule.finrank_add_inf_finrank_orthogonal hU]
    simpa [Module.finrank_pi] using W.finrank_range_le
  let f (j : s) := n+j.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Nat.add_left_cancel h)
  have hfN (j : s) : 0 < f j ∧ f j < N := by
    have := hs j j.property
    dsimp [f]
    omega
  have hz (j : s) : z (f j) ∈ Uᗮ := by
    have hker : U ≤ (innerSL ℝ (z (f j))).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change ⟪z (f j), z k⟫_ℝ = 0
      rw [inner_cosine (hfN j).2 (by omega), if_neg]
      have := (hs j j.property).1
      dsimp [f]
      omega
    exact (U.mem_orthogonal' _).2 fun _ hu => hker hu
  let v (j : s) : V := ⟨Uᗮ.starProjection (A (f j)), by
    refine ⟨(Uᗮ.orthogonalProjectionOnto _).property, ?_⟩
    rw [U.starProjection_orthogonal_val]
    exact W.range.sub_mem (LinearMap.mem_range_self W _)
      (hU (U.orthogonalProjectionOnto _).property)⟩
  let p (j : s) := V.orthogonalProjectionOnto (z (f j))
  have hvp (j : s) : ⟪p j, v j⟫_ℝ = ⟪z (f j), A (f j)⟫_ℝ := by
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪z (f j), Uᗮ.starProjection (A (f j))⟫_ℝ = _
    rw [← Uᗮ.inner_starProjection_left_eq_right, Uᗮ.starProjection_eq_self_iff.mpr (hz j)]
  let b := stdOrthonormalBasis ℝ V
  have hp : ∑ j, ‖p j‖^2 ≤ (N:ℝ)*r := calc
    _ = ∑ i, ∑ j, ⟪z (f j), (b i : E (Fin N))⟫_ℝ^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [← b.sum_sq_inner_left, p, V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ ≤ ∑ i, (N:ℝ)*‖(b i : E (Fin N))‖^2 :=
      sum_le_sum fun i _ => cosine_bessel (by omega) f hf hfN (b i)
    _ = _ := by
      have hb (i) : ‖(b i : E (Fin N))‖ = 1 := b.orthonormal.norm_eq_one i
      simp [hb, r, mul_comm]
  let pad (t : Fin N) : E (Fin N) := ∑ i : Y, EuclideanSpace.single (i:Fin N) (w t i)
  have hpad (t : Fin N) (x : E (Fin N)) :
      ⟪pad t, x⟫_ℝ = ∑ i : Y, w t i * x i := by
    simp [pad, sum_inner, EuclideanSpace.inner_single_left]
  have hpadNorm (t : Fin N) : ‖pad t‖^2 ≤ K^2 := by
    have h (i : Y) : pad t (i:Fin N) = w t i := by
      simp only [pad, WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single,
        Pi.single_apply, Subtype.val_inj]
      simp
    rw [← real_inner_self_eq_norm_sq, hpad]
    simp_rw [h, ← pow_two]
    calc
      _ ≤ (∑ i, |w t i|)^2 := by
        simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s := univ) (fun i _ => abs_nonneg (w t i))
      _ ≤ _ := by gcongr; exact hrow t
  have hA (k : ℕ) (t : Fin N) : A k t = ⟪z k, pad t⟫_ℝ := by
    rw [real_inner_comm, hpad]
    rfl
  have hv : ∑ j, ‖v j‖^2 ≤ ((N:ℝ)*K)^2 := calc
    _ ≤ ∑ j, ‖A (f j)‖^2 := sum_le_sum fun j _ => by
      gcongr
      exact Uᗮ.norm_starProjection_apply_le _
    _ = ∑ t, ∑ j, ⟪z (f j), pad t⟫_ℝ^2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq, hA]
      exact sum_comm
    _ ≤ ∑ _ : Fin N, (N:ℝ)*K^2 := sum_le_sum fun t _ =>
      (cosine_bessel (by omega) f hf hfN (pad t)).trans
        (mul_le_mul_of_nonneg_left (hpadNorm t) hN'.le)
    _ = _ := by simp; ring
  have hcs : ∑ j, |⟪p j, v j⟫_ℝ| ≤ ((N:ℝ)*K)*√((N:ℝ)*r) := calc
    _ ≤ ∑ j, ‖v j‖ * ‖p j‖ := sum_le_sum fun j _ => by
      rw [real_inner_comm]
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (v j) (p j)
    _ ≤ √(∑ j, ‖v j‖^2) * √(∑ j, ‖p j‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      rw [← sqrt_sq (show 0 ≤ (N:ℝ)*K by positivity)]
      exact mul_le_mul (sqrt_le_sqrt hv) (sqrt_le_sqrt hp) (sqrt_nonneg _) (sqrt_nonneg _)
  refine ⟨r, hr, ?_⟩
  rw [← sum_coe_sort]
  have hd (j : s) : diagonal w (n+j) = ⟪p j, v j⟫_ℝ / N := by
    rw [hvp, diagonal_eq]
    rfl
  simp_rw [hd, abs_div, abs_of_pos hN']
  rw [← sum_div, div_le_iff₀ hN']
  rw [show K*√((N:ℝ)*r)*N = ((N:ℝ)*K)*√((N:ℝ)*r) by ring]
  exact hcs

lemma rowTrace_bound {N : ℕ} {Y : Finset (Fin N)} (hN : (0:ℝ) < N)
    (w f : Fin N → Y → ℝ) {K : ℝ} (hw : ∀ t, ∑ i, |w t i| ≤ K)
    (hf : ∀ t i, |f t i| ≤ 20) : |rowTrace w f| ≤ K*20 := by
  change |(∑ t, ∑ i, w t i * f t i) / N| ≤ _
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc
    _ ≤ ∑ t, |∑ i, w t i * f t i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin N, K*20 := sum_le_sum fun t _ => calc
      _ ≤ ∑ i, |w t i * f t i| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i, |w t i| * 20 := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf t i) (abs_nonneg _)
      _ ≤ K*20 := by rw [← sum_mul]; gcongr; exact hw t
    _ = _ := by simp [mul_comm]

lemma impossible_grid {n N J q : ℕ} (hN : 2*n < N) (hJ : 0 < J)
    (hend : 2*(2^q*J) ≤ n)
    {Y : Finset (Fin N)} (w : Fin N → Y → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hcount : (N:ℝ)*((Y.card:ℝ)-n) ≤ (J:ℝ)^2) (hq : 84*K < (q:ℝ))
    (hrow : ∀ t, ∑ i, |w t i| ≤ K)
    (hrep : ∀ k ≤ n, ∀ t : Fin N, (∑ i, w t i * mode N k (i:Fin N)) = mode N k t) :
    False := by
  let s := Ico J (2^q*J)
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs (j : ℕ) (hj : j ∈ s) : 0 < j ∧ j < n := by grind
  obtain ⟨r, hr, hhigh⟩ := high_diagonal hN w hK hrow hrep s (fun j hj =>
    ⟨(hs j hj).1, (hs j hj).2.le⟩)
  have hrc : (r:ℝ) ≤ (Y.card:ℝ)-n := by
    have h : (n:ℝ)+1+r ≤ Y.card := by exact_mod_cast hr
    grind
  have hroot : √((N:ℝ)*r) ≤ (J:ℝ) := sqrt_le_iff.mpr
    ⟨hJ'.le, (mul_le_mul_of_nonneg_left hrc hN'.le).trans hcount⟩
  have hhi : ∑ j ∈ s, (1/(j:ℝ))*diagonal w (n+j) ≤ K := calc
    _ ≤ (1/(J:ℝ))*∑ j ∈ s, |diagonal w (n+j)| := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le hJ' (Nat.cast_le.mpr (mem_Ico.mp hj).1)) (abs_nonneg _)
    _ ≤ (1/(J:ℝ))*(K*√((N:ℝ)*r)) := by gcongr
    _ ≤ (1/(J:ℝ))*(K*J) := by gcongr
    _ = _ := by field_simp
  have hlo (j : ℕ) (hj : j ∈ s) : diagonal w (n-j) = 1/2 := by
    rw [diagonal_eq]
    have ht : (vec fun t => ∑ i, w t i * mode N (n-j) (i:Fin N)) = cosineVec N (n-j) := by aesop
    have h := (hs j hj).2
    rw [ht, inner_cosine (by omega) (by omega), if_pos rfl, if_neg (by omega)]
    grind
  let F := ∑ j ∈ s, (1/(j:ℝ)) • (tensor Y (n-j) - tensor Y (n+j))
  have hJL : J ≤ 2^q*J := by
    simpa using Nat.mul_le_mul_right J (show 1 ≤ (2:ℕ)^q from Nat.pow_pos (by decide))
  have hk (t : Fin N) (i : Y) : |F t i| ≤ 20 := by
    have he : F t i = ∑ j ∈ s,
        (cos (((n:ℝ)-j)*angle N t)*cos (((n:ℝ)-j)*angle N (i:Fin N)) -
         cos (((n:ℝ)+j)*angle N t)*cos (((n:ℝ)+j)*angle N (i:Fin N)))/(j:ℝ) := by
      simp only [F, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact sum_congr rfl fun j hj => by
        simp only [tensor, mode, Nat.cast_sub (hs j hj).2.le, Nat.cast_add]
        ring
    rw [he]
    exact harmonic_kernel n J (2^q*J) (angle N t) (angle N (i:Fin N)) hJL
  have he : rowTrace w F = (1/2:ℝ)*∑ j ∈ s, 1/(j:ℝ) -
      ∑ j ∈ s, (1/(j:ℝ))*diagonal w (n+j) := by
    simp only [F, map_sum, map_smul, map_sub, diagonal, smul_eq_mul, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun j hj => by
      change 1/(j:ℝ)*diagonal w (n-j) = _
      grind
  have ht := (le_abs_self (rowTrace w F)).trans (rowTrace_bound hN' w F hrow hk)
  rw [he] at ht
  linarith [dyadic_sum hJ q]

lemma cosine_growth (A : ℝ) (hA : 0 < A) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (1+ε)*n →
      ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc 0 π) →
        ∃ (a : Fin (n+1) → ℝ) (t : ℝ), 0 < |trig a t| ∧
          ∀ i, A*|trig a (x i)| < |trig a t| := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt (2*A*π + 2)
  obtain ⟨q, hq⟩ := exists_nat_gt (84*(2*A))
  let D := (4:ℝ)*2^q
  have hD : 0 < D := by positivity
  have hL' : 2 < L := by
    exact_mod_cast (show (2:ℝ) < (L:ℝ) by linarith [mul_pos (by positivity : 0 < 2*A) pi_pos])
  let ε := 1/((L:ℝ)*D^2)
  refine ⟨ε, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*2^q)] with n hlarge
  intro m hm hsize x hx
  obtain ⟨J, hJ, hend, hwidth⟩ := choose_band q n hlarge
  let N := L*n
  have hn : 0 < n := (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))).trans_le hlarge
  have hN : 2*n < N := Nat.mul_lt_mul_of_pos_right hL' hn
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmesh : 2*A*((n:ℝ)*(π/N)) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hN', one_mul]
    simpa [N, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (show 2*A*π ≤ (L:ℝ) by linarith) (Nat.cast_nonneg n)
  by_contra! h
  have hdom (a : Fin (n+1) → ℝ) (t : ℝ) : ∃ i, |trig a t| ≤ A*|trig a (x i)| := by
    by_cases ht : 0 < |trig a t|
    · exact h a t ht
    · exact ⟨⟨0,hm⟩, (not_lt.mp ht).trans (by positivity)⟩
  obtain ⟨Y,w,hy,hrow,hrep⟩ := grid_weights (by omega : 0 < N) hA hmesh x hx hdom
  have hy' : (Y.card:ℝ) ≤ m := by exact_mod_cast hy
  have hdiff : (Y.card:ℝ)-n ≤ ε*n := by grind
  have hwidth' : (n:ℝ) ≤ D*J := by
    dsimp [D]
    exact_mod_cast (show n ≤ 4*2^q*J by simpa [Nat.mul_assoc] using hwidth)
  have hcount : (N:ℝ)*((Y.card:ℝ)-n) ≤ (J:ℝ)^2 := calc
    _ ≤ (N:ℝ)*(ε*n) := mul_le_mul_of_nonneg_left hdiff hN'.le
    _ = ((n:ℝ)/D)^2 := by grind
    _ ≤ _ := by
      gcongr
      exact (div_le_iff₀ hD).2 (by simpa [mul_comm] using hwidth')
  exact impossible_grid hN hJ hend w (by positivity) hcount hq hrow hrep

end Erdos1133.CosineGrid

open Filter Polynomial Real Erdos1133.CosineGrid in
theorem OMA.solution : type_of% @Erdos1133.erdos_1133.variants.weaker := by
  intro C hC
  let A := 4*(C+1)
  obtain ⟨ε, hε, h⟩ := cosine_growth A (by positivity)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn hpos
  let m := ⌊(1+ε)*(n:ℝ)⌋₊
  change ∀ x : Fin m → Set.Icc (-1:ℝ) 1, _
  intro x
  have hm : n ≤ m := Nat.le_floor (by
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg n)])
  obtain ⟨a,t,ht,hs⟩ := hn m (by omega) (Nat.floor_le (by positivity))
    (fun i => arccos (x i)) (fun i => ⟨arccos_nonneg _, arccos_le_pi _⟩)
  -- Leave room at the samples to add a degree-n term if needed.
  let c := 2*(C+1)/|trig a t|
  let P := Polynomial.C c * poly a
  have hc : 0 < c := by positivity
  have he (u : ℝ) : |P.eval (cos u)| = c*|trig a u| := by
    simp [P, abs_mul, abs_of_pos hc, poly_cos]
  have hd : P.natDegree ≤ n := (natDegree_C_mul_le ..).trans (poly_deg a)
  have hPx (i) : |P.eval (x i : ℝ)| ≤ 1/2 := by
    rw [← cos_arccos (x i).property.1 (x i).property.2, he]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    grind
  have hz : cos t ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _,cos_le_one _⟩
  rcases hd.eq_or_lt with hd | hd
  · grind
  let Q : ℝ[X] := Polynomial.C (1/2) * X^n
  have hQ : Q.natDegree = n := natDegree_C_mul_X_pow n _ (by norm_num)
  have hQx (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : |Q.eval u| ≤ 1/2 := by
    simp only [Q, eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hu))
  refine ⟨P+Q, (natDegree_add_eq_right_of_natDegree_lt (show P.natDegree < Q.natDegree by rwa [hQ])).trans hQ,
    fun i => ?_, cos t, hz, ?_⟩
  · grind [eval_add]
  · grind [eval_add, add_sub_cancel_right]
