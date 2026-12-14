import OMAReductions.R_mo_514729_R1

/-!
# Proof of `mo-514729.R1.H1`: positive curvature score in the small-bias regions

We prove that for every strictly increasing `a : ℕ → ℕ` with `a 0 = 2`, every `n : ℕ`, and
every `p ∈ (0, 1)` within `1 / (32 (n + 1) log (2 (n + 1)))` of `0` or `1`,
`∑ i < a n, (f_i''(p) log f_i(p) + (f_i'(p))^2 / f_i(p)) > 0`, where `f_i(p) = mass a p n i`.

1. **Symmetry (`p ↔ 1 - p`)**: `mass a (1 - p) n i = mass a p n (a n - 1 - i)`, so the curvature
   score is invariant under `p ↦ 1 - p`, reducing to `p ≤ 1 / (32 N log (2 N))` with `N = n + 1`.
2. **Bernstein expansion**: Writing `mass a p n i = ∑_{k=0}^N c_i(k) p^k (1 - p)^{N - k}` with
   `∑_i c_i(k) = C(N, k)`, dropping the nonpositive middle term of `(p^k (1 - p)^{N-k})''` and
   using `f_i(p) ≥ p^k (1 - p)^{N-k}` whenever `c_i(k) ≥ 1` decouples the logarithmic sum from `a`
   completely, yielding `∑_i f_i''(p) log f_i(p) ≥ 2 N (N-1) (1 + (N-2) p) log p +
   2 N (N-1) (1 + (N-2) (1-p)) log(1 - p)`.
3. **Cauchy–Schwarz Fisher lower bound**: Since `mass a p n (a n - 1) = (1 - p)^N`, applying
   Cauchy–Schwarz to the remaining positive atoms gives
   `∑_i (f_i'(p))^2 / f_i(p) ≥ (N (1 - p)^{N - 1})^2 / (1 - (1 - p)^N) ≥ N (1 - N p)^2 / p`.
4. **Comparison**: On `0 < p ≤ 1 / (32 N log (2 N))`, the Fisher term exceeds twice the magnitude
   of the logarithmic term, so the curvature score is strictly positive.
-/

namespace MO514729H1

open OMA.S_mo_514729 Set Finset
open scoped BigOperators

private lemma a_ge_two (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) (n : ℕ) : 2 ≤ a n := by
  have h := inc.monotone (Nat.zero_le n)
  omega

private lemma pad_sum_nat (m d : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m + d), (if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [sum_range_add]
  have h1 : (∑ i ∈ range m, if i < m then f i else 0) = ∑ i ∈ range m, f i :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have h2 : (∑ i ∈ range d, if m + i < m then f (m + i) else 0) = 0 :=
    sum_eq_zero fun i _ => if_neg (by omega)
  rw [h1, h2, add_zero]

private lemma slide_sum_nat (m d : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (d + m), (if d ≤ i ∧ i < d + m then f (i - d) else 0) = ∑ i ∈ range m, f i := by
  rw [sum_range_add]
  have h1 : (∑ i ∈ range d, if d ≤ i ∧ i < d + m then f (i - d) else 0) = 0 :=
    sum_eq_zero fun i hi => if_neg fun h => by have := mem_range.mp hi; omega
  rw [h1, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-! ### Part 1: Symmetry `p ↔ 1 - p` -/

private lemma mass_symm (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) :
    ∀ n p i, i < a n → mass a (1 - p) n i = mass a p n (a n - 1 - i)
  | 0, p, i, hi => by
    rw [start] at hi ⊢
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [mass]
  | n + 1, p, i, hi => by
    have hlt : a n < a (n + 1) := inc (Nat.lt_succ_self n)
    have h2 : 2 ≤ a n := a_ge_two a inc start n
    set off := a (n + 1) - a n
    set j := a (n + 1) - 1 - i
    have hj : j < a (n + 1) := by omega
    simp only [mass]
    have hiff1 : i < a n ↔ off ≤ j ∧ j < a (n + 1) := by omega
    have hiff2 : off ≤ i ∧ i < a (n + 1) ↔ j < a n := by omega
    have t1 : (if i < a n then mass a (1 - p) n i else 0) =
        (if off ≤ j ∧ j < a (n + 1) then mass a p n (j - off) else 0) := by
      by_cases h : i < a n
      · rw [if_pos h, if_pos (hiff1.mp h), mass_symm a inc start n p i h]
        congr 1; omega
      · rw [if_neg h, if_neg (mt hiff1.mpr h)]
    have t2 : (if off ≤ i ∧ i < a (n + 1) then mass a (1 - p) n (i - off) else 0) =
        (if j < a n then mass a p n j else 0) := by
      by_cases h : off ≤ i ∧ i < a (n + 1)
      · rw [if_pos h, if_pos (hiff2.mp h), mass_symm a inc start n p (i - off) (by omega)]
        congr 1; omega
      · rw [if_neg h, if_neg (mt hiff2.mpr h)]
    change (1 - p) * (if i < a n then mass a (1 - p) n i else 0) +
        (1 - (1 - p)) * (if off ≤ i ∧ i < a (n + 1) then mass a (1 - p) n (i - off) else 0) =
      p * (if j < a n then mass a p n j else 0) +
        (1 - p) * (if off ≤ j ∧ j < a (n + 1) then mass a p n (j - off) else 0)
    rw [t1, t2]
    ring

private lemma deriv_comp_one_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (fun t => f (1 - t)) x = -deriv f (1 - x) := by
  have h1 : HasDerivAt f (deriv f (1 - x)) (1 - x) :=
    (hf.contDiffAt.differentiableAt (by decide)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact h.congr_deriv (by norm_num)
  exact (h1.comp x h2).deriv.trans (by ring)

private lemma deriv2_comp_one_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (fun t => f (1 - t))) x = deriv (deriv f) (1 - x) := by
  have heq : deriv (fun t => f (1 - t)) = fun t => -deriv f (1 - t) :=
    funext (deriv_comp_one_sub hf)
  rw [heq]
  have h1 : HasDerivAt (deriv f) (deriv (deriv f) (1 - x)) (1 - x) :=
    (((hf.contDiffAt (x := 1 - x)).derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact h.congr_deriv (by norm_num)
  exact ((h1.comp x h2).neg).deriv.trans (by ring)

private lemma score_symm (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) (n : ℕ) (p : ℝ) :
    (∑ i ∈ range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) (1 - p) * Real.log (f (1 - p)) + (deriv f (1 - p)) ^ 2 / f (1 - p)) =
    (∑ i ∈ range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p) ^ 2 / f p) := by
  rw [← sum_range_reflect (fun i =>
    let f := fun x => mass a x n i
    deriv (deriv f) p * Real.log (f p) + (deriv f p) ^ 2 / f p) (a n)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < a n := mem_range.mp hi
  have hj' : a n - 1 - i < a n := by omega
  set g : ℝ → ℝ := fun x => mass a x n (a n - 1 - i)
  have hg : ContDiff ℝ 2 g := EntropyRegular.mass_smooth a n (a n - 1 - i) 2
  have hfun : (fun x => mass a x n i) = (fun x => g (1 - x)) := by
    ext x
    have := mass_symm a inc start n (1 - x) i hi'
    simpa [g] using this
  dsimp only
  have h0 : mass a (1 - p) n i = g p := by rw [mass_symm a inc start n p i hi']
  have h1 : deriv (fun x => mass a x n i) (1 - p) = -deriv g p := by
    rw [hfun]
    simpa using deriv_comp_one_sub hg (1 - p)
  have h2 : deriv (deriv (fun x => mass a x n i)) (1 - p) = deriv (deriv g) p := by
    rw [hfun]
    simpa using deriv2_comp_one_sub hg (1 - p)
  rw [h0, h1, h2, neg_sq]

/-! ### Part 2: Bernstein expansion and top atom -/

private def coeffMass (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, i => if k = 1 ∧ i = 0 then 1 else if k = 0 ∧ i = 1 then 1 else 0
  | n + 1, k, i =>
    let off := a (n + 1) - a n
    (if 1 ≤ k ∧ i < a n then coeffMass a n (k - 1) i else 0) +
    (if off ≤ i ∧ i < a (n + 1) then coeffMass a n k (i - off) else 0)

private lemma coeffMass_eq_zero_of_gt (a : ℕ → ℕ) :
    ∀ n k i, n + 1 < k → coeffMass a n k i = 0
  | 0, k, i, hk => by
    simp only [coeffMass]
    rw [if_neg (by omega), if_neg (by omega)]
  | n + 1, k, i, hk => by
    simp only [coeffMass]
    have h1 : coeffMass a n (k - 1) i = 0 := coeffMass_eq_zero_of_gt a n (k - 1) i (by omega)
    have h2 : coeffMass a n k (i - (a (n + 1) - a n)) = 0 :=
      coeffMass_eq_zero_of_gt a n k (i - (a (n + 1) - a n)) (by omega)
    simp [h1, h2]

private def bern (N k : ℕ) (x : ℝ) : ℝ := x ^ k * (1 - x) ^ (N - k)

private lemma mass_eq_sum_coeffMass (a : ℕ → ℕ) :
    ∀ n p i, mass a p n i =
      ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * bern (n + 1) k p
  | 0, p, i => by
    rw [sum_range_succ, sum_range_one]
    by_cases h0 : i = 0
    · subst h0; simp [mass, coeffMass, bern]
    · by_cases h1 : i = 1
      · subst h1; simp [mass, coeffMass, bern]
      · simp [mass, coeffMass, bern, h0, h1]
  | n + 1, p, i => by
    set off := a (n + 1) - a n
    simp only [mass]
    have hL : p * (if i < a n then mass a p n i else 0) =
        ∑ k ∈ range (n + 3),
          ((if 1 ≤ k ∧ i < a n then coeffMass a n (k - 1) i else 0 : ℕ) : ℝ) *
            bern (n + 2) k p := by
      rw [sum_range_succ']
      simp only [show ¬(1 ≤ 0 ∧ i < a n) by omega, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      by_cases hi : i < a n
      · rw [if_pos hi, mass_eq_sum_coeffMass a n p i, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k < n + 2 := mem_range.mp hk
        rw [if_pos (by omega), Nat.add_sub_cancel]
        dsimp only [bern]
        rw [show n + 2 - (k + 1) = n + 1 - k by omega, pow_succ]
        ring
      · rw [if_neg hi, mul_zero]
        symm
        exact sum_eq_zero fun k _ => by simp [hi]
    have hR : (1 - p) * (if off ≤ i ∧ i < a (n + 1) then mass a p n (i - off) else 0) =
        ∑ k ∈ range (n + 3),
          ((if off ≤ i ∧ i < a (n + 1) then coeffMass a n k (i - off) else 0 : ℕ) : ℝ) *
            bern (n + 2) k p := by
      rw [sum_range_succ]
      have hlast : coeffMass a n (n + 2) (i - off) = 0 :=
        coeffMass_eq_zero_of_gt a n (n + 2) (i - off) (by omega)
      simp only [hlast, ite_self, Nat.cast_zero, zero_mul, add_zero]
      by_cases hi : off ≤ i ∧ i < a (n + 1)
      · rw [if_pos hi, mass_eq_sum_coeffMass a n p (i - off), mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k < n + 2 := mem_range.mp hk
        rw [if_pos hi]
        dsimp only [bern]
        rw [show n + 2 - k = (n + 1 - k) + 1 by omega, pow_succ]
        ring
      · rw [if_neg hi, mul_zero]
        symm
        exact sum_eq_zero fun k _ => by simp [hi]
    change p * (if i < a n then mass a p n i else 0) +
        (1 - p) * (if off ≤ i ∧ i < a (n + 1) then mass a p n (i - off) else 0) = _
    rw [hL, hR, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [coeffMass, Nat.cast_add]
    ring

private lemma sum_coeffMass_eq_choose (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) :
    ∀ n k, ∑ i ∈ range (a n), coeffMass a n k i = (n + 1).choose k
  | 0, k => by
    rw [start, sum_range_succ, sum_range_one]
    match k with
    | 0 => simp [coeffMass]
    | 1 => simp [coeffMass]
    | k + 2 => simp [coeffMass, Nat.choose_eq_zero_of_lt]
  | n + 1, k => by
    have hlt : a n < a (n + 1) := inc (Nat.lt_succ_self n)
    set off := a (n + 1) - a n
    have hlen1 : a n + off = a (n + 1) := by omega
    have hlen2 : off + a n = a (n + 1) := by omega
    simp only [coeffMass, sum_add_distrib]
    have hR : (∑ i ∈ range (a (n + 1)),
        if off ≤ i ∧ i < a (n + 1) then coeffMass a n k (i - off) else 0) =
        (n + 1).choose k := by
      have h := slide_sum_nat (a n) off (coeffMass a n k)
      rw [hlen2] at h
      rw [h, sum_coeffMass_eq_choose a inc start n k]
    match k with
    | 0 =>
      have hL : (∑ i ∈ range (a (n + 1)),
          if 1 ≤ 0 ∧ i < a n then coeffMass a n (0 - 1) i else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg (by omega)
      rw [hL, hR, zero_add, Nat.choose_zero_right, Nat.choose_zero_right]
    | m + 1 =>
      have hL : (∑ i ∈ range (a (n + 1)),
          if 1 ≤ m + 1 ∧ i < a n then coeffMass a n (m + 1 - 1) i else 0) =
          (n + 1).choose m := by
        have h := pad_sum_nat (a n) off (coeffMass a n m)
        rw [hlen1] at h
        have hcongr : (∑ i ∈ range (a (n + 1)),
            if 1 ≤ m + 1 ∧ i < a n then coeffMass a n (m + 1 - 1) i else 0) =
            ∑ i ∈ range (a (n + 1)), if i < a n then coeffMass a n m i else 0 := by
          refine sum_congr rfl fun i _ => ?_
          simp only [show 1 ≤ m + 1 by omega, true_and, Nat.add_sub_cancel]
        rw [hcongr, h, sum_coeffMass_eq_choose a inc start n m]
      rw [hL, hR]
      exact (Nat.choose_succ_succ (n + 1) m).symm

private lemma mass_top (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2) :
    ∀ n p, mass a p n (a n - 1) = (1 - p) ^ (n + 1)
  | 0, p => by rw [start]; simp [mass]
  | n + 1, p => by
    have hlt : a n < a (n + 1) := inc (Nat.lt_succ_self n)
    have h2 : 2 ≤ a n := a_ge_two a inc start n
    simp only [mass]
    rw [if_neg (by omega), if_pos (by omega)]
    rw [show a (n + 1) - 1 - (a (n + 1) - a n) = a n - 1 by omega]
    rw [mass_top a inc start n p, mul_zero, zero_add, ← pow_succ']

/-! ### Part 3: Derivatives of Bernstein basis functions and binomial moments -/

private lemma hasDerivAt_one_sub_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ m) (-((m : ℝ) * (1 - x) ^ (m - 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    simpa using h
  have h2 := h1.pow m
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_bern (N k : ℕ) (x : ℝ) :
    HasDerivAt (bern N k)
      ((k : ℝ) * (x ^ (k - 1) * (1 - x) ^ (N - k)) -
        ((N - k : ℕ) : ℝ) * (x ^ k * (1 - x) ^ (N - k - 1))) x := by
  have h := (hasDerivAt_pow k x).fun_mul (hasDerivAt_one_sub_pow (N - k) x)
  exact h.congr_deriv (by ring)

private lemma deriv2_bern (N k : ℕ) (x : ℝ) :
    deriv (deriv (bern N k)) x =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2) * (1 - x) ^ (N - k) -
      2 * (k : ℝ) * ((N - k : ℕ) : ℝ) * x ^ (k - 1) * (1 - x) ^ (N - k - 1) +
      ((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ) * x ^ k * (1 - x) ^ (N - k - 2) := by
  have h1 : deriv (bern N k) = fun t =>
      (k : ℝ) * (t ^ (k - 1) * (1 - t) ^ (N - k)) -
        ((N - k : ℕ) : ℝ) * (t ^ k * (1 - t) ^ (N - k - 1)) :=
    funext fun t => (hasDerivAt_bern N k t).deriv
  rw [h1]
  have hdA : HasDerivAt (fun t : ℝ => t ^ (k - 1) * (1 - t) ^ (N - k))
      (((k - 1 : ℕ) : ℝ) * x ^ (k - 2) * (1 - x) ^ (N - k) +
        x ^ (k - 1) * (-(((N - k : ℕ) : ℝ) * (1 - x) ^ (N - k - 1)))) x := by
    have h := (hasDerivAt_pow (k - 1) x).fun_mul (hasDerivAt_one_sub_pow (N - k) x)
    rwa [show k - 1 - 1 = k - 2 by omega] at h
  have hdB : HasDerivAt (fun t : ℝ => t ^ k * (1 - t) ^ (N - k - 1))
      ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (N - k - 1) +
        x ^ k * (-(((N - k - 1 : ℕ) : ℝ) * (1 - x) ^ (N - k - 2)))) x := by
    have h := (hasDerivAt_pow k x).fun_mul (hasDerivAt_one_sub_pow (N - k - 1) x)
    rwa [show N - k - 1 - 1 = N - k - 2 by omega] at h
  have hd := (hdA.const_mul (k : ℝ)).fun_sub (hdB.const_mul ((N - k : ℕ) : ℝ))
  rw [hd.deriv]
  ring

private def bernPos2 (N k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) * ((k - 1 : ℕ) : ℝ) * p ^ (k - 2) * (1 - p) ^ (N - k) +
    ((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ) * p ^ k * (1 - p) ^ (N - k - 2)

private lemma deriv2_bern_le (N k : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (bern N k)) p ≤ bernPos2 N k p := by
  rw [deriv2_bern, bernPos2]
  have hp0 : 0 ≤ p := hp.1.le
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have hmid : 0 ≤ 2 * (k : ℝ) * ((N - k : ℕ) : ℝ) * p ^ (k - 1) * (1 - p) ^ (N - k - 1) := by
    positivity
  linarith

private lemma bernPos2_nonneg (N k : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bernPos2 N k p := by
  have hp0 : 0 ≤ p := hp.1.le
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  unfold bernPos2
  positivity

private lemma deriv2_mass_eq (a : ℕ → ℕ) (n i : ℕ) (p : ℝ) :
    deriv (deriv (fun x => mass a x n i)) p =
      ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * deriv (deriv (bern (n + 1) k)) p := by
  have hfun : (fun x => mass a x n i) =
      fun x => ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * bern (n + 1) k x :=
    funext fun x => mass_eq_sum_coeffMass a n x i
  rw [hfun]
  have hd1 : ∀ x, HasDerivAt
      (fun t => ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * bern (n + 1) k t)
      (∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * deriv (bern (n + 1) k) x) x := by
    intro x
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((hasDerivAt_bern (n + 1) k x).const_mul _).congr_deriv (by rw [(hasDerivAt_bern (n + 1) k x).deriv])
  have hderiv1 : deriv (fun t => ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * bern (n + 1) k t) =
      fun x => ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * deriv (bern (n + 1) k) x :=
    funext fun x => (hd1 x).deriv
  rw [hderiv1]
  have hd2 : HasDerivAt
      (fun x => ∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * deriv (bern (n + 1) k) x)
      (∑ k ∈ range (n + 2), (coeffMass a n k i : ℝ) * deriv (deriv (bern (n + 1) k)) p) p := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hsm : ContDiff ℝ 2 (bern (n + 1) k) := by
      unfold bern; fun_prop
    have hdk : HasDerivAt (deriv (bern (n + 1) k)) (deriv (deriv (bern (n + 1) k)) p) p :=
      (((hsm.contDiffAt (x := p)).derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
    exact hdk.const_mul _
  exact hd2.deriv

private lemma binom_sum (M : ℕ) (p : ℝ) :
    ∑ j ∈ range (M + 1), (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) = 1 := by
  calc
    ∑ j ∈ range (M + 1), (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)
        = ∑ j ∈ range (M + 1), p ^ j * (1 - p) ^ (M - j) * (M.choose j : ℝ) :=
          sum_congr rfl fun j _ => by ring
    _ = (p + (1 - p)) ^ M := (add_pow p (1 - p) M).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma succ_mul_choose : ∀ (n k : ℕ), (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
      have h1 : (0 : ℕ).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (1 : ℕ).choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have hc1 : (n + 1 + 1).choose (k + 1 + 1) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
      Nat.choose_succ_succ (n + 1) (k + 1)
    have hc2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
      Nat.choose_succ_succ n k
    rw [hc1]
    have hlhs : (n + 1 + 1) * (n + 1).choose (k + 1) =
        (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
      rw [hc2]; ring
    rw [hlhs]
    linarith

private lemma choose_mul_fall2 (M j : ℕ) :
    (M + 2).choose (j + 2) * ((j + 2) * (j + 1)) = (M + 2) * (M + 1) * M.choose j := by
  have h1 := succ_mul_choose M j
  have h2 := succ_mul_choose (M + 1) (j + 1)
  nlinarith

private lemma choose_mul_fall3 (M j : ℕ) :
    (M + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1)) =
      (M + 3) * (M + 2) * (M + 1) * M.choose j := by
  have h3 := succ_mul_choose (M + 2) (j + 2)
  have h12 := choose_mul_fall2 M j
  calc
    (M + 3).choose (j + 3) * ((j + 3) * (j + 2) * (j + 1))
        = ((M + 3).choose (j + 3) * (j + 3)) * ((j + 2) * (j + 1)) := by ring
    _ = ((M + 3) * (M + 2).choose (j + 2)) * ((j + 2) * (j + 1)) := by rw [← h3]
    _ = (M + 3) * ((M + 2).choose (j + 2) * ((j + 2) * (j + 1))) := by ring
    _ = (M + 3) * ((M + 2) * (M + 1) * M.choose j) := by rw [h12]
    _ = (M + 3) * (M + 2) * (M + 1) * M.choose j := by ring

private lemma binom_fall2_sum (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self]
  have hsum : (∑ j ∈ range (M + 1),
      (((M + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * (((j + 2 - 1 : ℕ) : ℝ))) *
        p ^ (j + 2 - 2) * (1 - p) ^ (M + 2 - (j + 2)))) =
      ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) *
        ∑ j ∈ range (M + 1), (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hc : (((M + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))) =
        ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * (M.choose j : ℝ) := by
      exact_mod_cast choose_mul_fall2 M j
    rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
      show M + 2 - (j + 2) = M - j by omega, hc]
    ring
  rw [binom_sum M p, mul_one] at hsum
  rw [show M + 2 - 1 = M + 1 by omega, ← hsum]

private lemma binom_fall3_sum (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) *
        p ^ (k - 2) * (1 - p) ^ (N - k) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * p := by
  by_cases h2 : N = 2
  · subst h2
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    rw [sum_range_succ', sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, show (1 : ℕ) - 1 = 0 by rfl]
    have hsum : (∑ j ∈ range (M + 1),
        (((M + 3).choose (j + 3) : ℝ) *
          (((j + 3 : ℕ) : ℝ) * (((j + 3 - 1 : ℕ) : ℝ)) * (((j + 3 - 2 : ℕ) : ℝ))) *
          p ^ (j + 3 - 2) * (1 - p) ^ (M + 3 - (j + 3)))) =
        ((M + 3 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * p *
          ∑ j ∈ range (M + 1), (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hc : (((M + 3).choose (j + 3) : ℝ) *
            (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))) =
          ((M + 3 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * (M.choose j : ℝ) := by
        exact_mod_cast choose_mul_fall3 M j
      rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
        show M + 3 - (j + 3) = M - j by omega, pow_succ, hc]
      ring
    rw [binom_sum M p, mul_one] at hsum
    rw [show M + 3 - 1 = M + 2 by omega, show M + 3 - 2 = M + 1 by omega, ← hsum]

private lemma binom_S1 (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k) * (k : ℝ) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 + ((N - 2 : ℕ) : ℝ) * p) := by
  have hsplit : (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k) * (k : ℝ)) =
    2 * (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k)) +
    (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) *
        p ^ (k - 2) * (1 - p) ^ (N - k)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : 2 ≤ k
    · have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk]; norm_num
      rw [hk2]; ring
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> simp
  rw [hsplit, binom_fall2_sum N hN p, binom_fall3_sum N hN p]
  ring

private lemma binom_S2 (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k) *
        ((N - k : ℕ) : ℝ) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * (1 - p) := by
  have hsplit : (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k) *
        ((N - k : ℕ) : ℝ)) =
    ((N - 2 : ℕ) : ℝ) * (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * p ^ (k - 2) * (1 - p) ^ (N - k)) -
    (∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) *
        p ^ (k - 2) * (1 - p) ^ (N - k)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hk2 : 2 ≤ k
    · have heq : ((N - k : ℕ) : ℝ) = ((N - 2 : ℕ) : ℝ) - ((k - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkN, Nat.cast_sub hN, Nat.cast_sub hk2]; ring
      rw [heq]; ring
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> simp
  rw [hsplit, binom_fall2_sum N hN p, binom_fall3_sum N hN p]
  ring

private lemma binom_S3 (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * (((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ)) *
        p ^ k * (1 - p) ^ (N - k - 2) * (k : ℝ) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * p := by
  have href := sum_range_reflect (fun k =>
    (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (1 - p) ^ (k - 2) * p ^ (N - k) *
      ((N - k : ℕ) : ℝ)) (N + 1)
  have hS2 := binom_S2 N hN (1 - p)
  rw [sub_sub_cancel] at hS2
  rw [← hS2, ← href]
  refine sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : N + 1 - 1 - k = N - k := by omega
  have h2 : N - (N - k) = k := by omega
  rw [h1, Nat.choose_symm hkN, h2]
  ring

private lemma binom_S4 (N : ℕ) (hN : 2 ≤ N) (p : ℝ) :
    ∑ k ∈ range (N + 1),
      (N.choose k : ℝ) * (((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ)) *
        p ^ k * (1 - p) ^ (N - k - 2) * ((N - k : ℕ) : ℝ) =
    (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 + ((N - 2 : ℕ) : ℝ) * (1 - p)) := by
  have href := sum_range_reflect (fun k =>
    (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (1 - p) ^ (k - 2) * p ^ (N - k) *
      (k : ℝ)) (N + 1)
  have hS1 := binom_S1 N hN (1 - p)
  rw [sub_sub_cancel] at hS1
  rw [← hS1, ← href]
  refine sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : N + 1 - 1 - k = N - k := by omega
  have h2 : N - (N - k) = k := by omega
  rw [h1, Nat.choose_symm hkN, h2]
  ring

/-! ### Part 4: Decoupled lower bound on `∑ f_i'' log f_i` and Cauchy–Schwarz Fisher bound -/

private lemma mass_nonneg (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ mass a p n i := by
  rcases EntropyRegular.mass_zero_or_positive a n i with h0 | hpos
  · rw [h0 p]
  · exact (hpos p hp).le

private lemma mass_le_one (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n i : ℕ) (hi : i < a n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    mass a p n i ≤ 1 := by
  rw [← EntropyMass.total a inc start n p]
  exact single_le_sum (fun j _ => mass_nonneg a n j hp) (mem_range.mpr hi)

private lemma log_term_lower_bound (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let N : ℕ := n + 1
    2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * p) * Real.log p +
      2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (1 - p)) * Real.log (1 - p) ≤
    ∑ i ∈ range (a n),
      deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i) := by
  intro N
  have hN : 2 ≤ N := by omega
  have hp0 : 0 < p := hp.1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hlogp : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp.2.le
  have hlog1p : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p0.le (by linarith)
  have hpoint : ∀ i ∈ range (a n),
      ∑ k ∈ range (N + 1),
        (coeffMass a n k i : ℝ) * bernPos2 N k p *
          ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p)) ≤
      deriv (deriv (fun x => mass a x n i)) p * Real.log (mass a p n i) := by
    intro i hi
    have hi' : i < a n := mem_range.mp hi
    rcases EntropyRegular.mass_zero_or_positive a n i with hzero | hpos
    · have h0 : mass a p n i = 0 := hzero p
      rw [h0, Real.log_zero, mul_zero]
      refine sum_nonpos fun k _ => ?_
      have hnonneg : 0 ≤ (coeffMass a n k i : ℝ) * bernPos2 N k p :=
        mul_nonneg (Nat.cast_nonneg _) (bernPos2_nonneg N k hp)
      have hlog_np : (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (N - k)]
      exact mul_nonpos_of_nonneg_of_nonpos hnonneg hlog_np
    · have hfi_pos : 0 < mass a p n i := hpos p hp
      have hfi_le1 : mass a p n i ≤ 1 := mass_le_one a inc start n i hi' hp
      have hlog_le0 : Real.log (mass a p n i) ≤ 0 := Real.log_nonpos hfi_pos.le hfi_le1
      rw [deriv2_mass_eq a n i p, sum_mul]
      refine sum_le_sum fun k hk => ?_
      by_cases hc : coeffMass a n k i = 0
      · simp [hc]
      · have hc1 : (1 : ℝ) ≤ (coeffMass a n k i : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
        have hbern_pos : 0 < bern N k p := by unfold bern; positivity
        have hbern_le : bern N k p ≤ mass a p n i := by
          rw [mass_eq_sum_coeffMass a n p i]
          calc
            bern N k p = 1 * bern N k p := (one_mul _).symm
            _ ≤ (coeffMass a n k i : ℝ) * bern N k p :=
                mul_le_mul_of_nonneg_right hc1 hbern_pos.le
            _ ≤ ∑ j ∈ range (n + 2), (coeffMass a n j i : ℝ) * bern (n + 1) j p :=
                single_le_sum (f := fun j => (coeffMass a n j i : ℝ) * bern N j p)
                  (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by unfold bern; positivity)) hk
        have hlog_bern : Real.log (bern N k p) =
            (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p) := by
          unfold bern
          rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos h1p0 (N - k)).ne',
            Real.log_pow, Real.log_pow]
        have hlog_le : (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p) ≤
            Real.log (mass a p n i) := by
          rw [← hlog_bern]
          exact Real.log_le_log hbern_pos hbern_le
        calc
          (coeffMass a n k i : ℝ) * bernPos2 N k p *
              ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p))
              ≤ (coeffMass a n k i : ℝ) * bernPos2 N k p * Real.log (mass a p n i) :=
                mul_le_mul_of_nonneg_left hlog_le
                  (mul_nonneg (Nat.cast_nonneg _) (bernPos2_nonneg N k hp))
          _ ≤ (coeffMass a n k i : ℝ) * deriv (deriv (bern N k)) p * Real.log (mass a p n i) := by
                have hmul := mul_le_mul_of_nonneg_left (deriv2_bern_le N k hp)
                  (Nat.cast_nonneg (α := ℝ) (coeffMass a n k i))
                exact mul_le_mul_of_nonpos_right hmul hlog_le0
  have hsum := sum_le_sum hpoint
  have hswap : (∑ i ∈ range (a n), ∑ k ∈ range (N + 1),
        (coeffMass a n k i : ℝ) * bernPos2 N k p *
          ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p))) =
      ∑ k ∈ range (N + 1), (N.choose k : ℝ) * bernPos2 N k p *
        ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hch : (∑ i ∈ range (a n), (coeffMass a n k i : ℝ)) = (N.choose k : ℝ) := by
      exact_mod_cast sum_coeffMass_eq_choose a inc start n k
    rw [← hch, sum_mul, sum_mul]
  have heval : (∑ k ∈ range (N + 1), (N.choose k : ℝ) * bernPos2 N k p *
        ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p))) =
      2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * p) * Real.log p +
        2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (1 - p)) * Real.log (1 - p) := by
    have hsplit : (∑ k ∈ range (N + 1), (N.choose k : ℝ) * bernPos2 N k p *
          ((k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p))) =
        ((∑ k ∈ range (N + 1), (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) *
            p ^ (k - 2) * (1 - p) ^ (N - k) * (k : ℝ)) +
          (∑ k ∈ range (N + 1), (N.choose k : ℝ) * (((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ)) *
            p ^ k * (1 - p) ^ (N - k - 2) * (k : ℝ))) * Real.log p +
        ((∑ k ∈ range (N + 1), (N.choose k : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) *
            p ^ (k - 2) * (1 - p) ^ (N - k) * ((N - k : ℕ) : ℝ)) +
          (∑ k ∈ range (N + 1), (N.choose k : ℝ) * (((N - k : ℕ) : ℝ) * ((N - k - 1 : ℕ) : ℝ)) *
            p ^ k * (1 - p) ^ (N - k - 2) * ((N - k : ℕ) : ℝ))) * Real.log (1 - p) := by
      rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold bernPos2
      ring
    rw [hsplit, binom_S1 N hN p, binom_S2 N hN p, binom_S3 N hN p, binom_S4 N hN p]
    ring
  linarith [hsum, hswap, heval]

private lemma bernoulli_one_sub (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * p ≤ (1 - p) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_one_sub p hp m
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    have hp0 : 0 ≤ p := hp.1.le
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (m : ℝ) * p) * (1 - p) ≤ (1 - p) ^ m * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg p)]

private lemma fisher_lower_bound (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hNp : ((n + 1 : ℕ) : ℝ) * p ≤ 1) :
    ((n + 1 : ℕ) : ℝ) * (1 - ((n + 1 : ℕ) : ℝ) * p) ^ 2 / p ≤
    ∑ i ∈ range (a n), (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i := by
  set N : ℕ := n + 1
  have h2 : 2 ≤ a n := a_ge_two a inc start n
  have hsplit : a n = (a n - 1) + 1 := by omega
  have hsum_deriv_zero : ∑ i ∈ range (a n), deriv (fun x => mass a x n i) p = 0 := by
    have ds := HasDerivAt.fun_sum (u := range (a n)) (fun i _ =>
      ((EntropyRegular.mass_smooth a n i 2).contDiffAt (x := p) |>.differentiableAt (by decide)).hasDerivAt)
    have eqone : (fun t => ∑ i ∈ range (a n), mass a t n i) = fun _ => (1 : ℝ) :=
      funext (EntropyMass.total a inc start n)
    rw [eqone] at ds
    exact ds.unique (hasDerivAt_const p 1)
  have htop_deriv : deriv (fun x => mass a x n (a n - 1)) p =
      -((N : ℝ) * (1 - p) ^ (N - 1)) := by
    have hfun : (fun x => mass a x n (a n - 1)) = fun x => (1 - x) ^ N :=
      funext fun x => mass_top a inc start n x
    rw [hfun]
    exact (hasDerivAt_one_sub_pow N p).deriv
  have htop_val : mass a p n (a n - 1) = (1 - p) ^ N := mass_top a inc start n p
  have hsum_val_rest : ∑ i ∈ range (a n - 1), mass a p n i = 1 - (1 - p) ^ N := by
    have htot := EntropyMass.total a inc start n p
    rw [hsplit, sum_range_succ, htop_val] at htot
    linarith
  have hsum_deriv_rest : ∑ i ∈ range (a n - 1), deriv (fun x => mass a x n i) p =
      (N : ℝ) * (1 - p) ^ (N - 1) := by
    rw [hsplit, sum_range_succ, htop_deriv] at hsum_deriv_zero
    linarith
  set S : Finset ℕ := (range (a n - 1)).filter fun i => 0 < mass a p n i
  have hzero_on_compl : ∀ i ∈ range (a n - 1), i ∉ S →
      mass a p n i = 0 ∧ deriv (fun x => mass a x n i) p = 0 := by
    intro i hi hni
    have hle : ¬ (0 < mass a p n i) := fun hpos => hni (mem_filter.mpr ⟨hi, hpos⟩)
    rcases EntropyRegular.mass_zero_or_positive a n i with h0 | hpos
    · have hfun : (fun x => mass a x n i) = fun _ => (0 : ℝ) := funext h0
      exact ⟨h0 p, by rw [hfun]; simp⟩
    · exact absurd (hpos p hp) hle
  have hS_val : ∑ i ∈ S, mass a p n i = 1 - (1 - p) ^ N := by
    rw [← hsum_val_rest]
    exact sum_subset (filter_subset _ _) fun i hi hni => (hzero_on_compl i hi hni).1
  have hS_deriv : ∑ i ∈ S, deriv (fun x => mass a x n i) p = (N : ℝ) * (1 - p) ^ (N - 1) := by
    rw [← hsum_deriv_rest]
    exact sum_subset (filter_subset _ _) fun i hi hni => (hzero_on_compl i hi hni).2
  have hcs := sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (mass a p n i))
    (fun i => deriv (fun x => mass a x n i) p / Real.sqrt (mass a p n i))
  have hcs_lhs : (∑ i ∈ S, Real.sqrt (mass a p n i) *
      (deriv (fun x => mass a x n i) p / Real.sqrt (mass a p n i))) =
      (N : ℝ) * (1 - p) ^ (N - 1) := by
    rw [← hS_deriv]
    refine sum_congr rfl fun i hi => ?_
    have hpos : 0 < mass a p n i := (mem_filter.mp hi).2
    have hsq : Real.sqrt (mass a p n i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  have hcs_u : (∑ i ∈ S, Real.sqrt (mass a p n i) ^ 2) = 1 - (1 - p) ^ N := by
    rw [← hS_val]
    refine sum_congr rfl fun i hi => Real.sq_sqrt (mem_filter.mp hi).2.le
  have hcs_v : (∑ i ∈ S, (deriv (fun x => mass a x n i) p / Real.sqrt (mass a p n i)) ^ 2) =
      ∑ i ∈ S, (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i := by
    refine sum_congr rfl fun i hi => ?_
    rw [div_pow, Real.sq_sqrt (mem_filter.mp hi).2.le]
  rw [hcs_lhs, hcs_u, hcs_v] at hcs
  have hden_pos : 0 < 1 - (1 - p) ^ N := by
    have hlt1 : (1 - p) ^ N < 1 := pow_lt_one₀ (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) (by omega)
    linarith
  have hden_le : 1 - (1 - p) ^ N ≤ (N : ℝ) * p := by
    linarith [bernoulli_one_sub p hp N]
  have hnum_ge : 1 - (N : ℝ) * p ≤ (1 - p) ^ (N - 1) := by
    have h1 := bernoulli_one_sub p hp (N - 1)
    have h2' : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    nlinarith [hp.1]
  have hfish_S : ((N : ℝ) * (1 - (N : ℝ) * p) ^ 2) / p ≤
      ∑ i ∈ S, (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i := by
    have hS_nn : 0 ≤ ∑ i ∈ S, (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i :=
      sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (mem_filter.mp hi).2.le
    have hsq_ge : ((N : ℝ) * (1 - (N : ℝ) * p)) ^ 2 ≤ ((N : ℝ) * (1 - p) ^ (N - 1)) ^ 2 := by
      have ha : 0 ≤ (N : ℝ) * (1 - (N : ℝ) * p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hnum_ge (Nat.cast_nonneg (α := ℝ) N)]
    have hstep : ((N : ℝ) * (1 - (N : ℝ) * p)) ^ 2 ≤
        ((N : ℝ) * p) * ∑ i ∈ S, (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i :=
      le_trans hsq_ge (le_trans hcs (mul_le_mul_of_nonneg_right hden_le hS_nn))
    have hNp_pos : 0 < (N : ℝ) * p := mul_pos (by positivity) hp.1
    rw [div_le_iff₀ hp.1]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    nlinarith
  have hS_sub : ∑ i ∈ S, (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i ≤
      ∑ i ∈ range (a n), (deriv (fun x => mass a x n i) p) ^ 2 / mass a p n i := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => div_nonneg (sq_nonneg _) (mass_nonneg a n i hp)
    intro i hi
    have hi' : i < a n - 1 := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  exact le_trans hfish_S hS_sub

/-! ### Part 5: Final comparison on `0 < p ≤ 1 / (32 N log (2 N))` -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2) < 2 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have h := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp
  rwa [Real.log_exp] at h

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at h

private lemma small_p_pos (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hple : p ≤ 1 / (32 * ((n + 1 : ℕ) : ℝ) * Real.log (2 * ((n + 1 : ℕ) : ℝ)))) :
    0 < ∑ i ∈ range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p) ^ 2 / f p := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [start, sum_range_succ, sum_range_one]
    have h0 : (fun x => mass a x 0 0) = fun x => x := funext fun x => by simp [mass]
    have h1 : (fun x => mass a x 0 1) = fun x => 1 - x := funext fun x => by simp [mass]
    have hd0 : deriv (fun x => mass a x 0 0) p = 1 := by rw [h0]; simp
    have hd1 : deriv (fun x => mass a x 0 1) p = -1 := by
      rw [h1]; exact ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).deriv |>.trans (by norm_num)
    have hdd0 : deriv (deriv (fun x => mass a x 0 0)) p = 0 := by
      rw [h0]; simp [deriv_id'']
    have hdd1 : deriv (deriv (fun x => mass a x 0 1)) p = 0 := by
      have heq : deriv (fun x => mass a x 0 1) = fun _ => (-1 : ℝ) := by
        rw [h1]; ext x
        exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).deriv |>.trans (by norm_num)
      rw [heq]; simp
    dsimp only
    rw [hdd0, hdd1, hd0, hd1]
    simp only [zero_mul, zero_add, one_pow, neg_sq]
    have hv0 : mass a p 0 0 = p := by simp [mass]
    have hv1 : mass a p 0 1 = 1 - p := by simp [mass]
    rw [hv0, hv1]
    have hp0 : 0 < p := hp.1
    have h1p0 : 0 < 1 - p := sub_pos.mpr hp.2
    positivity
  · have hn1 : 1 ≤ n := by omega
    set N : ℕ := n + 1
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hp0 : 0 < p := hp.1
    have hlog2N_gt1 : 1 < Real.log (2 * (N : ℝ)) := by
      have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by linarith
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [half_lt_log_two, Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4]
    have hden_pos : 0 < 32 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by positivity
    have hNp_le : (N : ℝ) * p ≤ 1 / (32 * Real.log (2 * (N : ℝ))) := by
      have h1 : p * (32 * (N : ℝ) * Real.log (2 * (N : ℝ))) ≤ 1 :=
        (le_div_iff₀ hden_pos).mp hple
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Real.log (2 * (N : ℝ)))]
      linarith
    have hNp_le32 : (N : ℝ) * p ≤ 1 / 32 := by
      have h1 : 1 / (32 * Real.log (2 * (N : ℝ))) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact le_trans hNp_le h1
    have hp_le_half : p ≤ 1 / 2 := by nlinarith
    set x : ℝ := 1 / ((N : ℝ) * p)
    have hx_pos : 0 < x := by positivity
    have hx_ge_log : 32 * Real.log (2 * (N : ℝ)) ≤ x := by
      rw [le_div_iff₀ (mul_pos hNpos hp0)]
      have h1 : p * (32 * (N : ℝ) * Real.log (2 * (N : ℝ))) ≤ 1 :=
        (le_div_iff₀ hden_pos).mp hple
      linarith
    have hx_ge32 : 32 ≤ x := by linarith
    have hlogN_le : Real.log (N : ℝ) ≤ x / 32 := by
      have h1 : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hNpos (by linarith)
      linarith
    have hlogx_le : Real.log x ≤ 5 * x / 32 := by
      have h1 : Real.log (x / 16) ≤ x / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (x / 16) = Real.log x - Real.log 16 :=
        Real.log_div hx_pos.ne' (by norm_num)
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith [log_two_lt_one]
    have hneg_logp_le : -Real.log p ≤ 3 * x / 16 := by
      have hpx : (1 : ℝ) / p = (N : ℝ) * x := by
        dsimp [x]; field_simp
      have hlog : -Real.log p = Real.log (N : ℝ) + Real.log x := by
        rw [← Real.log_inv, ← one_div, hpx, Real.log_mul hNpos.ne' hx_pos.ne']
      linarith
    have hneg_log1p_le : -Real.log (1 - p) ≤ 2 * p := by
      have h1p_pos : 0 < 1 - p := by linarith
      have hinv : Real.log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
      rw [Real.log_inv] at hinv
      have hfrac : (1 - p)⁻¹ - 1 ≤ 2 * p := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1p_pos]
        nlinarith
      linarith
    have hlog_lb := log_term_lower_bound a inc start n hn1 hp
    have hfish_lb := fisher_lower_bound a inc start n hp (by linarith)
    rw [sum_add_distrib]
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
    have hA_bound : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * p) * (-Real.log p) ≤
        (198 / 512 : ℝ) * (N : ℝ) ^ 2 * x := by
      have h1 : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      have h2 : 1 + ((N - 2 : ℕ) : ℝ) * p ≤ 33 / 32 := by nlinarith
      have h3 : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp0.le hp.2.le)
      have h4 : 0 ≤ 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by positivity
      have h5 : 0 ≤ 1 + ((N - 2 : ℕ) : ℝ) * p := by positivity
      have h6 : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * p) ≤
          2 * (N : ℝ) ^ 2 * (33 / 32) := mul_le_mul h1 h2 h5 (by positivity)
      have h7 := mul_le_mul h6 hneg_logp_le h3 (by positivity)
      linarith
    have hB_bound : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (1 - p)) *
        (-Real.log (1 - p)) ≤ (2 / 512 : ℝ) * (N : ℝ) ^ 2 * x := by
      have h1 : 1 + ((N - 2 : ℕ) : ℝ) * (1 - p) ≤ (N : ℝ) := by
        have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub (show 2 ≤ N by omega)]; norm_num
        nlinarith
      have h2 : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (1 - p)) ≤
          2 * (N : ℝ) ^ 3 := by
        have h2a : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
        have h2b : 0 ≤ 1 + ((N - 2 : ℕ) : ℝ) * (1 - p) := by
          have : 0 ≤ 1 - p := by linarith
          positivity
        have h2c := mul_le_mul h2a h1 h2b (by positivity)
        linarith
      have h3 : 0 ≤ -Real.log (1 - p) :=
        neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      have h4 := mul_le_mul h2 hneg_log1p_le h3 (by positivity)
      have h5 : 2 * (N : ℝ) ^ 3 * (2 * p) = 4 * (N : ℝ) ^ 2 * ((N : ℝ) * p) := by ring
      have h6 : 4 * (N : ℝ) ^ 2 * ((N : ℝ) * p) ≤ 4 * (N : ℝ) ^ 2 * (1 / 32) :=
        mul_le_mul_of_nonneg_left hNp_le32 (by positivity)
      have h7 : (1 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ (2 / 512 : ℝ) * (N : ℝ) ^ 2 * x := by
        have hN2nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hx_ge32, hN2nn]
      linarith only [h4, h5, h6, h7]
    have hfish_x : (961 / 1024 : ℝ) * (N : ℝ) ^ 2 * x ≤
        ((N : ℝ) * (1 - (N : ℝ) * p) ^ 2) / p := by
      have heq : ((N : ℝ) * (1 - (N : ℝ) * p) ^ 2) / p =
          (N : ℝ) ^ 2 * (1 - (N : ℝ) * p) ^ 2 * x := by
        dsimp [x]; field_simp
      rw [heq]
      have hsq : (961 / 1024 : ℝ) ≤ (1 - (N : ℝ) * p) ^ 2 := by
        nlinarith only [hNp_le32]
      have hpos' : 0 < (N : ℝ) ^ 2 * x := mul_pos (sq_pos_of_pos hNpos) hx_pos
      nlinarith only [hsq, hpos']
    have hN2x_pos : 0 < (N : ℝ) ^ 2 * x := mul_pos (sq_pos_of_pos hNpos) hx_pos
    dsimp only at hlog_lb
    linarith only [hlog_lb, hfish_lb, hA_bound, hB_bound, hfish_x, hN2x_pos]

end MO514729H1

theorem OMA.solution : OMA.R_mo_514729_R1.H1 := by
  intro a inc start n p hp hreg
  rcases hreg with hleft | hright
  · exact MO514729H1.small_p_pos a inc start n hp hleft
  · have hsymm := MO514729H1.score_symm a inc start n (1 - p)
    rw [sub_sub_cancel] at hsymm
    rw [hsymm]
    have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
    exact MO514729H1.small_p_pos a inc start n h1p (by linarith)
