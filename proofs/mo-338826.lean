import OMAStatements.S_mo_338826

open Filter Finset
open scoped Topology BigOperators ENNReal

namespace OMA.Mo338826

noncomputable def c (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n
noncomputable def w (n : ℕ) : ℝ := (n : ℝ) + 1/2
noncomputable def K (m k : ℕ) : ℝ := c (m+k) / c m * ((m+k).choose k : ℝ)

lemma cpos (n : ℕ) : 0 < c n := by
  have h : (0 : ℝ) < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  exact div_pos h (by positivity)

lemma cstep (n : ℕ) : ((n:ℝ)+1) * c (n+1) = w n * c n := by
  have h : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [c, w, pow_succ, ← mul_div_assoc]
  rw [h]
  ring

lemma Kstep (m k : ℕ) : ((k:ℝ)+1) * K m (k+1) = w (m+k) * K m k := by
  have hc : ((m+k+1).choose (k+1) : ℝ) * ((k:ℝ)+1) =
      ((m+k).choose k : ℝ) * (((m+k : ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (m+k) k).symm.trans (Nat.mul_comm _ _)
  have hs := cstep (m+k)
  simp only [K, ← Nat.add_assoc]
  rw [show ((k:ℝ)+1) * (c (m+k+1) / c m * ((m+k+1).choose (k+1) : ℝ)) =
    c (m+k+1) / c m * (((m+k+1).choose (k+1) : ℝ) * ((k:ℝ)+1)) by ring, hc]
  rw [show c (m+k+1) / c m * (((m+k).choose k : ℝ) * (↑(m+k : ℕ) + 1)) =
    (↑(m+k : ℕ) + 1) * c (m+k+1) / c m * ((m+k).choose k : ℝ) by ring, hs]
  ring

lemma Kzero (m : ℕ) : K m 0 = 1 := by simp [K, (cpos m).ne']

lemma Kweight (m k : ℕ) : w (m+k) * K m k = w m * K (m+1) k := by
  induction k with
  | zero => simp [Kzero]
  | succ k ih =>
    have hn : (k : ℝ) + 1 ≠ 0 := by positivity
    have h₁ := Kstep m k
    have h₂ := Kstep (m+1) k
    rw [show K m (k+1) = w (m+k) * K m k / ((k:ℝ)+1) by exact (eq_div_iff hn).2 (by nlinarith),
      show K (m+1) (k+1) = w (m+1+k) * K (m+1) k / ((k:ℝ)+1) by exact (eq_div_iff hn).2 (by nlinarith),
      show m+(k+1) = m+1+k by omega]
    linear_combination (w (m+1+k) / ((k:ℝ)+1)) * ih

lemma Kmulti (m k : ℕ) : K m k = Ring.multichoose (w m) k := by
  induction k with
  | zero => simp [Kzero]
  | succ k ih =>
    have h₁ := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (w m) (k+1)
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at h₁
    simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h₁
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h := Kstep m k
    rw [ih, show w (m+k) = w m + (k:ℝ) by simp [w]; ring] at h
    apply (mul_left_cancel₀ (show ((k:ℝ)+1) * (k.factorial:ℝ) ≠ 0 by positivity))
    linear_combination (k.factorial:ℝ) * h - h₁

lemma Kbin (m k : ℕ) : K m k = Ring.choose (w m + k - 1) k := by
  rw [Ring.choose, show w m + (k:ℝ) - 1 - k + 1 = w m by ring, Kmulti]

lemma Ksum (m : ℕ) (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k => K m k * x^k) ((1-x)^(-w m)) := by
  have h := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (w m)
  have hh := h.hasSum (y := x) (by simpa [Metric.eball, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_one] using hx)
  simpa [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    ← Kbin, Real.rpow_neg (by linarith [le_abs_self x] : 0 ≤ 1-x), one_div, mul_comm] using hh

lemma Kpascal (m k : ℕ) : K (m+1) (k+1) = K m (k+1) + K (m+1) k := by
  simp only [Kbin]
  have h := Ring.choose_succ_succ (w m + ((k+1 : ℕ):ℝ) - 1) k
  have h₁ : w (m+1) + ((k+1 : ℕ):ℝ) - 1 = w m + ((k+1 : ℕ):ℝ) - 1 + 1 := by simp [w]; ring
  have h₂ : w (m+1) + (k:ℝ) - 1 = w m + ((k+1 : ℕ):ℝ) - 1 + 1 - 1 := by simp [w]; ring
  rw [h₁, h₂, add_sub_cancel_right]
  exact h.trans (add_comm _ _)

noncomputable def T (h : ℕ) (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), K (m+h) (n-m) * (1-q)^m * q^(n-m) * a m

noncomputable def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ range n, a m

lemma Tpascal (h : ℕ) (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    T (h+1) q a (n+1) = T h q a (n+1) + q * T (h+1) q a n := by
  simp only [T, sum_range_succ _ (n+1), Nat.sub_self, pow_zero, Kzero, one_mul, mul_one, mul_sum]
  rw [add_right_comm, add_left_inj, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hn : n+1-m = (n-m)+1 := by have := mem_range.mp hm; omega
  rw [hn, ← Nat.add_assoc m h 1, Kpascal, pow_succ]
  ring

lemma Tshift (h : ℕ) (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    T h q (fun m => S a (m+1)) (n+1) = T h q a (n+1) + (1-q) * T (h+1) q (fun m => S a (m+1)) n := by
  have hs (m : ℕ) : S a (m+1) = S a m + a m := sum_range_succ a m
  conv_lhs => simp only [hs, T, mul_add, sum_add_distrib]
  rw [add_comm]
  change T h q a (n+1) + _ = _
  rw [add_right_inj]
  simp only [T, mul_sum]
  rw [sum_range_succ']
  simp only [show S a 0 = 0 from rfl, mul_zero, add_zero]
  apply sum_congr rfl
  intro m hm
  rw [show n+1-(m+1) = n-m by omega, show m+1+h = m+(h+1) by omega, pow_succ (1-q)]
  ring

lemma Tpartial (h : ℕ) (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    S (T h q a) (n+1) = T (h+1) q (fun m => S a (m+1)) n := by
  induction n with
  | zero => simp [S, T, Kzero]
  | succ n ih =>
    rw [S, sum_range_succ, ← S, ih, Tpascal, Tshift]
    ring

lemma regular {M : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {L B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ n m, 0 ≤ M n m) (hb : ∀ n, ∑ m ∈ range (n+1), M n m ≤ B)
    (hz : ∀ m, Tendsto (fun n => M n m) atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 L)) :
    Tendsto (fun n => ∑ m ∈ range (n+1), M n m * (v m-L)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv δ hδ
  have hfin : Tendsto (fun n => ∑ m ∈ range N, M n m * |v m-L|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) (fun m _ => (hz m).mul_const |v m-L|)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hfin.eventually_lt_const (half_pos hε))
  refine ⟨max N N', fun n hn' => ?_⟩
  have hNn : N ≤ n+1 := by omega
  have hsplit := sum_range_add (fun m => M n m * |v m-L|) N (n+1-N)
  rw [Nat.add_sub_of_le hNn] at hsplit
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ ∑ m ∈ range (n+1), M n m * |v m - L| := by
      simpa only [abs_mul, abs_of_nonneg (hn n _)] using
        (Finset.abs_sum_le_sum_abs (f := fun m => M n m * (v m - L)) (range (n+1)))
    _ = _ := hsplit
    _ ≤ (∑ m ∈ range N, M n m * |v m-L|) + δ * B := by
      gcongr
      calc
        _ ≤ ∑ m ∈ range (n+1-N), δ * M n (N+m) := by
          apply sum_le_sum
          intro m hm
          rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hN (N+m) (by omega)).le) (hn _ _)
        _ ≤ _ := by
          rw [← mul_sum]
          apply mul_le_mul_of_nonneg_left _ hδ.le
          have hsplit' := sum_range_add (M n) N (n+1-N)
          rw [Nat.add_sub_of_le hNn] at hsplit'
          have hnon : 0 ≤ ∑ m ∈ range N, M n m := sum_nonneg fun i _ => hn n i
          linarith [hb n]
    _ < ε := by
      have hsmall : δ * B ≤ ε/2 := by
        have he : δ * (B+1) = ε/2 := by dsimp [δ]; field_simp
        nlinarith
      linarith [hN' n (by omega)]

lemma Trows (h : ℕ) (q : ℝ) (n : ℕ) :
    (∑ m ∈ range (n+1), K (m+(h+1)) (n-m) * (1-q)^m * q^(n-m)) =
      ∑ k ∈ range (n+1), K h k * q^k := by
  let a : ℕ → ℝ := fun m => if m=0 then 1 else 0
  have hs (m : ℕ) : S a (m+1) = 1 := by simp [S, a]
  have ht (k : ℕ) : T h q a k = K h k * q^k := by
    rw [T, sum_eq_single 0]
    · simp [a]
    · intro m hm hm0
      simp [a, hm0]
    · simp
  have hh := Tpartial h q a n
  rw [show (fun m => S a (m+1)) = (fun _ => 1) from funext hs] at hh
  simp only [S, ht] at hh
  simpa only [T, mul_one] using hh.symm

lemma Tlimit (h : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (a : ℕ → ℝ) (L : ℝ)
    (ha : Tendsto (S a) atTop (𝓝 L)) :
    Tendsto (S (T h q a)) atTop (𝓝 ((1-q)^(-w h)*L)) := by
  have hd : 0 < 1-q := by linarith
  have hqabs : |q| < 1 := by simpa [abs_of_nonneg hq] using hq'
  let M (n m : ℕ) := K (m+(h+1)) (n-m) * (1-q)^m * q^(n-m)
  have hn n m : 0 ≤ M n m := by
    have hK : 0 ≤ K (m+(h+1)) (n-m) := by
      unfold K
      exact mul_nonneg (div_nonneg (cpos _).le (cpos _).le) (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg hK (pow_nonneg hd.le _)) (pow_nonneg hq _)
  have hh := Ksum h q hqabs
  have hb n : ∑ m ∈ range (n+1), M n m ≤ (1-q)^(-w h) := by
    dsimp [M]
    rw [Trows]
    rw [← hh.tsum_eq]
    apply hh.summable.sum_le_tsum
    intro k hk
    unfold K
    have := (cpos h).le
    have := (cpos (h+k)).le
    positivity
  have hz m : Tendsto (fun n => M n m) atTop (𝓝 0) := by
    have hs := (Ksum (m+(h+1)) q hqabs).summable.tendsto_atTop_zero
    apply (tendsto_add_atTop_iff_nat m).1
    have ht := hs.mul_const ((1-q)^m)
    simpa [M, Nat.add_sub_cancel, Function.comp_def, mul_right_comm] using ht
  have hv := ha.comp (tendsto_add_atTop_nat 1)
  have he := regular (B := (1-q)^(-w h)) (by positivity) hn hb hz hv
  have hr : Tendsto (fun n => ∑ m ∈ range (n+1), M n m) atTop (𝓝 ((1-q)^(-w h))) := by
    simpa only [M, Trows, Function.comp_def] using hh.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply (tendsto_add_atTop_iff_nat 1).1
  have hl := (hr.mul_const L).add he
  rw [add_zero] at hl
  refine hl.congr (fun n => ?_)
  change (∑ m ∈ range (n+1), M n m) * L + (∑ m ∈ range (n+1), M n m * (S a (m+1)-L)) = S (T h q a) (n+1)
  rw [Tpartial, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  change M n m * L + M n m * (S a (m+1)-L) = M n m * S a (m+1)
  ring

lemma Sappend (a : ℕ → ℝ) (N n : ℕ) : S a (N+n) = S a N + S (fun j => a (N+j)) n :=
  sum_range_add a N n

lemma Stail (a : ℕ → ℝ) (N : ℕ) (L : ℝ) (h : Tendsto (S a) atTop (𝓝 L)) :
    Tendsto (S (fun j => a (N+j))) atTop (𝓝 (L-S a N)) := by
  have hh := (h.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds (b := S a N)
  refine hh.congr fun n => ?_
  change S a (n+N) - S a N = _
  rw [Nat.add_comm n N, Sappend]
  ring

lemma unweight (a : ℕ → ℝ) (A E L : ℝ) (hA : A ≠ 0)
    (h : Tendsto (S (fun j => (A*w j+E)*a j)) atTop (𝓝 L)) :
    ∃ M, Tendsto (S a) atTop (𝓝 M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-(1/2+E/A))
  let b := w N + E/A
  have hb : 0 < b := by dsimp [b, w]; linarith
  let z (j : ℕ) := (A*w (N+j)+E)*a (N+j)
  have hz : Tendsto (S z) atTop (𝓝 (L-S (fun j => (A*w j+E)*a j) N)) := Stail _ _ _ h
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto (S z) hz)
  let f (j : ℕ) := ((j:ℝ)+b)⁻¹
  have hf : Antitone f := by
    intro i j hij
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    dsimp [f]
    exact inv_anti₀ (by positivity) (by linarith)
  have hf0 : Tendsto f atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop.2 (fun x => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt (x-b)
    exact eventually_atTop.2 ⟨n, fun m hm => by
      have : (n:ℝ) ≤ m := by exact_mod_cast hm
      linarith⟩
  have hc := hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 (fun n => hB _ ⟨n,rfl⟩)
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
  have hh : Tendsto (S (fun j => a (N+j))) atTop (𝓝 (A⁻¹*M)) := by
    refine (hM.const_mul A⁻¹).congr (fun n => ?_)
    simp only [S, mul_sum, smul_eq_mul]
    apply sum_congr rfl
    intro j hj
    have hne : (j:ℝ)+b ≠ 0 := by positivity
    have he : A*w (N+j)+E = A*((j:ℝ)+b) := by dsimp [w,b]; push_cast; field_simp; ring
    dsimp [f, z]
    rw [he]
    field_simp
  refine ⟨S a N + A⁻¹*M, (tendsto_add_atTop_iff_nat N).1 ?_⟩
  refine (hh.const_add (S a N)).congr (fun n => ?_)
  change _ = S a (n+N)
  rw [Nat.add_comm n N, Sappend]

noncomputable def U (d q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), (n.choose m : ℝ) * d^m * q^(n-m) * a m

section
open Polynomial

noncomputable def lin (a : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ a ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap ∘ₗ
    (Polynomial.toFinsuppIsoLinear ℝ).toLinearMap

lemma lin_monomial (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : lin a (Polynomial.monomial n x) = x * a n := by
  change Finsupp.linearCombination ℝ a (AddMonoidAlgebra.coeff (Polynomial.monomial n x).toFinsupp) = _
  rw [Polynomial.toFinsupp_monomial, AddMonoidAlgebra.coeff_single]
  simp [smul_eq_mul]

lemma lin_C_mul_pow (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : lin a (C x * X^n) = x * a n := by
  rw [C_mul_X_pow_eq_monomial, lin_monomial]

lemma Ulin (d q : ℝ) (a : ℕ → ℝ) (n : ℕ) : U d q a n = lin a ((C d * X + C q)^n) := by
  rw [U, add_pow, map_sum]
  apply sum_congr rfl
  intro m hm
  trans lin a (C ((n.choose m : ℝ) * d^m * q^(n-m)) * X^m)
  · rw [lin_C_mul_pow]
  congr 1
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

lemma lin_comp (d q : ℝ) (a : ℕ → ℝ) (P : Polynomial ℝ) :
    lin (U d q a) P = lin a (P.comp (C d * X + C q)) := by
  induction P using Polynomial.induction_on' with
  | add p s hp hs => simp [Polynomial.add_comp, map_add, hp, hs]
  | monomial n x =>
    rw [lin_monomial, Ulin, ← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp]
    change _ = lin a ((algebraMap ℝ (Polynomial ℝ) x)*_)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma Ucomp (d q e t : ℝ) (a : ℕ → ℝ) : U e t (U d q a) = U (e*d) (e*q+t) a := by
  funext n
  rw [Ulin, lin_comp, Ulin, pow_comp, add_comp, mul_comp, C_comp, X_comp, C_comp]
  congr 2
  simp only [map_mul, map_add]
  ring

lemma Uid (a : ℕ → ℝ) : U 1 0 a = a := by
  funext n
  rw [Ulin]
  simpa using (lin_C_mul_pow a n 1)
end

lemma TU (q : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    T 0 q a n = c n * U (1-q) q (fun m => a m / c m) n := by
  simp only [T, U, mul_sum, Nat.add_zero]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by have := mem_range.mp hm; omega
  simp only [K, Nat.add_sub_of_le hmn, Nat.choose_symm hmn]
  ring

lemma Tinv (q : ℝ) (hq : q < 1) (a : ℕ → ℝ) : T 0 (-q/(1-q)) (T 0 q a) = a := by
  have hd : 0 < 1-q := by linarith
  have hd' : 1-(-q/(1-q)) = (1-q)⁻¹ := by field_simp; ring
  funext n
  rw [TU, hd']
  simp_rw [TU q, mul_div_cancel_left₀ _ (cpos _).ne']
  rw [Ucomp, inv_mul_cancel₀ hd.ne', show (1-q)⁻¹ * q + -q/(1-q) = 0 by ring, Uid]
  exact mul_div_cancel₀ _ (cpos _).ne'

noncomputable def W (A E : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := (A*w n+E)*a n

lemma WS (a : ℕ → ℝ) (A E : ℝ) (n : ℕ) : S (W A E a) n = S (W A 0 a) n + E * S a n := by
  simp [S,W,add_mul,sum_add_distrib,mul_sum]

lemma WT (q : ℝ) (a : ℕ → ℝ) (A E : ℝ) (n : ℕ) :
    W A (E/(1-q)) (T 0 q a) n = T 1 q (W A 0 a) n + (E/(1-q))*T 0 q a n := by
  simp only [W, T, add_mul, add_zero, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hw := Kweight m (n-m)
  rw [Nat.add_sub_of_le hmn] at hw
  linear_combination (A*(1-q)^m*q^(n-m)*a m)*hw

lemma powerfactor (d : ℝ) (hd : 0 < d) : d⁻¹ * d^(-w 0) = d^(-(3/2:ℝ)) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hd]
  norm_num [w]

lemma Tforward (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (a : ℕ → ℝ) (A E L : ℝ)
    (ha : Tendsto (S (W A E a)) atTop (𝓝 L)) :
    Tendsto (S (W A (E/(1-q)) (T 0 q a))) atTop (𝓝 ((1-q)^(-(3/2:ℝ))*L)) := by
  have hd : 0 < 1-q := by linarith
  have hpow := powerfactor (1-q) hd
  by_cases hA : A = 0
  · subst A
    have hh := (Tlimit 0 q hq hq' (W 0 E a) L ha).const_mul ((1-q)⁻¹)
    rw [← mul_assoc, hpow] at hh
    refine hh.congr (fun n => ?_)
    simp only [S, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [WT]
    simp only [W, zero_mul, add_zero, T, mul_sum, mul_zero, sum_const_zero, zero_add]
    apply sum_congr rfl
    intro j hj
    ring
  · obtain ⟨M, hM⟩ := unweight a A E L hA ha
    have hw : Tendsto (S (W A 0 a)) atTop (𝓝 (L-E*M)) := by
      refine (ha.sub (hM.const_mul E)).congr (fun n => ?_)
      rw [WS]
      ring
    have hx := Tlimit 1 q hq hq' (W A 0 a) (L-E*M) hw
    have hy := (Tlimit 0 q hq hq' a M hM).const_mul (E/(1-q))
    have hh := hx.add hy
    have he : (1-q)^(-w 1)*(L-E*M) + E/(1-q)*((1-q)^(-w 0)*M) = (1-q)^(-(3/2:ℝ))*L := by
      rw [show -w 1 = -(3/2:ℝ) by norm_num [w], ← hpow]
      ring
    rw [he] at hh
    refine hh.congr (fun n => ?_)
    simp only [S, mul_sum, ← sum_add_distrib, WT]

lemma Tgeneral (q : ℝ) (hq : q < 1) (a : ℕ → ℝ) (A E L R : ℝ)
    (ha : Tendsto (S (W A E a)) atTop (𝓝 L))
    (hb : Tendsto (S (W A (E/(1-q)) (T 0 q a))) atTop (𝓝 R)) :
    (1-q)^(-(3/2:ℝ))*L = R := by
  by_cases hq0 : 0 ≤ q
  · exact tendsto_nhds_unique (Tforward q hq0 hq a A E L ha) hb
  · let d := 1-q
    let t := -q/d
    have hd : 0 < d := by dsimp [d]; linarith
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hq0))) hd.le
    have hne : 1-q ≠ 0 := hd.ne'
    have het : 1-t = d⁻¹ := by dsimp [t, d]; field_simp [hne]; ring
    have ht' : t < 1 := by
      have : 0 < 1-t := by rw [het]; positivity
      linarith
    have h := Tforward t ht ht' (T 0 q a) A (E/d) R hb
    change Tendsto (S (W A (E/d/(1-t)) (T 0 t (T 0 q a)))) atTop (𝓝 ((1-t)^(-(3/2:ℝ))*R)) at h
    rw [show T 0 t (T 0 q a) = a from Tinv q hq a, het, div_inv_eq_mul, div_mul_cancel₀ _ hd.ne', Real.inv_rpow hd.le] at h
    rw [tendsto_nhds_unique ha h, Real.rpow_neg hd.le]
    have hpow : d^(3/2:ℝ) ≠ 0 := by positivity
    field_simp

noncomputable def sp (p : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ := if p ∣ m then f (m/p) else 0

lemma sp_sum {p : ℕ} (hp : 0 < p) (f g : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ range n, g m * sp p f m) =
    ∑ j ∈ (range n).filter (fun j => p*j < n), g (p*j) * f j := by
  rw [show (∑ m ∈ range n, g m * sp p f m) = ∑ m ∈ (range n).filter (fun m => p ∣ m), g m * f (m/p) by
    rw [sum_filter]; simp only [sp, mul_ite, mul_zero]]
  symm
  refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨hj.2, dvd_mul_right p j⟩
  · intro i hi j hj e
    exact Nat.eq_of_mul_eq_mul_left hp e
  · intro m hm
    simp only [mem_filter, mem_range] at hm ⊢
    obtain ⟨j, rfl⟩ := hm.2
    exact ⟨j, ⟨lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right j hp) hm.1, hm.1⟩, rfl⟩
  · intro j hj
    rw [Nat.mul_div_cancel_left _ hp]

lemma sp_limit {p : ℕ} (hp : 0 < p) (f g : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (S (fun j => g (p*j) * f j)) atTop (𝓝 L)) :
    Tendsto (S (fun m => g m * sp p f m)) atTop (𝓝 L) := by
  have hd : Tendsto (fun n : ℕ => (n+p-1)/p) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b*p, ?_⟩
    intro n hn
    exact (Nat.le_div_iff_mul_le hp).2 (by omega)
  refine (h.comp hd).congr fun n => ?_
  dsimp [Function.comp_def, S]
  rw [sp_sum hp]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  have he : j < (n+p-1)/p ↔ (j+1)*p ≤ n+p-1 := by
    rw [← Nat.le_div_iff_mul_le hp]; omega
  rw [he, Nat.add_mul, Nat.mul_comm j p]
  have hh : j ≤ p*j := by simpa using Nat.mul_le_mul_right j hp
  omega

lemma cscale (C : ℝ) (m : ℕ) : c m * (4/C)^m = (m.centralBinom : ℝ)/C^m := by
  rw [c, div_pow, div_mul_div_comm, mul_comm ((4:ℝ)^m) (C^m), mul_div_mul_right _ _ (by positivity)]

lemma Tsp {p : ℕ} (hp : 0 < p) (C D r q : ℝ) (f : ℕ → ℝ)
    (hd : (1-q)*(4/C) = 4/D) (hq : q = (4/D)*r) (n : ℕ) :
    T 0 q (fun m => c m * (4/C)^m * sp p f m) n =
      ((2*n).choose n : ℝ) / D^n * (∑ j ∈ range (n+1), (n.choose (p*j) : ℝ) * r^(n-p*j) * f j) := by
  rw [TU]
  have ha : (fun m => c m * (4/C)^m * sp p f m / c m) =
      (fun m => (4/C)^m * sp p f m) := by
    funext m
    field_simp [(cpos m).ne']
  rw [ha]
  have he : U (1-q) q (fun m => (4/C)^m * sp p f m) n = (4/D)^n *
      ∑ m ∈ range (n+1), (n.choose m : ℝ) * r^(n-m) * sp p f m := by
    rw [U, mul_sum]
    apply sum_congr rfl
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    calc
      _ = (n.choose m : ℝ) * ((1-q)*(4/C))^m * q^(n-m) * sp p f m := by rw [mul_pow]; ring
      _ = _ := by
        rw [hd, hq, mul_pow]
        have hpow : (4/D)^m * (4/D)^(n-m) = (4/D)^n := by rw [← pow_add, Nat.add_sub_of_le hmn]
        linear_combination ((n.choose m:ℝ)*r^(n-m)*sp p f m)*hpow
  rw [he, ← mul_assoc, cscale, sp_sum hp]
  simp only [Nat.centralBinom]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases hj' : p*j < n+1
  · simp [hj']
  · simp [hj', Nat.choose_eq_zero_of_lt (show n < p*j by omega)]
end OMA.Mo338826

open OMA.Mo338826
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_338826.main := by
  intro p hp A B C r hC L R hL hR
  let D := C+4*r
  let q := 4*r/D
  let E := B-A/2
  have hc : C ≠ 0 := by intro hz; simp [hz] at hC
  have hD : D ≠ 0 := by intro hz; change 0 < C*D at hC; simp [hz] at hC
  have hd : 1-q = C/D := by dsimp [q]; field_simp; dsimp [D]; ring
  have hdpos : 0 < 1-q := by
    rw [hd, div_pos_iff]
    exact mul_pos_iff.mp hC
  have hql : q < 1 := by linarith
  let f (j : ℕ) : ℝ := ((2*j).choose j : ℝ)*((p*j).choose j : ℝ)
  let a (m : ℕ) : ℝ := c m * (4/C)^m * sp p f m
  let g (m : ℕ) : ℝ := (A*w m+E)*(c m*(4/C)^m)
  have hl : Tendsto (S (W A E a)) atTop (𝓝 L) := by
    have h : Tendsto (S (fun j => g (p*j)*f j)) atTop (𝓝 L) := by
      refine hL.congr fun n => ?_
      apply sum_congr rfl
      intro j hj
      dsimp [g, f]
      rw [cscale]
      simp only [OMA.S_mo_338826.lhsTerm, Nat.cast_mul, Nat.centralBinom, w, E]
      ring
    refine (sp_limit hp f g L h).congr fun n => ?_
    apply sum_congr rfl
    intro m hm
    dsimp [W,a,g]
    ring
  have hds : (1-q)*(4/C) = 4/D := by rw [hd]; field_simp
  have hqs : q = (4/D)*r := by dsimp [q]; ring
  have hw (n : ℕ) : A*w n+E/(1-q) = A*n+B-(2*A-4*B)/C*r := by
    rw [hd]; dsimp [D, E, w]; field_simp; ring
  have hr : Tendsto (S (W A (E/(1-q)) (T 0 q a))) atTop (𝓝 R) := by
    refine hR.congr fun n => ?_
    apply sum_congr rfl
    intro k hk
    rw [W, hw, Tsp hp C D r q f hds hqs]
    simp only [OMA.S_mo_338826.rhsTerm, Nat.cast_mul, f]
    have he : (∑ j ∈ range (k+1), r^(k-p*j) * ((k.choose (p*j) : ℝ) * ((2*j).choose j : ℝ) * ((p*j).choose j : ℝ))) =
        ∑ j ∈ range (k+1), (k.choose (p*j) : ℝ)*r^(k-p*j)*(((2*j).choose j : ℝ)*((p*j).choose j : ℝ)) := by
      apply sum_congr rfl
      intro j hj
      ring
    rw [he]
    change _ / D^k = _
    ring
  have he := Tgeneral q hql a A E L R hl hr
  rw [Real.rpow_neg hdpos.le, ← Real.inv_rpow hdpos.le, hd, inv_div, mul_comm] at he
  exact he
