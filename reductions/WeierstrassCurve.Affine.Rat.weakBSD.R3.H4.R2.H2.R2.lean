import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! Ordinary central logarithmic moments for the rational elliptic-curve Taylor diagonal. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2
-- Credit: @yuyongsh

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R2
open Finset Filter Topology

set_option maxHeartbeats 2000000 in
private theorem rank_reduction (a : ℕ → ℂ) (r : ℕ) :
    let U (M : ℕ) : ℂ := ∑ n ∈ range M,
        (Real.exp (Real.log (n+1 : ℕ) / 16) : ℂ) * a (n+1) / (n+1 : ℕ)
    let S (j M : ℕ) : ℂ := ∑ n ∈ range M,
        (-1 : ℂ)^j * (Complex.log (n+1 : ℕ))^j * a (n+1) / (n+1 : ℕ)
    let T (j K : ℕ) : ℂ := ∑ k ∈ range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ)^(k+j) * (∑ n ∈ range (4096^K), LSeries.term (LSeries.logMul^[k+j] a) 4 n)) * (1-4 : ℂ)^k
    (∃ C : ℝ, ∀ M, ‖U M‖ ≤ C) → ((∀ j < 2, Tendsto (S j) atTop (𝓝 0)) →
        ∀ j, 2 ≤ j → j < r → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, ‖S j m‖ < ε) →
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < r, Tendsto (T j) atTop (𝓝 0) := by
  -- The truncated exponential defines positive, decreasing weights with pointwise limit one.
  let expSum (K : ℕ) (x : ℝ) := ∑ k ∈ range K, x ^ k / k.factorial
  let weight (K : ℕ) (x : ℝ) := Real.exp (-x) * expSum K x
  have partial_succ (K : ℕ) (x : ℝ) :
      expSum (K+1) x = expSum K x + x^K / K.factorial := by simp [expSum, sum_range_succ]
  have derivative_partial (K : ℕ) (x : ℝ) :
      HasDerivAt (expSum (K+1)) (expSum K x) x := by
    induction K with
    | zero =>
      rw [show expSum (0+1) = fun _ ↦ (1:ℝ) by funext y; simp [expSum]]
      simpa [expSum] using hasDerivAt_const x (1 : ℝ)
    | succ K ih =>
      have ht : HasDerivAt (fun y : ℝ ↦ y^(K+1) / ((K+1).factorial : ℝ)) (x^K / K.factorial) x := by
        have he : (((K+1 : ℕ) : ℝ) * x^((K+1)-1)) / ((K+1).factorial : ℝ) =
            x^K / (K.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          simp only [Nat.add_sub_cancel]
          push_cast
          have h1 : (K : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (K.factorial : ℝ) ≠ 0 := by positivity
          field_simp
        rw [← he]
        exact (hasDerivAt_pow (K+1) x).div_const _
      have e : expSum (K+1+1) = fun t ↦ expSum (K+1) t + t^(K+1) / (K+1).factorial := by
        funext t; exact partial_succ _ _
      rw [e,partial_succ]
      exact ih.add ht
  have derivative_weight (K : ℕ) (x : ℝ) :
      HasDerivAt (weight (K+1)) (-Real.exp (-x) * x^K / K.factorial) x := by
    have h := ((hasDerivAt_id x).neg.exp).mul (derivative_partial K x)
    have he : Real.exp (-x) * (-1) * expSum (K+1) x + Real.exp (-x) * expSum K x =
        -Real.exp (-x) * x^K / K.factorial := by rw [partial_succ]; ring
    rw [← he]
    exact h
  have weight_nonneg (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight K x := by
    apply mul_nonneg (Real.exp_pos _).le
    exact sum_nonneg fun _ _ ↦ by positivity
  have weight_antitone (K : ℕ) : AntitoneOn (weight K) (Set.Ici 0) := by
    cases K with
    | zero => simp [weight,expSum,AntitoneOn]
    | succ K =>
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
        (fun x _ ↦ (derivative_weight K x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (derivative_weight K x).hasDerivWithinAt)
      intro x hx
      have h0 : 0 ≤ x := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le)
        (pow_nonneg h0 _)) (by positivity)
  have tends_one (x : ℝ) : Tendsto (fun K ↦ weight K x) atTop (𝓝 1) := by
    have hs : HasSum (fun k : ℕ ↦ x ^ k / k.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have h := (tendsto_const_nhds (x := Real.exp (-x))).mul hs.tendsto_sum_nat
    simpa only [weight,expSum, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h
  let indexWeight (K n : ℕ) := weight K (3 * Real.log (n+1 : ℕ))
  have index_nonneg (K n : ℕ) : 0 ≤ indexWeight K n := weight_nonneg _ (by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    exact_mod_cast Nat.succ_pos n)
  have index_antitone (K : ℕ) : Antitone (indexWeight K) := by
    intro n m h
    have hx (j : ℕ) : 0 ≤ 3 * Real.log (j+1 : ℕ) := by
      apply mul_nonneg (by norm_num)
      apply Real.log_nonneg
      exact_mod_cast Nat.succ_pos j
    apply weight_antitone K (hx n) (hx m)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  have index_tends_one (n : ℕ) : Tendsto (fun K ↦ indexWeight K n) atTop (𝓝 1) := tends_one _
  have first_le_one (K : ℕ) : indexWeight K 0 ≤ 1 := by
    cases K with
    | zero => norm_num [indexWeight,weight,expSum]
    | succ k => simp [indexWeight,weight,expSum,Finset.sum_range_succ']
  -- Finite summation by parts transfers convergence of ordinary partial sums to the weighted rows.
  let partialSum (b : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, b i
  have by_parts (w : ℕ → ℝ) (b : ℕ → ℂ) (n : ℕ) :
      (∑ i ∈ range (n+1), w i • b i) = w n • partialSum b (n+1) +
        ∑ i ∈ range n, (w i - w (i+1)) • partialSum b (i+1) := by
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel, partialSum, ← neg_sub (w _ ) (w (_+1)), neg_smul,
      sum_neg_distrib, sub_neg_eq_add]
  have total_weight (w : ℕ → ℝ) (n : ℕ) :
      w n + ∑ i ∈ range n, (w i - w (i+1)) = w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith
  have weighted_bound (w : ℕ → ℝ) (b : ℕ → ℂ) (n : ℕ) {B : ℝ}
      (hw : Antitone w) (hp : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hb : ∀ i, ‖partialSum b i‖ ≤ B) :
      ‖∑ i ∈ range n, w i • b i‖ ≤ w 0 * B := by
    cases n with
    | zero => simpa using mul_nonneg (hp 0) hB
    | succ n =>
      rw [by_parts]
      have hd (i : ℕ) : 0 ≤ w i - w (i+1) := sub_nonneg.mpr (hw (Nat.le_succ i))
      calc
        _ ≤ ‖w n • partialSum b (n+1)‖ + ∑ i ∈ range n, ‖(w i - w (i+1)) • partialSum b (i+1)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i+1)) * B := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _), abs_of_nonneg (hd _)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb _) (hp _)) <|
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb _) (hd i)
        _ = _ := by rw [← sum_mul, ← add_mul, total_weight]
  have regular (w : ℕ → ℕ → ℝ) (M : ℕ → ℕ) (b : ℕ → ℂ) {L : ℂ}
      (hw : ∀ K, Antitone (w K)) (hp : ∀ K i, 0 ≤ w K i) (h0 : ∀ K, w K 0 ≤ 1)
      (hwlim : ∀ i, Tendsto (fun K ↦ w K i) atTop (𝓝 1))
      (hM : Tendsto M atTop atTop) (hb : Tendsto (partialSum b) atTop (𝓝 L)) :
      Tendsto (fun K ↦ ∑ i ∈ range (M K), w K i • b i) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hb ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hb (ε/5) (by positivity)
    have hprefix : Tendsto (fun K ↦ ∑ i ∈ range N, w K i • b i) atTop (𝓝 (partialSum b N)) := by
      simpa [partialSum] using tendsto_finsetSum (range N) (fun i _ ↦ (hwlim i).smul (tendsto_const_nhds (x := b i)))
    obtain ⟨K₁,hK₁⟩ := (Metric.tendsto_atTop.1 hprefix) (ε/5) (by positivity)
    obtain ⟨K₂,hK₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hM N)
    refine ⟨max K₁ K₂,fun K hK ↦ ?_⟩
    have hMN := hK₂ K ((le_max_right ..).trans hK)
    have hsplit (r : ℕ) : partialSum b (N+r) = partialSum b N + partialSum (fun i ↦ b (N+i)) r :=
      sum_range_add _ _ _
    have htail (r : ℕ) : ‖partialSum (fun i ↦ b (N+i)) r‖ ≤ 2*(ε/5) := by
      have eq : partialSum (fun i ↦ b (N+i)) r = partialSum b (N+r) - partialSum b N := by rw [hsplit]; abel
      rw [eq, ← dist_eq_norm]
      have a := hN (N+r) (Nat.le_add_right _ _)
      have bN := hN N le_rfl
      have tri := dist_triangle (partialSum b (N+r)) L (partialSum b N)
      rw [dist_comm L (partialSum b N)] at tri
      linarith
    let tail := ∑ i ∈ range (M K - N), w K (N+i) • b (N+i)
    have ht : ‖tail‖ ≤ 2*(ε/5) := by
      apply (weighted_bound (fun i ↦ w K (N+i)) (fun i ↦ b (N+i)) _ (fun _ _ h ↦
        hw K (Nat.add_le_add_left h N)) (fun i ↦ hp _ _) (by positivity) htail).trans
      simp only [Nat.add_zero]
      exact (mul_le_mul_of_nonneg_right ((hw K (Nat.zero_le N)).trans (h0 K)) (by positivity)).trans_eq (one_mul _)
    have he : (∑ i ∈ range (M K), w K i • b i) = (∑ i ∈ range N, w K i • b i) + tail := by
      simpa only [Nat.add_sub_of_le hMN, tail] using
        sum_range_add (fun i ↦ w K i • b i) N (M K-N)
    rw [he,dist_eq_norm]
    have err := hK₁ K ((le_max_left ..).trans hK)
    have ref := hN N le_rfl
    rw [dist_eq_norm] at err ref
    have e : (∑ i ∈ range N, w K i • b i) + tail - L =
        ((∑ i ∈ range N, w K i • b i) - partialSum b N) + tail + (partialSum b N - L) := by abel
    rw [e]
    have tri := norm_add_le ((∑ i ∈ range N, w K i • b i) - partialSum b N + tail) (partialSum b N - L)
    have tri' := norm_add_le ((∑ i ∈ range N, w K i • b i) - partialSum b N) tail
    linarith
  -- After exchanging the two finite sums, each row is a weighted ordinary central moment.
  let centralTerm (a : ℕ → ℂ) (j n : ℕ) : ℂ :=
    (-1 : ℂ)^j * (Complex.log (n+1 : ℕ))^j * a (n+1) / (n+1 : ℕ)
  let row (a : ℕ → ℂ) (j K M : ℕ) : ℂ :=
    ∑ k ∈ range K, (k.factorial : ℂ)⁻¹ *
      ((-1 : ℂ)^(k+j) * (∑ n ∈ range M, LSeries.term (LSeries.logMul^[k+j] a) 4 n)) * (1-4 : ℂ)^k
  have log_iterate (a : ℕ → ℂ) (r n : ℕ) :
      (LSeries.logMul^[r] a) n = (Complex.log n)^r * a n := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
      ring
  have exp_log_three {n : ℕ} (hn : 0 < n) :
      Real.exp (-(3 * Real.log n)) = ((n : ℝ)^3)⁻¹ := by
    have e : Real.exp (3 * Real.log n) = (n : ℝ)^3 := by
      simpa [Real.exp_log (Nat.cast_pos.mpr hn)] using Real.exp_nat_mul (Real.log n) 3
    rw [Real.exp_neg,e]
  have cancel_signs (k j : ℕ) :
      (-1 : ℂ)^(k+j) * (1-4 : ℂ)^k = (3 : ℂ)^k * (-1 : ℂ)^j := by
    rw [pow_add]
    calc
      _ = ((-1 : ℂ)^k * (1-4 : ℂ)^k) * (-1 : ℂ)^j := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have single_term (a : ℕ → ℂ) (j k n : ℕ) :
      (k.factorial : ℂ)⁻¹ * ((-1 : ℂ)^(k+j) *
        LSeries.term (LSeries.logMul^[k+j] a) 4 (n+1)) * (1-4 : ℂ)^k =
      (Real.exp (-(3*Real.log (n+1 : ℕ))) : ℂ) *
        (((3*Real.log (n+1 : ℕ))^k / k.factorial : ℝ) : ℂ) * centralTerm a j n := by
    let q := n+1
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hc : (q : ℂ)^(4 : ℂ) = (q : ℂ)^(4 : ℕ) := Complex.cpow_natCast _ _
    change (k.factorial : ℂ)⁻¹ * ((-1 : ℂ)^(k+j) *
      LSeries.term (LSeries.logMul^[k+j] a) 4 q) * (1-4 : ℂ)^k = _
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),log_iterate,hc]
    calc
      _ = ((-1 : ℂ)^(k+j) * (1-4 : ℂ)^k) * (k.factorial : ℂ)⁻¹ *
          (Complex.log q)^(k+j) * a q / (q : ℂ)^4 := by ring
      _ = _ := by
        rw [cancel_signs, pow_add, exp_log_three (Nat.succ_pos n)]
        change _ = (((q : ℝ)^3)⁻¹ : ℝ) *
          ((((3:ℝ)*Real.log q)^k / k.factorial : ℝ) : ℂ) *
          ((-1 : ℂ)^j * (Complex.log q)^j * a q / (q : ℂ))
        push_cast
        rw [mul_pow]
        field_simp
  have row_eq (a : ℕ → ℂ) (j K M : ℕ) :
      row a j K (M+1) = ∑ n ∈ range M, indexWeight K n • centralTerm a j n := by
    dsimp only [row]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_range_succ']
    simp only [LSeries.term_zero, mul_zero, zero_mul, sum_const_zero, add_zero]
    apply sum_congr rfl
    intro n hn
    simp_rw [single_term]
    rw [Complex.real_smul]
    simp only [indexWeight,weight,expSum,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  -- The event cutoff tends to infinity. Cofinal smallness identifies a convergent limit.
  have regular_row (a : ℕ → ℂ) (j : ℕ) (M : ℕ → ℕ) {z : ℂ}
      (hM : Tendsto M atTop atTop) (hc : Tendsto (partialSum (centralTerm a j)) atTop (𝓝 z)) :
      Tendsto (fun K ↦ row a j K (M K+1)) atTop (𝓝 z) := by
    simp only [row_eq]
    exact regular indexWeight M _ index_antitone index_nonneg first_le_one index_tends_one hM hc
  have exact_cutoff (a : ℕ → ℂ) (j : ℕ) {z : ℂ}
      (hc : Tendsto (partialSum (centralTerm a j)) atTop (𝓝 z)) :
      Tendsto (fun K ↦ row a j K (4096^K)) atTop (𝓝 z) := by
    have hp : Tendsto (fun K : ℕ ↦ 4096^K - 1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      have he : n < 4096^n := n.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) n)
      omega
    have h := regular_row a j (fun K ↦ 4096^K - 1) hp hc
    have eq (K : ℕ) : 4096^K - 1 + 1 = 4096^K :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4096 : ℕ)) K))
    simpa only [eq] using h
  have zero_of_cofinal (f : ℕ → ℂ) {z : ℂ} (hf : Tendsto f atTop (𝓝 z))
      (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖f n‖ < ε) : z = 0 := by
    by_contra hz
    have hpos := norm_pos_iff.mpr hz
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hf (‖z‖/2) (by positivity)
    obtain ⟨n,hn,h⟩ := hsmall (‖z‖/2) (by positivity) N
    have he := hN n hn
    have ht := dist_triangle z (f n) 0
    rw [dist_zero_right,dist_comm z,dist_zero_right] at ht
    linarith
  -- One Dirichlet bound gives convergence for every logarithmic weight at the center.
  let logIndex (n : ℕ) : ℝ := Real.log (n+1 : ℕ) / 16
  let interiorTerm (a : ℕ → ℂ) (n : ℕ) : ℂ :=
    (Real.exp (logIndex n) : ℂ) * a (n+1) / (n+1 : ℕ)
  let damped (j : ℕ) (x : ℝ) := x^j * Real.exp (-x)
  have logIndex_mono : Monotone logIndex := by
    intro n m h
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have logIndex_atTop : Tendsto logIndex atTop atTop := by
    have h : Tendsto (fun n : ℕ ↦ ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (Real.tendsto_log_atTop.comp h).atTop_div_const (by norm_num : (0:ℝ)<16)
  have damped_antitone (j : ℕ) : AntitoneOn (damped j) (Set.Ici (j : ℝ)) := by
    cases j with
    | zero =>
      intro x hx y hy h
      simpa [damped] using Real.exp_le_exp.mpr (neg_le_neg h)
    | succ j =>
      have hd (x : ℝ) : HasDerivAt (damped (j+1))
          (x^j * Real.exp (-x) * ((j+1 : ℕ) - x)) x := by
        have h := (hasDerivAt_pow (j+1) x).mul (hasDerivAt_id x).neg.exp
        have e : (((j+1 : ℕ) : ℝ) * x^((j+1)-1)) * Real.exp (-x) +
            x^(j+1) * (Real.exp (-x) * -1) = x^j * Real.exp (-x) * ((j+1 : ℕ) - x) := by
          rw [Nat.add_sub_cancel, pow_succ]
          ring
        rw [← e]
        exact h
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
      intro x hx
      have h : ((j+1 : ℕ) : ℝ) ≤ x := interior_subset hx
      have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans h
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
  have change_finitely_many {f g : ℕ → ℂ} {L : ℂ} (ht : Tendsto (partialSum g) atTop (𝓝 L))
      (hfg : f =ᶠ[atTop] g) : ∃ z, Tendsto (partialSum f) atTop (𝓝 z) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hfg
    refine ⟨L + (partialSum f N - partialSum g N), (ht.add_const _).congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [partialSum,sum_range_add]
    have e : (∑ i ∈ range d, g (N+i)) = ∑ i ∈ range d, f (N+i) :=
      sum_congr rfl fun _ _ ↦ (hN _ (Nat.le_add_right _ _)).symm
    rw [e]
    abel
  have central_factor (a : ℕ → ℂ) (j n : ℕ) :
      centralTerm a j n = (-16 : ℂ)^j * (damped j (logIndex n) • interiorTerm a n) := by
    let t := logIndex n
    have hlog : Complex.log (n+1 : ℕ) = (16 : ℂ) * (t : ℂ) := by
      rw [← Complex.natCast_log]
      dsimp [t,logIndex]
      push_cast
      ring
    have hx : (Real.exp (-t) : ℂ) * (Real.exp t : ℂ) = 1 := by
      exact_mod_cast (show Real.exp (-t) * Real.exp t = 1 by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
    dsimp only [centralTerm]
    rw [hlog,Complex.real_smul]
    change _ = (-16 : ℂ)^j * (((t^j * Real.exp (-t) : ℝ) : ℂ) *
      ((Real.exp t : ℂ) * a (n+1) / (n+1 : ℕ)))
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    have he : (-16 : ℂ)^j = (-1 : ℂ)^j * 16^j := by rw [← mul_pow]; norm_num
    rw [he, mul_pow]
    calc
      _ = ((-1 : ℂ)^j * (16^j * (t : ℂ)^j) * a (n+1) / (n+1 : ℕ)) *
          ((Real.exp (-t) : ℂ) * (Real.exp t : ℂ)) := by rw [hx, mul_one]
      _ = _ := by ring
  have all_moments (a : ℕ → ℂ) (j : ℕ) {C : ℝ}
      (hC : ∀ N, ‖partialSum (interiorTerm a) N‖ ≤ C) :
      ∃ z, Tendsto (partialSum (centralTerm a j)) atTop (𝓝 z) := by
    let t (n : ℕ) := max (j : ℝ) (logIndex n)
    let w (n : ℕ) := damped j (t n)
    have hw : Antitone w := by
      intro n m h
      have hn : (j : ℝ) ≤ t n := le_max_left _ _
      have hm : (j : ℝ) ≤ t m := le_max_left _ _
      exact damped_antitone j hn hm (max_le_max_left _ (logIndex_mono h))
    have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun _ ↦ le_max_right _ _) logIndex_atTop
    have hz : Tendsto w atTop (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp ht
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
      (hw.cauchySeq_series_mul_of_tendsto_zero_of_bounded hz hC)
    refine change_finitely_many (g := fun n ↦ (-16 : ℂ)^j * (w n • interiorTerm a n))
      (L := (-16 : ℂ)^j * L) ?_ ?_
    · change Tendsto (fun M ↦ ∑ n ∈ range M, (-16 : ℂ)^j * (w n • interiorTerm a n))
          atTop (𝓝 ((-16 : ℂ)^j * L))
      simpa only [← Finset.mul_sum] using (tendsto_const_nhds (x := (-16 : ℂ)^j)).mul hL
    · filter_upwards [tendsto_atTop.1 logIndex_atTop (j : ℝ)] with n hn
      simpa [w,t,max_eq_right hn] using central_factor a j n
  change (∃ C : ℝ, ∀ N, ‖partialSum (interiorTerm a) N‖ ≤ C) →
    ((∀ j < 2, Tendsto (partialSum (centralTerm a j)) atTop (𝓝 0)) →
      ∀ j, 2 ≤ j → j < r → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, ‖partialSum (centralTerm a j) m‖ < ε) →
    (∀ j < 2, Tendsto (fun K ↦ row a j K (4096^K)) atTop (𝓝 0)) →
    ∀ j < r, Tendsto (fun K ↦ row a j K (4096^K)) atTop (𝓝 0)
  intro hbound hsmall hlow
  obtain ⟨C,hC⟩ := hbound
  have low (j : ℕ) (hj : j < 2) : Tendsto (partialSum (centralTerm a j)) atTop (𝓝 0) := by
    obtain ⟨z,hz⟩ := all_moments a j hC
    have e := tendsto_nhds_unique (exact_cutoff a j hz) (hlow j hj)
    simpa only [e] using hz
  intro j hj
  by_cases h : j < 2
  · exact hlow j h
  · obtain ⟨z,hz⟩ := all_moments a j hC
    have e := zero_of_cofinal _ hz (hsmall low j (by omega) hj)
    simpa only [e] using exact_cutoff a j hz

/-- Bounded ordinary Dirichlet partial sums at the real argument 15/16. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let U (M : ℕ) : ℂ := ∑ n ∈ range M,
      (Real.exp (Real.log (n+1 : ℕ) / 16) : ℂ) * a (n+1) / (n+1 : ℕ)
  ∃ C : ℝ, ∀ M, ‖U M‖ ≤ C

/-- When the two lowest ordinary moments vanish, the higher partial moments
below the Mordell–Weil rank are arbitrarily small at cofinal cutoffs. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let S (j M : ℕ) : ℂ := ∑ n ∈ range M,
      (-1 : ℂ)^j * (Complex.log (n+1 : ℕ))^j * a (n+1) / (n+1 : ℕ)
  (∀ j < 2, Tendsto (S j) atTop (𝓝 0)) →
    ∀ j, 2 ≤ j → j < Module.finrank ℤ E.Point → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m ≥ N, ‖S j m‖ < ε

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H2 := by
  intro hbound hsmall E _
  exact rank_reduction (fun n ↦ (E.LFunction n : ℂ)) (Module.finrank ℤ E.Point)
    (hbound E) (hsmall E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R2
