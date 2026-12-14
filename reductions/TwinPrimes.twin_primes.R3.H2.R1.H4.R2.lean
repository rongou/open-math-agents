import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1
import Mathlib

-- Credit: @mattdax

/-
# A signed integer inequality on pairs of composites

This route to the proper-divisor inequality uses no long bilinear
hypothesis. At X=N^5 take the sum of μ(d) over d|n with d≤N^2.
Its value on primes in the interval is 1. Multiplying two such
sums at distance 2 and using inclusion and exclusion isolates
the twin count in the sum over two composites. H2 and H3 control
the error to within O(X/log^5 X). H1 translates a positive lower
bound back to the weighted expression of the parent reduction.

The open input H4 uses only integers, with Nat.log 2 for the
integer part of the binary logarithm. The comparison itself does
not establish that this signed sum is positive.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
open Finset Filter
open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius

/-- Two-sided asymptotic on the short weighted sum including the divisor 1. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    let W := fun d : ℕ =>
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
    let U := ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p *
      ∑ d ∈ (p+2).divisors,
        (μ d:ℝ) * W d * (Real.log (p+2:ℕ) - Real.log d)
    (1/4) * Real.log N ≤ W 1 ∧ |U / (X * Real.log N) - 1| ≤ ε

/-- Two arithmetic bounds without primality conditions on the shifted pair. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let O := (Ioc X (2*X)).filter Odd
    let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ N^2, μ d
    let Z := ∑ d ∈ Icc 1 (N^2) with Odd d ∧ Squarefree d, (μ d:ℝ)/d.totient
    |((∑ n ∈ O, D n * D (n+2) : ℤ):ℝ)| * Real.log X ^ 8 ≤ C*X ∧
      |Z| * Real.log X ^ 4 ≤ C

/-- Uniform loss when just one entry is prime, in both orientations. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let O := (Ioc X (2*X)).filter Odd
    let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ N^2, μ d
    let Z := ∑ d ∈ Icc 1 (N^2) with Odd d ∧ Squarefree d, (μ d:ℝ)/d.totient
    ∀ b : Bool,
      let i : ℕ := if b then 2 else 0
      let j : ℕ := if !b then 2 else 0
      |((∑ n ∈ O with (n+i).Prime, D (n+j) : ℤ):ℝ)| * Real.log X ^ 5 ≤
        (X:ℝ) + 3*X*(|Z| * Real.log X ^ 4)

/-- The open inequality. All values in the finite test are integers. -/
def H4 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let O := (Ioc X (2*X)).filter Odd
    let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ N^2, μ d
    let E := O.filter fun n => n.minFac < n ∧ (n+2).minFac < n+2
    (X:ℤ) ≤ C * (Nat.log 2 X : ℤ)^2 * ∑ n ∈ E, D n * D (n+2)

lemma isComposite {n : ℕ} (hn : 2 ≤ n) : n.minFac < n ↔ ¬n.Prime := by
  rw [Nat.prime_def_minFac]
  have := Nat.minFac_le (show 0 < n by omega)
  omega

lemma odd_count {x : ℕ} (hx : 2 ≤ x) (D : ℕ → ℤ)
    (hD : ∀ n, x < n → n.Prime → D n = 1) :
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => n.minFac < n ∧ (n+2).minFac < n+2
    let T := ((Ioc x (2*x)).filter Nat.Prime).filter fun p => (p+2).Prime
    (∑ n ∈ E, D n * D (n+2)) = (∑ n ∈ O, D n * D (n+2)) -
      (∑ n ∈ O with n.Prime, D (n+2)) -
      (∑ n ∈ O with (n+2).Prime, D n) + (T.card:ℤ) := by
  intro O E T
  have ht : T = O.filter (fun p => p.Prime ∧ (p+2).Prime) := by
    ext p
    simp only [T,O,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.odd_of_ne_two (by have := h.1.1.1;omega)⟩,h.1.2,h.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩⟩
  have he : (T.card:ℤ) = ∑ n ∈ O, if n.Prime ∧ (n+2).Prime then (1:ℤ) else 0 := by
    rw [ht,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  unfold E
  simp only [sum_filter]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hv := (mem_Ioc.mp (mem_filter.mp hn).1).1
  simp only [isComposite (by omega : 2 ≤ n),isComposite (by omega : 2 ≤ n+2)]
  by_cases hp : n.Prime
  · have hd := hD n hv hp
    by_cases hq : (n+2).Prime
    · simp [hp,hq,hd,hD (n+2) (by omega) hq]
    simp [hp,hq,hd]
  by_cases hq : (n+2).Prime
  · simp [hp,hq,hD (n+2) (by omega) hq]
  simp [hp,hq]

lemma binary {x : ℕ} (hx : 0 < x) :
    (Nat.log 2 x:ℝ) * Real.log 2 ≤ Real.log x := by
  have h := Nat.pow_log_le_self 2 hx.ne'
  have he := Real.log_le_log (by positivity : (0:ℝ) < (↑(2^Nat.log 2 x:ℕ):ℝ))
    (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at he
  exact he

lemma binary_gain {x C : ℕ} (hx : 0 < x) (hc : 0 < C) {s : ℤ}
    (hs : (x:ℤ) ≤ C * (Nat.log 2 x : ℤ)^2 * s) :
    2*(Real.log 2 ^ 2/(2*C)) * x ≤ (s:ℝ) * Real.log x ^ 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (x:ℝ) ≤ (C:ℝ) * (Nat.log 2 x : ℝ)^2 * s := by exact_mod_cast hs
  have hz : 0 ≤ (s:ℝ) := by
    by_contra! hg
    have hl := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0:ℝ) ≤ C * (Nat.log 2 x : ℝ)^2) hg.le
    exact (show (0:ℝ) < x by positivity).not_ge (h.trans hl)
  have hb := pow_le_pow_left₀ (by positivity) (binary hx) 2
  rw [mul_pow] at hb
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log 2)),
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ C * (s:ℝ))]

lemma signed_gain {A L x c a b d e t : ℝ} (hl : 1 ≤ L) (hx : 0 < x) (hc : 0 < c)
    (hbig : 2+7*A ≤ c*L)
    (hA : |a| * L^8 ≤ A*x) (hB : |b| * L^5 ≤ x + 3*x*A)
    (hD : |d| * L^5 ≤ x + 3*x*A)
    (hs : e = a-b-d+t) (he : 2*c*x ≤ e * L^2) :
    c*x ≤ t * L^2 := by
  have h0 : 0 < L := by linarith
  have ha := (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity : 0 ≤ L^5)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 5 ≤ 8))
      (abs_nonneg _)).trans hA)
  have hb := (mul_le_mul_of_nonneg_right (neg_le_abs b) (by positivity : 0 ≤ L^5)).trans hB
  have hd := (mul_le_mul_of_nonneg_right (neg_le_abs d) (by positivity : 0 ≤ L^5)).trans hD
  have hu := hbig.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 3 ≠ 0)) hc.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^3)
  linarith only [ha,hb,hd,mul_le_mul_of_nonneg_right hu hx.le,
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L^3),
    congrArg (· * L^5) hs]

lemma log_large : Tendsto (fun N : ℕ => Real.log (N^5:ℕ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
    (tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0))

lemma many_pairs (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let X := N^5
      let T := ((Ioc X (2*X)).filter Nat.Prime).filter (fun p => (p+2).Prime)
      c * (X:ℝ) ≤ T.card * Real.log X ^ 2 := by
  obtain ⟨A,_,h⟩ := h2
  obtain ⟨C,hc,hc'⟩ := h4
  let c := Real.log 2 ^ 2/(2*C)
  have hpos : 0 < c := by
    have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  refine ⟨c,hpos,?_⟩
  unfold H3 at h3
  filter_upwards [h,h3,hc',eventually_ge_atTop 2,log_large.eventually_ge_atTop 1,
    log_large.eventually_ge_atTop ((2+7*A)/c)] with N ha hb he hn hl hu
  let X := N^5
  let D := fun n : ℕ => ∑ d ∈ n.divisors with d ≤ N^2, μ d
  let Z := ∑ d ∈ Icc 1 (N^2) with Odd d ∧ Squarefree d, (μ d:ℝ)/d.totient
  have hx : 2 ≤ X := hn.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N)
  have h0 : 0 < X := by omega
  have hd : ∀ n, X < n → n.Prime → D n = 1 := by
    intro n hn' hp
    have hz : N^2 < n := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 2 ≤ 5)) hn'
    unfold D
    rw [hp.divisors,sum_filter,sum_insert (by simpa using hp.ne_one.symm),sum_singleton]
    simp [hz.not_ge,show 1 ≤ N^2 from Nat.one_le_pow _ _ (by omega)]
  have hs := congrArg (Int.cast (R:=ℝ)) (odd_count hx D hd)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast] at hs
  have hm : (X:ℝ)+3*X*(|Z| *Real.log X^4) ≤ X+3*X*A :=
    add_le_add_right (mul_le_mul_of_nonneg_left ha.2 (by positivity)) _
  have hl' : 2+7*A ≤ c*Real.log X := by
    rw [mul_comm c]
    exact (div_le_iff₀ hpos).mp hu
  refine signed_gain hl (by positivity) hpos hl' ha.1 ?_ ?_ hs (binary_gain h0 hc he)
  · simpa only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,add_zero]
      using (hb false).trans hm
  simpa only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false,add_zero]
    using (hb true).trans hm

lemma count_weight {x : ℕ} (hx : 2 ≤ x) :
    let P := (Ioc x (2*x)).filter Nat.Prime
    let T := P.filter fun p => (p+2).Prime
    T.card * Real.log x ^ 2 ≤ ∑ p ∈ P, Real.log p * Λ (p+2) := by
  intro P T
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ p ∈ T, Real.log p * Λ (p+2)) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg))
  apply sum_le_sum
  intro p hp
  have hv := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hl : Real.log x ≤ Real.log p :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hv.le)
  have hr : Real.log x ≤ Real.log (p+2:ℕ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
  rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2,sq]
  exact mul_le_mul hl hr (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma sum_shift (x : ℕ) (W : ℕ → ℝ) :
    let P := (Ioc x (2*x)).filter Nat.Prime
    (∑ p ∈ P, Real.log p * ∑ d ∈ (p+2).divisors,
      (μ d:ℝ) * W d * (Real.log (p+2:ℕ) - Real.log d)) +
      (∑ p ∈ P, Real.log p * ∑ d ∈ (p+2).divisors with 1 < d ∧ d < p+2,
        (μ d:ℝ) * (W 1 - W d) * (Real.log (p+2:ℕ) - Real.log d)) =
        W 1 * ∑ p ∈ P, Real.log p * Λ (p+2) := by
  intro P
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add,OMA.R_TwinPrimes_twin_primes_R3_H2_R1.split_shift _ (by omega),mul_left_comm]

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨c,hc,h⟩ := many_pairs h2 h3 h4
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [h,h1 (c/8) (by positivity),eventually_ge_atTop 2] with N hn hu hN
  let X := N^5
  let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
  let W := fun d : ℕ =>
    ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
  have hx : 2 ≤ X := hN.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hg := mul_le_mul hu.1 (hn.trans (count_weight hx)) (by positivity)
    (le_trans (by positivity) hu.1)
  have hm := (div_le_iff₀ (by positivity : 0 < (X:ℝ) * Real.log N)).mp
    (sub_le_iff_le_add.mp (abs_le.mp hu.2).2)
  change (c/8 - 1) * (X:ℝ) * Real.log N ≤
    ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p *
      ∑ d ∈ (p+2).divisors with 1 < d ∧ d < p+2,
        (μ d:ℝ) * (W 1 - W d) * (Real.log (p+2:ℕ) - Real.log d)
  linarith only [hg,hm,sum_shift X W]

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
