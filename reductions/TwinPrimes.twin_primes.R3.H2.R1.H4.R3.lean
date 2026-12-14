import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1
import Mathlib

-- Credit: @mattdax

/-
# Two centered divisor sums on nonnegative Möbius classes

Let G(n) be the logarithmic Möbius divisor sum cut at the exact square
root of n. It is log(n)/2 on primes and zero on composite n with μ(n) = −1.
Consequently, excluding μ = −1 on each side leaves a sum E satisfying

  E / X = A / X − J + T / (4 X),

where T counts twins with both prime logarithms, A is the unrestricted
odd sum of G(n)G(n+2), and J is the symmetrized prime average of G.
H1 handles the short prime sums including the comparison with the
weighted sum of the parent. H2 is an estimate at the exact center,
where an error of one per divisor pair is too large. H3 moves from the
short prime averages to the center. The open sign problem H4 involves
only pairs of composites. Non-squarefree numbers are included.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3
open Finset Filter
open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius

/-- One-sided comparison of the prime sums at the shorter cutoffs. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    let W := fun d : ℕ =>
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
    let U := ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p *
      ∑ d ∈ (p+2).divisors,
        (μ d:ℝ) * W d * (Real.log (p+2:ℕ) - Real.log d)
    let t := Real.log X / 2 - (Real.log X)^((400:ℝ)⁻¹)
    let Z := ∑ d ∈ Icc 1 ⌊Real.exp t⌋₊ with Odd d ∧ Squarefree d,
      (μ d:ℝ)*(t - Real.log d)/d.totient
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    let F := fun n : ℕ => ∑ d ∈ n.divisors, (μ d:ℝ)*max (t - Real.log d) 0
    let V := (∑ n ∈ Ioc X (2*X), (θ n * F (n+2) + θ (n+2) * F n)) / (2*X)
    Real.log N/4 ≤ W 1 ∧ U/(X*Real.log N) + Z ≤ 1 + V + ε

/-- The mean of two moving divisor sums over odd integers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let t := Real.log X / 2 - (Real.log X)^((400:ℝ)⁻¹)
    let Z := ∑ d ∈ Icc 1 ⌊Real.exp t⌋₊ with Odd d ∧ Squarefree d,
      (μ d:ℝ)*(t - Real.log d)/d.totient
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let O := (Ioc X (2*X)).filter Odd
    let A := ∑ n ∈ O, G n * G (n+2)
    |A/X - Z| ≤ ε

/-- Movement of the prime averages up to the exact square roots. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let t := Real.log X / 2 - (Real.log X)^((400:ℝ)⁻¹)
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    let F := fun n : ℕ => ∑ d ∈ n.divisors, (μ d:ℝ)*max (t - Real.log d) 0
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let V := (∑ n ∈ Ioc X (2*X), (θ n * F (n+2) + θ (n+2) * F n)) / (2*X)
    let J := (∑ n ∈ Ioc X (2*X), (θ n * G (n+2) + θ (n+2) * G n)) / (2*X)
    |J - V| ≤ ε

/-- A signed lower bound on pairs with both Möbius values nonnegative. -/
def H4 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let O := (Ioc X (2*X)).filter Odd
    let E := ∑ n ∈ O with 0 ≤ μ n ∧ 0 ≤ μ (n+2), G n * G (n+2)
    η ≤ E/X

open ArithmeticFunction

lemma flip_sign {n d : ℕ} (h : μ n = -1) (hd : d ∣ n) : (μ (n/d):ℝ) = -(μ d:ℝ) := by
  have hs := moebius_ne_zero_iff_squarefree.mp (by rw [h];decide : μ n ≠ 0)
  have hc : d.Coprime (n/d) := Nat.coprime_of_squarefree_mul (by
    rwa [Nat.mul_div_cancel' hd])
  have hm := isMultiplicative_moebius.map_mul_of_coprime hc
  rw [Nat.mul_div_cancel' hd] at hm
  have hd2 : (μ d:ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hd)
  have he : (μ n:ℝ)*(μ d:ℝ) = (μ (n/d):ℝ) := by
    rw [hm,Int.cast_mul,mul_right_comm,←sq,hd2,one_mul]
  rw [←he,h];push_cast;ring

lemma center_mask {n : ℕ} (hn : 1 < n) :
    let G := ∑ d ∈ n.divisors, (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    (if 0 ≤ μ n then G else 0) = G - (if n.Prime then Real.log n else 0)/2 := by
  intro G
  by_cases h : 0 ≤ μ n
  · have hp : ¬n.Prime := by
      intro hp
      rw [moebius_apply_prime hp] at h
      contradiction
    rw [if_pos h,if_neg hp,zero_div,sub_zero]
  have he : μ n = -1 := by have := abs_le.mp (abs_moebius_le_one (n:=n));omega
  have hs := moebius_ne_zero_iff_squarefree.mp (by rw [he];decide : μ n ≠ 0)
  have ht : (if n.Prime then Real.log n else 0) = Λ n := by
    split
    next hp => exact (vonMangoldt_apply_prime hp).symm
    next hp =>
      exact (vonMangoldt_eq_zero_iff.mpr
        (fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,h⟩))).symm
  let t := Real.log n/2
  have hf : (∑ d ∈ n.divisors, -(μ d:ℝ)*max (Real.log d-t) 0) = G := by
    refine sum_bij' (fun d _ => n/d) (fun d _ => n/d) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd
        (Nat.mem_divisors.mp hi).1,by omega⟩
    · exact fun i hi => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd
        (Nat.mem_divisors.mp hi).1,by omega⟩
    · exact fun i hi => Nat.div_div_self (Nat.mem_divisors.mp hi).1 (by omega)
    · exact fun i hi => Nat.div_div_self (Nat.mem_divisors.mp hi).1 (by omega)
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hu := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hd'
    have hl : Real.log (n/d:ℕ) + Real.log d = Real.log n := by
      rw [←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul,Nat.div_mul_cancel hdiv]
    rw [flip_sign he hdiv,show Real.log d-t = Real.log n/2-Real.log (n/d:ℕ) by
      unfold t;linarith]
  have hh : G + G = Λ n := by
    have hl := OMA.R_TwinPrimes_twin_primes_R3_H2_R1.log_identity n hn t 1
    simp only [one_mul] at hl
    conv_lhs => rhs;rw [←hf]
    rw [←hl,←sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    change (μ d:ℝ)*max (t-Real.log d) 0 + _ = _
    rcases le_total (Real.log d) t with hd|hd
    · rw [max_eq_left (sub_nonneg.mpr hd),max_eq_right (sub_nonpos.mpr hd)];ring
    rw [max_eq_right (sub_nonpos.mpr hd),max_eq_left (sub_nonneg.mpr hd)];ring
  rw [if_neg h,ht]
  linarith

lemma centered_partition {X : ℕ} (hx : 2 ≤ X) :
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    let O := (Ioc X (2*X)).filter Odd
    let E := ∑ n ∈ O with 0 ≤ μ n ∧ 0 ≤ μ (n+2), G n * G (n+2)
    E = (∑ n ∈ O, G n * G (n+2)) -
      (∑ n ∈ Ioc X (2*X), (θ n * G (n+2) + θ (n+2) * G n))/2 +
      (∑ n ∈ Ioc X (2*X), θ n * θ (n+2))/4 := by
  intro G θ O E
  unfold E O
  rw [sum_filter,sum_filter,sum_filter,sum_div,sum_div,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h1 : 2 < n := hx.trans_lt (mem_Ioc.mp hn).1
  by_cases ho : Odd n
  · rw [if_pos ho,if_pos ho]
    have e (m : ℕ) (hm : 1 < m) :
        (if 0 ≤ μ m then G m else 0) = G m - θ m/2 := center_mask hm
    have he : (if 0 ≤ μ n ∧ 0 ≤ μ (n+2) then G n*G (n+2) else 0) =
        (if 0 ≤ μ n then G n else 0)*(if 0 ≤ μ (n+2) then G (n+2) else 0) := by
      by_cases ha : 0 ≤ μ n <;> by_cases hb : 0 ≤ μ (n+2) <;> simp [ha,hb]
    rw [he,e n (by omega),e (n+2) (by omega)]
    ring
  have hp : ¬n.Prime := fun hp => ho (hp.odd_of_ne_two (by omega))
  have hq : ¬(n+2).Prime := fun hq => ho (by
    have he := hq.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at *;omega)
  simp [ho,θ,hp,hq]

lemma twin_lower (X : ℕ) :
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    (∑ n ∈ Ioc X (2*X), θ n * θ (n+2)) ≤
      ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p * Λ (p+2) := by
  intro θ
  rw [sum_filter]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · rw [if_pos hp]
    by_cases hq : (p+2).Prime
    · simp [θ,hp,hq,ArithmeticFunction.vonMangoldt_apply_prime hq]
    simp only [θ,if_neg hq,mul_zero]
    exact mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  simp [θ,hp]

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
lemma account {η X L W A B V E U Z C T D : ℝ} (hx : 0 < X) (hl : 0 < L) (he : 0 < η)
    (h1 : L/4 ≤ W ∧ U/(X*L) + Z ≤ 1 + V + η/5) (h2 : |A/X-Z| ≤ η/5)
    (h3 : |B/(2*X)-V| ≤ η/5) (h4 : η ≤ E/X)
    (hs : E = A - B/2 + T/4) (ht : T ≤ C) (hc : 0 ≤ C) (h : U+D = W*C) :
    (η/4-1)*X*L ≤ D := by
  have ha : E/X = A/X - B/(2*X) + T/(4*X) := by rw [hs];ring
  have hu : U/(X*L) ≤ T/(4*X) + 1 - η/4 := by
    linarith only [h1.2,(abs_le.mp h2).2,(abs_le.mp h3).1,h4,ha,he]
  rw [div_le_iff₀ (by positivity : 0 < X*L),
      show (T/(4*X) + 1 - η/4)*(X*L) = L/4*T + (1-η/4)*X*L by field_simp;ring] at hu
  have hc' : L/4*T ≤ W*C := (mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (mul_le_mul_of_nonneg_right h1.1 hc)
  linarith only [hu,hc',h]

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨η,he,he'⟩ := h4
  have hp := tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)
  have hη : 0 < η/5 := by positivity
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [he',h1 _ hη,hp.eventually (h2 _ hη),hp.eventually (h3 _ hη),
    eventually_ge_atTop 2] with N heN hu ha hb hN
  let X := N^5
  let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
  let W := fun d : ℕ =>
    ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
  have hx : 2 ≤ X := hN.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N)
  have hx' : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hc : 0 ≤ ∑ p ∈ (Ioc X (2*X)).filter Nat.Prime, Real.log p * Λ (p+2) :=
    sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _)
      ArithmeticFunction.vonMangoldt_nonneg
  exact account hx' hl he hu ha hb heN (centered_partition hx) (twin_lower X)
    hc (sum_shift X W)

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3
