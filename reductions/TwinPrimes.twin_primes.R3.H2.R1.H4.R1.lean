import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1
import Mathlib

-- Credit: @mattdax

/-!
# The remaining sum as a bilinear estimate near the square root

We allow any fixed 1/2 < α ≤ 3/4. The last input has no auxiliary sieve
weights. For each k in a fixed interval, sum μ(d) log(dk−2) over the d
with dk−2 prime in (X,2X]. In particular, k and d are both larger than
1 for large X, so the expression can be measured using composite shifts.

The other inputs are distribution in progressions with a moving endpoint
and two arithmetic main terms. The finite product is the usual singular
series truncated at N. A fixed positive saving over complete cancellation
in the last sum gives the required weighted lower bound.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1
open Finset Filter
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-- Two short-modulus comparisons. The first endpoint depends on d since k>K. -/
def H1 : Prop :=
  ∀ α : ℝ, 1/2 < α → α ≤ 3/4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let K := ⌊(X:ℝ)^α⌋₊
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    let W := fun d : ℕ =>
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
    let M := ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r
    let R := ∑ n ∈ Ioc X (2*X),
      ∑ d ∈ (Icc 1 ((n+1)/K)).filter (fun d => Odd d),
        (μ d : ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
    let P := (Ioc X (2*X)).filter Nat.Prime
    let T := ∑ p ∈ P, Real.log p *
      ∑ d ∈ (p+2).divisors with d*K < p+2,
        (μ d : ℝ) * (Real.log (p+2:ℕ) - Real.log d)
    let U := ∑ p ∈ P, Real.log p * ∑ d ∈ (p+2).divisors,
      (μ d : ℝ) * W d * (Real.log (p+2:ℕ) - Real.log d)
    |T - R| ≤ ε * X ∧ U ≤ (X:ℝ)*M + ε * X * Real.log N

/-- Arithmetic estimates over all integers, with no prime-shift correlation. -/
def H2 : Prop :=
  ∀ α : ℝ, 1/2 < α → α ≤ 3/4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let K := ⌊(X:ℝ)^α⌋₊
    let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
    let W := fun d : ℕ =>
      ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
    let M := ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r
    let R := ∑ n ∈ Ioc X (2*X),
      ∑ d ∈ (Icc 1 ((n+1)/K)).filter (fun d => Odd d),
        (μ d : ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
    let S := ∏ q ∈ N.primesBelow,
      (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
    (S-ε) * X ≤ R ∧ M ≤ (1+ε) * Real.log N ∧ (1/4) * Real.log N ≤ W 1

/-- The one-sided bilinear estimate. This is the open parity-sensitive input. -/
def H3 : Prop :=
  ∃ α δ : ℝ, 1/2 < α ∧ α ≤ 3/4 ∧ 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let K := ⌊(X:ℝ)^α⌋₊
    let S := ∏ q ∈ N.primesBelow,
      (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
    let V := ∑ k ∈ Ioc 1 K, Real.log k *
      ∑ d ∈ Ioc 0 (2*X+2) with X+2 < d*k ∧ d*k ≤ 2*X+2 ∧ (d*k-2).Prime,
        (μ d : ℝ) * Real.log (d*k-2:ℕ)
    (δ - S) * X ≤ V

lemma bilinear_reindex (x K : ℕ) :
    (∑ k ∈ Ioc 1 K, Real.log k *
    ∑ d ∈ Ioc 0 (2*x+2) with x+2 < d*k ∧ d*k ≤ 2*x+2 ∧ (d*k-2).Prime,
      (μ d:ℝ) * Real.log (d*k-2:ℕ)) =
    ∑ p ∈ (Ioc x (2*x)).filter Nat.Prime, Real.log p *
      ∑ d ∈ (p+2).divisors with p+2 ≤ d*K ∧ d < p+2,
        (μ d:ℝ) * (Real.log (p+2:ℕ) - Real.log d) := by
  simp only [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun i _ => ⟨i.2*i.1-2,i.2⟩) (fun i _ => ⟨(i.1+2)/i.2,i.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,d⟩ hi
    simp only [mem_sigma,mem_filter,mem_Ioc] at hi
    obtain ⟨⟨hk,hk'⟩,⟨hd,hd'⟩,hl,hu,hp⟩ := hi
    have he : d*k-2+2 = d*k := by omega
    have hd1 : d < d*k := by simpa using (Nat.mul_lt_mul_of_pos_left hk hd)
    simp only [mem_sigma,mem_filter,mem_Ioc,Nat.mem_divisors,he]
    exact ⟨⟨⟨by omega,by omega⟩,hp⟩,⟨dvd_mul_right _ _,by omega⟩,
      Nat.mul_le_mul_left d hk',hd1⟩
  · rintro ⟨p,d⟩ hi
    simp only [mem_sigma,mem_filter,mem_Ioc] at hi
    obtain ⟨⟨⟨hp,hp'⟩,hq⟩,hd,hl,hu⟩ := hi
    have hd0 := Nat.pos_of_mem_divisors hd
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hv : 1 < (p+2)/d := lt_of_mul_lt_mul_left
      (by rw [mul_one,he]; exact hu : d*1 < d*((p+2)/d)) hd0.le
    simp only [mem_sigma,mem_filter,mem_Ioc, he, Nat.add_sub_cancel]
    exact ⟨⟨hv,Nat.div_le_of_le_mul hl⟩,⟨hd0,by omega⟩,by omega,by omega,hq⟩
  · rintro ⟨k,d⟩ hi
    simp only [mem_sigma,mem_filter,mem_Ioc] at hi
    have h := hi.2.2.1
    dsimp
    rw [show d*k-2+2 = d*k by omega,Nat.mul_div_cancel_left k hi.2.1.1]
  · rintro ⟨p,d⟩ hi
    have h := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp hi).2).1).1
    dsimp at h ⊢
    rw [Nat.mul_div_cancel' h, Nat.add_sub_cancel]
  · rintro ⟨k,d⟩ hi
    simp only [mem_sigma,mem_filter,mem_Ioc] at hi
    obtain ⟨⟨hk,_⟩,⟨hd,_⟩,hl,_,_⟩ := hi
    dsimp
    rw [show d*k-2+2 = d*k by omega, Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    ring

lemma complete_split (x K : ℕ) :
    (∑ p ∈ (Ioc x (2*x)).filter Nat.Prime, Real.log p * Λ (p+2)) =
    (∑ p ∈ (Ioc x (2*x)).filter Nat.Prime, Real.log p *
      ∑ d ∈ (p+2).divisors with d*K < p+2,
        (μ d:ℝ) * (Real.log (p+2:ℕ) - Real.log d)) +
    (∑ k ∈ Ioc 1 K, Real.log k *
    ∑ d ∈ Ioc 0 (2*x+2) with x+2 < d*k ∧ d*k ≤ 2*x+2 ∧ (d*k-2).Prime,
      (μ d:ℝ) * Real.log (d*k-2:ℕ)) := by
  rw [bilinear_reindex,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add]
  congr 1
  have hh := OMA.R_TwinPrimes_twin_primes_R3_H2_R1.log_identity
    (p+2) (by omega) (Real.log (p+2:ℕ)) 1
  simp only [one_mul] at hh
  rw [← hh,← sum_filter_add_sum_filter_not (p+2).divisors (fun d => d*K < p+2)]
  congr 1
  symm
  apply sum_subset
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,not_lt.mpr (mem_filter.mp hd).2.1⟩
  intro d hd h
  obtain ⟨hi,hk⟩ := mem_filter.mp hd
  have hu := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.mem_divisors.mp hi).1
  have he : d = p+2 := by
    by_contra hn
    exact h (mem_filter.mpr ⟨hi,le_of_not_gt hk,lt_of_le_of_ne hu hn⟩)
  simp [he]

lemma gain {δ A L W M R S T U V F Q : ℝ} (hδ : 0 < δ) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (ht : |T-R| ≤ δ/32*A) (hu : U ≤ A*M + δ/32*A*L)
    (hr : (S-δ/32)*A ≤ R) (hm : M ≤ (1+δ/32)*L) (hw : (1/4)*L ≤ W)
    (hv : (δ-S)*A ≤ V) (hf : F = T+V) (hq : U+Q = W*F) :
    (δ/8 - 1)*A*L ≤ Q := by
  have hs : (δ*15/16)*A ≤ F := by linarith only [abs_le.mp ht,hr,hv,hf]
  have hlow := mul_le_mul hw hs (by positivity) (hw.trans' (by positivity))
  linarith only [hlow,hq,hu,mul_le_mul_of_nonneg_left hm ha,
    mul_nonneg (mul_nonneg hδ.le ha) hl]

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1.H4 := by
  intro h1 h2 h3
  obtain ⟨α,δ,hα,hα',hδ,h⟩ := h3
  refine ⟨δ/8,by positivity,?_⟩
  filter_upwards [h1 α hα hα' (δ/32) (by positivity),h2 α hα hα' (δ/32) (by positivity),h]
    with N ht hm hv
  let X := N^5
  let K := ⌊(X:ℝ)^α⌋₊
  let w := fun r : ℕ => ∏ q ∈ r.primeFactors, (1 / ((q : ℝ) - 1)) ^ (r.factorization q)
  let W := fun d : ℕ =>
    ∑ k ∈ (Ioc 0 (N^2)).filter (fun k => Odd k ∧ N < d*k ∧ d*k ≤ N^2), w k
  let M := ∑ r ∈ (Ioc N (N^2)).filter (fun r => Odd r), w r * Λ r
  let R := ∑ n ∈ Ioc X (2*X),
    ∑ d ∈ (Icc 1 ((n+1)/K)).filter (fun d => Odd d),
      (μ d : ℝ) / d.totient * (Real.log (n+2:ℕ) - Real.log d)
  let S := ∏ q ∈ N.primesBelow,
    (if q = 2 then (2:ℝ) else 1 - 1/((q:ℝ)-1)^2)
  let P := (Ioc X (2*X)).filter Nat.Prime
  let T := ∑ p ∈ P, Real.log p *
    ∑ d ∈ (p+2).divisors with d*K < p+2,
      (μ d : ℝ) * (Real.log (p+2:ℕ) - Real.log d)
  let U := ∑ p ∈ P, Real.log p * ∑ d ∈ (p+2).divisors,
    (μ d : ℝ) * W d * (Real.log (p+2:ℕ) - Real.log d)
  let V := ∑ k ∈ Ioc 1 K, Real.log k *
    ∑ d ∈ Ioc 0 (2*X+2) with X+2 < d*k ∧ d*k ≤ 2*X+2 ∧ (d*k-2).Prime,
      (μ d : ℝ) * Real.log (d*k-2:ℕ)
  let F := ∑ p ∈ P, Real.log p * Λ (p+2)
  let Q := ∑ p ∈ P, Real.log p *
    ∑ d ∈ (p+2).divisors with 1 < d ∧ d < p+2,
      (μ d : ℝ) * (W 1 - W d) * (Real.log (p+2:ℕ) - Real.log d)
  have he : U+Q = W 1*F := by
    unfold U Q F
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_add,OMA.R_TwinPrimes_twin_primes_R3_H2_R1.split_shift (p+2) (by omega)]
    ring
  exact gain (W:=W 1) (M:=M) (R:=R) (S:=S) (T:=T) (U:=U) (V:=V) (F:=F) (Q:=Q)
    hδ (Nat.cast_nonneg X) (Real.log_natCast_nonneg N) ht.1 ht.2 hm.1 hm.2.1 hm.2.2 hv
    (complete_split X K) he

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R1
