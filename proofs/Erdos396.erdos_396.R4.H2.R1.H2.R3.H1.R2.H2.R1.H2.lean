import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

open Filter Topology

/- Charge floor(log₂ p) to each multiple of p up to N. The combined
charge at a single integer is at most floor(log₂ N), since the product
of its distinct prime divisors divides the integer. -/
private lemma charge (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (N/p)*p.log2) ≤ N*N.log2 := by
  let f (i p : ℕ) := if p ∣ i+1 then p.log2 else 0
  have col (p : ℕ) : ∑ i ∈ range N, f i p = (N/p)*p.log2 := by
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.card_multiples]
  have row (i : ℕ) (hi : i ∈ range N) : ∑ p ∈ P, f i p ≤ N.log2 := by
    let S := P.filter fun p => p ∣ i+1
    have sub : S ⊆ (i+1).primeFactors := by
      intro p hp
      obtain ⟨h,d⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hP p h,d,by omega⟩
    have dvd : (∏ p ∈ S, p) ∣ i+1 :=
      (prod_dvd_prod_of_subset S _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
    have il := mem_range.mp hi
    unfold f
    rw [← sum_filter]
    apply (Nat.le_log2 (by omega : N ≠ 0)).mpr
    rw [← prod_pow_eq_pow_sum]
    refine le_trans (b:=∏ p ∈ S, p) (prod_le_prod' ?_) ((Nat.le_of_dvd (by omega) dvd).trans il)
    exact fun p hp => Nat.log2_self_le (hP p (mem_filter.mp hp).1).ne_zero
  calc
    _ = ∑ p ∈ P, ∑ i ∈ range N, f i p := sum_congr rfl (fun p _ => (col p).symm)
    _ = ∑ i ∈ range N, ∑ p ∈ P, f i p := sum_comm
    _ ≤ ∑ _ ∈ range N, N.log2 := sum_le_sum row
    _ = _ := by simp

private lemma level (N p : ℕ) (hp : p.Prime) (le : p ≤ N) :
    N*N.log2 ≤ 4*((Nat.log p N-1)+2) * ((N/p)*p.log2) * p := by
  have pp := hp.two_le
  have d : 1 ≤ N/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have nv : N ≤ 2*(N/p)*p := by
    have eq := Nat.mod_add_div N p
    have lt := Nat.mod_lt N hp.pos
    have m := Nat.mul_le_mul_left p d
    rw [mul_one] at m
    rw [mul_assoc,mul_comm (N/p)]
    omega
  have lx : 1 ≤ p.log2 := (Nat.le_log2 hp.ne_zero).mpr hp.two_le
  have b : N.log2 ≤ 2*((Nat.log p N-1)+2)*p.log2 := by
    have first := Nat.lt_pow_succ_log_self hp.one_lt N
    have next : p^(Nat.log p N + 1) ≤ (2^(p.log2+1))^(Nat.log p N + 1) :=
      Nat.pow_le_pow_left Nat.lt_log2_self.le _
    rw [← pow_mul] at next
    have lt := (Nat.log2_lt (by omega : N ≠ 0)).mpr (first.trans_le next)
    apply le_trans lt.le
    calc
      _ ≤ (2*p.log2)*((Nat.log p N-1)+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  exact le_trans (Nat.mul_le_mul nv b) (by exact le_of_eq (by ring))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H2_R1.H2 := by
  intro C
  have decay : Tendsto (fun i : ℕ => 4*(C:ℝ)*(i+2:ℝ)*(3/4:ℝ)^i) atTop (𝓝 0) := by
    have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
    have q := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ)≤3/4) (by norm_num)
    simpa only [pow_one,mul_assoc,add_mul,mul_zero,add_zero] using
      (q.add (p.const_mul 2)).const_mul (4*(C:ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨M+1,2,by omega,?_⟩
  intro N hn P hP
  have nz : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have lg : 1 ≤ N.log2 := (Nat.le_log2 (by omega : N≠0)).mpr hn
  have pos : 0 < (N:ℝ)*N.log2 := by positivity
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one,mul_sum,mul_sum]
  have bill := charge N P (fun p hp => (hP p hp).1)
  apply le_trans _ (show ∑ p ∈ P, (↑(N/p):ℝ)*p.log2 ≤ (N:ℝ)*N.log2 from by exact_mod_cast bill)
  refine sum_le_sum (fun p h => ?_)
  obtain ⟨hp,pow⟩ := hP p h
  have small := Nat.le_log_of_pow_le hp.one_lt pow
  let i := Nat.log p N-1
  have pn : p ≤ N := (Nat.le_self_pow (by omega : M+1 ≠ 0) p).trans pow
  have bp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hq : 4*(C:ℝ)*(i+2:ℝ)*(3/4:ℝ)^i ≤ 1 := (hM i (by dsimp [i]; omega)).le
  have bd : (N:ℝ)*N.log2 ≤ 4*(i+2:ℝ)*((↑(N/p):ℝ)*p.log2)*p := by
    exact_mod_cast level N p hp pn
  calc
    _ ≤ (4*(i+2:ℝ)*((↑(N/p):ℝ)*p.log2)*p) * (C*((3/4:ℝ)^i/p)) :=
      mul_le_mul_of_nonneg_right bd (by positivity)
    _ = (4*(C:ℝ)*(i+2:ℝ)*(3/4:ℝ)^i)*((↑(N/p):ℝ)*p.log2) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hq
