import OMAStatements.S_oeis_a294472
import Mathlib

namespace OMA.R_oeis_a294472_R1
open OMA.S_oeis_a294472

private theorem least_of_factor {n k : ℕ} (hk : 0 < k) (hk' : k < n)
    (hs : Squarefree (k * (n-k))) :
    ∃ z : ℕ, IsLeast (admissibleIndices n) z ∧ 1 ≤ z := by
  classical
  let m := n*k-k^2
  have eqm : m = k*(n-k) := by simp [m,Nat.mul_sub,pow_two,Nat.mul_comm]
  have high : m+1 ≤ Nat.nth Nat.Prime (m+1) :=
    Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have hmem : m+2 ∈ admissibleIndices n := by
    refine ⟨by omega,k,hk,hk',(show Squarefree m from eqm.symm ▸ hs),?_⟩
    intro p hp q hq hhigh
    have hp' : p ≤ m := Nat.le_of_mem_primeFactors hp
    change Nat.nth Nat.Prime (m+1) ≤ p at hhigh
    omega
  have h : (admissibleIndices n).Nonempty := ⟨_,hmem⟩
  exact ⟨_,h.isLeast_natFind,h.isLeast_natFind.1.1⟩

private theorem of_prime {n p : ℕ} (hp : p.Prime) (hlt : p < n)
    (hnd : ¬p ∣ n) (hs : Squarefree (n-p)) :
    Squarefree (p*(n-p)) := by
  exact (Nat.squarefree_mul ((Nat.coprime_sub_self_right hlt.le).2
    (hp.coprime_iff_not_dvd.2 hnd))).2 ⟨hp.squarefree,hs⟩

private def candidates (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun p => p.Prime ∧ Squarefree (n-p)

private theorem positive_density (h : ∀ n : ℕ, 10^10 ≤ n →
  11 / 100 - 2 * Real.log n / Real.sqrt n - Real.log n / Real.sqrt (Real.sqrt n) <
    (∑ p ∈ candidates n, Real.log p) / n) {n : ℕ} (hn : 10^10 ≤ n) :
    3 * (n:ℝ) / 100 < ∑ p ∈ candidates n, Real.log p := by
  let t := Real.sqrt (Real.sqrt n)
  have hn' : (10^10:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (100000:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have h₀ : (315:ℝ) ≤ t :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have ht : 0 < t := by linarith
  have h315 : Real.log 315 < 6 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    calc (315:ℝ) < (8/3:ℝ)^6 := by norm_num
         _ ≤ Real.exp 1 ^ 6 := by gcongr; linarith [Real.exp_one_gt_d9]
         _ = Real.exp 6 := Real.exp_one_pow 6
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t/315 by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at hlog
  have heq : Real.log t = Real.log n / 2 / 2 := by
    dsimp [t]; rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)]
  have h₁ : Real.log n / t ≤ 77/1000 := (div_le_iff₀ ht).2 (by linarith)
  have h₂ : 2 * Real.log n / Real.sqrt n ≤ 1/1000 := by
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (n:ℝ))).2
    have ht2 : t^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
    nlinarith [(div_le_iff₀ ht).1 h₁, mul_nonneg ht.le (sub_nonneg.mpr h₀)]
  have hprop := h n hn
  change 11/100 - 2 * Real.log n / Real.sqrt n - Real.log n / t < _ at hprop
  have hd : (3:ℝ)/100 < (∑ p ∈ candidates n, Real.log p) / n := by linarith
  have hp : (0:ℝ) < n := by linarith
  linarith [(lt_div_iff₀ hp).1 hd]

private theorem log_small {n : ℕ} (hn : 10^10 ≤ n) :
    Real.log n < 3 * (n:ℝ) / 100 := by
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000 ≤ n by omega)
  have hpos : (0:ℝ) < n := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/100 by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)
  rw [Real.log_div hpos.ne' (by norm_num)] at h₁
  linarith

private theorem prime_outside {n : ℕ} (hn : 1 < n)
    (h : Real.log n < ∑ p ∈ candidates n, Real.log p) :
    ∃ p ∈ candidates n, ¬p ∣ n := by
  classical
  by_contra! hall
  have hsub : candidates n ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1.mem_primeFactors (hall p hp) (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => Real.log_nonneg (show (1:ℝ) ≤ p by
      exact_mod_cast (Nat.pos_of_mem_primeFactors hp)))
  have hp0 : ∀ p ∈ n.primeFactors, (p:ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  have hrad : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hpos : (0:ℝ) < ∏ p ∈ n.primeFactors, (p:ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  rw [← Real.log_prod hp0] at hle
  apply (not_lt_of_ge (hle.trans (Real.log_le_log hpos (by rw [← Nat.cast_prod]; exact_mod_cast hrad)))) h

/-- The finite check can use one or a prime at most 67 for the first summand. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n < 10^10 →
  Squarefree (n-1) ∨ ∃ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ Squarefree (n-p)), p ≤ 67 ∧ ¬p ∣ n

/-- Dudek, section 2.3, with A = 1/4 and the stated lower bound on the Euler product. -/
def H2 : Prop := ∀ n : ℕ, 10^10 ≤ n →
  11 / 100 - 2 * Real.log n / Real.sqrt n - Real.log n / Real.sqrt (Real.sqrt n) <
    (∑ p ∈ ((Finset.range n).filter fun p => p.Prime ∧ Squarefree (n-p)), Real.log p) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294472.main := by
  intro hsmall hlarge n hn
  by_cases h : n < 10^10
  · rcases hsmall n hn h with hs | ⟨p,hp,_,hnd⟩
    · exact least_of_factor (k:=1) (by decide) hn (by simpa using hs)
    · obtain ⟨hlt,hprime,hs⟩ := Finset.mem_filter.mp hp
      exact least_of_factor hprime.pos (Finset.mem_range.mp hlt)
        (of_prime hprime (Finset.mem_range.mp hlt) hnd hs)
  · obtain ⟨p,hp,hnd⟩ := prime_outside hn ((log_small (by omega)).trans (positive_density hlarge (by omega)))
    obtain ⟨hlt,hprime,hs⟩ := Finset.mem_filter.mp hp
    exact least_of_factor hprime.pos (Finset.mem_range.mp hlt)
      (of_prime hprime (Finset.mem_range.mp hlt) hnd hs)

end OMA.R_oeis_a294472_R1
