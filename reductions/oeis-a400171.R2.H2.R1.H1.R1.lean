import OMAReductions.R_oeis_a400171_R2_H2_R1
import Mathlib.Tactic

namespace OMA.R_oeis_a400171_R2_H2_R1_H1_R1
open OMA.S_oeis_a400171 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a400171.R1.lean
-- Adapted from @nickLayman's merged reduction linked above. The checker
-- allows only the direct parent and Mathlib imports in a reduction file.
private theorem extend_sum {n : ℕ} {s : Finset ℕ} (hs : n.primeFactors ⊆ s) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p * f p = ∑ p ∈ s, n.factorization p * f p := by
  apply Finset.sum_subset hs
  intro p _ h
  have hz : n.factorization p = 0 := by
    by_contra! v
    exact h (Finsupp.mem_support_iff.mpr v)
  simp [hz]

private theorem log_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a*b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [extend_sum (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by simp [add_mul])

private theorem distribute_term (a b p : ℕ) :
    a.factorization p * (a*b/p) = b * (a.factorization p * (a/p)) := by
  by_cases h : p ∣ a
  · rw [Nat.mul_comm a b, Nat.mul_div_assoc b h]
    ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

private theorem derivative_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithmeticDerivative (a*b) = b * arithmeticDerivative a + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [extend_sum (n:=a) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.add_apply, add_mul, distribute_term a b p]
  have h : b.factorization p * (a*b/p) = a * (b.factorization p * (b/p)) := by
    simpa only [Nat.mul_comm b a] using distribute_term b a p
  rw [h]

private theorem derivative_prime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  simp [arithmeticDerivative, hp, Nat.div_self hp.pos]

private theorem derivative_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithmeticDerivative (p^e) = e*p^(e-1) := by
  induction e with
  | zero => simp [arithmeticDerivative]
  | succ n ih =>
    rw [pow_succ, derivative_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, derivative_prime hp, ih]
    cases n with
    | zero => simp
    | succ a => simp [pow_succ, Nat.add_mul]; ring

private theorem log_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primorialLog (p^e) = e * primorial (p-1) := by
  induction e with
  | zero => simp [primorialLog]
  | succ n ih =>
    rw [pow_succ, log_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih, Nat.succ_mul]
    simp [primorialLog, hp]

private theorem logRem {r : ℕ} (hr : r ≠ 0) (h3 : ¬ 3 ∣ r)
    (cap : ¬ 2^2 ∣ r) :
    primorialLog r % 3 = if 2 ∣ r then 1 else 0 := by
  let f (p : ℕ) := r.factorization p * primorial (p-1)
  have high (p : ℕ) (hm : p ∈ r.primeFactors) (h2 : p ≠ 2) :
      3 ∣ f p := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hne : p ≠ 3 := fun e => h3 (e ▸ Nat.dvd_of_mem_primeFactors hm)
    have hge : 3 ≤ p-1 := by have := hp.two_le; omega
    have hP : 3 ∣ primorial 3 := by decide +kernel
    exact dvd_mul_of_dvd_right (hP.trans (primorial_dvd_primorial hge)) _
  change (∑ p ∈ r.primeFactors, f p) % 3 = _
  by_cases h2 : 2 ∣ r
  · have hm : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h2, hr⟩
    have hpos := (by decide : Nat.Prime 2).factorization_pos_of_dvd hr h2
    have hlt : r.factorization 2 < 2 := lt_of_not_ge
      (mt ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hr).mpr cap)
    have he : r.factorization 2 = 1 := by omega
    have term : f 2 = 1 := by
      have hP : primorial (2 - 1) = 1 := by decide +kernel
      simp [f, he, hP]
    have hz : 3 ∣ ∑ p ∈ r.primeFactors.erase 2, f p :=
      Finset.dvd_sum fun p hi =>
        high p (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
    have hs := Finset.sum_erase_add _ f hm
    rw [if_pos h2, ← hs, term]
    have hz' := Nat.mod_eq_zero_of_dvd hz
    omega
  · have hz : 3 ∣ ∑ p ∈ r.primeFactors, f p :=
      Finset.dvd_sum fun p hi => high p hi (fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hi))
    simpa only [if_neg h2] using Nat.mod_eq_zero_of_dvd hz

private theorem excludeThree {k : ℕ} (hk : 1 < k) (cap2 : ¬ 2^2 ∣ k)
    (cap3 : ¬ 3^3 ∣ k) (hd : primorialLog k ∣ arithmeticDerivative k)
    (hcase : 3^2 ∣ k ∨ (2 ∣ k ∧ 3 ∣ k)) :
    arithmeticDerivative k / primorialLog k ≠ 1 := by
  have hk0 : k ≠ 0 := by omega
  have hp : Nat.Prime 3 := by decide
  let e := k.factorization 3
  let r := k / 3^e
  have he2 : e < 3 := lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hk0).mpr cap3)
  have h3k : 3 ∣ k := hcase.elim (fun h =>
    (show 3 ∣ 3^2 by decide).trans h) And.right
  have he0 : 0 < e := hp.factorization_pos_of_dvd hk0 h3k
  have hr0 : r ≠ 0 := (Nat.ordCompl_pos 3 hk0).ne'
  have hr3 : ¬ 3 ∣ r := Nat.not_dvd_ordCompl hp hk0
  have hrk : r ∣ k := Nat.ordCompl_dvd k 3
  have heq : r*3^e = k := Nat.div_mul_cancel (Nat.ordProj_dvd k 3)
  have hr2 : ¬ 2^2 ∣ r := fun h => cap2 (h.trans hrk)
  have hm := logRem hr0 hr3 hr2
  have d := derivative_mul hr0 (pow_ne_zero e (by decide : 3 ≠ 0))
  rw [heq, derivative_prime_pow hp] at d
  have l := log_mul hr0 (pow_ne_zero e (by decide : 3 ≠ 0))
  rw [heq, log_prime_pow hp] at l
  have hw : primorial (3-1) = 2 := by decide +kernel
  rw [hw] at l
  intro one
  have eq : arithmeticDerivative k = primorialLog k := by
    have h := Nat.mul_div_cancel' hd
    rwa [one, mul_one, eq_comm] at h
  by_cases he : e = 1
  · have h2k : 2 ∣ k := by
      rcases hcase with h | h
      · have hz : 2 ≤ e := (hp.pow_dvd_iff_le_factorization hk0).mp h
        omega
      · exact h.1
    have h2r : 2 ∣ r := by
      rw [← heq, he, pow_one] at h2k
      exact ((by decide : Nat.Prime 2).dvd_mul.mp h2k).resolve_right (by decide)
    rw [if_pos h2r] at hm
    rw [he] at l d
    have hL : primorialLog k % 3 = 0 := by omega
    have hd3 : arithmeticDerivative k % 3 ≠ 0 := by
      have h : r % 3 ≠ 0 := fun h => hr3 (Nat.dvd_iff_mod_eq_zero.mpr h)
      norm_num at d
      omega
    apply hd3
    rw [eq]
    exact hL
  · have he' : e = 2 := by omega
    rw [he'] at l d
    have hD : arithmeticDerivative k % 3 = 0 := by
      norm_num at d
      omega
    have hL : primorialLog k % 3 ≠ 0 := by
      split at hm <;> omega
    apply hL
    rw [← eq]
    exact hD

/-- The odd inputs containing exactly one factor of three. -/
def H1 : Prop := ∀ k : ℕ, 1 < k →
  (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
  primorialLog k ∣ arithmeticDerivative k → ¬ IsPrimePow k → ¬ Squarefree k →
  3 ∣ k → ¬ 3^2 ∣ k → ¬ 2 ∣ k →
  arithmeticDerivative k / primorialLog k ≠ 1

/-- The independent case where three is absent. -/
def H2 : Prop := ∀ k : ℕ, 1 < k →
  (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
  primorialLog k ∣ arithmeticDerivative k → ¬ IsPrimePow k → ¬ Squarefree k →
  ¬ 3 ∣ k → arithmeticDerivative k / primorialLog k ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H2_R1.H1 := by
  intro yes no k hk cap hd outside nsf
  have hnp : ¬ IsPrimePow k := fun h => outside (Or.inl h)
  have hne : arithmeticDerivative k / primorialLog k ≠ 1 := by
    by_cases h3 : 3 ∣ k
    · by_cases h' : 3^2 ∣ k ∨ 2 ∣ k
      · exact excludeThree hk (cap 2 (by decide)) (cap 3 (by decide)) hd
          (h'.imp id (fun h => ⟨h,h3⟩))
      · exact yes k hk cap hd hnp nsf h3 (fun h => h' (Or.inl h))
          (fun h => h' (Or.inr h))
    · exact no k hk cap hd hnp nsf h3
  exact ⟨fun h => False.elim (hne h), fun h => False.elim (nsf h)⟩

end OMA.R_oeis_a400171_R2_H2_R1_H1_R1
