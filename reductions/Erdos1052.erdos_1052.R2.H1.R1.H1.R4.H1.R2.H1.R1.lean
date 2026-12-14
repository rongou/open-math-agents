import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2

/-!
For a repeated prime dividing the binary seed, let d be the least exponent
such that q divides 2^d + 1. Write d as 2^t times its odd part. A uniform
bound on t leaves only finitely many odd-part bounds to combine, and then
q is at most 2^d + 1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2_H1_R1

open scoped BigOperators

/-- Bound the binary valuation of the first exponent at which two gives minus one. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q d : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    q ∣ 2 ^ d + 1 → (∀ e : ℕ, q ∣ 2 ^ e + 1 → d ≤ e) →
    d.factorization 2 ≤ B

/-- Bound the odd part of that exponent for each fixed binary valuation. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n q d : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    q ∣ 2 ^ d + 1 → (∀ e : ℕ, q ∣ 2 ^ e + 1 → d ≤ e) →
    d.factorization 2 = t → d / 2 ^ t ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2.H1 := by
  classical
  rintro ⟨T, hT⟩ hOdd
  choose C hC using hOdd
  let U := (Finset.range (T + 1)).sup C
  refine ⟨2 ^ (2 ^ T * U) + 1, ?_⟩
  intro n q hn S R a k hS hR ha hq htwo hk hseed hsq hf hv
  have hex : ∃ e : ℕ, q ∣ 2 ^ e + 1 := ⟨a, hseed⟩
  let d := Nat.find hex
  have hd : q ∣ 2 ^ d + 1 := Nat.find_spec hex
  have hmin (e : ℕ) (he : q ∣ 2 ^ e + 1) : d ≤ e := Nat.find_min' hex he
  let t := d.factorization 2
  have ht : t ≤ T := hT n q d hn hS hR ha hq htwo hk hseed hsq hf hv hd hmin
  have hc : d / 2 ^ t ≤ C t := hC t n q d hn hS hR ha hq htwo hk hseed hsq hf hv hd hmin rfl
  have hu : C t ≤ U := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hdiv : 2 ^ t ∣ d := Nat.ordProj_dvd _ _
  have hle : d ≤ 2 ^ T * U := calc
    d = 2 ^ t * (d / 2 ^ t) := (Nat.mul_div_cancel' hdiv).symm
    _ ≤ 2 ^ T * U := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) (hc.trans hu)
  exact (Nat.le_of_dvd (Nat.succ_pos _) hd).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hle) 1)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2_H1_R1
