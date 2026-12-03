import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1
/-!
# Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H3
With `n = 2 ^ a X`, `X = ∏_R q ^ e_q ∏_S p` (splitting the odd prime factors by exponent), the
identity reads `(1 + 2 ^ a) Y = 2 ^ (a + 1) X`. As `a ≥ 1`, `1 + 2 ^ a` is odd, hence coprime to
`2 ^ (a + 1)`, so it divides `X = n / 2 ^ a`. For `q ∈ R`, `q ^ e_q` divides the right side, hence
`(1 + q ^ e_q) * Z` with `Z` the claimed cofactor; being coprime to `1 + q ^ e_q`, it divides `Z`.
-/
-- Step Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H3.R1
-- Credit: @SulkBash
namespace Erdos1052OddSplit
open Finset
/-- The odd prime factors split into exponent-one primes `S` and repeated primes `R`. -/
lemma split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto
lemma disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2
lemma prod_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [split n, prod_union (disj n), mul_comm]
lemma prod_S_pow (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])
lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega
/-- `n = 2 ^ a * ((∏_R q ^ e_q) * ∏_S p)` (via `prod_primeFactors_pow_self` of reduction R1). -/
lemma n_eq {n : ℕ} (hn0 : n ≠ 0) (h2 : 2 ∈ n.primeFactors) :
    n = 2 ^ padicValNat 2 n *
      ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, prod_split, prod_S_pow, Nat.factorization_def n Nat.prime_two] at h
  exact h.symm
end Erdos1052OddSplit
open Finset Erdos1052OddSplit in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H3 := by
  intro n hn ha
  dsimp only
  intro h
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_mem hn0 ha
  constructor
  · have hX : n / 2 ^ padicValNat 2 n =
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
            q ^ n.factorization q) *
          ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
      nth_rw 1 [n_eq hn0 h2]
      exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hX, add_comm]
    have hodd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
      have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      generalize 2 ^ padicValNat 2 n = w at h2d ⊢
      omega
    have hcop : Nat.Coprime (1 + 2 ^ padicValNat 2 n) (2 ^ (padicValNat 2 n + 1)) :=
      Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd))
    apply hcop.dvd_of_dvd_mul_left
    rw [← mul_assoc, ← h, mul_assoc]
    exact dvd_mul_right _ _
  · intro q hq
    have hqe : q ^ n.factorization q ∣
        (1 + 2 ^ padicValNat 2 n) *
          (∏ r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
            (1 + r ^ n.factorization r)) *
          ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) := by
      rw [h]
      exact (Dvd.dvd.mul_left (dvd_prod_of_mem (fun q => q ^ n.factorization q) hq) _).mul_right _
    rw [← mul_prod_erase _ (fun r => 1 + r ^ n.factorization r) hq] at hqe
    have hre : (1 + 2 ^ padicValNat 2 n) *
        ((1 + q ^ n.factorization q) *
          ∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
            (1 + r ^ n.factorization r)) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) =
        (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
          (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
            (1 + r ^ n.factorization r)) *
          ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) := by
      ring
    rw [hre] at hqe
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
      Nat.coprime_comm.mp (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
    exact hcop.dvd_of_dvd_mul_left hqe