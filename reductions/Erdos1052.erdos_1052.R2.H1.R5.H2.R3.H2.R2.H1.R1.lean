import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2

/-! Reduce the uniform bound to a prime cutoff and bounds at each fixed prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2_H1_R1

open Finset

/-- Uniform cutoff for common primes detected in a single linear shift. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    ∀ p, Nat.Prime p → p ∣ C → ∀ q ∈ n.primeFactors,
      ¬ Even (n.factorization q) → p ∣ 1 + q → p ≤ B

/-- For each fixed prime, the common prime powers are bounded across all inputs. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
    ∀ e : ℕ, p ^ e ∣ C → p ^ e ∣ ∏ q ∈ S, (1 + q) → p ^ e ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2.H1 := by
  classical
  rintro ⟨B, hB⟩ hlocal
  let M (p : ℕ) := if h : p.Prime then (hlocal p h).choose + 1 else 1
  refine ⟨∏ p ∈ range (B + 1), M p, ?_⟩
  intro n hn hs
  let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p ^ n.factorization p
  let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
  let L := ∏ q ∈ S, (1 + q)
  let d := Nat.gcd C L
  change d ≤ _
  have hpos : 0 < L := Finset.prod_pos fun q _ => by omega
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_right C hpos).ne'
  have fac := Nat.prod_primeFactors_pow_factorization hd
  calc
    d = _ := fac
    _ ≤ ∏ p ∈ d.primeFactors, M p := by
      apply Finset.prod_le_prod'
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have dvd : p ^ d.factorization p ∣ d := by
        exact (Finset.dvd_prod_of_mem (fun i => i ^ d.factorization i) hp).trans fac.symm.dvd
      have bound := (hlocal p pp).choose_spec n hn hs (d.factorization p)
        (dvd.trans (Nat.gcd_dvd_left C L)) (dvd.trans (Nat.gcd_dvd_right C L))
      simpa [M, pp] using bound.trans (Nat.le_succ _)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro p hp
        obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨q, hq, hdq⟩ := (pp.prime.dvd_finsetProd_iff _).mp
          (show p ∣ ∏ q ∈ S, (1 + q) from pd.trans (Nat.gcd_dvd_right C L))
        obtain ⟨hq', ho⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (hB n hn hs p pp (pd.trans (Nat.gcd_dvd_left C L)) q hq' ho hdq))
      · exact fun _ _ => Nat.zero_le _
      · intro p _ _
        by_cases h : p.Prime <;> simp [M, h]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2_H1_R1
