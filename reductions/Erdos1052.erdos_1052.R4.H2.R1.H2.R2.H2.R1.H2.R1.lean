import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H2_R1

/-- A primitive divisor of the power of order twice p survives in the odd
multiple exponent. -/
def H1 : Prop :=
  ∀ q p e : ℕ, q.Prime → q ≠ 2 → p.Prime → p ≠ 2 → Odd e → p ∣ e →
    ∃ r : ℕ, r.Prime ∧ 2 * p ∣ r - 1 ∧ r ∣ 1 + q ^ e

/-- Total multiplicity available in the progression of auxiliary primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    (∑ r ∈ n.primeFactors.filter (fun r => 2 * p ∣ r - 1), n.factorization r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  rintro h ⟨B, hB⟩
  refine ⟨B, fun n hn p hp hp2 hrep => ?_⟩
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let F := S.filter (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac = p)
  let T := F.filter (fun q => p ∣ 1 + q ∧ p ∣ n.factorization q)
  let R := n.primeFactors.filter (fun r => 2 * p ∣ r - 1)
  change T.card ≤ B
  have facts (q : ℕ) (hq : q ∈ T) := Finset.mem_filter.mp
    (show q ∈ S from (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have aux (q : ℕ) (hq : q ∈ T) : ∃ r ∈ R, r ∣ 1 + q ^ n.factorization q := by
    obtain ⟨hm, hodd, _, he⟩ := facts q hq
    obtain ⟨r, hr, hc, hd⟩ := h q p _ (Nat.prime_of_mem_primeFactors hm) hodd hp hp2 he
      (Finset.mem_filter.mp hq).2.2
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (show 0 < 2 - 1 by decide) hc
      have := hp.two_le
      omega
    have hprod := dvd_trans hd (Finset.dvd_prod_of_mem (fun a => 1 + a ^ n.factorization a) hm)
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hprod
    have hrn := (hr.dvd_mul.mp hprod).resolve_left (fun hd2 => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2))
    exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩, hc⟩, hd⟩
  have witnesses (q : ℕ) : ∃ r, q ∈ T → r ∈ R ∧ r ∣ 1 + q ^ n.factorization q := by
    by_cases hq : q ∈ T
    · obtain ⟨r, hr⟩ := aux q hq
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hh => (hq hh).elim⟩
  choose g hg using witnesses
  calc
    T.card = ∑ r ∈ R, (T.filter (fun q => g q = r)).card := by
      exact (Finset.card_eq_sum_card_fiberwise (fun q hq => (hg q hq).1))
    _ ≤ ∑ r ∈ R, n.factorization r := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hr
      have hr2 : r ≠ 2 := by
        rintro rfl
        have := Nat.le_of_dvd (show 0 < 2 - 1 by decide) hc
        have := hp.two_le
        omega
      apply OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.card_le_valuation hn
        (Nat.prime_of_mem_primeFactors hm) hr2
      · intro q hq
        exact (facts q (Finset.mem_filter.mp hq).1).1
      · intro q hq
        obtain ⟨ht, he⟩ := Finset.mem_filter.mp hq
        exact he ▸ (hg q ht).2
    _ ≤ B := hB n hn p hp hp2 hrep

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1_H2_R1
