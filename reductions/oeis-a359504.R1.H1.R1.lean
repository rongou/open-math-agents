import OMAReductions.R_oeis_a359504_R1

-- Reduction oeis-a359504.R1.H1.R1 of step oeis-a359504.R1.H1
-- Credit: @EN1AK

/-!
# Split off the case where the least missing prime divides the first product

If `q` is the least missing prime and `q` does not divide `firstP + 1`, every
new prime factor is strictly larger than `q`.  Two distinct new prime factors
therefore give the stronger lower bound `(q + 1) * (q + 2)`.  The two
hypotheses retain this extra information in the non-divisibility case.
-/

namespace OMA.R_oeis_a359504_R1_H1_R1

open OMA.S_oeis_a359504

/-- The case in which the least missing prime divides the first product plus one. -/
def H1 : Prop :=
  ∀ j q : ℕ, q.Prime → q ∉ terms j → (∀ p < q, p.Prime → p ∈ terms j) →
    ¬ Squarefree (q - 1) → ¬ (Squarefree (2 * q - 1) ∧ ¬ (2 * q - 1).Prime) →
    q * (q + 1) ≤ firstP (terms j) + 1 →
    (∀ r ∈ terms j, r.Prime → ¬ r ∣ firstP (terms j) + 1) →
    q ∣ firstP (terms j) + 1 →
    ((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1

/-- The case in which the least missing prime does not divide the first product plus one.
Two distinct new prime factors yield the displayed stronger lower bound. -/
def H2 : Prop :=
  ∀ j q : ℕ, q.Prime → q ∉ terms j → (∀ p < q, p.Prime → p ∈ terms j) →
    ¬ Squarefree (q - 1) → ¬ (Squarefree (2 * q - 1) ∧ ¬ (2 * q - 1).Prime) →
    (q + 1) * (q + 2) ≤ firstP (terms j) + 1 →
    (∀ r ∈ terms j, r.Prime → ¬ r ∣ firstP (terms j) + 1) →
    ¬ q ∣ firstP (terms j) + 1 →
    ((firstP (terms j) + 1).primeFactors.filter (fun p => p ∉ terms j)).card ≤ 1

private theorem strong_pair_bound (l : List ℕ) (m q : ℕ) (hm : 0 < m)
    (hq : ∀ p < q, p.Prime → p ∈ l)
    (hcard : 1 < (m.primeFactors.filter (fun p => p ∉ l)).card)
    (hqd : ¬ q ∣ m) : (q + 1) * (q + 2) ≤ m := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hu, hul⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hvl⟩ := Finset.mem_filter.mp hv
  obtain ⟨hup, hud, _⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp, hvd, _⟩ := Nat.mem_primeFactors.mp hv
  have hqu : q + 1 ≤ u := by
    have hle : q ≤ u := le_of_not_gt fun h => hul (hq u h hup)
    have hne : q ≠ u := by
      intro heq
      subst u
      exact hqd hud
    omega
  have hqv : q + 1 ≤ v := by
    have hle : q ≤ v := le_of_not_gt fun h => hvl (hq v h hvp)
    have hne : q ≠ v := by
      intro heq
      subst v
      exact hqd hvd
    omega
  have hcop : Nat.Coprime u v :=
    hup.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hup hvp).mp hd))
  have hdiv : u * v ∣ m := hcop.mul_dvd_of_dvd_of_dvd hud hvd
  have hprod : (q + 1) * (q + 2) ≤ u * v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.mul_le_mul hqu (by omega)
    · rw [Nat.mul_comm u v]
      exact Nat.mul_le_mul hqv (by omega)
  exact hprod.trans (Nat.le_of_dvd hm hdiv)

theorem main : H1 → H2 → OMA.R_oeis_a359504_R1.H1 := by
  intro hdiv hnodiv j q hqp hqm hq hsf hdouble hlarge hnold
  classical
  by_contra! hcard
  by_cases hqd : q ∣ firstP (terms j) + 1
  · exact (not_le_of_gt hcard)
      (hdiv j q hqp hqm hq hsf hdouble hlarge hnold hqd)
  · have hb : (q + 1) * (q + 2) ≤ firstP (terms j) + 1 :=
      strong_pair_bound (terms j) (firstP (terms j) + 1) q (Nat.succ_pos _)
        hq hcard hqd
    exact (not_le_of_gt hcard)
      (hnodiv j q hqp hqm hq hsf hdouble hb hnold hqd)

end OMA.R_oeis_a359504_R1_H1_R1
