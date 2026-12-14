import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Split off the five proper divisors of 45 in an excess certificate. -/

-- Source: reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.lean

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

private def small : Finset ℕ := {1, 3, 5, 9, 15}

set_option maxHeartbeats 800000 in
private lemma fill {r : ℕ} (hr : r ≤ 33)
    (hg : r ∉ ({2, 7, 11, 22, 26, 31} : Finset ℕ)) :
    ∃ A ⊆ small, (∑ i ∈ A, i) = r := by
  interval_cases r
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{3, 1}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{5, 1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{5, 3}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{9, 1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{9, 3}, by decide, by decide⟩
  · exact ⟨{9, 3, 1}, by decide, by decide⟩
  · exact ⟨{9, 5}, by decide, by decide⟩
  · exact ⟨{15}, by decide, by decide⟩
  · exact ⟨{15, 1}, by decide, by decide⟩
  · exact ⟨{9, 5, 3}, by decide, by decide⟩
  · exact ⟨{15, 3}, by decide, by decide⟩
  · exact ⟨{15, 3, 1}, by decide, by decide⟩
  · exact ⟨{15, 5}, by decide, by decide⟩
  · exact ⟨{15, 5, 1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{15, 5, 3}, by decide, by decide⟩
  · exact ⟨{15, 9}, by decide, by decide⟩
  · exact ⟨{15, 9, 1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{15, 9, 3}, by decide, by decide⟩
  · exact ⟨{15, 9, 3, 1}, by decide, by decide⟩
  · exact ⟨{15, 9, 5}, by decide, by decide⟩
  · exact ⟨{15, 9, 5, 1}, by decide, by decide⟩
  · exact (hg (by decide)).elim
  · exact ⟨{15, 9, 5, 3}, by decide, by decide⟩
  · exact ⟨{15, 9, 5, 3, 1}, by decide, by decide⟩

private lemma finish {n : ℕ} (hn : 0 < n) (h45 : 45 ∣ n)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors \ small)
    (r : ℕ) (hr : r ≤ 33) (hg : r ∉ ({2, 7, 11, 22, 26, 31} : Finset ℕ))
    (he : (∑ t ∈ T, t) + r + n = ∑ i ∈ n.properDivisors, i) :
    n.Pseudoperfect := by
  obtain ⟨A, hA, hsum⟩ := fill hr hg
  have hsmall : small ⊆ n.properDivisors := by
    intro d hd
    have hn45 := Nat.le_of_dvd hn h45
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans ?_ h45, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdis : Disjoint T A := by
    exact Finset.disjoint_left.mpr fun _ ht ha => (Finset.mem_sdiff.mp (hT ht)).2 (hA ha)
  have hsub : T ∪ A ⊆ n.properDivisors := Finset.union_subset
    (fun _ ht => (Finset.mem_sdiff.mp (hT ht)).1) (fun _ ha => hsmall (hA ha))
  have hs : (∑ x ∈ n.properDivisors \ (T ∪ A), x) + (∑ x ∈ T ∪ A, x) =
      ∑ x ∈ n.properDivisors, x := Finset.sum_sdiff hsub
  rw [Finset.sum_union hdis, hsum] at hs
  exact ⟨hn, n.properDivisors \ (T ∪ A), Finset.sdiff_subset, by omega⟩

/-- The six gaps among small excesses require a divisor outside the fixed set. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 2 →
    let e := (∑ i ∈ n.properDivisors, i) - n
    e ∈ ({2, 7, 11, 22, 26, 31} : Finset ℕ) →
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ n ∧ p ≤ e ∧
      e - p ∉ ({2, 7, 11, 22, 26, 31} : Finset ℕ)

/-- For larger excess, hit one of the attainable residual sums. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 2 →
    let e := (∑ i ∈ n.properDivisors, i) - n
    33 < e → ∃ T ⊆ n.properDivisors \ ({1, 3, 5, 9, 15} : Finset ℕ),
      (∑ t ∈ T, t) ≤ e ∧ e - (∑ t ∈ T, t) ≤ 33 ∧
      e - (∑ t ∈ T, t) ∉ ({2, 7, 11, 22, 26, 31} : Finset ℕ)

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 n hn ho ha hp h3 hc h5 hn7 he2
  have hpos : 0 < n := ho.pos
  have h9 : 3 ^ 2 ∣ n :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  have h45 : 45 ∣ n := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (3 ^ 2) 5) h9 h5
    simpa using h
  let e := (∑ i ∈ n.properDivisors, i) - n
  change n < (∑ i ∈ n.properDivisors, i) at ha
  have he : e + n = ∑ i ∈ n.properDivisors, i := Nat.sub_add_cancel ha.le
  by_cases hl : 33 < e
  · obtain ⟨T, hT, ht, hr, hg⟩ := h2 n hn ho ha hp h3 hc h5 hn7 he2 hl
    exact finish hpos h45 T hT (e - ∑ t ∈ T, t) hr hg (by omega)
  by_cases hg : e ∈ ({2, 7, 11, 22, 26, 31} : Finset ℕ)
  · obtain ⟨p, hprime, hlow, hd, hle, hgap⟩ := h1 n hn ho ha hp h3 hc h5 hn7 he2 hg
    have hsub : ({p} : Finset ℕ) ⊆ n.properDivisors \ small := by
      have hn45 := Nat.le_of_dvd hpos h45
      apply Finset.singleton_subset_iff.mpr
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨hd, by omega⟩, ?_⟩
      have hne : p ≠ 15 := by
        intro h
        rw [h] at hprime
        exact (by decide : ¬ Nat.Prime 15) hprime
      simp only [small, Finset.mem_insert, Finset.mem_singleton]
      omega
    exact finish hpos h45 {p} hsub (e - p) (by omega) hgap (by rw [Finset.sum_singleton]; omega)
  exact finish hpos h45 ∅ (Finset.empty_subset _) e (by omega) hg (by simpa using he)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
