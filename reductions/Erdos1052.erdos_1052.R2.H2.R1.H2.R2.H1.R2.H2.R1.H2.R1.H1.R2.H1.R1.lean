import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2

/-! Bound the cover by packing successors with disjoint odd prime supports. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ T ⊆ S, (∀ r ∈ T, ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ∣ r + 1) →
        (∀ r ∈ T, ∀ t ∈ T, r ≠ t → ∀ d : ℕ, d.Prime → d ≠ 2 →
          d ∣ r + 1 → ¬ d ∣ t + 1) → T.card ≤ K

def H2 : Prop :=
  ∀ q e a : ℕ, q.Prime → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p →
    ∀ r ∈ S, ∀ t ∈ S, r ≠ t → ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ q →
      d ∣ r + 1 → ¬ d ∣ t + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro packing unique q e hq h5 he hqe hmod hsq
  obtain ⟨K, bound⟩ := packing q e hq h5 he hqe hmod hsq
  refine ⟨K + 1, ?_⟩
  intro a S
  dsimp only
  intro ha ho h3 h3a hres hc hsub hprime hbal
  let T := S.filter (fun r => ¬ q ∣ r + 1 ∧ 1 < (r + 1).primeFactors.card)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have pick : ∀ r ∈ T, ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ∣ r + 1 := by
    intro r hr
    have h := (Finset.mem_filter.mp hr).2.2
    have hn : ¬ (r + 1).primeFactors ⊆ {2} := by
      intro hs
      have := Finset.card_le_card hs
      simp at this
      omega
    obtain ⟨d, hd, hne⟩ := Finset.not_subset.mp hn
    exact ⟨d, (Nat.mem_primeFactors.mp hd).1, by simpa using hne,
      (Nat.mem_primeFactors.mp hd).2.1⟩
  have hdiv : (∏ r ∈ S, (1 + r)) ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hcard := bound a S ha ho h3 h3a hres hc hsub hprime hbal T sub pick
  have size : T.card ≤ K := by
    apply hcard
    intro r hr t ht hrt d hd hd2 hdr
    have hdq : d ≠ q := fun h => (Finset.mem_filter.mp hr).2.1 (h ▸ hdr)
    exact unique q e a hq S (fun p hp => (hprime p hp).1) hdiv r (sub hr) t
      (sub ht) hrt d hd hd2 hdq hdr
  let f := fun r => if h : r ∈ T then (pick r h).choose else 2
  refine ⟨insert q (T.image f), (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans size) 1), ?_⟩
  intro r hr hn
  by_cases hqr : q ∣ r + 1
  · exact ⟨q, Finset.mem_insert_self _ _, hq, by omega, hqr⟩
  · have ht : r ∈ T := Finset.mem_filter.mpr ⟨hr, hqr, hn⟩
    refine ⟨f r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ht), ?_⟩
    simpa [f, ht] using (pick r ht).choose_spec

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1
