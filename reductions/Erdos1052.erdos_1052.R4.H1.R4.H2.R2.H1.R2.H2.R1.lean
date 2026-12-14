import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

/-! Order the shifted primes by divisibility. Removing all maximal elements costs
at most the antichain bound and lowers the maximum chain length by one. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2_H2_R1

open Finset

/-- Uniform length of a chain of shifted divisors. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → T.card ≤ L

/-- Uniform size of a primitive set of shifted divisors. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) → T.card ≤ L

lemma layered_bound (s : Finset ℕ) (d w : ℕ)
    (chain : ∀ t ⊆ s, (∀ p ∈ t, ∀ q ∈ t, p ≠ q →
      p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → t.card ≤ d)
    (width : ∀ t ⊆ s, (∀ p ∈ t, ∀ q ∈ t, p ≠ q →
      ¬ (p + 1 ∣ q + 1)) → t.card ≤ w) : s.card ≤ d * w := by
  classical
  induction d generalizing s with
  | zero =>
    by_contra! h
    obtain ⟨p, hp⟩ := card_pos.mp (by simpa using h)
    have := chain {p} (singleton_subset_iff.mpr hp) (by simp)
    simp at this
  | succ d ih =>
    let a := s.filter fun p => ∀ q ∈ s, p + 1 ∣ q + 1 → p = q
    have ha : a.card ≤ w := width a (filter_subset _ _) (by
      intro p hp q hq hne hd
      exact hne ((mem_filter.mp hp).2 q (mem_filter.mp hq).1 hd))
    let r := s \ a
    have hrs : r ⊆ s := sdiff_subset
    have hr : r.card ≤ d * w := by
      apply ih r _ (fun t ht => width t (ht.trans hrs))
      intro t ht hc
      by_cases hem : t.Nonempty
      · let m := t.max' hem
        have hm : m ∈ t := max'_mem _ _
        have hms := mem_sdiff.mp (ht hm)
        have hn : ¬ ∀ q ∈ s, m + 1 ∣ q + 1 → m = q :=
          fun h => hms.2 (mem_filter.mpr ⟨hms.1, h⟩)
        push Not at hn
        obtain ⟨q, hq, hd, hne⟩ := hn
        have hmq := Nat.le_of_dvd (Nat.succ_pos q) hd
        have hqt : q ∉ t := fun h => by
          have : q ≤ m := le_max' _ _ h
          omega
        have hall (p : ℕ) (hp : p ∈ t) : p + 1 ∣ q + 1 := by
          by_cases he : p = m
          · exact he ▸ hd
          rcases hc p hp m hm he with h | h
          · exact h.trans hd
          · have := Nat.le_of_dvd (Nat.succ_pos p) h
            have : p ≤ m := le_max' _ _ hp
            omega
        have hb := chain (insert q t) (insert_subset hq (ht.trans hrs)) (by
          intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hxt
          · rcases mem_insert.mp hy with rfl | hy
            · exact False.elim (hxy rfl)
            · exact Or.inr (hall _ hy)
          · rcases mem_insert.mp hy with rfl | hy
            · exact Or.inl (hall _ hxt)
            · exact hc _ hxt _ hy hxy)
        rw [card_insert_of_notMem hqt] at hb
        omega
      · simp [not_nonempty_iff_eq_empty.mp hem]
    exact card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hr ha).trans_eq (Nat.succ_mul _ _).symm)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2.H2 := by
  rintro ⟨d, hd⟩ ⟨w, hw⟩
  refine ⟨d * w, ?_⟩
  intro n S hn hp hs hm T hT hdiv hcop
  apply layered_bound
  all_goals
    intro t ht
    have hsub := prod_dvd_prod_of_subset t T (fun p => p + 1) ht
    first
    | exact hd n hn hp hs hm t (ht.trans hT) (hsub.trans hdiv) (hcop.of_dvd_left hsub)
    | exact hw n hn hp hs hm t (ht.trans hT) (hsub.trans hdiv) (hcop.of_dvd_left hsub)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2_H2_R1
