import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H2_R1

/-- Uniform congestion at a cut in the ordered set of primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ t : ℕ, (P.filter fun r => t ≤ r ∧ ∃ q ∈ P,
      ordCompl[2] (q+1) = 1 ∧ q ∣ r+1 ∧ q ≤ t).card ≤ B

/-- Uniform packing bound for separated divisor-to-receiver intervals. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ S ⊆ P, ∀ f : ℕ → ℕ,
      (∀ r ∈ S, f r ∈ P ∧ ordCompl[2] (f r+1) = 1 ∧ f r ∣ r+1) →
      (∀ r ∈ S, ∀ s ∈ S, r < s → r < f s) → S.card ≤ B

lemma packing (f : ℕ → ℕ) (S : Finset ℕ) (C : ℕ)
    (left : ∀ r ∈ S, f r ≤ r)
    (cut : ∀ t, (S.filter fun r => f r ≤ t ∧ t ≤ r).card ≤ C) :
    ∃ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, r < s → r < f s) ∧ S.card ≤ T.card * C := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hn : S.Nonempty
    · let t := S.min' hn
      have ht : t ∈ S := S.min'_mem hn
      let U := S.filter fun r => t < f r
      have sub : U ⊆ S := Finset.filter_subset _ _
      have out : t ∉ U := fun h => (Nat.not_lt_of_ge (left t ht)) (Finset.mem_filter.mp h).2
      have strict : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun e => out (e ▸ ht)⟩
      obtain ⟨T,hT,sep,b⟩ := ih U strict (fun r hr => left r (sub hr)) (fun k =>
        (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cut k))
      refine ⟨insert t T, Finset.insert_subset ht (hT.trans sub), ?_, ?_⟩
      · intro r hr s hs h
        rcases Finset.mem_insert.mp hs with e | hs
        · subst s
          exact False.elim ((Nat.not_lt_of_ge (S.min'_le r
            (Finset.insert_subset ht (hT.trans sub) hr))) h)
        · rcases Finset.mem_insert.mp hr with e | hr
          · exact e ▸ (Finset.mem_filter.mp (hT hs)).2
          · exact sep r hr s hs h
      · have cover : S ⊆ U ∪ S.filter (fun r => f r ≤ t ∧ t ≤ r) := by
          intro r hr
          by_cases h : t < f r
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hr, Nat.le_of_not_gt h, S.min'_le r hr⟩)
        have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        rw [Finset.card_insert_of_notMem (fun h => out (hT h)), Nat.succ_mul]
        exact bound.trans (Nat.add_le_add b (cut t))
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2.H2 := by
  classical
  rintro ⟨C,cut⟩ ⟨D,pack⟩
  refine ⟨D*C, ?_⟩
  intro a P ha hp E
  let S := P.filter fun r => ∃ q ∈ P, ordCompl[2] (q+1) = 1 ∧ q ∣ r+1
  have wit (r) (hr : r ∈ S) := (Finset.mem_filter.mp hr).2
  let f := fun r => if h : r ∈ S then (wit r h).choose else 0
  have spec (r) (hr : r ∈ S) : f r ∈ P ∧ ordCompl[2] (f r+1) = 1 ∧ f r ∣ r+1 := by
    simpa [f,hr] using (wit r hr).choose_spec
  have left (r) (hr : r ∈ S) : f r ≤ r := by
    have h := spec r hr
    have le := Nat.le_of_dvd (Nat.succ_pos r) h.2.2
    have pp := (hp (f r) h.1).1
    have pr := hp r (Finset.mem_filter.mp hr).1
    have odd := pr.1.odd_of_ne_two (fun e => pr.2 (by simp [e]))
    have ne : f r ≠ r+1 := by
      intro e
      obtain ⟨k,hk⟩ := odd
      have d : 2 ∣ f r := ⟨k+1, by omega⟩
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp d
      exact (hp (f r) h.1).2 (by simp [← eq])
    omega
  obtain ⟨T,sub,sep,b⟩ := packing f S C left (fun t =>
    (Finset.card_le_card (by
      intro r hr
      obtain ⟨hs,lo,hi⟩ := Finset.mem_filter.mp hr
      have h := spec r hs
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hi,f r,h.1,h.2.1,h.2.2,lo⟩)).trans
        (cut a P ha hp E t))
  exact b.trans (Nat.mul_le_mul_right C (pack a P ha hp E T
    (sub.trans (Finset.filter_subset _ _)) f (fun r hr => spec r (sub hr)) sep))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H2_R1
