import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1

/-! Counting prime factors of successors using the available multiplicities. -/

private lemma count_budget (Q : Finset ℕ) (L : List ℕ) :
    ∑ q ∈ Q, L.count q ≤ L.length := by
  classical
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    have h : (∑ q ∈ Q, (if x == q then 1 else 0 : ℕ)) ≤ 1 := by
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq]
      split <;> omega
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1.H1 := by
  classical
  intro c b S hc hp hd
  have hn : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
  have hs := Finset.prod_ne_zero_iff.mpr hn
  have budget (q : ℕ) (hq : q ≠ 2) :
      (∑ p ∈ S, (p+1).factorization q) ≤ c.factorization q + (if q ∈ S then 1 else 0) := by
    have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr
      (fun p (_ : p ∈ S) => Nat.succ_ne_zero p)) (by positivity)).2 hd q
    rw [Nat.factorization_prod (fun p (_ : p ∈ S) => Nat.succ_ne_zero p),
      Finsupp.finsetSum_apply, Nat.factorization_mul (by positivity) hs, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_of_ne hq, zero_add, Nat.factorization_prod hn, Finsupp.finsetSum_apply] at h
    have hv : (∑ p ∈ S, p.factorization q) = if q ∈ S then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).factorization, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' S q _
    rwa [hv] at h
  let Q := (S.biUnion (fun p => (p+1).primeFactors)).filter (fun q => q ≠ 2 ∧ q % 3 = 2)
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ Q, (p+1).factorization q := by
      apply Finset.sum_le_sum
      intro p h
      split_ifs with hex
      · obtain ⟨q, hq, hnq, hr⟩ := hex
        exact ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (Nat.succ_ne_zero p)
          (Nat.dvd_of_mem_primeFactors hq)).trans_le (Finset.single_le_sum
            (fun i _ => Nat.zero_le ((p+1).factorization i))
            (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,h,hq⟩, hnq,hr⟩ : q ∈ Q))
      · exact Nat.zero_le _
    _ = ∑ q ∈ Q, ∑ p ∈ S, (p+1).factorization q := Finset.sum_comm
    _ ≤ ∑ q ∈ Q, (c.factorization q + (if q ∈ S then 1 else 0)) :=
      Finset.sum_le_sum fun q h => budget q (Finset.mem_filter.mp h).2.1
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hcore := count_budget Q c.primeFactorsList
      simp only [Nat.primeFactorsList_count_eq] at hcore
      have hthree := budget 3 (by decide)
      have hQ : (∑ q ∈ Q, (if q ∈ S then 1 else 0 : ℕ)) ≤ ∑ p ∈ S, (p+1).factorization 3 := by
        rw [← Finset.card_filter]
        rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
          Finset.card_filter]
        apply Finset.sum_le_sum
        intro p _
        split_ifs with h
        · have hr := (Finset.mem_filter.mp (show p ∈ Q from h)).2.2
          exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
        · exact Nat.zero_le _
      split_ifs at hthree <;> omega
