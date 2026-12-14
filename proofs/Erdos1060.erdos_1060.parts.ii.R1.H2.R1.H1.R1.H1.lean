import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1

-- Credit: @longvvy

/-! Pointwise bound on the number of shallow odd shared-prime projections via 2-adic valuation. -/

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n hn
  let V := n.factorization 2
  let D := n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n
  let coreFn (k : ℕ) := ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p
  let C := D.image coreFn
  let projFn (c : ℕ) := ∏ p ∈ c.primeFactors with p ≠ 2 ∧ ¬ p ^ 3 ∣ n, p ^ c.factorization p
  let target := C.image projFn
  change target.card ≤ (n.primeFactors.card + 1) ^ V
  have hS_prop : ∀ s ∈ target, ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧ S.card ≤ V ∧
      s = ∏ p ∈ S, p := by
    intro s hs
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨k, hkD, rfl⟩ := Finset.mem_image.mp hcC
    have hk_mem := Finset.mem_filter.mp hkD
    have hk_dvd : k ∣ n := (Nat.mem_divisors.mp hk_mem.1).1
    have hk_eq : k * σ 1 k = n := hk_mem.2.2
    have hk_ne : k ≠ 0 := fun h0 => hn.ne' (by rw [h0, zero_mul] at hk_eq; exact hk_eq.symm)
    let c₀ := coreFn k
    have hc₀_eq : c₀ = (k.factorization.filter (fun p => p ∣ σ 1 k)).prod (· ^ ·) := by
      dsimp [c₀, coreFn]
      rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
    have hc₀_fact : c₀.factorization = k.factorization.filter (fun p => p ∣ σ 1 k) := by
      rw [hc₀_eq]
      apply Nat.factorization_prod_pow_eq_self_of_le_factorization
      intro p
      change (k.factorization.filter (fun p => p ∣ σ 1 k)) p ≤ k.factorization p
      rw [Finsupp.filter_apply]
      split <;> simp
    have hc₀_pf : c₀.primeFactors = k.primeFactors.filter (fun p => p ∣ σ 1 k) := by
      rw [← Nat.support_factorization c₀, hc₀_fact, Finsupp.support_filter,
        Nat.support_factorization]
    let S := k.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ σ 1 k ∧ ¬ p ^ 3 ∣ n)
    have hS_sub_k : S ⊆ k.primeFactors := Finset.filter_subset _ _
    have hS_sub_n : S ⊆ n.primeFactors := hS_sub_k.trans (Nat.primeFactors_mono hk_dvd hn.ne')
    have hk_fact1 : ∀ p ∈ S, k.factorization p = 1 := by
      intro p hpS
      obtain ⟨hpk, _, hps, hnp3⟩ := Finset.mem_filter.mp hpS
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpk
      have h1 : 1 ≤ k.factorization p := hpp.dvd_iff_one_le_factorization hk_ne |>.mp
        (Nat.dvd_of_mem_primeFactors hpk)
      have hlt2 : k.factorization p < 2 := by
        by_contra! h2
        have hp2 : p ^ 2 ∣ k := (hpp.pow_dvd_iff_le_factorization hk_ne).mpr h2
        have hp3 : p ^ 3 ∣ n := by
          rw [← hk_eq, pow_succ]
          exact mul_dvd_mul hp2 hps
        exact hnp3 hp3
      omega
    have hS_card : S.card ≤ V := by
      have htwo_pow : 2 ^ S.card ∣ n := by
        have h1 : 2 ^ S.card = ∏ _p ∈ S, 2 := by simp
        have h2 : (∏ _p ∈ S, 2) ∣ ∏ p ∈ S, (1 + p) := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hpS
          obtain ⟨hpk, hp2, _, _⟩ := Finset.mem_filter.mp hpS
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpk
          have hodd := hpp.odd_of_ne_two hp2
          obtain ⟨m, hm⟩ := hodd
          exact ⟨m + 1, by omega⟩
        have h3 : (∏ p ∈ S, (1 + p)) =
            ∏ p ∈ S, ∑ i ∈ Finset.range (k.factorization p + 1), p ^ (i * 1) := by
          apply Finset.prod_congr rfl
          intro p hpS
          rw [hk_fact1 p hpS]
          simp [Finset.sum_range_succ]
        have h4 : (∏ p ∈ S, ∑ i ∈ Finset.range (k.factorization p + 1), p ^ (i * 1)) ∣
            ∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (k.factorization p + 1), p ^ (i * 1) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hS_sub_k
        have h5 : (∏ p ∈ k.primeFactors, ∑ i ∈ Finset.range (k.factorization p + 1), p ^ (i * 1)) =
            σ 1 k :=
          (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk_ne).symm
        have h6 : σ 1 k ∣ n := ⟨k, by rw [← hk_eq, mul_comm]⟩
        rw [h1]
        exact h2.trans (h3 ▸ (h4.trans (h5 ▸ h6)))
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp htwo_pow
    have hs_eq : projFn c₀ = ∏ p ∈ S, p := by
      dsimp [projFn]
      rw [hc₀_pf, Finset.filter_filter]
      have hfilt : c₀.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ^ 3 ∣ n) = S := by
        rw [hc₀_pf, Finset.filter_filter]
        ext p
        simp only [S, Finset.mem_filter]
        tauto
      have hfilt2 : (k.primeFactors.filter (fun p => p ∣ σ 1 k ∧ p ≠ 2 ∧ ¬ p ^ 3 ∣ n)) = S := by
        ext p
        simp only [S, Finset.mem_filter]
        tauto
      rw [hfilt2]
      apply Finset.prod_congr rfl
      intro p hpS
      have hps : p ∣ σ 1 k := (Finset.mem_filter.mp hpS).2.2.1
      rw [hc₀_fact, Finsupp.filter_apply, if_pos hps, hk_fact1 p hpS, pow_one]
    exact ⟨S, hS_sub_n, hS_card, hs_eq⟩
  let Code := Fin V → Option ↥n.primeFactors
  let decode : Code → ℕ := fun g =>
    ∏ p ∈ Finset.univ.biUnion (fun i : Fin V =>
      match g i with
      | none => ∅
      | some q => {q.val}), p
  have hsub : target ⊆ Finset.univ.image decode := by
    intro s hs
    obtain ⟨S, hSn, hSV, rfl⟩ := hS_prop s hs
    have hSV' : Fintype.card ↥S ≤ V := (Fintype.card_coe S).symm ▸ hSV
    let e := (Fintype.equivFin S).symm
    let g : Code := fun i =>
      if hi : i.val < Fintype.card ↥S then
        some ⟨(e ⟨i.val, hi⟩).val, hSn (e ⟨i.val, hi⟩).property⟩
      else none
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ g, ?_⟩
    dsimp [decode]
    congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [g] at hi
      split_ifs at hi with hlt
      · rw [Finset.mem_singleton] at hi
        rw [hi]
        exact (e ⟨i.val, hlt⟩).property
      · simp at hi
    · intro hpS
      let j : Fin (Fintype.card ↥S) := (Fintype.equivFin S) ⟨p, hpS⟩
      have hjV : j.val < V := j.isLt.trans_le hSV'
      refine ⟨⟨j.val, hjV⟩, ?_⟩
      dsimp [g]
      rw [dif_pos j.isLt, Finset.mem_singleton]
      have hej : e ⟨j.val, j.isLt⟩ = ⟨p, hpS⟩ := by
        dsimp [e, j]
        exact (Fintype.equivFin S).symm_apply_apply ⟨p, hpS⟩
      exact (congrArg Subtype.val hej).symm
  calc
    target.card ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
    _ = (n.primeFactors.card + 1) ^ V := by
      simp [Code, Fintype.card_option, Fintype.card_coe]
