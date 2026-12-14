import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1

/-! The sum of unitary divisors expands as a product over full prime powers. -/

private lemma selected_primes (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs (Finset.mem_insert_self p s)
    have hsub : s ⊆ n.primeFactors := Finset.Subset.trans (Finset.subset_insert _ _) hs
    have hprime := Nat.prime_of_mem_primeFactors h
    have hpos := hprime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h).2.2
      (Nat.dvd_of_mem_primeFactors h)
    have hprod : (∏ q ∈ s, q ^ n.factorization q) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero) hprod,
      Nat.primeFactors_pow _ hpos.ne', hprime.primeFactors, ih hsub, Finset.singleton_union]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1.H1 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  let D := insert n (Erdos1052.properUnitaryDivisors n)
  have memD (d : ℕ) : d ∈ D ↔ d ∣ n ∧ d.Coprime (n / d) := by
    simp only [D, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · simp [Nat.div_self hpos]
      · exact h
    · rintro ⟨hd, hc⟩
      have := Nat.le_of_dvd hpos hd
      have := Nat.pos_of_dvd_of_pos hd hpos
      by_cases he : d = n
      · exact Or.inl he
      · exact Or.inr ⟨by omega, hd, hc⟩
  let F (s : Finset ℕ) := ∏ p ∈ s, p ^ n.factorization p
  have full : F n.primeFactors = n := (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  rw [Finset.prod_one_add]
  calc
    _ = ∑ d ∈ D, d := by
      apply Finset.sum_bij (fun s _ => F s)
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        let t := n.primeFactors \ s
        have ht : t ⊆ n.primeFactors := Finset.sdiff_subset
        have hdis : Disjoint s t := Finset.disjoint_sdiff
        have he : F s * F t = n := by
          rw [← full]
          change (∏ p ∈ s, _) * (∏ p ∈ t, _) = _
          rw [← Finset.prod_union hdis]
          congr 1
          exact Finset.union_sdiff_of_subset hsub
        have hfs : 0 < F s := by by_contra! hz; simp [show F s = 0 by omega] at he; omega
        apply (memD _).mpr
        refine ⟨⟨F t, he.symm⟩, ?_⟩
        rw [← he, Nat.mul_div_cancel_left _ hfs]
        apply (Nat.disjoint_primeFactors hfs.ne' (by intro h; simp [h] at he; omega)).mp
        simpa only [F, selected_primes n s hsub, selected_primes n t ht] using hdis
      · intro s hs t ht he
        simpa only [F, selected_primes n s (Finset.mem_powerset.mp hs),
          selected_primes n t (Finset.mem_powerset.mp ht)] using congrArg Nat.primeFactors he
      · intro d hd
        obtain ⟨hdvd, hc⟩ := (memD d).mp hd
        have hdpos := Nat.pos_of_dvd_of_pos hdvd hpos
        have he := Nat.mul_div_cancel' hdvd
        have hq : n / d ≠ 0 := by intro h; simp [h] at he; omega
        refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
        calc
          F d.primeFactors = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            apply Finset.prod_congr rfl
            intro p hp
            have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
            have hz : (n / d).factorization p = 0 := by
              exact Nat.factorization_eq_zero_of_not_dvd fun h =>
                hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hq⟩)
            have hf := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hdpos.ne' hq)
            rw [he] at hf
            simp [hf, hz]
          _ = d := (Nat.prod_primeFactors_pow_factorization hdpos.ne').symm
      · intros
        rfl
    _ = 2 * n := by
      have hnmem : n ∉ Erdos1052.properUnitaryDivisors n := by simp [Erdos1052.properUnitaryDivisors]
      dsimp only [D]
      rw [Finset.sum_insert hnmem, hsum]
      omega
