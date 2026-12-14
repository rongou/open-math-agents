import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1

/-! The prime-power product formula for unitary perfect numbers. -/

open Finset

private lemma block_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private lemma block_support {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs (mem_insert_self p s)
    have hsub := (insert_subset_iff.mp hs).2
    rw [prod_insert hp, Nat.primeFactors_mul
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero) (block_pos hsub).ne',
      Nat.primeFactors_prime_pow (show n.factorization p ≠ 0 from Finsupp.mem_support_iff.mp h)
        (Nat.prime_of_mem_primeFactors h), ih hsub, singleton_union]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1.H1 := by
  classical
  intro n hn hperfect
  let f := fun p : ℕ => p ^ n.factorization p
  let b := fun s : Finset ℕ => ∏ p ∈ s, f p
  let U := insert n (Erdos1052.properUnitaryDivisors n)
  have memU (d : ℕ) : d ∈ U ↔ d ∣ n ∧ d.Coprime (n / d) := by
    simp only [U, mem_insert, Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico]
    constructor
    · rintro (rfl | h)
      · simp [Nat.div_self hn]
      · exact h.2
    · rintro ⟨hd, hc⟩
      have := Nat.le_of_dvd hn hd
      have := Nat.pos_of_dvd_of_pos hd hn
      exact (eq_or_lt_of_le ‹d ≤ n›).imp_right fun h => ⟨⟨by omega, h⟩, hd, hc⟩
  have image_eq : n.primeFactors.powerset.image b = U := by
    ext d
    rw [mem_image, memU]
    constructor
    · rintro ⟨s, hs, rfl⟩
      replace hs := mem_powerset.mp hs
      let t := n.primeFactors \ s
      have ht : t ⊆ n.primeFactors := sdiff_subset
      have he : b t * b s = n :=
        (prod_sdiff (f := f) hs).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      have hpos := block_pos hs
      have hdiv : n / b s = b t := by
        rw [← he, Nat.mul_div_cancel _ hpos]
      refine ⟨⟨b t, he.symm.trans (Nat.mul_comm _ _)⟩, ?_⟩
      rw [hdiv, ← Nat.disjoint_primeFactors hpos.ne' (block_pos ht).ne',
        block_support hs, block_support ht]
      exact disjoint_sdiff_self_right
    · rintro ⟨hd, hc⟩
      have hdpos := Nat.pos_of_dvd_of_pos hd hn
      have he := Nat.mul_div_cancel' hd
      have hq : n / d ≠ 0 := by
        intro hz
        rw [hz, Nat.mul_zero] at he
        omega
      refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd hn.ne'), ?_⟩
      change (∏ p ∈ d.primeFactors, p ^ n.factorization p) = d
      refine (prod_congr rfl fun p hp => ?_).trans
        (Nat.prod_primeFactors_pow_factorization hdpos.ne').symm
      have hnot := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
      have hz : (n / d).factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      have he' := congrArg (fun a : ℕ => a.factorization p) he
      simp only [Nat.factorization_mul hdpos.ne' hq, Finsupp.add_apply, hz, add_zero] at he'
      exact congrArg (p ^ ·) he'.symm
  have hnmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [prod_add_one]
  change (∑ s ∈ n.primeFactors.powerset, b s) = 2 * n
  calc
    _ = ∑ d ∈ n.primeFactors.powerset.image b, d := by
      apply Eq.symm
      apply sum_image
      intro s hs t ht he
      exact (block_support (mem_powerset.mp hs)).symm.trans
        ((congrArg Nat.primeFactors he).trans (block_support (mem_powerset.mp ht)))
    _ = 2 * n := by rw [image_eq, show U = _ from rfl, sum_insert hnmem, hperfect.1]; omega
