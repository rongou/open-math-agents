-- Credit: @MBimrose
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1

/-- Peel off one squarefree prime factor at a time: an odd divisor of `2^n * b * ∏ r ∈ S, r`
(with every `r ∈ S` prime) splits into a divisor of `b` times a subproduct of `S`. -/
private lemma split_odd_dvd (S : Finset ℕ) :
    ∀ (c n b : ℕ), (∀ r ∈ S, Nat.Prime r) → ¬ 2 ∣ c →
      c ∣ 2 ^ n * b * ∏ r ∈ S, r →
      ∃ a : ℕ, a ∣ b ∧ ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = S ∧
        c = a * ∏ r ∈ A, r := by
  induction S using Finset.induction_on with
  | empty =>
    intro c n b _ hodd hdvd
    refine ⟨c, ?_, ∅, ∅, Finset.disjoint_empty_left ∅, by simp, by simp⟩
    have hoddC : Odd c := Nat.not_even_iff_odd.mp fun he => hodd (even_iff_two_dvd.mp he)
    have hcop : Nat.Coprime c (2 ^ n) := hoddC.coprime_two_right.pow_right n
    exact hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
  | insert p S hp ih =>
    intro c n b hS hodd hdvd
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hmem : ∀ q ∈ S, q ≠ p := fun q hq hqp => hp (hqp ▸ hq)
    by_cases hpc : p ∣ c
    · obtain ⟨c', hc⟩ : ∃ c', c = p * c' := hpc
      have hc'odd : ¬ 2 ∣ c' := fun h2 => hodd (hc.symm ▸ dvd_mul_of_dvd_right h2 p)
      have hdvd' : c' ∣ 2 ^ n * b * ∏ r ∈ S, r := by
        have h := hdvd
        rw [hc, Finset.prod_insert hp] at h
        have heq : 2 ^ n * b * (p * ∏ r ∈ S, r) = p * (2 ^ n * b * ∏ r ∈ S, r) := by
          ring
        rw [heq] at h
        exact (mul_dvd_mul_iff_left hpp.ne_zero).mp h
      obtain ⟨a, hab, A, B, hdis, hun, hce⟩ := ih c' n b hS' hc'odd hdvd'
      have hpA : p ∉ A := by
        intro h
        exact hp (hun ▸ Finset.mem_union_left B h)
      have hpB : p ∉ B := by
        intro h
        exact hp (hun ▸ Finset.mem_union_right A h)
      refine ⟨a, hab, insert p A, B, Finset.disjoint_insert_left.mpr ⟨hpB, hdis⟩, ?_, ?_⟩
      · rw [Finset.insert_union, hun]
      · rw [Finset.prod_insert hpA, hc, hce]
        ring
    · have hccop : Nat.Coprime c p := (hpp.coprime_iff_not_dvd.mpr hpc).symm
      have hdvd' : c ∣ 2 ^ n * b * ∏ r ∈ S, r := by
        have h := hdvd
        rw [Finset.prod_insert hp] at h
        have heq : 2 ^ n * b * (p * ∏ r ∈ S, r) = p * (2 ^ n * b * ∏ r ∈ S, r) := by
          ring
        rw [heq] at h
        exact hccop.dvd_of_dvd_mul_left h
      obtain ⟨a, hab, A, B, hdis, hun, hce⟩ := ih c n b hS' hodd hdvd'
      have hpA : p ∉ A := by
        intro h
        exact hp (hun ▸ Finset.mem_union_left B h)
      have hpB : p ∉ B := by
        intro h
        exact hp (hun ▸ Finset.mem_union_right A h)
      exact ⟨a, hab, A, insert p B, Finset.disjoint_insert_right.mpr ⟨hpA, hdis⟩, by
        rw [Finset.union_insert, hun], hce⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1.H1 := by
  intro c n b S hS hodd hdvd
  exact split_odd_dvd S c n b hS hodd hdvd
