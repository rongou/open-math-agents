import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1

/-- A uniform relative deficit for deficient cofactors whose unitary sum
is a power of three times their deficit. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, ¬ 3 ∣ m →
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    s < 2 * m → (∃ a : ℕ, s = 3 ^ a * (2 * m - s)) →
    m ≤ K * (2 * m - s)

/-- Removing the full power of three identifies the cofactor deficit. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    let m := n / 3 ^ n.factorization 3
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    ¬ 3 ∣ m ∧ s < 2 * m ∧ s = 3 ^ n.factorization 3 * (2 * m - s)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2.H2 := by
  rintro ⟨K, gap⟩ cofactor
  refine ⟨2 * K, ?_⟩
  intro n S hn _ _ hcard l hl hc
  have desc : l.IsChain (· > ·) := hc.imp (fun _ _ h => h.1)
  have nd : l.Nodup := (List.isChain_iff_pairwise.mp desc).imp
    (fun h => Ne.symm (Nat.ne_of_lt h))
  let t := l.filter (fun p => decide (p % 3 = 2))
  have sub : t.toFinset ⊆ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2) := by
    intro p hp
    obtain ⟨hm, hr⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨hf, hne, he⟩ := Finset.mem_filter.mp (hl p hm)
    exact Finset.mem_filter.mpr ⟨hf, hne, he, of_decide_eq_true hr⟩
  have count := (Finset.card_le_card sub).trans hcard
  rw [List.toFinset_card_of_nodup (nd.filter _)] at count
  apply count.trans
  by_cases hd : 3 ∣ n
  · let m := n / 3 ^ n.factorization 3
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    obtain ⟨hm, hs, he⟩ := cofactor n hn hd
    have bound := gap m hm hs ⟨_, he⟩
    change m ≤ K * (2 * m - s) at bound
    change s < 2 * m at hs
    change s = 3 ^ n.factorization 3 * (2 * m - s) at he
    have hp : 3 ^ n.factorization 3 ≤ 2 * K := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hs)
      rw [← he, Nat.mul_assoc]
      omega
    exact (n.factorization 3).lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans hp)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1
