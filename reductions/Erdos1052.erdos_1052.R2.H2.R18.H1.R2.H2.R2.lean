import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2

/-! Decompose the shifts missed by the sieve at three into maximal chains under
    the map from q to twice q minus one. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H2_R2

/- Bound the starts of maximal Cunningham chains among the missed primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let T := S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ¬ 3 ∣ 1+p)
      (T.filter (fun p => ∀ q ∈ T, 2*q ≠ p+1)).card ≤ B

/- Bound the length of a consecutive Cunningham chain in one balanced support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let T := S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ¬ 3 ∣ 1+p)
      ∀ x k : ℕ, (∀ i ≤ k, 2^i*x+1 ∈ T) → k ≤ B

private lemma chain_cover (T : Finset ℕ) (pos : ∀ p ∈ T, 2 ≤ p)
    (p : ℕ) (hp : p ∈ T) :
    ∃ h ∈ T.filter (fun t => ∀ q ∈ T, 2*q ≠ t+1), ∃ k : ℕ,
      p = 2^k*(h-1)+1 ∧ ∀ i ≤ k, 2^i*(h-1)+1 ∈ T := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases head : ∀ q ∈ T, 2*q ≠ p+1
    · refine ⟨p, Finset.mem_filter.mpr ⟨hp,head⟩, 0, ?_, ?_⟩
      · simp; have := pos p hp; omega
      · intro i hi
        have : i = 0 := by omega
        simpa [this, Nat.sub_add_cancel (show 1 ≤ p by have := pos p hp; omega)] using hp
    · push Not at head
      obtain ⟨q,hq,he⟩ := head
      have hlt : q < p := by have := pos p hp; omega
      obtain ⟨t,ht,k,eq,run⟩ := ih q hlt hq
      have last : p = 2^(k+1)*(t-1)+1 := by
        rw [pow_succ]
        nlinarith only [eq,he]
      refine ⟨t,ht,k+1,last,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · exact run i (by omega)
      · exact last ▸ hp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2.H2 := by
  classical
  intro starts lengths c odd pow exc
  obtain ⟨A,hA⟩ := starts c odd pow exc
  obtain ⟨B,hB⟩ := lengths c odd pow exc
  refine ⟨{3}, A*(B+1), by simp; decide, ?_⟩
  intro a S b u ha hs sub primes bal
  let T := S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ ¬ 3 ∣ 1+p)
  let heads := T.filter (fun t => ∀ q ∈ T, 2*q ≠ t+1)
  have bound : heads.card ≤ A := hA a S ha hs sub primes bal
  have cover : T ⊆ (heads ×ˢ Finset.range (B+1)).image
      (fun z : ℕ × ℕ => 2^z.2*(z.1-1)+1) := by
    intro p hp
    obtain ⟨t,ht,k,eq,run⟩ := chain_cover T (fun q hq =>
      (primes q (Finset.mem_filter.mp hq).1).1.two_le) p hp
    have hk := hB a S ha hs sub primes bal (t-1) k run
    exact Finset.mem_image.mpr ⟨(t,k), Finset.mem_product.mpr
      ⟨ht,Finset.mem_range.mpr (by omega)⟩,eq.symm⟩
  have count := (Finset.card_le_card cover).trans Finset.card_image_le
  simp only [Finset.card_product, Finset.card_range] at count
  simpa [T] using count.trans (Nat.mul_le_mul_right (B+1) bound)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H2_R2
