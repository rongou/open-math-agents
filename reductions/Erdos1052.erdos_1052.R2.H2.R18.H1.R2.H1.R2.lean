import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2

/-! Count Mersenne support primes by the seed and by the shifts they divide. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R2

/- A Mersenne prime above three has odd exponent and hence odd order of two.
It can enter the seed only through the fixed odd core contribution. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∃ B : ℕ, ∀ a : ℕ, 5 ≤ a →
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
    (u.primeFactors.filter (fun p => (1+p).primeFactors.erase 2 = ∅)).card ≤ B

/- Count shifts carrying at least one Mersenne support prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun q => ∃ p ∈ S, (1+p).primeFactors.erase 2 = ∅ ∧ p ∣ 1+q)).card ≤ M

/- Bound the number of distinct Mersenne support primes sharing one shift. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ q ∈ S, (S.filter (fun p => (1+p).primeFactors.erase 2 = ∅ ∧ p ∣ 1+q)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2.H1 := by
  classical
  intro seed carriers width c hc hpow hex
  obtain ⟨B, hb⟩ := seed c hc
  obtain ⟨N, hn⟩ := carriers c hc hpow hex
  obtain ⟨W, hw⟩ := width c hc hpow hex
  refine ⟨B + N*W, ?_⟩
  intro a S b u ha hs hsub hp bal
  let A := u.primeFactors.filter (fun p => (1+p).primeFactors.erase 2 = ∅)
  let Q := S.filter (fun q => ∃ p ∈ S, (1+p).primeFactors.erase 2 = ∅ ∧ p ∣ 1+q)
  let F := fun q : ℕ => S.filter (fun p => (1+p).primeFactors.erase 2 = ∅ ∧ p ∣ 1+q)
  have cover : S.filter (fun p => (1+p).primeFactors.erase 2 = ∅) ⊆ A ∪ Q.biUnion F := by
    intro p h
    obtain ⟨hS, hm⟩ := Finset.mem_filter.mp h
    have prime := (hp p hS).1
    have hd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hS
    have hbal : p ∣ u * ∏ q ∈ S, (1+q) := bal ▸ hd.trans (dvd_mul_left _ _)
    rcases prime.dvd_mul.mp hbal with hu | hsh
    · have pos : 0 < u := Finset.prod_pos (fun q _ => by change 0 < 1 + _; omega)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, hu, pos.ne'⟩, hm⟩)
    · obtain ⟨q, hq, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hsh
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, p, hS, hm, hdiv⟩,
          Finset.mem_filter.mpr ⟨hS, hm, hdiv⟩⟩)
  have hQ : Q.card ≤ N := hn a S ha hs hsub hp bal
  have hF : (Q.biUnion F).card ≤ Q.card * W := calc
    _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, W := Finset.sum_le_sum fun q hq =>
      hw a S ha hs hsub hp bal q (Finset.mem_filter.mp hq).1
    _ = _ := by simp
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hb a ha) (hF.trans (Nat.mul_le_mul_right W hQ))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H1_R2
