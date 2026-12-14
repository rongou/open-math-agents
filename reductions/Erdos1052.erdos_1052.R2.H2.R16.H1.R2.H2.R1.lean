import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2_H2_R1

-- Bound the number of primes with no smaller predecessor in the support.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → (S.filter (fun p => ¬ ∃ q ∈ S, q < p ∧ q ∣ p+1)).card ≤ K

-- Bound the number of primes reached from a single starting prime.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → ∀ r ∈ S,
          Set.ncard {p ∈ (S : Set ℕ) | Relation.ReflTransGen
            (fun q p : ℕ => p ∈ S ∧ q < p ∧ q ∣ p+1) r p} ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2.H2 := by
  classical
  intro hroots hpaths c hc hpow hne
  obtain ⟨R, hr⟩ := hroots c hc hpow hne
  obtain ⟨L, hl⟩ := hpaths c hc hpow hne
  refine ⟨R*L, ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp he
  specialize hr a ha S hs hsub hp he
  specialize hl a ha S hs hsub hp he
  let roots := S.filter (fun p => ¬ ∃ q ∈ S, q < p ∧ q ∣ p+1)
  let edge := fun q p : ℕ => p ∈ S ∧ q < p ∧ q ∣ p+1
  let reach := fun r => S.filter (fun p => Relation.ReflTransGen edge r p)
  have cover (p : ℕ) : p ∈ S → ∃ r ∈ roots, Relation.ReflTransGen edge r p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hmem
      by_cases pred : ∃ q ∈ S, q < p ∧ q ∣ p+1
      · obtain ⟨q, hq, hlt, hd⟩ := pred
        obtain ⟨r, hroot, hpath⟩ := ih q hlt hq
        exact ⟨r, hroot, hpath.tail ⟨hmem, hlt, hd⟩⟩
      · exact ⟨p, Finset.mem_filter.mpr ⟨hmem, pred⟩, .refl⟩
  have bound (r : ℕ) (h : r ∈ roots) : (reach r).card ≤ L := by
    have eqset : {p ∈ (S : Set ℕ) | Relation.ReflTransGen edge r p} =
        (reach r : Set ℕ) := by ext p; simp [reach]
    have hlen := hl r (Finset.mem_filter.mp h).1
    change Set.ncard {p ∈ (S : Set ℕ) | Relation.ReflTransGen edge r p} ≤ L at hlen
    simpa only [eqset, Set.ncard_coe_finset] using hlen
  calc
    S.card ≤ (roots.biUnion reach).card := Finset.card_le_card (by
      intro p hmem
      obtain ⟨r, hroot, hpath⟩ := cover p hmem
      exact Finset.mem_biUnion.mpr ⟨r, hroot, Finset.mem_filter.mpr ⟨hmem, hpath⟩⟩)
    _ ≤ ∑ r ∈ roots, (reach r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ roots, L := Finset.sum_le_sum bound
    _ = roots.card * L := by simp
    _ ≤ R * L := Nat.mul_le_mul_right L hr

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2_H2_R1
