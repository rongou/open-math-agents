import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2_H2_R1

-- Count the exponents at which a qualifying prime first appears.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    ((Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)).card ≤ C

-- Bound the qualifying primitive divisors of a single term of the sequence.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    ∀ d ≤ ordCompl[q] a,
      ((1 + 2 ^ d : ℕ).primeFactors.filter (fun p =>
        p ∣ m ∧ p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
        ∀ e < d, ¬ p ∣ 1 + 2 ^ e)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨K, hK⟩
  refine ⟨K * D, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs
  let b := ordCompl[q] (n.factorization 2)
  let m := 1 + 2 ^ b
  let S := m.primeFactors.filter (fun p => p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p)
  let f := fun p : ℕ => if h : ∃ e : ℕ, p ∣ 1 + 2 ^ e then Nat.find h else 0
  have spec (p) (hp : p ∈ S) :
      f p ≤ b ∧ p ∣ 1 + 2 ^ f p ∧ ∀ e < f p, ¬ p ∣ 1 + 2 ^ e := by
    have hb : p ∣ 1 + 2 ^ b := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hex : ∃ e : ℕ, p ∣ 1 + 2 ^ e := ⟨b, hb⟩
    simp only [f, dif_pos hex]
    exact ⟨Nat.find_min' hex hb, Nat.find_spec hex, fun _ he => Nat.find_min hex he⟩
  have hlevels := hD n q hn ha hq hne hv hs
  have him : (S.image f).card ≤ D := by
    apply le_trans (Finset.card_le_card ?_) hlevels
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, hsq, he, hshift⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, hdvd, hmin⟩ := spec p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      p, hm, hsq, he, hshift, hdvd, hmin⟩
  have hfiber (d) (hd : d ∈ S.image f) : (S.filter (fun p => f p = d)).card ≤ K := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    apply le_trans (Finset.card_le_card ?_) (hK n q hn ha hq hne hv hs (f r) (spec r hr).1)
    intro p hp
    obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hsq, he, hshift⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hdvd, hmin⟩ := spec p hp
    rw [← heq]
    exact Finset.mem_filter.mpr ⟨(Nat.prime_of_mem_primeFactors hm).mem_primeFactors hdvd
      (by positivity), Nat.dvd_of_mem_primeFactors hm, hsq, he, hshift, hmin⟩
  exact (Finset.card_le_mul_card_image S K hfiber).trans (Nat.mul_le_mul_left K him)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2_H2_R1
