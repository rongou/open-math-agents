import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 →
      (u.primeFactors.filter (fun p => p % 3 = 1)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 →
      ((∏ p ∈ S, (1 + p)).primeFactors.filter (fun p => p % 3 = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3.H1 := by
  intro first second c hc powerful
  obtain ⟨K, hK⟩ := first c hc powerful
  obtain ⟨L, hL⟩ := second c hc powerful
  refine ⟨K + L, ?_⟩
  intro a S b u ha hs hsub hp E hfour hne hseed
  have hk := hK a S ha hs hsub hp E hfour hne hseed
  have hl := hL a S ha hs hsub hp E hfour hne hseed
  let v := ∏ p ∈ S, (1 + p)
  have hu : 0 < u := Finset.prod_pos fun q _ => by positivity
  have hv : 0 < v := Finset.prod_pos fun p _ => by omega
  have cover : S.filter (fun p => p % 3 = 1) ⊆
      (u.primeFactors.filter (fun p => p % 3 = 1)) ∪
      (v.primeFactors.filter (fun p => p % 3 = 1)) := by
    intro p h
    obtain ⟨hS, hr⟩ := Finset.mem_filter.mp h
    have prime := (hp p hS).1
    have hd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hS
    have hd' : p ∣ u * v := E.symm ▸ dvd_mul_of_dvd_right hd (2 * b)
    rcases prime.dvd_mul.mp hd' with left | right
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, left, hu.ne'⟩, hr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, right, hv.ne'⟩, hr⟩)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hk hl))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R1
