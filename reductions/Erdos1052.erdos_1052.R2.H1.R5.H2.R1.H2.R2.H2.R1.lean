import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ P : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    (∀ p ∈ R₁ ∪ R₃, p ≤ P) →
    (n.primeFactors.filter (fun p => P < p)).card ≤ K

def H2 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2.H2 := by
  intro count finiteClass P
  obtain ⟨K, hK⟩ := count P
  let F := (finiteClass (P + 1 + K)).toFinset
  refine ⟨F.sup (fun n => n.primeFactors.sup (fun p => n.factorization p)), ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd ha hb hp p hmem
  have hlarge := hK n hn hs h3 hv3 hv2 hc hval hd ha hb hp
  have sub : n.primeFactors ⊆ Finset.range (P + 1) ∪
      n.primeFactors.filter (fun q => P < q) := by
    intro q hq
    by_cases h : q ≤ P
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by omega⟩)
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have hnF : n ∈ F := by
    apply (Set.Finite.mem_toFinset _).2
    exact ⟨hn, hcard.trans (Nat.add_le_add_left hlarge _)⟩
  have hpn : p ∈ n.primeFactors := by
    rcases Finset.mem_union.mp hmem with h | h <;> exact (Finset.mem_filter.mp h).1
  exact (Finset.le_sup (f := fun q => n.factorization q) hpn).trans
    (Finset.le_sup (f := fun m : ℕ => m.primeFactors.sup (fun q => m.factorization q)) hnF)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2_H2_R1
