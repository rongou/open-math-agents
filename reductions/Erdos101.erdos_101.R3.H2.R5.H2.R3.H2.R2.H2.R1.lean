import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Sampling a bounded number of anchor groups retains a quadratic family
of lines once every marked vertex has linear degree. Each line needs
only sixteen anchors to certify its four marks. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card →
    ∀ A : Finset ℝ², A.card ^ 2 ≤ K * U.card →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), B.Nonempty →
    ∀ p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²,
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      Function.Injective (p L) ∧ ∀ i, p L i ∈ U ∧ p L i ∈ L) →
    NonCollinearFor 5 (U : Set ℝ²) →
    (∀ L ∈ B, ∀ i, ε * U.card < ((B.filter (fun M => p L i ∈ M)).card : ℝ)) →
    ∀ W : AffineSubspace ℝ ℝ² → Finset ℝ²,
    (∀ L ∈ B, W L ⊆ A ∧ (W L).card ≤ 16) →
    ∃ S : Finset ℝ², S.card ^ 2 ≤ U.card ∧
      δ * (U.card : ℝ)^2 ≤ ((B.filter (fun L => W L ⊆ S)).card : ℝ)

/-- Quadratic sparsity with a unit anchor budget. Only lines certified
entirely by the selected anchors are counted. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    ∀ X : Fin 4 → Finset ℝ², (∀ i, X i ⊆ U) →
    ∀ E : Fin 4 → ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ i, ∀ x ∈ X i, (E i x).card = 2 ∧ ∀ L ∈ E i x,
      x ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ line[ℝ, a, b] = L) →
    (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (E i x) (E i y)) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), B.Nonempty →
    ∀ p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²,
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      Function.Injective (p L) ∧ ∀ i, p L i ∈ X i ∧ p L i ∈ L) →
    ∀ S : Finset ℝ², S.card ^ 2 ≤ U.card →
    ((B.filter (fun L => ∀ i, ∀ M ∈ E i (p L i),
      ∃ a ∈ S ∩ P i, ∃ b ∈ S ∩ P i, a ≠ b ∧ line[ℝ,a,b] = M)).card : ℝ)
      < δ * (U.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2.H2 := by
  classical
  intro sample sparse K ε he
  obtain ⟨δ, hd, N, hs⟩ := sample K ε he
  obtain ⟨N', ht⟩ := sparse δ hd
  refine ⟨max N N', ?_⟩
  intro U hu P hPP hUP hnc hsize X hX E hE hm B hB p hp
  by_contra! dense
  let A := Finset.univ.biUnion P
  have ha : A.card ^ 2 ≤ K * U.card :=
    (Nat.pow_le_pow_left (Finset.card_biUnion_le) 2).trans hsize
  let cert (L : AffineSubspace ℝ ℝ²) (i : Fin 4) (M : AffineSubspace ℝ ℝ²) :=
    ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ line[ℝ,a,b] = M
  let a L i M := if h : cert L i M then h.choose else (0 : ℝ²)
  let b L i M := if h : cert L i M then h.choose_spec.2.choose else (0 : ℝ²)
  have ends L i M (hc : cert L i M) :
      a L i M ∈ P i ∧ b L i M ∈ P i ∧ a L i M ≠ b L i M ∧
      line[ℝ,a L i M,b L i M] = M := by
    simpa [a,b,hc] using And.intro hc.choose_spec.1 hc.choose_spec.2.choose_spec
  let W L := Finset.univ.biUnion fun i : Fin 4 =>
    (E i (p L i)).biUnion fun M => {a L i M, b L i M}
  have hc L (hl : L ∈ B) i M (hm' : M ∈ E i (p L i)) : cert L i M :=
    ((hE i _ ((hp L hl).2.2 i).1).2 M hm').2
  have hw L (hl : L ∈ B) : W L ⊆ A ∧ (W L).card ≤ 16 := by
    constructor
    · intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨M, hM, hx⟩ := Finset.mem_biUnion.mp hi
      have hab := ends L i M (hc L hl i M hM)
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hab.1
      · exact hab.2.1
    · apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ i : Fin 4, (E i (p L i)).card * 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.card_biUnion_le.trans
          simpa using (Finset.sum_le_sum (s := E i (p L i))
            (fun M _ => Finset.card_insert_le (a L i M) {b L i M}))
        _ = 16 := by simp [(hE _ _ ((hp L hl).2.2 _).1).1]
  obtain ⟨S,hS,many⟩ := hs U (by omega) A ha B hB p
    (fun L hl => ⟨(hp L hl).1,(hp L hl).2.1,fun i =>
      ⟨hX i ((hp L hl).2.2 i).1, ((hp L hl).2.2 i).2⟩⟩)
    (NonCollinearFor.subset (by exact_mod_cast Finset.subset_union_left) hnc)
    dense W hw
  apply (not_lt_of_ge many)
  apply lt_of_le_of_lt _ (ht U (by omega) P hPP hUP hnc X hX E hE hm B hB p hp S hS)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro L hL
  obtain ⟨hl,hs'⟩ := Finset.mem_filter.mp hL
  refine Finset.mem_filter.mpr ⟨hl, ?_⟩
  intro i M hM
  have hab := ends L i M (hc L hl i M hM)
  have inc : ({a L i M, b L i M} : Finset ℝ²) ⊆ W L := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨M,hM,hx⟩⟩
  exact ⟨_, Finset.mem_inter.mpr ⟨hs' (inc (by simp)),hab.1⟩,
    _, Finset.mem_inter.mpr ⟨hs' (inc (by simp)),hab.2.1⟩,hab.2.2⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2_H2_R1
