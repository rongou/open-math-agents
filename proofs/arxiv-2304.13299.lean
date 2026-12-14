import OMAStatements.S_arxiv_2304_13299
import Mathlib

namespace OMA.S_arxiv_2304_13299

open Multiset

private def sqPotential {V : Type} [Fintype V] [DecidableEq V] (D : Clusters V) : ℕ :=
  (D.map fun A => A.card ^ 2).sum

private lemma sqPotential_le {V : Type} [Fintype V] [DecidableEq V] (D : Clusters V) :
    sqPotential D ≤ D.card * (Fintype.card V) ^ 2 := by
  unfold sqPotential
  induction D using Multiset.induction with
  | empty => simp
  | cons A D ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hA : A.card ^ 2 ≤ (Fintype.card V) ^ 2 :=
      Nat.pow_le_pow_left (Finset.card_le_univ A) 2
    nlinarith

private lemma uncross_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (a : V → ℕ) (D : Clusters V)
    (hcov : Covers G m a D) (hnot : ¬ laminar D) :
    ∃ D' : Clusters V,
      D'.card = D.card ∧
      Covers G m a D' ∧
      clusterCost D' = clusterCost D ∧
      sqPotential D < sqPotential D' := by
  unfold laminar at hnot
  simp only [not_forall, not_or] at hnot
  obtain ⟨A, hA, B, hB, hAB, hBA, hndisj⟩ := hnot
  have hne : A ≠ B := fun h => hAB (h ▸ Finset.Subset.refl _)
  have hAB_inter : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hndisj
  have hAB_union : (A ∪ B).Nonempty := hAB_inter.mono Finset.inter_subset_union
  let R : Clusters V := (D.erase A).erase B
  have h1 : B ∈ D.erase A := (Multiset.mem_erase_of_ne hne.symm).mpr hB
  have hD' : D = A ::ₘ B ::ₘ R := by
    rw [Multiset.cons_erase h1, Multiset.cons_erase hA]
  let D' : Clusters V := (A ∪ B) ::ₘ (A ∩ B) ::ₘ R
  have hcard_eq : D'.card = D.card := by simp [D', hD']
  have hcard_id : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hcost_eq : clusterCost D' = clusterCost D := by
    unfold clusterCost
    rw [hD']
    simp only [D', Multiset.map_cons, Multiset.sum_cons]
    have h1 : 1 ≤ A.card := Finset.Nonempty.card_pos (hcov.1 A hA)
    have h2 : 1 ≤ B.card := Finset.Nonempty.card_pos (hcov.1 B hB)
    have h3 : 1 ≤ (A ∪ B).card := hAB_union.card_pos
    have h4 : 1 ≤ (A ∩ B).card := hAB_inter.card_pos
    omega
  have hcov' : Covers G m a D' := by
    constructor
    · intro X hX
      simp only [D', Multiset.mem_cons] at hX
      rcases hX with rfl | rfl | hXR
      · exact hAB_union
      · exact hAB_inter
      · exact hcov.1 X (by rw [hD']; simp [hXR])
    · intro i j hij
      have hle := hcov.2 i j hij
      refine le_trans hle ?_
      have hcnt : coverCount D i j ≤ coverCount D' i j := by
        unfold coverCount
        rw [hD']
        simp only [D', Multiset.filter_cons]
        by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
          by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;>
          simp [hiA, hjA, hiB, hjB]
      omega
  have hpot : sqPotential D < sqPotential D' := by
    unfold sqPotential
    rw [hD']
    simp only [D', Multiset.map_cons, Multiset.sum_cons]
    have hltA : (A ∩ B).card < A.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h =>
        hAB (h ▸ Finset.inter_subset_right)⟩)
    have hltB : (A ∩ B).card < B.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h =>
        hBA (h ▸ Finset.inter_subset_left)⟩)
    nlinarith
  exact ⟨D', hcard_eq, hcov', hcost_eq, hpot⟩

private lemma exists_laminar_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (a : V → ℕ) (D : Clusters V) (hcov : Covers G m a D) :
    ∃ D' : Clusters V, Covers G m a D' ∧ laminar D' ∧ clusterCost D' = clusterCost D := by
  suffices h : ∀ k : ℕ, ∀ D : Clusters V,
      D.card * (Fintype.card V) ^ 2 - sqPotential D ≤ k →
      Covers G m a D →
      ∃ D' : Clusters V, Covers G m a D' ∧ laminar D' ∧ clusterCost D' = clusterCost D from
    h (D.card * (Fintype.card V) ^ 2 - sqPotential D) D le_rfl hcov
  intro k
  induction k with
  | zero =>
    intro D hk hcov
    by_cases hlam : laminar D
    · exact ⟨D, hcov, hlam, rfl⟩
    · exfalso
      obtain ⟨D', hcard, -, -, hpot⟩ := uncross_step G m a D hcov hlam
      have hle := sqPotential_le D'
      rw [hcard] at hle
      omega
  | succ k ih =>
    intro D hk hcov
    by_cases hlam : laminar D
    · exact ⟨D, hcov, hlam, rfl⟩
    · obtain ⟨D', hcard, hcov', hcost', hpot⟩ := uncross_step G m a D hcov hlam
      have hle := sqPotential_le D'
      rw [hcard] at hle
      have hk' : D'.card * (Fintype.card V) ^ 2 - sqPotential D' ≤ k := by
        rw [hcard]; omega
      obtain ⟨D'', hcov'', hlam'', hcost''⟩ := ih D' hk' hcov'
      exact ⟨D'', hcov'', hlam'', hcost''.trans hcost'⟩

private theorem w_main {V : Type} [Fintype V] [DecidableEq V] :
    ∀ G : SimpleGraph V, logCanonicalThreshold G = packingOptimum G := by
  intro G
  unfold logCanonicalThreshold packingOptimum
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, a, D, hm, hcov, -, hs⟩
    exact ⟨m, a, D, hm, hcov, hs⟩
  · rintro ⟨m, a, D, hm, hcov, hs⟩
    obtain ⟨D', hcov', hlam', hcost'⟩ := exists_laminar_cover G m a D hcov
    refine ⟨m, a, D', hm, hcov', hlam', ?_⟩
    rw [hs]
    simp [price, hcost']

end OMA.S_arxiv_2304_13299

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := OMA.S_arxiv_2304_13299.w_main
