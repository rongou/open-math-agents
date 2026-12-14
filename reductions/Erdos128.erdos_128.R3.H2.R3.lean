import OMAReductions.R_Erdos128_erdos_128_R3
import Mathlib.Order.Preorder.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Maximal triangle-free reduction of the higher-chromatic Erdős 128 branch

Every finite triangle-free graph has an edge-maximal triangle-free supergraph.
Non-3-colorability and the expansion and matching hypotheses survive adding
edges, and a sparse half of the supergraph is also sparse in the original.
In a counterexample, the independence bound from @iskamag's R2 proof applies.
The two residual branches distinguish large and small neighborhood unions,
with the completion obstruction and degree-moment estimates adapted from the
previous R3.H1.R2 research draft, which credits Baxtertime for the degree
moment observation. The reduction proves neither residual hypothesis.
-/

open Finset SimpleGraph

lemma maximal_trianglefree_extension {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) :
    ∃ M : SimpleGraph V, G ≤ M ∧ Maximal (fun H : SimpleGraph V => H.CliqueFree 3) M := by
  classical
  exact Set.Finite.exists_le_maximal (Set.toFinite {H : SimpleGraph V | H.CliqueFree 3}) hG

theorem maximal_higher_chromatic_reduction
    (hmax : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 3 →
      4 ∣ Fintype.card V →
      Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G →
      (¬ G.Colorable 3) →
      (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
        23 * I.card + 2 * Fintype.card V <
          25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
      (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
      (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
        ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
      ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    OMA.R_Erdos128_erdos_128_R3.H2 := by
  intro V _ G hTF h4 hcol hexp htau hrob
  obtain ⟨G', hGG', hG'max⟩ := maximal_trianglefree_extension G hTF
  have hG'TF := hG'max.1
  have hG'notcol : ¬ G'.Colorable 3 := fun hc => hcol (SimpleGraph.Colorable.mono_left hGG' hc)
  have hexp' : ∀ I : Finset V, I.Nonempty → G'.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G'.Adj y x} : Set V).ncard := by
    intro I hne hI'
    have hI : G.IsIndepSet (I : Set V) := fun x hx y hy hxy hadj => hI' hx hy hxy (hGG' hadj)
    have hsub : {x : V | ∃ y ∈ I, G.Adj y x} ⊆ {x : V | ∃ y ∈ I, G'.Adj y x} := by
      rintro x ⟨y, hy, hadj⟩
      exact ⟨y, hy, hGG' hadj⟩
    have hle : ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard ≤
        ({x : V | ∃ y ∈ I, G'.Adj y x} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h0 := hexp I hne hI
    omega
  have htau' : ∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G'.Adj v (τ v)) := by
    obtain ⟨τ, hinv, hadj⟩ := htau
    exact ⟨τ, hinv, fun v => hGG' (hadj v)⟩
  have hrob' : ∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G'.Adj v.val (σ v).val := by
    intro D hD
    obtain ⟨σ, hσ⟩ := hrob D hD
    exact ⟨σ, fun v => hGG' (hσ v)⟩
  obtain ⟨S, hScard, hSedges⟩ := hmax V G' hG'TF h4 hG'max hG'notcol hexp' htau' hrob'
  refine ⟨S, hScard, ?_⟩
  have hsubE : (G.induce S).edgeSet ⊆ (G'.induce S).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact hGG' he
  have hleE : (G.induce S).edgeSet.ncard ≤ (G'.induce S).edgeSet.ncard :=
    Set.ncard_le_ncard hsubE (Set.toFinite _)
  omega

namespace OMA.R_Erdos128_erdos_128_R3_H2_R3

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    G.CliqueFree 3 → 4 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u w : V, ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card) →
    (∀ (u w : V) (J : Finset V), J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, ((G.neighborFinset u).filter (G.Adj z)).card) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Residual case with small neighborhood unions and an explicit degree moment. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    G.CliqueFree 3 → 4 ∣ Fintype.card V →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborFinset u ∪ G.neighborFinset w).card < Fintype.card V) →
    (∃ z : V, 3 * (G.neighborFinset z).card < Fintype.card V) →
    ((0 : ℤ) < ∑ z : V,
      (3 * ((G.neighborFinset z).card : ℤ) - Fintype.card V) *
        (2 * ((G.neighborFinset z).card : ℤ) - Fintype.card V)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

namespace IndependenceBound

open OMA.R_Erdos128_erdos_128_R3

lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

/-- Number of r-subsets of R containing two distinct fixed elements u, v ∈ R. -/
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

/-- Master exact averaging identity over all r-subsets S ⊆ R added to a disjoint independent set I. -/
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

/-- Strict version of the master averaging lemma. -/
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- In a triangle-free graph, no three pairwise adjacent vertices exist. -/
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

/-- In a triangle-free graph, every neighborhood (filtered to any set) is an independent set. -/
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- Theorem A (Master α < 2n/5 theorem): 12-line elementary all-finite-n proof of Razborov (2021). -/
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  -- Pick maximum independent Finset I
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  -- Step 1: α < k (else k-subset of I has 0 edges)
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  -- Step 2: every k-subset has 2 * e > α * r
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  -- Step 3: Partition V \ I into R₁ (high deg into I) and R₀ (low deg into I)
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  -- Step 4: Max independent subset J ⊆ R₀
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  -- Case 1: r ≤ β
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  -- Case 2: β < r
  · push Not at hβ
    -- Show 1 ≤ β (hence 2 ≤ r and 4 ≤ m₀)
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    -- (F1): e₁ + e₂ + d₀ ≤ m₀ * α
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    -- (F2): e₁ ≤ α * (r - 1)
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    -- (F3): averaging over r-subsets S ⊆ R₀ added to I
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    -- (F4): averaging over r₁-subsets S' ⊆ R₀ added to R₁
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    -- Exact integer cancellation ending in d² + (r+d)*s + 2r + 3d > 0
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

end IndependenceBound
lemma neighborFinset_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3) (v : V) :
    G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
  apply hTF {v, x, y}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hx
    · exact hy
    · exact hx.symm
    · exact absurd rfl hab
    · exact hadj
    · exact hy.symm
    · exact hadj.symm
    · exact absurd rfl hab
  · have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]

/-- Double-counting inequality in Case B:
    if `G.CliqueFree 3`, `Nonempty V`, and `∀ u w, ¬ G.Adj u w → 2 * |N(u) ∪ N(w)| < n`,
    then `0 < ∑ z : V, ((3 * deg z : ℤ) - n) * ((2 * deg z : ℤ) - n)`. -/
theorem caseB_sum_deg_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hTF : G.CliqueFree 3) (_hNonempty : Nonempty V)
    (hCaseB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborFinset u ∪ G.neighborFinset w).card < Fintype.card V) :
    (0 : ℤ) < ∑ z : V,
      ((3 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ)) *
        (2 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ))) := by
  let n : ℤ := (Fintype.card V : ℤ)
  let d : V → ℤ := fun z => ((G.neighborFinset z).card : ℤ)
  let D : ℤ := ∑ z : V, d z
  let S2 : ℤ := ∑ z : V, d z ^ 2
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd_lt : ∀ z : V, 2 * d z < n := by
    intro z
    have hz := hCaseB z z (G.loopless.irrefl z)
    rw [Finset.union_idempotent] at hz
    dsimp only [d, n]
    exact_mod_cast hz
  have h2D_lt : 2 * D < n ^ 2 := by
    have hsum_lt : ∑ z : V, 2 * d z < ∑ _z : V, n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ => hd_lt z)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    change 2 * D < n * n at hsum_lt
    linarith [show n * n = n ^ 2 by ring]
  have hS2_eq : S2 =
      ∑ u : V, ∑ w : V, ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) := by
    have hsum_z : ∀ z : V,
        (∑ u : V, ∑ w : V,
          if z ∈ G.neighborFinset u ∩ G.neighborFinset w then (1 : ℤ) else 0) = d z ^ 2 := by
      intro z
      have hterm : ∀ u w : V,
          (if z ∈ G.neighborFinset u ∩ G.neighborFinset w then (1 : ℤ) else 0) =
            (if u ∈ G.neighborFinset z then (1 : ℤ) else 0) *
              (if w ∈ G.neighborFinset z then (1 : ℤ) else 0) := by
        intro u w
        by_cases hu : u ∈ G.neighborFinset z <;> by_cases hw : w ∈ G.neighborFinset z
        · have hu' : z ∈ G.neighborFinset u := by
            simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hu
          have hw' : z ∈ G.neighborFinset w := by
            simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hw
          simp [hu, hw, hu', hw']
        · have hw' : z ∉ G.neighborFinset w := by
            simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hw
          simp [hu, hw, hw']
        · have hu' : z ∉ G.neighborFinset u := by
            simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hu
          simp [hu, hw, hu']
        · have hu' : z ∉ G.neighborFinset u := by
            simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hu
          simp [hu, hw, hu']
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hdz : ∀ x : V, (∑ u : V, if u ∈ G.neighborFinset x then (1 : ℤ) else 0) = d x := by
        intro x
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : Finset.univ.filter (fun u : V => u ∈ G.neighborFinset x) = G.neighborFinset x := by
          ext u; simp
        rw [this]
      rw [hdz z]
      ring
    calc S2 = ∑ z : V, d z ^ 2 := rfl
      _ = ∑ z : V, ∑ u : V, ∑ w : V,
            if z ∈ G.neighborFinset u ∩ G.neighborFinset w then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl; intro z _; exact (hsum_z z).symm
      _ = ∑ u : V, ∑ z : V, ∑ w : V,
            if z ∈ G.neighborFinset u ∩ G.neighborFinset w then (1 : ℤ) else 0 := Finset.sum_comm
      _ = ∑ u : V, ∑ w : V, ∑ z : V,
            if z ∈ G.neighborFinset u ∩ G.neighborFinset w then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      _ = ∑ u : V, ∑ w : V, ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : Finset.univ.filter (fun z : V => z ∈ G.neighborFinset u ∩ G.neighborFinset w) =
              G.neighborFinset u ∩ G.neighborFinset w := by
            ext z; simp
          rw [this]
  have hpair_bound : ∀ u w : V,
      (if G.Adj u w then (0 : ℤ) else 2 * d u + 2 * d w - n + 1) ≤
        2 * ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) := by
    intro u w
    by_cases hadj : G.Adj u w
    · simp [hadj]
    · simp only [hadj, if_false]
      have hcard_union :
          (G.neighborFinset u ∪ G.neighborFinset w).card +
              (G.neighborFinset u ∩ G.neighborFinset w).card =
            (G.neighborFinset u).card + (G.neighborFinset w).card :=
        Finset.card_union_add_card_inter _ _
      have hB := hCaseB u w hadj
      have h1 : 2 * ((G.neighborFinset u ∪ G.neighborFinset w).card : ℤ) + 1 ≤ n := by
        dsimp only [n]; omega
      have h2 : ((G.neighborFinset u ∪ G.neighborFinset w).card : ℤ) +
          ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) = d u + d w := by
        dsimp only [d]; omega
      linarith
  have hsum_pair :
      (∑ u : V, ∑ w : V, (if G.Adj u w then (0 : ℤ) else 2 * d u + 2 * d w - n + 1)) ≤
        2 * S2 := by
    rw [hS2_eq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w _
    exact hpair_bound u w
  have hsplit_pair :
      (∑ u : V, ∑ w : V, (if G.Adj u w then (0 : ℤ) else 2 * d u + 2 * d w - n + 1)) =
        (∑ u : V, ∑ w : V, (2 * d u + 2 * d w - n + 1)) -
          ∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d u + 2 * d w - n + 1 else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro w _
    split_ifs <;> ring
  have hall_eval :
      (∑ u : V, ∑ w : V, (2 * d u + 2 * d w - n + 1)) =
        4 * n * D - n ^ 3 + n ^ 2 := by
    have hinner : ∀ u : V, (∑ w : V, (2 * d u + 2 * d w - n + 1)) =
        n * (2 * d u - n + 1) + 2 * D := by
      intro u
      have : (∑ w : V, (2 * d u + 2 * d w - n + 1)) =
          (∑ _w : V, (2 * d u - n + 1)) + ∑ w : V, 2 * d w := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _; ring
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum1 : (∑ u : V, n * (2 * d u - n + 1)) = 2 * n * D - n ^ 3 + n ^ 2 := by
      have : (∑ u : V, n * (2 * d u - n + 1)) =
          (∑ u : V, 2 * n * d u) + ∑ _u : V, (-n ^ 2 + n) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [this, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 2 * n * D + n * (-n ^ 2 + n) = _
      ring
    rw [hsum1]
    change 2 * n * D - n ^ 3 + n ^ 2 + n * (2 * D) = _
    ring
  have hadj_eval :
      (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d u + 2 * d w - n + 1 else 0)) =
        4 * S2 - n * D + D := by
    have h1 : ∀ u : V, (∑ w : V, (if G.Adj u w then 1 else 0 : ℤ)) = d u := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : Finset.univ.filter (fun w : V => G.Adj u w) = G.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [this]
    have hsplit_adj :
        (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d u + 2 * d w - n + 1 else 0)) =
          (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d u else 0)) +
          (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d w else 0)) +
          (1 - n) * ∑ u : V, ∑ w : V, (if G.Adj u w then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro w _
      split_ifs <;> ring
    have ht1 : (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d u else 0)) = 2 * S2 := by
      have : ∀ u : V, (∑ w : V, (if G.Adj u w then 2 * d u else 0)) =
          2 * d u * ∑ w : V, (if G.Adj u w then (1 : ℤ) else 0) := by
        intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; split_ifs <;> ring
      simp_rw [this, h1]
      dsimp only [S2]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    have ht2 : (∑ u : V, ∑ w : V, (if G.Adj u w then 2 * d w else 0)) = 2 * S2 := by
      rw [Finset.sum_comm]
      have : ∀ w : V, (∑ u : V, (if G.Adj u w then 2 * d w else 0)) =
          2 * d w * ∑ u : V, (if G.Adj w u then (1 : ℤ) else 0) := by
        intro w
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        by_cases h : G.Adj u w
        · have h' : G.Adj w u := h.symm
          simp [h, h']
        · have h' : ¬ G.Adj w u := fun hwu => h hwu.symm
          simp [h, h']
      simp_rw [this, h1]
      dsimp only [S2]
      have hsq : ∑ w : V, 2 * d w * d w = 2 * ∑ w : V, d w ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      exact hsq
    have ht3 : (1 - n) * ∑ u : V, ∑ w : V, (if G.Adj u w then (1 : ℤ) else 0) =
        (1 - n) * D := by
      simp_rw [h1]; rfl
    rw [hsplit_adj, ht1, ht2, ht3]
    ring
  rw [hsplit_pair, hall_eval, hadj_eval] at hsum_pair
  have hpoly :
      ∑ z : V, ((3 * d z - n) * (2 * d z - n)) = 6 * S2 - 5 * n * D + n ^ 3 := by
    have hterm : ∀ z : V, (3 * d z - n) * (2 * d z - n) =
        6 * d z ^ 2 + (-5 * n) * d z + n ^ 2 := fun z => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change 6 * S2 + (-5 * n) * D + n * n ^ 2 = _
    ring
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun z _ => Nat.cast_nonneg _)
  change 0 < ∑ z : V, (3 * d z - n) * (2 * d z - n)
  rw [hpoly]
  linarith

/-- From `caseB_sum_deg_ineq`, at least one vertex `z` satisfies `3 * deg(z) < n`. -/
theorem caseB_exists_deg_lt_third {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hNonempty : Nonempty V)
    (hCaseB : ∀ u w : V, ¬ G.Adj u w →
      2 * (G.neighborFinset u ∪ G.neighborFinset w).card < Fintype.card V) :
    ∃ z : V, 3 * (G.neighborFinset z).card < Fintype.card V := by
  have hpos := caseB_sum_deg_ineq G hTF hNonempty hCaseB
  by_contra! hge
  have hle : ∑ z : V,
      ((3 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ)) *
        (2 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro z _
    have h1 : (0 : ℤ) ≤ 3 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ) := by
      have := hge z
      omega
    have h2 : 2 * ((G.neighborFinset z).card : ℤ) - (Fintype.card V : ℤ) < 0 := by
      have hz := hCaseB z z (G.loopless.irrefl z)
      rw [Finset.union_idempotent] at hz
      omega
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2.le
  omega

private theorem neighborhood_completion_cost {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (u w : V) (J : Finset V) (hJ : J ⊆ G.neighborFinset w \ G.neighborFinset u) :
    (G.induce ((G.neighborFinset u ∪ J : Finset V) : Set V)).edgeSet.ncard =
      ∑ z ∈ J, ((G.neighborFinset u).filter (G.Adj z)).card := by
  let X := G.neighborFinset u
  have hd : Disjoint X J := disjoint_left.mpr fun z hzX hzJ => (mem_sdiff.mp (hJ hzJ)).2 hzX
  have hIX := neighborFinset_isIndepSet G hTF u
  have hIJ : G.IsIndepSet (J : Set V) :=
    (neighborFinset_isIndepSet G hTF w).mono (coe_subset.mpr (hJ.trans sdiff_subset))
  have hX (x) (hx : x ∈ X) (y) (hy : y ∈ X) : ¬ G.Adj x y :=
    fun ha => hIX hx hy ha.ne ha
  have hY (x) (hx : x ∈ J) (y) (hy : y ∈ J) : ¬ G.Adj x y :=
    fun ha => hIJ hx hy ha.ne ha
  have hcount := OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G (X ∪ J)
  rw [OMA.R_Erdos128_erdos_128_R3.sum_adj_union_indep G hd hX] at hcount
  have hzero : (∑ z ∈ J, (J.filter (G.Adj z)).card) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y hy => hY z hz y hy
  rw [hzero, add_zero] at hcount
  change (G.induce ((X ∪ J : Finset V) : Set V)).edgeSet.ncard =
    ∑ z ∈ J, (X.filter (G.Adj z)).card
  omega

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H2 := by
  classical
  intro caseA caseB
  apply maximal_higher_chromatic_reduction
  intro V _ G hTF h4 hmax hcol hexp htau hrob
  by_contra hbad
  have hdense (S : Set V) (hsize : 2 * S.ncard + 1 ≥ Fintype.card V) :
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 :=
    lt_of_not_ge fun hsmall => hbad ⟨S, hsize, hsmall⟩
  have halpha := IndependenceBound.five_mul_indep_lt_two_mul_card G hTF hdense
  have hn : Nonempty V := by
    have h := halpha (∅ : Set V) (by simp)
    apply Fintype.card_pos_iff.mp
    omega
  by_cases hA : ∃ u w : V, ¬ G.Adj u w ∧
      Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card
  · apply hbad
    refine caseA V G hTF h4 hmax hcol halpha hexp htau hrob hA ?_
    intro u w J hJ hsize
    have hd : Disjoint (G.neighborFinset u) J := disjoint_left.mpr fun z hzU hzJ =>
      (mem_sdiff.mp (hJ hzJ)).2 hzU
    have hsize' : 2 * ((G.neighborFinset u ∪ J : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
      rwa [Set.ncard_coe_finset, card_union_of_disjoint hd]
    simpa only [neighborhood_completion_cost G hTF u w J hJ] using hdense _ hsize'
  · push Not at hA
    exact hbad (caseB V G hTF h4 hmax hcol halpha hexp htau hrob hA
      (caseB_exists_deg_lt_third G hTF hn hA) (caseB_sum_deg_ineq G hTF hn hA))

end OMA.R_Erdos128_erdos_128_R3_H2_R3
