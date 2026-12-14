import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1

private lemma even_bad (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (f : Fin 25 → Bool) :
    ∃ k : ℕ, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) = k + k := by
  let a (i j : Fin 25) := if G.Adj i j ∧ f i = f j ∧ i < j then (1:ℕ) else 0
  have pair (i j : Fin 25) :
      (if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) = a i j + a j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [a, h, h.not_gt]
    · simp [a]
    · simp [a, h, h.not_gt, G.adj_comm (u := j) (v := i), eq_comm (a := f j)]
  refine ⟨∑ i, ∑ j, a i j, ?_⟩
  simp_rw [pair, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

-- If no 25-edge deletion works, every small test cut forces an independent set
-- outside it. Each extra edge of gain forces another independent vertex.
set_option maxHeartbeats 1500000 in
private lemma obstruction (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (fail : ¬ ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50 : ℕ))
    (S : Finset (Fin 25)) (p : Fin 25 → Bool) :
    ∃ D ⊆ Sᶜ, G.IsIndepSet (D : Set (Fin 25)) ∧
      (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (if p i = p j then (-1:ℤ) else 1) else 0) +
        2 * ((Sᶜ.card : ℤ) - D.card) + 104 ≤ 2 * (G.edgeFinset.card : ℤ) := by
  -- The signed weight is positive for cut edges and negative for uncut edges.
  let wt (f : (Fin 25) → Bool) (x y : (Fin 25)) : ℤ :=
    if G.Adj x y then (if f x = f y then -1 else 1) else 0

  let score (S : Finset (Fin 25)) (f : (Fin 25) → Bool) : ℤ :=
    ∑ x ∈ S, ∑ y ∈ S, wt f x y

  -- At least one of the two relative orientations preserves both internal gains.
  have join_cut (A B : Finset (Fin 25)) (hd : Disjoint A B) (f g : (Fin 25) → Bool) :
      ∃ h, score A f + score B g ≤ score (A ∪ B) h := by
    let h (b : Bool) (x : (Fin 25)) := if x ∈ A then f x else if b then g x else !(g x)
    have both : score (A ∪ B) (h true) + score (A ∪ B) (h false) =
        2 * score A f + 2 * score B g := by
      let w (x y : (Fin 25)) := wt (h true) x y + wt (h false) x y
      have ha (x : (Fin 25)) (hx : x ∈ A) :
          (∑ y ∈ A ∪ B, w x y) = 2 * ∑ y ∈ A, wt f x y := by
        rw [sum_union hd, mul_sum, ← add_zero (∑ y ∈ A, 2 * wt f x y)]
        congr 1
        · refine sum_congr rfl fun y hy => ?_
          rw [two_mul]
          simp [w, wt, h, hx, hy]
        · refine sum_eq_zero fun y hy => ?_
          have hya := disjoint_left.mp hd.symm hy
          cases ex : f x <;> cases ey : g y <;> by_cases he : G.Adj x y <;>
            simp [w, wt, h, hx, hya, ex, ey, he]
      have hb (x : (Fin 25)) (hx : x ∈ B) :
          (∑ y ∈ A ∪ B, w x y) = 2 * ∑ y ∈ B, wt g x y := by
        have hxa := disjoint_left.mp hd.symm hx
        rw [sum_union hd, mul_sum, ← zero_add (∑ y ∈ B, 2 * wt g x y)]
        congr 1
        · refine sum_eq_zero fun y hy => ?_
          cases ex : g x <;> cases ey : f y <;> by_cases he : G.Adj x y <;>
            simp [w, wt, h, hxa, hy, ex, ey, he]
        · refine sum_congr rfl fun y hy => ?_
          have hya := disjoint_left.mp hd.symm hy
          rw [two_mul]
          simp [w, wt, h, hxa, hya]
      unfold score
      rw [← sum_add_distrib, sum_union hd, mul_sum, mul_sum]
      simp_rw [← sum_add_distrib]
      exact congrArg₂ (· + ·) (sum_congr rfl ha) (sum_congr rfl hb)
    by_cases e : score A f + score B g ≤ score (A ∪ B) (h true)
    · exact ⟨_, e⟩
    · exact ⟨h false, by omega⟩

  have star_score (ht : G.CliqueFree 3) (x : (Fin 25)) (L : Finset (Fin 25))
      (hl : ∀ y ∈ L, G.Adj x y) :
      ∃ f, score (insert x L) f = 2 * (L.card : ℤ) := by
    let f (z : (Fin 25)) := decide (z = x)
    have hn : x ∉ L := fun hx => (hl x hx).ne rfl
    have row (y : (Fin 25)) (hy : y ∈ L) : (∑ z ∈ insert x L, wt f y z) = 1 := by
      have zero : (∑ z ∈ L, wt f y z) = 0 := by
        refine sum_eq_zero fun z hz => ?_
        have he : ¬ G.Adj y z := fun e =>
          ht _ (is3Clique_triple_iff.mpr ⟨hl y hy, hl z hz, e⟩)
        simp [wt, he]
      rw [sum_insert hn, zero]
      simp [wt, (hl y hy).symm, f, (hl y hy).ne.symm]
    have first : (∑ y ∈ L, wt f x y) = ∑ _y ∈ L, (1 : ℤ) := by
      refine sum_congr rfl fun y hy => ?_
      simp [wt, hl y hy, f, (hl y hy).ne.symm]
    refine ⟨f, ?_⟩
    unfold score
    rw [sum_insert hn, sum_insert hn, first, sum_congr rfl row]
    simp [wt, two_mul]


  -- Remove closed neighbourhoods. Their centres are pairwise nonadjacent.
  have peel (ht : G.CliqueFree 3) (S : Finset (Fin 25)) :
      ∃ D ⊆ S, G.IsIndepSet (D : Set (Fin 25)) ∧
        ∃ f, 2 * ((S.card : ℤ) - D.card) ≤ score S f := by
    induction S using Finset.strongInductionOn
    · rename_i S ih
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact ⟨∅, Subset.rfl, by simp [isIndepSet_iff], fun _ => false, by simp [score]⟩
      let L := S.filter (G.Adj x)
      let A := insert x L
      let B := S \ A
      have ha : A ⊆ S := insert_subset hx (filter_subset _ _)
      have hxa : x ∈ A := mem_insert_self _ _
      have hb : B ⊆ S := sdiff_subset
      have hxb : x ∉ B := fun h => (mem_sdiff.mp h).2 hxa
      have hlt : B ⊂ S := ⟨hb, fun e => hxb (e hx)⟩
      obtain ⟨D, hd, hind, f, hf⟩ := ih B hlt
      have hfree (y : (Fin 25)) (hy : y ∈ D) : ¬ G.Adj x y := by
        intro he
        exact (mem_sdiff.mp (hd hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hb (hd hy), he⟩))
      have hi : G.IsIndepSet ((insert x D : Finset (Fin 25)) : Set (Fin 25)) := by
        rw [isIndepSet_iff] at hind ⊢
        intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hiD <;> rcases mem_insert.mp hj with rfl | hjD
        · exact absurd rfl hij
        · exact hfree _ hjD
        · exact fun he => hfree _ hiD he.symm
        · exact hind hiD hjD hij
      obtain ⟨g, hg⟩ := star_score ht x L (fun _ hy => (mem_filter.mp hy).2)
      obtain ⟨c, hc⟩ := join_cut A B disjoint_sdiff_self_left.symm g f
      have hu : A ∪ B = S := union_sdiff_of_subset ha
      have hcard := card_union_of_disjoint (show Disjoint A B from disjoint_sdiff_self_left.symm)
      rw [hu] at hcard hc
      have hca : A.card = L.card + 1 := card_insert_of_notMem
        (show x ∉ L from fun h => (mem_filter.mp h).2.ne rfl)
      change score A g = _ at hg
      refine ⟨insert x D, insert_subset hx (hd.trans hb), hi, c, ?_⟩
      rw [card_insert_of_notMem (show x ∉ D from fun h => hxb (hd h))]
      omega

  have total_score (f : Fin 25 → Bool) :
      score univ f = 2 * (G.edgeFinset.card : ℤ) -
        2 * ↑(∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) := by
    have hrow (i : Fin 25) : (∑ j, if G.Adj i j then (1:ℕ) else 0) = G.degree i := by
      rw [← sum_filter, ← G.neighborFinset_eq_filter]
      simp
    have hs : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
      simp_rw [hrow]
      exact G.sum_degrees_eq_twice_card_edges
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, ← hs]
    simp only [score, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j <;> by_cases c : f i = f j <;> norm_num [wt, e, c]



  obtain ⟨D, hD, hi, g, hg⟩ := peel ht Sᶜ
  obtain ⟨f, hf⟩ := join_cut S Sᶜ disjoint_compl_right p g
  rw [union_compl, total_score] at hf
  obtain ⟨k, hk⟩ := even_bad G f
  have large : 50 < (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) :=
    lt_of_not_ge (fun e => fail ⟨f, e⟩)
  refine ⟨D, hD, hi, ?_⟩
  change score S p + _ + _ ≤ _
  omega

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    63 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 80 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    (∀ S : Finset (Fin 25), S.card ≤ 16 → ∀ p : Fin 25 → Bool,
      ∃ D ⊆ Sᶜ, G.IsIndepSet (D : Set (Fin 25)) ∧
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (if p i = p j then (-1:ℤ) else 1) else 0) +
          2 * ((Sᶜ.card : ℤ) - D.card) + 104 ≤ 2 * (G.edgeFinset.card : ℤ)) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    81 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    (∀ S : Finset (Fin 25), S.card ≤ 16 → ∀ p : Fin 25 → Bool,
      ∃ D ⊆ Sᶜ, G.IsIndepSet (D : Set (Fin 25)) ∧
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (if p i = p j then (-1:ℤ) else 1) else 0) +
          2 * ((Sᶜ.card : ℤ) - D.card) + 104 ≤ 2 * (G.edgeFinset.card : ℤ)) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2.H1 := by
  intro low high G ht hdeg hcycle _ hmax hi
  by_contra fail
  have test := obstruction G ht fail
  obtain ⟨D, _, hd, bound⟩ := test ∅ (fun _ => false)
  simp only [sum_empty, compl_empty, card_univ, Fintype.card_fin] at bound
  have cap := hi D hd
  have lower : 63 ≤ G.edgeFinset.card := by omega
  by_cases h : G.edgeFinset.card ≤ 80
  · exact fail (low G ht hdeg hcycle lower h hi (fun S _ => test S))
  · exact fail (high G ht hdeg hcycle (by omega) hmax hi (fun S _ => test S))

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1
