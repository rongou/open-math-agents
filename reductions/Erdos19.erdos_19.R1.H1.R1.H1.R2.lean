import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1
import Mathlib

/-!
# Colouring triples and pairs on thirteen points

For at most 32 blocks and at most one block of size four or five, count
the covered pairs and the blocks through each point. A four-point block
gives four independent odd-degree points in the pair graph. A five-point
block gives an even graph with at most eleven edges. Disjoint triples are paired by Tutte's theorem. An intersecting family
has at most seven members, and every subfamily of at least nineteen
triples has a connected disjointness graph. Greedy extension and a Hall
matching colour all pair subfamilies having at most one point of degree
at least four after repeated greedy deletion. Four-cycle deletion also
removes any quadrilateral whose four edges each have as many allowed
colours as neighbouring edges. A finite list-colouring argument also
handles two adjacent centres with five common neighbours. Prescribing a
colour on one edge of a six-edge star settles the mixed degrees, leaving
at least three points of degree four in any irreducible case. Eleven graph-polynomial certificates prove the required list colourings, with transport
to arbitrary point labels. The two inputs are the remaining orders and block
shapes, and the structural identification of the last pair graphs. Written arguments for the edge colourings appear in desk
notes 755986, 758316, 761922, 763616 and 763661.

Credit: @Katsurado
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2

open Finset
open scoped Classical

/-- The remaining orders, block sizes and block counts. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (n ≤ 12 ∨ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card))) →
    (n ≤ 12 ∨ 33 ≤ L.card ∨ (∃ b ∈ L, 6 ≤ b.card) ∨
      2 ≤ (L.filter (fun b => 4 ≤ b.card)).card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The remaining purely structural step identifies an irreducible pair graph from its degrees. -/
def H2 : Prop := ∀ (P S : Finset (Finset (Fin 13))),
    (∀ e ∈ P, e.card = 2) → P.card ≤ 11 →
    (9 < P.card → ∀ z : Fin 13, ¬ Odd ((P.filter (fun e => z ∈ e)).card)) →
    S ⊆ P →
    (∀ x y : Fin 13, x ≠ y → ({x,y} : Finset (Fin 13)) ∈ S →
      3 ≤ (S.filter (fun b => x ∈ b)).card / 2 + (S.filter (fun b => y ∈ b)).card / 2) →
    3 ≤ ((Finset.univ : Finset (Fin 13)).filter (fun x => 4 ≤ (S.filter (fun b => x ∈ b)).card)).card →
    ∃ E : List (ℕ × ℕ), E ∈ ([
      [(0,1), (0,3), (0,4), (0,5), (1,3), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,5), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,5), (3,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
    ] : List (List (ℕ × ℕ))) ∧
      ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
        ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x,y}

lemma pair_sets_disjoint (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
  classical
  intro a ha b hb hab
  change Disjoint (a.powersetCard 2) (b.powersetCard 2)
  rw [Finset.disjoint_left]
  intro p hpa hpb
  obtain ⟨hsa, hcard⟩ := Finset.mem_powersetCard.mp hpa
  have hsb := (Finset.mem_powersetCard.mp hpb).1
  have hle := Finset.card_le_card (Finset.subset_inter hsa hsb)
  have hcap := lin a ha b hb hab
  omega

lemma pair_weight_sum (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (∑ b ∈ L, b.card.choose 2) = 78 := by
  classical
  have hdisj := pair_sets_disjoint L lin
  have hunion : L.biUnion (fun b => b.powersetCard 2) =
      (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩
    · intro hp
      have hcard := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨b, hb, hx, hy⟩ := cover x y hxy
      refine Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩
      rw [heq]
      exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  calc
    _ = (L.biUnion (fun b => b.powersetCard 2)).card := by
      simp only [Finset.card_biUnion hdisj, Finset.card_powersetCard]
    _ = ((Finset.univ : Finset (Fin 13)).powersetCard 2).card := congrArg Finset.card hunion
    _ = 78 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] <;> decide

lemma pair_total (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (L.filter (fun b => b.card = 2)).card +
      3 * (L.filter (fun b => b.card = 3)).card +
      6 * (L.filter (fun b => b.card = 4)).card = 78 := by
  classical
  let weight (k : ℕ) (b : Finset (Fin 13)) : ℕ := if b.card = k then 1 else 0
  have hcount (k : ℕ) : (∑ b ∈ L, weight k b) = (L.filter (fun b => b.card = k)).card := by
    simp [weight, Finset.sum_boole]
  calc
    _ = ∑ b ∈ L, (weight 2 b + 3 * weight 3 b + 6 * weight 4 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
    _ = ∑ b ∈ L, b.card.choose 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨hlo, hhi⟩ := sizes b hb
      have cases' : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
      rcases cases' with h | h | h <;> simp [weight, h] <;> decide
    _ = 78 := pair_weight_sum L lin cover

lemma pair_total_five (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) :
    (L.filter (fun b => b.card = 2)).card +
      3 * (L.filter (fun b => b.card = 3)).card +
      10 * (L.filter (fun b => b.card = 5)).card = 78 := by
  classical
  let weight (k : ℕ) (b : Finset (Fin 13)) : ℕ := if b.card = k then 1 else 0
  have hcount (k : ℕ) : (∑ b ∈ L, weight k b) = (L.filter (fun b => b.card = k)).card := by
    simp [weight, Finset.sum_boole]
  calc
    _ = ∑ b ∈ L, (weight 2 b + 3 * weight 3 b + 10 * weight 5 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
    _ = ∑ b ∈ L, b.card.choose 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rcases sizes b hb with h | h | h <;> simp [weight, h] <;> decide
    _ = 78 := pair_weight_sum L lin cover

lemma point_weight_sum (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    (∑ b ∈ L.filter (fun a => x ∈ a), (b.erase x).card) = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase x) := by
    intro a ha b hb hab
    change Disjoint (a.erase x) (b.erase x)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hcap := lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    exact (Finset.mem_erase.mp hya).1 (Finset.card_le_one.mp hcap y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hya).2, (Finset.mem_erase.mp hyb).2⟩)
      x (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
  have hunion : S.biUnion (fun b => b.erase x) = (Finset.univ : Finset (Fin 13)).erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyb).1, Finset.mem_univ y⟩
    · intro hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      obtain ⟨b, hb, hxb, hyb⟩ := cover x y hyx.symm
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩,
        Finset.mem_erase.mpr ⟨hyx, hyb⟩⟩
  calc
    _ = (S.biUnion (fun b => b.erase x)).card := (Finset.card_biUnion hdisj).symm
    _ = 12 := by rw [hunion]; simp

lemma point_tally (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => b.card = 3)).filter (fun b => x ∈ b)).card +
      3 * ((L.filter (fun b => b.card = 4)).filter (fun b => x ∈ b)).card = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  let f (n : ℕ) (b : Finset (Fin 13)) := if b.card = n then (1 : ℕ) else 0
  have hcount (n : ℕ) :
      ((L.filter (fun b => b.card = n)).filter (fun b => x ∈ b)).card =
        ∑ b ∈ S, f n b := by
    have hswap : (L.filter (fun b => b.card = n)).filter (fun b => x ∈ b) =
        S.filter (fun b => b.card = n) := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [hswap]
    exact Finset.card_filter _ _
  rw [hcount 2, hcount 3, hcount 4]
  calc
    _ = ∑ b ∈ S, (f 2 b + 2 * f 3 b + 3 * f 4 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbL, hxb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hmin, hmax⟩ := sizes b hbL
      have hcases : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
      rw [Finset.card_erase_of_mem hxb]
      rcases hcases with h | h | h <;> simp [f, h]
    _ = 12 := point_weight_sum L lin cover x

lemma point_tally_five (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => b.card = 3)).filter (fun b => x ∈ b)).card +
      4 * ((L.filter (fun b => b.card = 5)).filter (fun b => x ∈ b)).card = 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  let f (n : ℕ) (b : Finset (Fin 13)) := if b.card = n then (1 : ℕ) else 0
  have hcount (n : ℕ) :
      ((L.filter (fun b => b.card = n)).filter (fun b => x ∈ b)).card =
        ∑ b ∈ S, f n b := by
    have hswap : (L.filter (fun b => b.card = n)).filter (fun b => x ∈ b) =
        S.filter (fun b => b.card = n) := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [hswap]
    exact Finset.card_filter _ _
  rw [hcount 2, hcount 3, hcount 5]
  calc
    _ = ∑ b ∈ S, (f 2 b + 2 * f 3 b + 4 * f 5 b) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbL, hxb⟩ := Finset.mem_filter.mp hb
      rw [Finset.card_erase_of_mem hxb]
      rcases sizes b hbL with h | h | h <;> simp [f, h]
    _ = 12 := point_weight_sum L lin cover x

lemma point_budget (L : Finset (Finset (Fin 13)))
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (x : Fin 13) :
    ((L.filter (fun b => b.card = 2)).filter (fun b => x ∈ b)).card +
      2 * ((L.filter (fun b => 3 ≤ b.card)).filter (fun b => x ∈ b)).card ≤ 12 := by
  classical
  let S := L.filter (fun b => x ∈ b)
  have count (p : Finset (Fin 13) → Prop) [DecidablePred p] :
      ((L.filter p).filter (fun b => x ∈ b)).card = ∑ b ∈ S, (if p b then 1 else 0 : ℕ) := by
    have swap : (L.filter p).filter (fun b => x ∈ b) = S.filter p := by
      ext b
      simp [S, and_assoc, and_left_comm, and_comm]
    rw [swap]
    exact Finset.card_filter _ _
  rw [count (fun b => b.card = 2), count (fun b => 3 ≤ b.card)]
  calc
    _ = ∑ b ∈ S, ((if b.card = 2 then 1 else 0) + 2 * (if 3 ≤ b.card then 1 else 0) : ℕ) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ∑ b ∈ S, (b.erase x).card := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2]
      by_cases he : b.card = 2
      · simp [he]
      · by_cases ht : 3 ≤ b.card <;> simp [he, ht] <;> omega
    _ = 12 := point_weight_sum L lin cover x

lemma small_geometry : ∀ L : Finset (Finset (Fin 13)),
    (∀ a ∈ L, 2 ≤ a.card ∧ a.card ≤ 4) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b) →
    L.card ≤ 32 → (L.filter (fun b => b.card = 4)).card ≤ 1 →
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∧ (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧
      21 ≤ T.card ∧ T.card ≤ 26 ∧ ((L.filter (fun b => b.card = 4)).Nonempty → T.card ≤ 22) := by
  classical
  intro L sizes lin cover hL hq
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => b.card = 4)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4) ∧ (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧
    21 ≤ T.card ∧ T.card ≤ 26 ∧ (Q.Nonempty → T.card ≤ 22)
  change Q.card ≤ 1 at hq
  have total : P.card + 3 * T.card + 6 * Q.card = 78 := pair_total L sizes lin cover
  have tally (x : Fin 13) : (P.filter (fun e => x ∈ e)).card +
      2 * (T.filter (fun e => x ∈ e)).card + 3 * (Q.filter (fun e => x ∈ e)).card = 12 :=
    point_tally L sizes lin cover x
  have count : P.card + T.card + Q.card = L.card := by
    calc
      _ = ∑ b ∈ L, ((if b.card = 2 then 1 else 0) + (if b.card = 3 then 1 else 0) +
          (if b.card = 4 then 1 else 0) : ℕ) := by
        simp [P, T, Q, Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _b ∈ L, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        obtain ⟨hlo, hhi⟩ := sizes b hb
        have hc : b.card = 2 ∨ b.card = 3 ∨ b.card = 4 := by omega
        rcases hc with h | h | h <;> simp [h]
      _ = L.card := by simp
  have hp : P.card ≤ 9 := by by_cases h0 : Q.card = 0 <;> omega
  have htlo : 21 ≤ T.card := by omega
  have hthi : T.card ≤ 26 := by omega
  by_cases hn : Q.Nonempty
  · obtain ⟨b, hb⟩ := hn
    have hbL : b ∈ L ∧ b.card = 4 := Finset.mem_filter.mp hb
    have hQ : Q = {b} := by
      ext a
      rw [Finset.mem_singleton]
      exact ⟨fun ha => Finset.card_le_one.mp hq a ha b hb, fun h => h.symm ▸ hb⟩
    have hq1 : Q.card = 1 := by simp [hQ]
    have hV : V = b := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        by_contra hxb
        have h0 : (Q.filter (fun e => x ∈ e)).card = 0 := by simp [hQ, hxb]
        have hd := tally x
        rw [h0] at hd
        omega
      · intro hx
        have h1 : (Q.filter (fun e => x ∈ e)).card = 1 := by
          simp only [hQ, Finset.filter_singleton, if_pos hx, Finset.card_singleton]
        have hd := tally x
        rw [h1] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, 4 - (T.filter (fun e => x ∈ e)).card, ?_⟩
        omega
    have meet (e : Finset (Fin 13)) (he : e ∈ P) : (e ∩ b).card ≤ 1 := by
      have heL : e ∈ L ∧ e.card = 2 := Finset.mem_filter.mp he
      apply lin e heL.1 b hbL.1
      intro heq
      have hh := heL.2
      rw [heq, hbL.2] at hh
      omega
    have hsub : b ⊆ P.biUnion (fun e => e ∩ b) := by
      intro x hx
      have hxV : x ∈ V := by rwa [hV]
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hxV).2
      have hpos : 0 < (P.filter (fun e => x ∈ e)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨heP, hxe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨e, heP, Finset.mem_inter.mpr ⟨hxe, hx⟩⟩
    have hfour : 4 ≤ P.card := calc
      4 = b.card := hbL.2.symm
      _ ≤ (P.biUnion (fun e => e ∩ b)).card := Finset.card_le_card hsub
      _ ≤ P.card * 1 := Finset.card_biUnion_le_card_mul P (fun e => e ∩ b) 1 meet
      _ = P.card := Nat.mul_one _
    rw [hV]
    exact ⟨hp, Or.inr hbL.2, meet, htlo, hthi, fun _ => by omega⟩
  · have hQ : Q = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hn ⟨a, ha⟩).elim
      · simp
    have hV : V = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        have hd := tally x
        rw [hQ] at hd
        simp at hd
        exact False.elim (by omega)
      · simp
    rw [hV]
    exact ⟨hp, Or.inl (by simp), by simp, htlo, hthi, fun h => (hn h).elim⟩

lemma five_geometry (L : Finset (Finset (Fin 13)))
    (sizes : ∀ a ∈ L, a.card = 2 ∨ a.card = 3 ∨ a.card = 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (small : L.card ≤ 32) (one : (L.filter (fun b => b.card = 5)).card = 1) :
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    P.card ≤ 11 ∧ V.card = 0 ∧ 19 ≤ T.card ∧ T.card ≤ 22 := by
  classical
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => b.card = 5)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change P.card ≤ 11 ∧ V.card = 0 ∧ 19 ≤ T.card ∧ T.card ≤ 22
  change Q.card = 1 at one
  have total : P.card + 3 * T.card + 10 * Q.card = 78 := pair_total_five L sizes lin cover
  have count : P.card + T.card + Q.card = L.card := by
    calc
      _ = ∑ b ∈ L, ((if b.card = 2 then 1 else 0) + (if b.card = 3 then 1 else 0) +
          (if b.card = 5 then 1 else 0) : ℕ) := by
        simp [P, T, Q, Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _b ∈ L, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rcases sizes b hb with h | h | h <;> simp [h]
      _ = L.card := by simp
  have hV : V = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
      have hd : (P.filter (fun e => x ∈ e)).card +
          2 * (T.filter (fun e => x ∈ e)).card + 4 * (Q.filter (fun e => x ∈ e)).card = 12 :=
        point_tally_five L sizes lin cover x
      exact False.elim (by omega)
    · simp
  have ht : 19 ≤ T.card := by omega
  exact ⟨by omega, by simp [hV], ht, by omega⟩

lemma block_geometry (L : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 5)
    (lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ x y : Fin 13, x ≠ y → ∃ b ∈ L, x ∈ b ∧ y ∈ b)
    (small : L.card ≤ 32) (one : (L.filter (fun b => 4 ≤ b.card)).card ≤ 1) :
    let P := L.filter (fun b => b.card = 2)
    let T := L.filter (fun b => b.card = 3)
    let Q := L.filter (fun b => 4 ≤ b.card)
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
    ((P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4)) ∨ (P.card ≤ 11 ∧ V.card = 0)) ∧
      (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧ 19 ≤ T.card ∧ T.card ≤ 26 ∧
      (Q.Nonempty → T.card ≤ 22) := by
  classical
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => 4 ≤ b.card)
  let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun b => x ∈ b)).card))
  change ((P.card ≤ 9 ∧ (V.card = 0 ∨ V.card = 4)) ∨ (P.card ≤ 11 ∧ V.card = 0)) ∧
    (∀ e ∈ P, (e ∩ V).card ≤ 1) ∧ 19 ≤ T.card ∧ T.card ≤ 26 ∧ (Q.Nonempty → T.card ≤ 22)
  change Q.card ≤ 1 at one
  by_cases hex : ∃ b ∈ L, b.card = 5
  · obtain ⟨b, hb, hfive⟩ := hex
    have hbQ : b ∈ Q := Finset.mem_filter.mpr ⟨hb, by omega⟩
    have sizes5 (a : Finset (Fin 13)) (ha : a ∈ L) :
        a.card = 2 ∨ a.card = 3 ∨ a.card = 5 := by
      by_cases hlarge : 4 ≤ a.card
      · have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨ha, hlarge⟩
        have heq := Finset.card_le_one.mp one a haQ b hbQ
        exact Or.inr (Or.inr (by rw [heq, hfive]))
      · have hlo := (sizes a ha).1
        omega
    have hsingle : L.filter (fun a => a.card = 5) = {b} := by
      ext a
      rw [Finset.mem_singleton]
      constructor
      · intro ha
        obtain ⟨haL, ha5⟩ := Finset.mem_filter.mp ha
        have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨haL, by omega⟩
        exact Finset.card_le_one.mp one a haQ b hbQ
      · rintro rfl
        exact Finset.mem_filter.mpr ⟨hb, hfive⟩
    have one5 : (L.filter (fun a => a.card = 5)).card = 1 := by simp [hsingle]
    obtain ⟨hp, hv, htlo, hthi⟩ := five_geometry L sizes5 lin cover small one5
    change P.card ≤ 11 at hp
    change V.card = 0 at hv
    change 19 ≤ T.card at htlo
    change T.card ≤ 22 at hthi
    have hVempty : V = ∅ := Finset.card_eq_zero.mp hv
    exact ⟨Or.inr ⟨hp, hv⟩, by simp [hVempty], htlo, by omega, fun _ => hthi⟩
  · have sizes4 (a : Finset (Fin 13)) (ha : a ∈ L) : 2 ≤ a.card ∧ a.card ≤ 4 := by
      obtain ⟨hlo, hhi⟩ := sizes a ha
      have hne : a.card ≠ 5 := fun h => hex ⟨a, ha, h⟩
      exact ⟨hlo, by omega⟩
    have hQ : Q = L.filter (fun a => a.card = 4) := by
      ext a
      simp only [Q, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hlarge⟩
        have hle := (sizes4 a ha).2
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hfour⟩
        exact ⟨ha, by omega⟩
    have one4 : (L.filter (fun a => a.card = 4)).card ≤ 1 := hQ ▸ one
    obtain ⟨hp, hv, hmeet, htlo, hthi, hbound⟩ := small_geometry L sizes4 lin cover small one4
    change 21 ≤ T.card at htlo
    exact ⟨Or.inl ⟨hp, hv⟩, hmeet, by omega, hthi, fun h => hbound (hQ ▸ h)⟩

lemma color_large_parts (O T Q : Finset (Finset (Fin 13))) (hU : O = T ∪ Q)
    (hdis : Disjoint T Q) (hq : Q.card ≤ 1) (c : Finset (Fin 13) → Fin 13)
    (hproper : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (hcap : ∀ k, (T.filter (fun b => c b = k)).card ≤ 2)
    (hreserve : Q.Nonempty → ∀ a ∈ T, c a ≠ (12 : Fin 13)) :
    ∃ f : Finset (Fin 13) → Fin 13,
      (∀ a ∈ O, ∀ b ∈ O, a ≠ b → (a ∩ b).Nonempty → f a ≠ f b) ∧
      ∀ k, (O.filter (fun b => f b = k)).card ≤ 2 := by
  classical
  subst O
  by_cases hQ : Q.Nonempty
  · let f : Finset (Fin 13) → Fin 13 := fun a => if a ∈ T then c a else 12
    have outside {a : Finset (Fin 13)} (ha : a ∈ Q) : a ∉ T :=
      fun ht => Finset.disjoint_left.mp hdis ht ha
    refine ⟨f, ?_, ?_⟩
    · intro a ha b hb hab hi
      rcases Finset.mem_union.mp ha with hat | haq <;>
        rcases Finset.mem_union.mp hb with hbt | hbq
      · simpa only [f, if_pos hat, if_pos hbt] using hproper a hat b hbt hab hi
      · simpa only [f, if_pos hat, if_neg (outside hbq)] using hreserve hQ a hat
      · simpa only [f, if_neg (outside haq), if_pos hbt] using (hreserve hQ b hbt).symm
      · exact (hab (Finset.card_le_one.mp hq a haq b hbq)).elim
    · intro k
      by_cases hk : k = (12 : Fin 13)
      · subst k
        have hsub : (T ∪ Q).filter (fun b => f b = 12) ⊆ Q := by
          intro b hb
          obtain ⟨hbU, hcol⟩ := Finset.mem_filter.mp hb
          rcases Finset.mem_union.mp hbU with ht | hmem
          · have heq : c b = 12 := by simpa only [f, if_pos ht] using hcol
            exact (hreserve hQ b ht heq).elim
          · exact hmem
        exact (Finset.card_le_card hsub).trans (hq.trans (by decide))
      · have hsub : (T ∪ Q).filter (fun b => f b = k) ⊆ T.filter (fun b => c b = k) := by
          intro b hb
          obtain ⟨hbU, hcol⟩ := Finset.mem_filter.mp hb
          rcases Finset.mem_union.mp hbU with ht | hmem
          · exact Finset.mem_filter.mpr ⟨ht, by simpa only [f, if_pos ht] using hcol⟩
          · have heq : (12 : Fin 13) = k := by
              simpa only [f, if_neg (outside hmem)] using hcol
            exact (hk heq.symm).elim
        exact (Finset.card_le_card hsub).trans (hcap k)
  · have hE : Q = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hQ ⟨a, ha⟩).elim
      · simp
    rw [hE, Finset.union_empty]
    exact ⟨c, hproper, hcap⟩

lemma overlap_budget (O : Finset (Finset (Fin 13))) (c : Finset (Fin 13) → Fin 13)
    (hlin : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → (a ∩ b).card ≤ 1)
    (fiber : ∀ k, (O.filter (fun b => c b = k)).card ≤ 2)
    (k l : Fin 13) (hkl : k ≠ l) :
    ((Finset.univ : Finset (Fin 13)).filter (fun x =>
      k ∈ (O.filter (fun b => x ∈ b)).image c ∧
      l ∈ (O.filter (fun b => x ∈ b)).image c)).card ≤ 4 := by
  classical
  let K := O.filter (fun b => c b = k)
  let L := O.filter (fun b => c b = l)
  let cover (a : Finset (Fin 13)) := L.biUnion (fun b => a ∩ b)
  have cover_bound (a : Finset (Fin 13)) (ha : a ∈ K) : (cover a).card ≤ 2 := by
    have hak : a ∈ O ∧ c a = k := Finset.mem_filter.mp ha
    calc
      (cover a).card ≤ ∑ b ∈ L, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ L, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbl : b ∈ O ∧ c b = l := Finset.mem_filter.mp hb
        apply hlin a hak.1 b hbl.1
        intro hab
        exact hkl (hak.2.symm.trans ((congrArg c hab).trans hbl.2))
      _ = L.card := by simp
      _ ≤ 2 := fiber l
  calc
    _ ≤ (K.biUnion cover).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxk, hxl⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨a, ha, hca⟩ := Finset.mem_image.mp hxk
      obtain ⟨b, hb, hcb⟩ := Finset.mem_image.mp hxl
      obtain ⟨haO, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbO, hxb⟩ := Finset.mem_filter.mp hb
      have haK : a ∈ K := Finset.mem_filter.mpr ⟨haO, hca⟩
      have hbL : b ∈ L := Finset.mem_filter.mpr ⟨hbO, hcb⟩
      exact Finset.mem_biUnion.mpr ⟨a, haK,
        Finset.mem_biUnion.mpr ⟨b, hbL, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
    _ ≤ K.card * 2 := Finset.card_biUnion_le_card_mul K cover 2 cover_bound
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (fiber k)
    _ = 4 := rfl

lemma triple_count_bound (T : Finset (Finset (Fin 13))) (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) : T.card ≤ 26 := by
  classical
  have sub : T.biUnion (fun a => a.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hpa).2⟩
  have total : 3 * T.card ≤ 78 := calc
    _ = ∑ _a ∈ T, (3 : ℕ) := by simp [Nat.mul_comm]
    _ = ∑ a ∈ T, (a.powersetCard 2).card := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.card_powersetCard, hsize a ha] <;> decide
    _ = (T.biUnion (fun a => a.powersetCard 2)).card :=
      (Finset.card_biUnion (pair_sets_disjoint T hlin)).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = 78 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] <;> decide
  omega

lemma triple_pencil (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (x : Fin 13) : (T.filter (fun a => x ∈ a)).card ≤ 6 := by
  classical
  let S := T.filter (fun a => x ∈ a)
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase x) := by
    intro a ha b hb hab
    change Disjoint (a.erase x) (b.erase x)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hcap := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    exact (Finset.mem_erase.mp hya).1 (Finset.card_le_one.mp hcap y
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hya).2, (Finset.mem_erase.mp hyb).2⟩)
      x (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩))
  have htotal : S.card * 2 ≤ 12 := by
    calc
      S.card * 2 = ∑ _b ∈ S, (2 : ℕ) := by simp
      _ = ∑ b ∈ S, (b.erase x).card := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨hbT, hxb⟩ := Finset.mem_filter.mp hb
        rw [Finset.card_erase_of_mem hxb, hsize b hbT]
      _ = (S.biUnion (fun b => b.erase x)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset (Fin 13)).erase x).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyb).1, Finset.mem_univ y⟩
      _ = 12 := by simp
  change S.card ≤ 6
  omega

lemma triple_meets_bound (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Finset (Fin 13)} (ha : a ∈ T) :
    (T.filter (fun b => (b ∩ a).Nonempty)).card ≤ 16 := by
  classical
  let M := T.filter (fun b => (b ∩ a).Nonempty)
  let other (x : Fin 13) := (T.filter (fun b => x ∈ b)).erase a
  have hother (x : Fin 13) (hx : x ∈ a) : (other x).card ≤ 5 := by
    have h := triple_pencil T hsize hlin x
    have ham : a ∈ T.filter (fun b => x ∈ b) := Finset.mem_filter.mpr ⟨ha, hx⟩
    change ((T.filter (fun b => x ∈ b)).erase a).card ≤ 5
    rw [Finset.card_erase_of_mem ham]
    omega
  have hsub : M.erase a ⊆ a.biUnion other := by
    intro b hb
    obtain ⟨hne, hbM⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbT, x, hxb⟩ := Finset.mem_filter.mp hbM
    obtain ⟨hx, hxa⟩ := Finset.mem_inter.mp hxb
    exact Finset.mem_biUnion.mpr ⟨x, hxa,
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hbT, hx⟩⟩⟩
  have hrest : (M.erase a).card ≤ 15 := calc
    _ ≤ (a.biUnion other).card := Finset.card_le_card hsub
    _ ≤ a.card * 5 := Finset.card_biUnion_le_card_mul a other 5 hother
    _ = 15 := by rw [hsize a ha]
  have hnon : a.Nonempty := Finset.card_pos.mp (by simp [hsize a ha])
  have haM : a ∈ M := Finset.mem_filter.mpr ⟨ha, by simpa using hnon⟩
  have hcard := Finset.card_erase_add_one haM
  change M.card ≤ 16
  omega

lemma cross_nine (T : Finset (Finset (Fin 13))) (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Finset (Fin 13)} (ha : a ∈ T) (hb : b ∈ T) (hab : Disjoint a b) :
    (T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty)).card ≤ 9 := by
  classical
  let S := T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty)
  let pick (s : Finset (Fin 13)) : Fin 13 := if h : s.Nonempty then Classical.choose h else 0
  have pick_mem {s : Finset (Fin 13)} (h : s.Nonempty) : pick s ∈ s := by
    simpa only [pick, dif_pos h] using Classical.choose_spec h
  let f (c : Finset (Fin 13)) : Fin 13 × Fin 13 := (pick (c ∩ a), pick (c ∩ b))
  have spec {c : Finset (Fin 13)} (hc : c ∈ S) :
      (f c).1 ∈ c ∧ (f c).1 ∈ a ∧ (f c).2 ∈ c ∧ (f c).2 ∈ b := by
    obtain ⟨_, hca, hcb⟩ := Finset.mem_filter.mp hc
    have hx := Finset.mem_inter.mp (pick_mem hca)
    have hy := Finset.mem_inter.mp (pick_mem hcb)
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  calc
    S.card ≤ (a.product b).card := by
      apply Finset.card_le_card_of_injOn f
      · intro c hc
        obtain ⟨_, hxa, _, hyb⟩ := spec hc
        exact Finset.mem_product.mpr ⟨hxa, hyb⟩
      · intro c hc d hd heq
        by_contra hne
        obtain ⟨hxc, hxa, hyc, hyb⟩ := spec hc
        obtain ⟨hxd, _, hyd, _⟩ := spec hd
        have he : f c = f d := heq
        have hcap := hlin c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1 hne
        have hx : (f c).1 ∈ c ∩ d := Finset.mem_inter.mpr ⟨hxc, by simpa only [he] using hxd⟩
        have hy : (f c).2 ∈ c ∩ d := Finset.mem_inter.mpr ⟨hyc, by simpa only [he] using hyd⟩
        have hxy := Finset.card_le_one.mp hcap (f c).1 hx (f c).2 hy
        exact Finset.disjoint_left.mp hab hxa (by simpa only [hxy] using hyb)
    _ = 9 := by simp [Finset.card_product, hsize a ha, hsize b hb]

lemma triple_intersecting_seven (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (allmeet : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty) :
    T.card ≤ 7 := by
  classical
  by_cases common : ∃ x : Fin 13, ∀ a ∈ T, x ∈ a
  · obtain ⟨x, hx⟩ := common
    have heq : T.filter (fun a => x ∈ a) = T := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hx a h⟩⟩
    have hdeg := triple_pencil T hsize hlin x
    rw [heq] at hdeg
    omega
  · have avoid (x : Fin 13) : ∃ g ∈ T, x ∉ g := by
      by_contra h
      apply common
      refine ⟨x, ?_⟩
      intro a ha
      by_contra hx
      exact h ⟨a, ha, hx⟩
    have uniquePair (x y : Fin 13) (hxy : x ≠ y) :
        (T.filter (fun a => x ∈ a ∧ y ∈ a)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hab
      obtain ⟨haT, hxa, hya⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hxb, hyb⟩ := Finset.mem_filter.mp hb
      exact hxy (Finset.card_le_one.mp (hlin a haT b hbT hab)
        x (Finset.mem_inter.mpr ⟨hxa, hxb⟩) y (Finset.mem_inter.mpr ⟨hya, hyb⟩))
    have degree (x : Fin 13) : (T.filter (fun a => x ∈ a)).card ≤ 3 := by
      obtain ⟨g, hg, hxg⟩ := avoid x
      let B := fun y : Fin 13 => T.filter (fun a => x ∈ a ∧ y ∈ a)
      have sub : T.filter (fun a => x ∈ a) ⊆ g.biUnion B := by
        intro a ha
        obtain ⟨haT, hxa⟩ := Finset.mem_filter.mp ha
        have hne : a ≠ g := fun h => hxg (h ▸ hxa)
        obtain ⟨y, hy⟩ := allmeet a haT g hg hne
        obtain ⟨hya, hyg⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_biUnion.mpr ⟨y, hyg, Finset.mem_filter.mpr ⟨haT, hxa, hya⟩⟩
      have atMostOne (y : Fin 13) (hy : y ∈ g) : (B y).card ≤ 1 := by
        apply uniquePair x y
        intro h
        exact hxg (h.symm ▸ hy)
      calc
        _ ≤ (g.biUnion B).card := Finset.card_le_card sub
        _ ≤ g.card * 1 := Finset.card_biUnion_le_card_mul g B 1 atMostOne
        _ = 3 := by simp [hsize g hg]
    obtain ⟨g, hg, _⟩ := avoid 0
    let D := fun x : Fin 13 => (T.filter (fun a => x ∈ a)).erase g
    have coverOthers : T.erase g ⊆ g.biUnion D := by
      intro a ha
      obtain ⟨hag, haT⟩ := Finset.mem_erase.mp ha
      obtain ⟨x, hx⟩ := allmeet a haT g hg hag
      obtain ⟨hxa, hxg⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_biUnion.mpr ⟨x, hxg,
        Finset.mem_erase.mpr ⟨hag, Finset.mem_filter.mpr ⟨haT, hxa⟩⟩⟩
    have atMostTwo (x : Fin 13) (hx : x ∈ g) : (D x).card ≤ 2 := by
      have hgin : g ∈ T.filter (fun a => x ∈ a) := Finset.mem_filter.mpr ⟨hg, hx⟩
      change ((T.filter (fun a => x ∈ a)).erase g).card ≤ 2
      rw [Finset.card_erase_of_mem hgin]
      have hd := degree x
      omega
    have herase : (T.erase g).card ≤ 6 := calc
      _ ≤ (g.biUnion D).card := Finset.card_le_card coverOthers
      _ ≤ g.card * 2 := Finset.card_biUnion_le_card_mul g D 2 atMostTwo
      _ = 6 := by rw [hsize g hg]
    rw [Finset.card_erase_of_mem hg] at herase
    omega

lemma triple_cross_cut (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (A B : Finset (Finset (Fin 13))) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (sep : Disjoint A B) (large : 19 ≤ A.card + B.card) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, Disjoint a b := by
  classical
  let U := A ∪ B
  have hUT : U ⊆ T := Finset.union_subset hAT hBT
  have hlarge : 19 ≤ U.card := by
    simpa only [U, Finset.card_union_of_disjoint sep] using large
  have partner (a : Finset (Fin 13)) (haU : a ∈ U) : ∃ b ∈ U, Disjoint a b := by
    by_contra hn
    have hsub : U ⊆ U.filter (fun b => (b ∩ a).Nonempty) := by
      intro b hbU
      refine Finset.mem_filter.mpr ⟨hbU, Finset.not_disjoint_iff_nonempty_inter.mp ?_⟩
      exact fun hba => hn ⟨b, hbU, hba.symm⟩
    have hmeet := triple_meets_bound U (fun c hc => hsize c (hUT hc))
      (fun c hc d hd => hlin c (hUT hc) d (hUT hd)) haU
    have hle := (Finset.card_le_card hsub).trans hmeet
    omega
  have side_bound (X Y : Finset (Finset (Fin 13))) (hU : U = X ∪ Y) (hYT : Y ⊆ T)
      (hx : X.Nonempty) (cross : ∀ x ∈ X, ∀ y ∈ Y, ¬ Disjoint x y) : Y.card ≤ 9 := by
    obtain ⟨a, haX⟩ := hx
    have haU : a ∈ U := by rw [hU]; exact Finset.mem_union.mpr (Or.inl haX)
    obtain ⟨b, hbU, hab⟩ := partner a haU
    have hbXY : b ∈ X ∪ Y := by rwa [← hU]
    have hbX : b ∈ X := (Finset.mem_union.mp hbXY).resolve_right (fun hy => cross a haX b hy hab)
    have hsub : Y ⊆ T.filter (fun c => (c ∩ a).Nonempty ∧ (c ∩ b).Nonempty) := by
      intro c hc
      refine Finset.mem_filter.mpr ⟨hYT hc, ?_, ?_⟩
      · exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => cross a haX c hc h.symm)
      · exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => cross b hbX c hc h.symm)
    exact (Finset.card_le_card hsub).trans (cross_nine T hsize hlin (hUT haU) (hUT hbU) hab)
  by_contra hn
  have hB := side_bound A B rfl hBT ha (fun a haA b hbB h => hn ⟨a, haA, b, hbB, h⟩)
  have hA := side_bound B A (Finset.union_comm A B) hAT hb
    (fun b hbB a haA h => hn ⟨a, haA, b, hbB, h.symm⟩)
  omega

lemma exists_padded_graph (T : Finset (Finset (Fin 13))) (d : ℕ)
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ G : SimpleGraph (↑T ⊕ Fin d),
      (∀ x y : ↑T, G.Adj (Sum.inl x) (Sum.inl y) → Disjoint x.val y.val) ∧
      (∀ S : Finset (↑T ⊕ Fin d), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) → S.card ≤ 7) ∧
      (∀ X Y : Finset (↑T ⊕ Fin d), Disjoint X Y → 19 ≤ X.card + Y.card →
        X.Nonempty → Y.Nonempty → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) := by
  classical
  let block : (↑T ⊕ Fin d) → Finset (Fin 13)
    | .inl a => a.val
    | .inr _ => ∅
  let G : SimpleGraph (↑T ⊕ Fin d) :=
    { Adj := fun x y => x ≠ y ∧ Disjoint (block x) (block y)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let paddedOriginals (S : Finset (↑T ⊕ Fin d)) : Finset (Finset (Fin 13)) :=
    S.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩

  have mem_paddedOriginals
      {S : Finset (↑T ⊕ Fin d)} {a : Finset (Fin 13)} :
      a ∈ paddedOriginals S ↔ ∃ ha : a ∈ T, Sum.inl (⟨a, ha⟩ : ↑T) ∈ S := by
    constructor
    · intro ha
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp ha
      change x.val = a at he
      subst a
      exact ⟨x.property, Finset.mem_toLeft.mp hx⟩
    · rintro ⟨ha, hx⟩
      exact Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_toLeft.mpr hx, rfl⟩
  have paddedOriginals_subset
      (S : Finset (↑T ⊕ Fin d)) : paddedOriginals S ⊆ T := by
    intro a ha
    obtain ⟨h, _⟩ := mem_paddedOriginals.mp ha
    exact h
  have paddedOriginals_card
      (S : Finset (↑T ⊕ Fin d)) (h : ¬ S.toRight.Nonempty) : (paddedOriginals S).card = S.card := by
    have hzero : S.toRight.card = 0 := by
      by_contra hn
      exact h (Finset.card_pos.mp (Nat.pos_of_ne_zero hn))
    have hc : S.toLeft.card + S.toRight.card = S.card := Finset.card_toLeft_add_card_toRight
    simpa only [paddedOriginals, Finset.card_map, hzero, Nat.add_zero] using hc
  refine ⟨G, (fun _ _ hadj => hadj.2), ?_, ?_⟩
  · intro S indep
    by_cases hd : S.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hd
      have hiS : Sum.inr i ∈ S := Finset.mem_toRight.mp hi
      have sub : S ⊆ {Sum.inr i} := by
        intro x hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact indep x hx _ hiS hne ⟨hne, by simp [block]⟩
      exact (Finset.card_le_card sub).trans (by simp)
    · rw [← paddedOriginals_card S hd]
      apply triple_intersecting_seven (paddedOriginals S)
        (fun a ha => hsize a (paddedOriginals_subset S ha))
        (fun a ha b hb => hlin a (paddedOriginals_subset S ha) b (paddedOriginals_subset S hb))
      intro a ha b hb hab
      obtain ⟨haT, haS⟩ := mem_paddedOriginals.mp ha
      obtain ⟨hbT, hbS⟩ := mem_paddedOriginals.mp hb
      have hne : (Sum.inl (⟨a, haT⟩ : ↑T) : ↑T ⊕ Fin d) ≠ Sum.inl (⟨b, hbT⟩ : ↑T) :=
        fun h => hab (congrArg block h)
      exact Finset.not_disjoint_iff_nonempty_inter.mp (fun h => indep _ haS _ hbS hne ⟨hne, h⟩)
  · intro X Y sep large hx hy
    have ne {x y : ↑T ⊕ Fin d} (hxX : x ∈ X) (hyY : y ∈ Y) : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.mp sep hxX hyY
    by_cases hxD : X.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hxD
      have hiX : Sum.inr i ∈ X := Finset.mem_toRight.mp hi
      obtain ⟨y, hyY⟩ := hy
      exact ⟨_, hiX, y, hyY, ne hiX hyY, by simp [block]⟩
    by_cases hyD : Y.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hyD
      have hiY : Sum.inr i ∈ Y := Finset.mem_toRight.mp hi
      obtain ⟨x, hxX⟩ := hx
      exact ⟨x, hxX, _, hiY, ne hxX hiY, by simp [block]⟩
    have hX := paddedOriginals_card X hxD
    have hY := paddedOriginals_card Y hyD
    have dis : Disjoint (paddedOriginals X) (paddedOriginals Y) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨_, haX⟩ := mem_paddedOriginals.mp ha
      obtain ⟨_, haY⟩ := mem_paddedOriginals.mp hb
      exact Finset.disjoint_left.mp sep haX haY
    obtain ⟨a, ha, b, hb, hab⟩ := triple_cross_cut T hsize hlin (paddedOriginals X) (paddedOriginals Y)
      (paddedOriginals_subset X) (paddedOriginals_subset Y) dis (by simpa only [hX, hY] using large)
      (Finset.card_pos.mp (by rw [hX]; exact Finset.card_pos.mpr hx))
      (Finset.card_pos.mp (by rw [hY]; exact Finset.card_pos.mpr hy))
    obtain ⟨_, haX⟩ := mem_paddedOriginals.mp ha
    obtain ⟨_, hbY⟩ := mem_paddedOriginals.mp hb
    exact ⟨_, haX, _, hbY, ne haX hbY, hab⟩

lemma components_le_of_independence {V : Type} [Fintype V] (G : SimpleGraph V)
    (alpha : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) → S.card ≤ 7)
    (u : Set V) : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ 7 := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts u
  let C : Set H.coe.ConnectedComponent := H.coe.oddComponents
  let rep (c : H.coe.ConnectedComponent) : V := c.out.val
  have mk_rep (c : H.coe.ConnectedComponent) : H.coe.connectedComponentMk c.out = c := c.out_eq
  have inj : Function.Injective rep := by
    intro c d h
    have hout : c.out = d.out := Subtype.ext h
    exact (mk_rep c).symm.trans ((congrArg H.coe.connectedComponentMk hout).trans (mk_rep d))
  let S := C.toFinite.toFinset.image rep
  have hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y := by
    intro x hx y hy hxy hadj
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    have he : H.coe.Adj c.out d.out := SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨trivial, c.out.property.2, trivial, d.out.property.2, hadj⟩
    have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he
    exact hxy (congrArg rep ((mk_rep c).symm.trans (heq.trans (mk_rep d))))
  calc
    C.ncard = C.toFinite.toFinset.card := Set.ncard_eq_toFinset_card C C.toFinite
    _ = S.card := (Finset.card_image_of_injective C.toFinite.toFinset inj).symm
    _ ≤ 7 := alpha S hind

lemma remaining_card {V : Type} [Fintype V] (G : SimpleGraph V) (u : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = Nat.card V - u.ncard := by
  classical
  rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
  have disj : Disjoint ((Set.univ : Set V) \ u) u :=
    Set.disjoint_left.mpr fun _ hx hu => hx.2 hu
  have htotal := Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _)
  rw [Set.sdiff_union_of_subset (Set.subset_univ u), Set.ncard_univ] at htotal
  omega

lemma perfect_of_component_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    (even : Even (Nat.card V))
    (small : ∀ u : Set V, u.ncard ≤ 5 → ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected)
    (few : ∀ u : Set V, ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ 7) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u hviol
  let H := ((⊤ : G.Subgraph).deleteVerts u).coe
  change u.ncard < H.oddComponents.ncard at hviol
  have alternatives :
      (u.ncard = 0 ∧ H.oddComponents.ncard = 1) ∨
      (u.ncard = 6 ∧ H.oddComponents.ncard = 7) := by
    by_cases hs : u.ncard ≤ 5
    · have hconn : H.Preconnected := small u hs
      letI : Subsingleton H.ConnectedComponent := hconn.subsingleton_connectedComponent
      letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hone : H.oddComponents.ncard ≤ 1 := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
      exact Or.inl ⟨by omega, by omega⟩
    · have hseven : H.oddComponents.ncard ≤ 7 := few u
      exact Or.inr ⟨by omega, by omega⟩
  have hodd : Odd H.oddComponents.ncard := by
    rcases alternatives with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨0, by omega⟩
    · exact ⟨3, by omega⟩
  have hleft : Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) :=
    (SimpleGraph.odd_ncard_oddComponents H).mp hodd
  obtain ⟨j, hj⟩ := hleft
  obtain ⟨k, hk⟩ := even
  have hc := remaining_card G u
  rcases alternatives with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega

lemma survivors_preconnected {V : Type} [Fintype V] (G : SimpleGraph V)
    (largeCuts : ∀ (X Y : Finset V), Disjoint X Y → 19 ≤ X.card + Y.card →
      X.Nonempty → Y.Nonempty → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (size : 24 ≤ Nat.card V) (u : Set V) (small : u.ncard ≤ 5) :
    ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts u
  letI : Fintype H.verts := Fintype.ofFinite _
  change H.coe.Preconnected
  intro a b
  by_contra hab
  let A : Finset H.verts := Finset.univ.filter (H.coe.Reachable a)
  let B : Finset H.verts := Finset.univ \ A
  let emb : H.verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have ha : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hb : b ∈ B := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun h => hab (Finset.mem_filter.mp h).2⟩
  have hdisj : Disjoint (A.map emb) (B.map emb) := by
    apply (Finset.disjoint_map emb).mpr
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp hzB).2 hzA
  have hsize : 19 ≤ (A.map emb).card + (B.map emb).card := by
    have htotal : B.card + A.card = Fintype.card H.verts := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hrem : Nat.card H.verts = Nat.card V - u.ncard := remaining_card G u
    have hbound : 19 ≤ Nat.card H.verts := by omega
    rw [Nat.card_eq_fintype_card] at hbound
    simp only [Finset.card_map]
    omega
  obtain ⟨x, hx, y, hy, hadj⟩ := largeCuts (A.map emb) (B.map emb) hdisj hsize
    ⟨emb a, (Finset.mem_map' emb).mpr ha⟩ ⟨emb b, (Finset.mem_map' emb).mpr hb⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  have hedge : H.coe.Adj x' y' := SimpleGraph.Subgraph.Adj.coe <|
    SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨by trivial, x'.2.2, by trivial, y'.2.2, hadj⟩
  have hreachesX : H.coe.Reachable a x' := (Finset.mem_filter.mp hx').2
  have hreach : H.coe.Reachable a y' := hreachesX.trans hedge.reachable
  exact (Finset.mem_sdiff.mp hy').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)

lemma perfect_pair_labels {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : Fintype.card V = 2 * k) (M : G.Subgraph) (hm : M.IsPerfectMatching) :
    ∃ c : V → Fin k, (∀ x y, x ≠ y → c x = c y → G.Adj x y) ∧
      ∀ j, (Finset.univ.filter (fun x => c x = j)).card ≤ 2 := by
  classical
  letI : Fintype M.edgeSet := Fintype.ofFinite _
  let edge (x : V) : M.edgeSet := hm.1.toEdge ⟨x, hm.2 x⟩
  have incident (x : V) : x ∈ (edge x : Sym2 V) :=
    hm.1.mem_coe_toEdge (hm.2 x)
  have fiber : ∀ e : M.edgeSet, (Finset.univ.filter (fun x => edge x = e)).card = 2 := by
    rintro ⟨⟨u, v⟩, huv⟩
    change M.Adj u v at huv
    have endpoints : Finset.univ.filter (fun x => edge x = ⟨s(u, v), huv⟩) =
        ({u, v} : Finset V) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hmem := incident x
        rw [hx] at hmem
        exact Sym2.mem_iff.mp hmem
      · rintro (rfl | rfl)
        · exact hm.1.toEdge_eq_of_adj huv
        · exact (hm.1.toEdge_eq_toEdge_of_adj huv).symm.trans (hm.1.toEdge_eq_of_adj huv)
    rw [endpoints]
    exact Finset.card_pair huv.ne
  have htotal : Fintype.card M.edgeSet * 2 = Fintype.card V := by
    simpa [fiber] using
      (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
        (Finset.univ : Finset M.edgeSet) edge)
  let label : M.edgeSet ≃ Fin k := Fintype.equivFinOfCardEq (by omega)
  refine ⟨fun x => label (edge x), ?_, ?_⟩
  · intro x y hne hsame
    have heq : edge x = edge y := label.injective hsame
    have hy : y ∈ (edge x : Sym2 V) := by rw [heq]; exact incident y
    have hval := (Sym2.mem_and_mem_iff hne).mp ⟨incident x, hy⟩
    have hmem := (edge x).property
    rw [hval] at hmem
    exact M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp hmem)
  · intro j
    obtain ⟨e, rfl⟩ := label.surjective j
    simpa only [label.injective.eq_iff] using (fiber e).le

lemma group_triples (T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Finset (Fin 13) → Fin 13,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ j, (T.filter (fun b => c b = j)).card ≤ 2) ∧
      (T.card ≤ 24 → ∀ a ∈ T, c a ≠ (12 : Fin 13)) := by
  classical
  by_cases he : T = ∅
  · subst T
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  have hn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hmax := triple_count_bound T hsize hlin
  let k : ℕ := if T.card ≤ 24 then 12 else 13
  let d := 2*k - T.card
  have bounds : 12 ≤ k ∧ k ≤ 13 ∧ T.card ≤ 2*k := by
    by_cases h : T.card ≤ 24 <;> simp [k, h] <;> omega
  obtain ⟨G, originals, independent, crossing⟩ := exists_padded_graph T d hsize hlin
  have cardV : Fintype.card (↑T ⊕ Fin d) = 2*k := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    dsimp [d]
    omega
  have natV : Nat.card (↑T ⊕ Fin d) = 2*k := by rwa [Nat.card_eq_fintype_card]
  have ev : Even (Nat.card (↑T ⊕ Fin d)) := ⟨k, by omega⟩
  have small : ∀ u : Set (↑T ⊕ Fin d), u.ncard ≤ 5 →
      ((⊤ : G.Subgraph).deleteVerts u).coe.Preconnected :=
    survivors_preconnected G crossing (by omega)
  have few := components_le_of_independence G independent
  obtain ⟨M, hM⟩ := perfect_of_component_bounds G ev small few
  obtain ⟨label, paired, twice⟩ := perfect_pair_labels G k cardV M hM
  obtain ⟨a₀, ha₀⟩ := hn
  let lift (a : Finset (Fin 13)) : ↑T := if h : a ∈ T then ⟨a, h⟩ else ⟨a₀, ha₀⟩
  have lift_val (a : Finset (Fin 13)) (ha : a ∈ T) : (lift a).val = a := by
    simp [lift, ha]
  let real (a : Finset (Fin 13)) : ↑T ⊕ Fin d := Sum.inl (lift a)
  have real_inj : Set.InjOn real (↑T : Set (Finset (Fin 13))) := by
    intro a ha b hb he
    have hs : (Sum.inl (lift a) : ↑T ⊕ Fin d) = Sum.inl (lift b) := he
    have hl : lift a = lift b := Sum.inl.inj hs
    simpa only [lift_val a ha, lift_val b hb] using congrArg Subtype.val hl
  let c (a : Finset (Fin 13)) : Fin 13 :=
    ⟨(label (real a)).val, (label (real a)).isLt.trans_le bounds.2.1⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a ha b hb hab hmeet same
    have different : real a ≠ real b := fun eq => hab (real_inj ha hb eq)
    have hval : (c a).val = (c b).val := congrArg (fun j : Fin 13 => j.val) same
    have lab : label (real a) = label (real b) := Fin.ext hval
    have adj := paired (real a) (real b) different lab
    have hdis : Disjoint (lift a).val (lift b).val := originals (lift a) (lift b) adj
    rw [lift_val a ha, lift_val b hb] at hdis
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr hmeet) hdis
  · intro j
    by_cases hj : j.val < k
    · let idx : Fin k := ⟨j.val, hj⟩
      refine le_trans ?_ (twice idx)
      apply Finset.card_le_card_of_injOn real
      · intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hval : (c a).val = j.val := congrArg (fun z : Fin 13 => z.val) (Finset.mem_filter.mp ha).2
        exact Fin.ext hval
      · intro a ha b hb eq
        exact real_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq
    · have emp : T.filter (fun b => c b = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hh : (label (real a)).val = j.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
        exact hj (hh ▸ (label (real a)).isLt)
      simp [emp]
  · intro h a _ he
    have hk : k = 12 := if_pos h
    have hh : (label (real a)).val = 12 := congrArg Fin.val he
    have hlt := (label (real a)).isLt
    omega

lemma edge_extend_one (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (e : Finset (Fin 13)) (he : e ∈ S)
    (soft : (e.biUnion F).card + ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card < 13)
    (g : Finset (Fin 13) → Fin 13)
    (avoid : ∀ b ∈ S.erase e, ∀ x ∈ b, g b ∉ F x)
    (proper : ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b) :
    ∃ h : Finset (Fin 13) → Fin 13, (∀ b ∈ S, ∀ x ∈ b, h b ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → h a ≠ h b := by
  classical
  let N := (S.erase e).filter (fun b => (e ∩ b).Nonempty)
  let used := e.biUnion F ∪ N.image g
  have hcard : used.card < (Finset.univ : Finset (Fin 13)).card := calc
    used.card ≤ (e.biUnion F).card + (N.image g).card := Finset.card_union_le _ _
    _ ≤ (e.biUnion F).card + N.card := Nat.add_le_add_left Finset.card_image_le _
    _ < 13 := soft
    _ = (Finset.univ : Finset (Fin 13)).card := by simp
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have fresh (b : Finset (Fin 13)) (hb : b ∈ S) (hbe : b ≠ e) (hm : (e ∩ b).Nonempty) :
      k ≠ g b := by
    intro hkb
    apply hk
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbe, hb⟩, hm⟩, hkb.symm⟩)
  let h (b : Finset (Fin 13)) := if b = e then k else g b
  have hon : h e = k := by simp [h]
  have hoff (b : Finset (Fin 13)) (hbe : b ≠ e) : h b = g b := by simp [h, hbe]
  refine ⟨h, ?_, ?_⟩
  · intro b hb x hx
    by_cases hbe : b = e
    · subst b
      rw [hon]
      intro hkx
      exact hk (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨x, hx, hkx⟩)))
    · rw [hoff b hbe]
      exact avoid b (Finset.mem_erase.mpr ⟨hbe, hb⟩) x hx
  · intro a ha b hb hab hm
    by_cases hae : a = e
    · subst a
      rw [hon, hoff b hab.symm]
      exact fresh b hb hab.symm hm
    · by_cases hbe : b = e
      · subst b
        rw [hoff a hae, hon]
        exact (fresh a ha hae (by rw [Finset.inter_comm]; exact hm)).symm
      · rw [hoff a hae, hoff b hbe]
        exact proper a (Finset.mem_erase.mpr ⟨hae, ha⟩)
          b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hab hm

lemma edge_neighbours_tally (S : Finset (Finset (Fin 13))) (x y : Fin 13) (hxy : x ≠ y)
    (hsize : ∀ e ∈ S, e.card = 2) (he : ({x, y} : Finset (Fin 13)) ∈ S) :
    (((S.erase {x, y}).filter (fun b => (({x, y} : Finset (Fin 13)) ∩ b).Nonempty)).card + 2 =
      (S.filter (fun b => x ∈ b)).card + (S.filter (fun b => y ∈ b)).card) := by
  classical
  let e : Finset (Fin 13) := {x, y}
  let X := (S.filter (fun b => x ∈ b)).erase e
  let Y := (S.filter (fun b => y ∈ b)).erase e
  have hxe : x ∈ e := by simp [e]
  have hye : y ∈ e := by simp [e]
  have pair_mem (b : Finset (Fin 13)) : (e ∩ b).Nonempty ↔ x ∈ b ∨ y ∈ b := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨hze, hzb⟩ := Finset.mem_inter.mp hz
      have h : z = x ∨ z = y := by simpa only [e, Finset.mem_insert, Finset.mem_singleton] using hze
      rcases h with rfl | rfl
      · exact Or.inl hzb
      · exact Or.inr hzb
    · rintro (hx | hy)
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hx⟩⟩
      · exact ⟨y, Finset.mem_inter.mpr ⟨hye, hy⟩⟩
  have part : (S.erase e).filter (fun b => (e ∩ b).Nonempty) = X ∪ Y := by
    ext b
    simp only [X, Y, Finset.mem_filter, Finset.mem_erase, Finset.mem_union, pair_mem]
    tauto
  have dis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro b hx hy
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hx
    obtain ⟨hbS, hxb⟩ := Finset.mem_filter.mp hb
    have hyb : y ∈ b := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    have hsub : e ⊆ b := Finset.insert_subset hxb (Finset.singleton_subset_iff.mpr hyb)
    have hc : e.card = 2 := Finset.card_pair hxy
    exact hne (Finset.eq_of_subset_of_card_le hsub ((hsize b hbS).trans hc.symm).le).symm
  have hx : X.card + 1 = (S.filter (fun b => x ∈ b)).card :=
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hxe⟩)
  have hy : Y.card + 1 = (S.filter (fun b => y ∈ b)).card :=
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨he, hye⟩)
  change ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card + 2 = _
  rw [part, Finset.card_union_of_disjoint dis]
  omega

lemma star_leaves (P S : Finset (Finset (Fin 13))) (v : Fin 13) (hSP : S ⊆ P)
    (sz : ∀ e ∈ P, e.card = 2) (center : ∀ e ∈ S, v ∈ e) :
    ∃ X : Finset (Fin 13), v ∉ X ∧ X.card = S.card ∧
      X.card ≤ (P.filter (fun e => v ∈ e)).card ∧
      (∀ x ∈ X, 1 ≤ (P.filter (fun e => x ∈ e)).card) ∧
      (∀ e, e ∈ S ↔ ∃ x ∈ X, e = ({v, x} : Finset (Fin 13))) := by
  classical
  let X := (Finset.univ : Finset (Fin 13)).filter (fun x => x ≠ v ∧ ({v, x} : Finset (Fin 13)) ∈ S)
  have spec (e : Finset (Fin 13)) : e ∈ S ↔ ∃ x ∈ X, e = ({v, x} : Finset (Fin 13)) := by
    constructor
    · intro he
      obtain ⟨a, b, hab, hp⟩ := Finset.card_eq_two.mp (sz e (hSP he))
      have hv : v = a ∨ v = b := by
        simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using center e he
      have other : ∃ x, x ≠ v ∧ e = ({v, x} : Finset (Fin 13)) := by
        rcases hv with hv | hv
        · exact ⟨b, by simpa only [hv] using hab.symm, by simpa only [hv] using hp⟩
        · exact ⟨a, by simpa only [hv] using hab,
            by simpa only [hv] using hp.trans (Finset.pair_comm a b)⟩
      obtain ⟨x, hne, hpair⟩ := other
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpair ▸ he⟩, hpair⟩
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2.2
  let edge (x : Fin 13) : Finset (Fin 13) := {v, x}
  have image_eq : X.image edge = S := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp he
      exact (spec e).mpr ⟨x, hx, h.symm⟩
    · intro he
      obtain ⟨x, hx, h⟩ := (spec e).mp he
      exact Finset.mem_image.mpr ⟨x, hx, h.symm⟩
  have inj : Set.InjOn edge (X : Set (Fin 13)) := by
    intro x hx y _ heq
    have hmem : x ∈ edge y := by rw [← heq]; simp [edge]
    have h : x = v ∨ x = y := by
      simpa only [edge, Finset.mem_insert, Finset.mem_singleton] using hmem
    exact h.resolve_left (Finset.mem_filter.mp hx).2.1
  have hc : X.card = S.card := (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card image_eq)
  have hsub : S ⊆ P.filter (fun e => v ∈ e) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨hSP he, center e he⟩
  refine ⟨X, fun h => (Finset.mem_filter.mp h).2.1 rfl, hc, hc.le.trans (Finset.card_le_card hsub), ?_, spec⟩
  intro x hx
  exact Finset.card_pos.mpr ⟨{v, x}, Finset.mem_filter.mpr ⟨hSP (Finset.mem_filter.mp hx).2.2, by simp⟩⟩

lemma star_hall_bound (X A : Finset (Fin 13)) (F : Fin 13 → Finset (Fin 13))
    (cap : X.card ≤ 12) (room : 14 + X.card ≤ 2 * A.card)
    (leaf : ∀ x ∈ X, (F x).card ≤ 5)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x)).card ≤ 4)
    (Y : Finset (Fin 13)) (hY : Y ⊆ X) :
    Y.card ≤ (Y.biUnion (fun x => A \ F x)).card := by
  classical
  let U := Y.biUnion (fun x => A \ F x)
  change Y.card ≤ U.card
  have hYX := Finset.card_le_card hY
  by_cases hy : Y.card ≤ 4
  · by_cases hzero : Y.card = 0
    · rw [hzero]
      exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hzero
      have hlist : A \ F x ⊆ U := by
        intro k hk
        exact Finset.mem_biUnion.mpr ⟨x, hx, hk⟩
      have hlow : A.card ≤ (A \ F x).card + (F x).card := Finset.card_le_card_sdiff_add_card
      have hupper := leaf x (hY hx)
      have hmap := Finset.card_le_card hlist
      omega
  · have hall (k : Fin 13) (hk : k ∈ A \ U) (x : Fin 13) (hx : x ∈ Y) : k ∈ F x := by
      by_contra hmiss
      obtain ⟨hkA, hkU⟩ := Finset.mem_sdiff.mp hk
      exact hkU (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨hkA, hmiss⟩⟩)
    have hone : (A \ U).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro k hk l hl
      by_contra hkl
      have hsub : Y ⊆ (Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall k hk x hx, hall l hl x hx⟩
      exact hy ((Finset.card_le_card hsub).trans (overlap k l hkl))
    have hUA : U ⊆ A := by
      intro k hk
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_sdiff.mp hx).1
    have hsum := Finset.card_sdiff_add_card_eq_card hUA
    omega

lemma colour_star (P S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (v : Fin 13) (hSP : S ⊆ P) (sz : ∀ e ∈ P, e.card = 2)
    (center : ∀ e ∈ S, v ∈ e)
    (budget : ∀ x, (P.filter (fun e => x ∈ e)).card + 2 * (F x).card ≤ 12)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x)).card ≤ 4) :
    ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
  classical
  obtain ⟨X, _, _, hdeg, hleaf, hrepr⟩ := star_leaves P S v hSP sz center
  let A := (Finset.univ : Finset (Fin 13)) \ F v
  have hbudget := budget v
  have cap : X.card ≤ 12 := by omega
  have palette : A.card + (F v).card = 13 := calc
    _ = (Finset.univ : Finset (Fin 13)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (F v))
    _ = 13 := by simp
  have room : 14 + X.card ≤ 2 * A.card := by omega
  have leaf (x : Fin 13) (hx : x ∈ X) : (F x).card ≤ 5 := by
    have hp := hleaf x hx
    have hb := budget x
    omega
  let avail : {x : Fin 13 // x ∈ X} → Finset (Fin 13) := fun x => A \ F x.val
  have hh (s : Finset {x : Fin 13 // x ∈ X}) : s.card ≤ (s.biUnion avail).card := by
    let Y : Finset (Fin 13) := s.image Subtype.val
    have hY : Y ⊆ X := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have htransfer : Y.biUnion (fun x => A \ F x) ⊆ s.biUnion avail := by
      intro k hk
      obtain ⟨x, hx, hkx⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨z, hz, hkx⟩
    calc
      s.card = Y.card := (Finset.card_image_of_injective s Subtype.val_injective).symm
      _ ≤ (Y.biUnion (fun x => A \ F x)).card := star_hall_bound X A F cap room leaf overlap Y hY
      _ ≤ (s.biUnion avail).card := Finset.card_le_card htransfer
  obtain ⟨f, hinj, hallowed⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hh
  have rep (e : Finset (Fin 13)) (he : e ∈ S) :
      ∃ x : {x : Fin 13 // x ∈ X}, e = {v, x.val} := by
    obtain ⟨x, hx, heq⟩ := (hrepr e).mp he
    exact ⟨⟨x, hx⟩, heq⟩
  let g : Finset (Fin 13) → Fin 13 := fun e =>
    if he : e ∈ S then f (rep e he).choose else 0
  have atEdge (e : Finset (Fin 13)) (he : e ∈ S) :
      g e = f (rep e he).choose := dif_pos he
  refine ⟨g, ?_, ?_⟩
  · intro e he y hy
    let x := (rep e he).choose
    have heq : e = {v, x.val} := (rep e he).choose_spec
    have hok : f x ∈ A \ F x.val := hallowed x
    have hcenter : f x ∈ (Finset.univ : Finset (Fin 13)) \ F v := (Finset.mem_sdiff.mp hok).1
    rw [atEdge e he]
    change f x ∉ F y
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (Finset.mem_sdiff.mp hcenter).2
    · exact (Finset.mem_sdiff.mp hok).2
  · intro a ha b hb hab _ hc
    rw [atEdge a ha, atEdge b hb] at hc
    apply hab
    calc
      a = {v, (rep a ha).choose.val} := (rep a ha).choose_spec
      _ = {v, (rep b hb).choose.val} :=
        congrArg (fun x : {x : Fin 13 // x ∈ X} => ({v, x.val} : Finset (Fin 13))) (hinj hc)
      _ = b := (rep b hb).choose_spec.symm

lemma edge_has_high_point (P S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (hSP : S ⊆ P) (sz : ∀ e ∈ P, e.card = 2)
    (budget : ∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12)
    (e : Finset (Fin 13)) (he : e ∈ S)
    (hard : 13 ≤ (e.biUnion F).card +
      ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card) :
    ∃ x ∈ e, 4 ≤ (S.filter (fun b => x ∈ b)).card := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (sz e (hSP he))
  have degree (z : Fin 13) : (S.filter (fun b => z ∈ b)).card ≤
      (P.filter (fun b => z ∈ b)).card := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hbS, hzb⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hSP hbS, hzb⟩
  have tally := edge_neighbours_tally S x y hxy (fun b hb => sz b (hSP hb)) he
  have union : (({x, y} : Finset (Fin 13)).biUnion F).card ≤ (F x).card + (F y).card := by
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion] using Finset.card_union_le (F x) (F y)
  by_cases hx : 4 ≤ (S.filter (fun b => x ∈ b)).card
  · exact ⟨x, by simp, hx⟩
  refine ⟨y, by simp, ?_⟩
  have bx := budget x
  have by' := budget y
  have dx := degree x
  have dy := degree y
  omega

lemma square_room (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (Q : Finset (Finset (Fin 13))) (hQS : Q ⊆ S) (e : Finset (Fin 13)) (he : e ∈ Q)
    (neighbors : 2 ≤ ((Q.erase e).filter (fun b => (e ∩ b).Nonempty)).card)
    (room : (e.biUnion F).card + ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card ≤ 13)
    (g : Finset (Fin 13) → Fin 13) :
    2 ≤ ((Finset.univ : Finset (Fin 13)) \ (e.biUnion F ∪
      (((S \ Q).filter (fun b => (e ∩ b).Nonempty)).image g))).card := by
  classical
  let inside := (Q.erase e).filter (fun b => (e ∩ b).Nonempty)
  let outside := (S \ Q).filter (fun b => (e ∩ b).Nonempty)
  let adjacent := (S.erase e).filter (fun b => (e ∩ b).Nonempty)
  have dis : Disjoint inside outside := by
    rw [Finset.disjoint_left]
    intro b hi ho
    have hbQ : b ∈ Q := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ho).1).2 hbQ
  have sub : inside ∪ outside ⊆ adjacent := by
    intro b hb
    rcases Finset.mem_union.mp hb with hi | ho
    · obtain ⟨hbe, hmeet⟩ := Finset.mem_filter.mp hi
      obtain ⟨hne, hbQ⟩ := Finset.mem_erase.mp hbe
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hQS hbQ⟩, hmeet⟩
    · obtain ⟨hbo, hmeet⟩ := Finset.mem_filter.mp ho
      obtain ⟨hbS, hbQ⟩ := Finset.mem_sdiff.mp hbo
      have hne : b ≠ e := fun h => hbQ (h.symm ▸ he)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hbS⟩, hmeet⟩
  have counted : inside.card + outside.card ≤ adjacent.card := calc
    _ = (inside ∪ outside).card := (Finset.card_union_of_disjoint dis).symm
    _ ≤ adjacent.card := Finset.card_le_card sub
  let used := e.biUnion F ∪ outside.image g
  have bound : used.card ≤ (e.biUnion F).card + outside.card := calc
    _ ≤ (e.biUnion F).card + (outside.image g).card := Finset.card_union_le _ _
    _ ≤ (e.biUnion F).card + outside.card := Nat.add_le_add_left Finset.card_image_le _
  have palette : ((Finset.univ : Finset (Fin 13)) \ used).card + used.card = 13 := calc
    _ = (Finset.univ : Finset (Fin 13)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    _ = 13 := by simp
  change 2 ≤ inside.card at neighbors
  change (e.biUnion F).card + adjacent.card ≤ 13 at room
  change 2 ≤ ((Finset.univ : Finset (Fin 13)) \ used).card
  omega

lemma square_lists (A B C D : Finset (Fin 13))
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hc : 2 ≤ C.card) (hd : 2 ≤ D.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  classical
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  by_cases hxD : x ∈ D
  · by_cases hxC : x ∈ C
    · obtain ⟨b, hbB, hbx⟩ := Finset.exists_mem_ne hb x
      obtain ⟨d, hdD, hdx⟩ := Finset.exists_mem_ne hd x
      exact ⟨x, hxA, b, hbB, x, hxC, d, hdD, hbx.symm, hbx, hdx.symm, hdx⟩
    · obtain ⟨a, haA, hax⟩ := Finset.exists_mem_ne ha x
      obtain ⟨b, hbB, hba⟩ := Finset.exists_mem_ne hb a
      obtain ⟨c, hcC, hcb⟩ := Finset.exists_mem_ne hc b
      exact ⟨a, haA, b, hbB, c, hcC, x, hxD, hba.symm, hcb.symm, fun h => hxC (h ▸ hcC), hax.symm⟩
  · obtain ⟨b, hbB, hbx⟩ := Finset.exists_mem_ne hb x
    obtain ⟨c, hcC, hcb⟩ := Finset.exists_mem_ne hc b
    obtain ⟨d, hdD, hdc⟩ := Finset.exists_mem_ne hd c
    exact ⟨x, hxA, b, hbB, c, hcC, d, hdD, hbx.symm, hcb.symm, hdc.symm, fun h => hxD (h ▸ hdD)⟩

lemma square_paste (S Q : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (g h : Finset (Fin 13) → Fin 13) (hQS : Q ⊆ S)
    (oldA : ∀ b ∈ S \ Q, ∀ x ∈ b, g b ∉ F x)
    (oldP : ∀ a ∈ S \ Q, ∀ b ∈ S \ Q, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b)
    (fresh : ∀ e ∈ Q, h e ∈ (Finset.univ : Finset (Fin 13)) \
      (e.biUnion F ∪ (((S \ Q).filter (fun b => (e ∩ b).Nonempty)).image g)))
    (inside : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).Nonempty → h a ≠ h b) :
    ∃ c : Finset (Fin 13) → Fin 13, (∀ b ∈ S, ∀ x ∈ b, c b ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  have cross (e b : Finset (Fin 13)) (he : e ∈ Q) (hb : b ∈ S \ Q)
      (hm : (e ∩ b).Nonempty) : h e ≠ g b := by
    intro heq
    apply (Finset.mem_sdiff.mp (fresh e he)).2
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hm⟩, heq.symm⟩)
  let c (b : Finset (Fin 13)) := if b ∈ Q then h b else g b
  refine ⟨c, ?_, ?_⟩
  · intro b hb x hx
    by_cases hbQ : b ∈ Q
    · change (if b ∈ Q then h b else g b) ∉ F x
      rw [if_pos hbQ]
      intro hbx
      exact (Finset.mem_sdiff.mp (fresh b hbQ)).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨x, hx, hbx⟩)))
    · simpa only [c, if_neg hbQ] using oldA b (Finset.mem_sdiff.mpr ⟨hb, hbQ⟩) x hx
  · intro a ha b hb hne hm
    by_cases haQ : a ∈ Q <;> by_cases hbQ : b ∈ Q
    · simpa only [c, if_pos haQ, if_pos hbQ] using inside a haQ b hbQ hne hm
    · simpa only [c, if_pos haQ, if_neg hbQ] using
        cross a b haQ (Finset.mem_sdiff.mpr ⟨hb, hbQ⟩) hm
    · have hm' : (b ∩ a).Nonempty := by rwa [Finset.inter_comm]
      simpa only [c, if_neg haQ, if_pos hbQ] using
        (cross b a hbQ (Finset.mem_sdiff.mpr ⟨ha, haQ⟩) hm').symm
    · simpa only [c, if_neg haQ, if_neg hbQ] using
        oldP a (Finset.mem_sdiff.mpr ⟨ha, haQ⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbQ⟩) hne hm

lemma square_neighbours (q : Fin 4 → Finset (Fin 13)) (inj : Function.Injective q)
    (hit : ∀ i : Fin 4, (q i ∩ q (i + 1)).Nonempty) (i : Fin 4) :
    2 ≤ (((Finset.univ.image q).erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card := by
  classical
  have indices : ∀ k : Fin 4, k + 1 ≠ k ∧ k + 3 ≠ k ∧ k + 1 ≠ k + 3 ∧ (k + 3) + 1 = k := by decide
  obtain ⟨h1, h3, h13, h31⟩ := indices i
  let N := ((Finset.univ.image q).erase (q i)).filter (fun b => (q i ∩ b).Nonempty)
  have memN (j : Fin 4) (hne : j ≠ i) (hm : (q i ∩ q j).Nonempty) : q j ∈ N := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h => hne (inj h), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩, hm⟩
  have back : (q i ∩ q (i + 3)).Nonempty := by
    obtain ⟨x, hx⟩ := hit (i + 3)
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨by simpa only [h31] using hr, hl⟩⟩
  have sub : ({q (i + 1), q (i + 3)} : Finset (Finset (Fin 13))) ⊆ N :=
    Finset.insert_subset (memN _ h1 (hit i)) (Finset.singleton_subset_iff.mpr (memN _ h3 back))
  calc
    2 = ({q (i + 1), q (i + 3)} : Finset (Finset (Fin 13))).card :=
      (Finset.card_pair (fun h => h13 (inj h))).symm
    _ ≤ N.card := Finset.card_le_card sub

lemma square_assign (q : Fin 4 → Finset (Fin 13)) (inj : Function.Injective q)
    (dis02 : Disjoint (q 0) (q 2)) (dis13 : Disjoint (q 1) (q 3))
    (A : Finset (Fin 13) → Finset (Fin 13)) (enough : ∀ i, 2 ≤ (A (q i)).card) :
    ∃ h : Finset (Fin 13) → Fin 13, (∀ e ∈ Finset.univ.image q, h e ∈ A e) ∧
      ∀ a ∈ Finset.univ.image q, ∀ b ∈ Finset.univ.image q,
        a ≠ b → (a ∩ b).Nonempty → h a ≠ h b := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, hda⟩ :=
    square_lists (A (q 0)) (A (q 1)) (A (q 2)) (A (q 3))
      (enough 0) (enough 1) (enough 2) (enough 3)
  let t : Fin 4 → Fin 13 := ![a, b, c, d]
  let h (e : Finset (Fin 13)) := t (Function.invFun q e)
  have eval (i : Fin 4) : h (q i) = t i :=
    congrArg t (Function.leftInverse_invFun inj i)
  refine ⟨h, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rw [eval]
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  · intro e he f hf hne hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x, hx⟩ := hm
    obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
    simp only [eval]
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hne rfl)
      | exact hab
      | exact hab.symm
      | exact hbc
      | exact hbc.symm
      | exact hcd
      | exact hcd.symm
      | exact hda
      | exact hda.symm
      | exact False.elim (Finset.disjoint_left.mp dis02 hxi hxj)
      | exact False.elim (Finset.disjoint_left.mp dis02 hxj hxi)
      | exact False.elim (Finset.disjoint_left.mp dis13 hxi hxj)
      | exact False.elim (Finset.disjoint_left.mp dis13 hxj hxi)

lemma square_extend (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (q : Fin 4 → Finset (Fin 13)) (inj : Function.Injective q) (mem : ∀ i, q i ∈ S)
    (hit : ∀ i : Fin 4, (q i ∩ q (i+1)).Nonempty)
    (dis02 : Disjoint (q 0) (q 2)) (dis13 : Disjoint (q 1) (q 3))
    (room : ∀ i, ((q i).biUnion F).card +
      ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card ≤ 13)
    (g : Finset (Fin 13) → Fin 13)
    (oldA : ∀ b ∈ S \ (Finset.univ.image q), ∀ x ∈ b, g b ∉ F x)
    (oldP : ∀ a ∈ S \ (Finset.univ.image q), ∀ b ∈ S \ (Finset.univ.image q),
      a ≠ b → (a ∩ b).Nonempty → g a ≠ g b) :
    ∃ c : Finset (Fin 13) → Fin 13, (∀ b ∈ S, ∀ x ∈ b, c b ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  let Q := Finset.univ.image q
  have hQS : Q ⊆ S := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem i
  let A (e : Finset (Fin 13)) := (Finset.univ : Finset (Fin 13)) \
    (e.biUnion F ∪ (((S \ Q).filter (fun b => (e ∩ b).Nonempty)).image g))
  have enough (i : Fin 4) : 2 ≤ (A (q i)).card :=
    square_room S F Q hQS (q i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      (square_neighbours q inj hit i) (room i) g
  obtain ⟨h, fresh, inside⟩ := square_assign q inj dis02 dis13 A enough
  exact square_paste S Q F g h hQS oldA oldP fresh inside

lemma kernel_list_color {α : Type} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (ker : ∀ T : Finset α, ∃ K ⊆ T, (∀ a ∈ K, ∀ b ∈ K, ¬ R a b) ∧
      ∀ a ∈ T, a ∉ K → ∃ b ∈ K, R a b)
    (S : Finset α) (L : α → Finset (Fin 13))
    (enough : ∀ a ∈ S, (S.filter (R a)).card < (L a).card) :
    ∃ c : α → Fin 13, (∀ a ∈ S, c a ∈ L a) ∧
      ∀ a ∈ S, ∀ b ∈ S, R a b → c a ≠ c b := by
  classical
  revert L
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro L enough
    by_cases hs : S.Nonempty
    · obtain ⟨v, hv⟩ := hs
      have hpos : 0 < (L v).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (enough v hv)
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      let T := S.filter (fun a => k ∈ L a)
      obtain ⟨K, hKT, independent, absorbs⟩ := ker T
      have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hv, hk⟩
      have hK : K.Nonempty := by
        by_cases hvK : v ∈ K
        · exact ⟨v, hvK⟩
        · obtain ⟨b, hb, _⟩ := absorbs v hvT hvK
          exact ⟨b, hb⟩
      let D := S \ K
      have proper : D ⊂ S := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        obtain ⟨b, hb⟩ := hK
        have hbS : b ∈ S := (Finset.mem_filter.mp (hKT hb)).1
        intro h
        have hbD : b ∈ D := h.symm ▸ hbS
        exact (Finset.mem_sdiff.mp hbD).2 hb
      let L' := fun a => (L a).erase k
      have smaller (a : α) (ha : a ∈ D) : (D.filter (R a)).card < (L' a).card := by
        obtain ⟨haS, haK⟩ := Finset.mem_sdiff.mp ha
        have hprev := enough a haS
        have sub : D.filter (R a) ⊆ S.filter (R a) := by
          intro b hb
          obtain ⟨hbD, hab⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbD).1, hab⟩
        change (D.filter (R a)).card < ((L a).erase k).card
        by_cases hak : k ∈ L a
        · obtain ⟨b, hb, hab⟩ := absorbs a (Finset.mem_filter.mpr ⟨haS, hak⟩) haK
          have hbS : b ∈ S := (Finset.mem_filter.mp (hKT hb)).1
          have strict : D.filter (R a) ⊂ S.filter (R a) := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨sub, ?_⟩
            intro h
            have hbOld : b ∈ S.filter (R a) := Finset.mem_filter.mpr ⟨hbS, hab⟩
            have hbNew : b ∈ D.filter (R a) := h.symm ▸ hbOld
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbNew).1).2 hb
          have hdrop := Finset.card_lt_card strict
          rw [Finset.card_erase_of_mem hak]
          omega
        · rw [Finset.erase_eq_of_notMem hak]
          exact Nat.lt_of_le_of_lt (Finset.card_le_card sub) hprev
      obtain ⟨f, allowed, distinct⟩ := ih D proper L' smaller
      let c : α → Fin 13 := fun a => if a ∈ K then k else f a
      have rest (a : α) (ha : a ∈ S) (haK : a ∉ K) : f a ≠ k ∧ f a ∈ L a :=
        Finset.mem_erase.mp (allowed a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))
      refine ⟨c, ?_, ?_⟩
      · intro a ha
        by_cases haK : a ∈ K
        · simpa only [c, if_pos haK] using (Finset.mem_filter.mp (hKT haK)).2
        · simpa only [c, if_neg haK] using (rest a ha haK).2
      · intro a ha b hb hab
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · exact (independent a haK b hbK hab).elim
        · simpa only [c, if_pos haK, if_neg hbK] using (rest b hb hbK).1.symm
        · simpa only [c, if_neg haK, if_pos hbK] using (rest a ha haK).1
        · simpa only [c, if_neg haK, if_neg hbK] using
            distinct a (Finset.mem_sdiff.mpr ⟨ha, haK⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) hab
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro a ha
        exact (hs ⟨a, ha⟩).elim
      · intro a ha
        exact (hs ⟨a, ha⟩).elim

lemma five_orientation :
    ∃ R : Fin 10 → Fin 10 → Prop,
      (∀ T : Finset (Fin 10), ∃ K ⊆ T,
        (∀ a ∈ K, ∀ b ∈ K, ¬ R a b) ∧ ∀ a ∈ T, a ∉ K → ∃ b ∈ K, R a b) ∧
      (∀ i j : Fin 10, i ≠ j →
        (i.val / 5 = j.val / 5 ∨ i.val % 5 = j.val % 5) → R i j ∨ R j i) ∧
      (∀ i : Fin 10, (Finset.univ.filter (fun j => R i j)).card <
        (if i = 0 ∨ i = 6 then 5 else 4)) := by
  let out : Fin 10 → Finset (Fin 10) :=
    ![{1, 2, 3, 4}, {6}, {1, 3, 4}, {1, 8}, {1, 3},
      {0}, {5, 7, 8, 9}, {2, 5}, {5, 7, 9}, {4, 5, 7}]
  refine ⟨fun i j => j ∈ out i, ?_, ?_, ?_⟩
  · intro T
    -- Outside B, every vertex either belongs to K or points to K.
    have cert (K B : Finset (Fin 10))
        (check : (∀ a ∈ K, ∀ b ∈ K, b ∉ out a) ∧
          ∀ a : Fin 10, a ∈ B ∨ a ∈ K ∨ ∃ b ∈ K, b ∈ out a)
        (present : ∀ a ∈ K, a ∈ T) (absent : ∀ a ∈ B, a ∉ T) :
        ∃ S ⊆ T, (∀ a ∈ S, ∀ b ∈ S, b ∉ out a) ∧
          ∀ a ∈ T, a ∉ S → ∃ b ∈ S, b ∈ out a := by
      refine ⟨K, ?_, check.1, ?_⟩
      · intro a ha
        exact present a ha
      · intro a ha hn
        rcases check.2 a with hb | hk | hed
        · exact (absent a hb ha).elim
        · exact (hn hk).elim
        · exact hed
    by_cases h1 : (1 : Fin 10) ∈ T
    · by_cases h5 : (5 : Fin 10) ∈ T
      · exact cert {1, 5} ∅ (by dsimp only [out]; decide)
          (by simp [Finset.forall_mem_insert, h1, h5]) (by simp)
      · by_cases h7 : (7 : Fin 10) ∈ T
        · exact cert {1, 7} {5} (by dsimp only [out]; decide)
            (by simp [Finset.forall_mem_insert, h1, h7]) (by simp [h5])
        · by_cases h9 : (9 : Fin 10) ∈ T
          · exact cert {1, 9} {5, 7} (by dsimp only [out]; decide)
              (by simp [Finset.forall_mem_insert, h1, h9]) (by simp [Finset.forall_mem_insert, h5, h7])
          · by_cases h8 : (8 : Fin 10) ∈ T
            · exact cert {1, 8} {5, 7, 9} (by dsimp only [out]; decide)
                (by simp [Finset.forall_mem_insert, h1, h8]) (by simp [Finset.forall_mem_insert, h5, h7, h9])
            · by_cases h6 : (6 : Fin 10) ∈ T
              · by_cases h3 : (3 : Fin 10) ∈ T
                · exact cert {3, 6} {5, 7, 8, 9} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h3, h6]) (by simp [Finset.forall_mem_insert, h5, h7, h8, h9])
                · by_cases h4 : (4 : Fin 10) ∈ T
                  · exact cert {4, 6} {3, 5, 7, 8} (by dsimp only [out]; decide)
                      (by simp [Finset.forall_mem_insert, h4, h6]) (by simp [Finset.forall_mem_insert, h3, h5, h7, h8])
                  · by_cases h2 : (2 : Fin 10) ∈ T
                    · exact cert {2, 6} {3, 4, 5, 8, 9} (by dsimp only [out]; decide)
                        (by simp [Finset.forall_mem_insert, h2, h6]) (by simp [Finset.forall_mem_insert, h3, h4, h5, h8, h9])
                    · by_cases h0 : (0 : Fin 10) ∈ T
                      · exact cert {0, 6} {2, 3, 4, 7, 8, 9} (by dsimp only [out]; decide)
                          (by simp [Finset.forall_mem_insert, h0, h6]) (by simp [Finset.forall_mem_insert, h2, h3, h4, h7, h8, h9])
                      · exact cert {6} {0, 2, 3, 4, 5, 7, 8, 9} (by dsimp only [out]; decide)
                          (by simp [h6]) (by simp [Finset.forall_mem_insert, h0, h2, h3, h4, h5, h7, h8, h9])
              · exact cert {1} {5, 6, 7, 8, 9} (by dsimp only [out]; decide)
                  (by simp [h1]) (by simp [Finset.forall_mem_insert, h5, h6, h7, h8, h9])
    · by_cases h3 : (3 : Fin 10) ∈ T
      · by_cases h5 : (5 : Fin 10) ∈ T
        · exact cert {3, 5} {1} (by dsimp only [out]; decide)
            (by simp [Finset.forall_mem_insert, h3, h5]) (by simp [h1])
        · by_cases h7 : (7 : Fin 10) ∈ T
          · exact cert {3, 7} {1, 5} (by dsimp only [out]; decide)
              (by simp [Finset.forall_mem_insert, h3, h7]) (by simp [Finset.forall_mem_insert, h1, h5])
          · by_cases h9 : (9 : Fin 10) ∈ T
            · exact cert {3, 9} {1, 5, 7} (by dsimp only [out]; decide)
                (by simp [Finset.forall_mem_insert, h3, h9]) (by simp [Finset.forall_mem_insert, h1, h5, h7])
            · by_cases h8 : (8 : Fin 10) ∈ T
              · by_cases h4 : (4 : Fin 10) ∈ T
                · exact cert {4, 8} {1, 5, 7} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h4, h8]) (by simp [Finset.forall_mem_insert, h1, h5, h7])
                · by_cases h2 : (2 : Fin 10) ∈ T
                  · exact cert {2, 8} {1, 4, 5, 9} (by dsimp only [out]; decide)
                      (by simp [Finset.forall_mem_insert, h2, h8]) (by simp [Finset.forall_mem_insert, h1, h4, h5, h9])
                  · by_cases h0 : (0 : Fin 10) ∈ T
                    · exact cert {0, 8} {1, 2, 4, 7, 9} (by dsimp only [out]; decide)
                        (by simp [Finset.forall_mem_insert, h0, h8]) (by simp [Finset.forall_mem_insert, h1, h2, h4, h7, h9])
                    · exact cert {8} {0, 1, 2, 4, 5, 7, 9} (by dsimp only [out]; decide)
                        (by simp [h8]) (by simp [Finset.forall_mem_insert, h0, h1, h2, h4, h5, h7, h9])
              · by_cases h6 : (6 : Fin 10) ∈ T
                · exact cert {3, 6} {5, 7, 8, 9} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h3, h6]) (by simp [Finset.forall_mem_insert, h5, h7, h8, h9])
                · exact cert {3} {1, 5, 6, 7, 8, 9} (by dsimp only [out]; decide)
                    (by simp [h3]) (by simp [Finset.forall_mem_insert, h1, h5, h6, h7, h8, h9])
      · by_cases h4 : (4 : Fin 10) ∈ T
        · by_cases h5 : (5 : Fin 10) ∈ T
          · exact cert {4, 5} {1, 3} (by dsimp only [out]; decide)
              (by simp [Finset.forall_mem_insert, h4, h5]) (by simp [Finset.forall_mem_insert, h1, h3])
          · by_cases h7 : (7 : Fin 10) ∈ T
            · exact cert {4, 7} {1, 3, 5} (by dsimp only [out]; decide)
                (by simp [Finset.forall_mem_insert, h4, h7]) (by simp [Finset.forall_mem_insert, h1, h3, h5])
            · by_cases h8 : (8 : Fin 10) ∈ T
              · exact cert {4, 8} {1, 5, 7} (by dsimp only [out]; decide)
                  (by simp [Finset.forall_mem_insert, h4, h8]) (by simp [Finset.forall_mem_insert, h1, h5, h7])
              · by_cases h6 : (6 : Fin 10) ∈ T
                · exact cert {4, 6} {3, 5, 7, 8} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h4, h6]) (by simp [Finset.forall_mem_insert, h3, h5, h7, h8])
                · exact cert {4} {1, 3, 5, 6, 7, 8} (by dsimp only [out]; decide)
                    (by simp [h4]) (by simp [Finset.forall_mem_insert, h1, h3, h5, h6, h7, h8])
        · by_cases h2 : (2 : Fin 10) ∈ T
          · by_cases h5 : (5 : Fin 10) ∈ T
            · exact cert {2, 5} {1, 3, 4} (by dsimp only [out]; decide)
                (by simp [Finset.forall_mem_insert, h2, h5]) (by simp [Finset.forall_mem_insert, h1, h3, h4])
            · by_cases h9 : (9 : Fin 10) ∈ T
              · exact cert {2, 9} {1, 3, 4, 5} (by dsimp only [out]; decide)
                  (by simp [Finset.forall_mem_insert, h2, h9]) (by simp [Finset.forall_mem_insert, h1, h3, h4, h5])
              · by_cases h8 : (8 : Fin 10) ∈ T
                · exact cert {2, 8} {1, 4, 5, 9} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h2, h8]) (by simp [Finset.forall_mem_insert, h1, h4, h5, h9])
                · by_cases h6 : (6 : Fin 10) ∈ T
                  · exact cert {2, 6} {3, 4, 5, 8, 9} (by dsimp only [out]; decide)
                      (by simp [Finset.forall_mem_insert, h2, h6]) (by simp [Finset.forall_mem_insert, h3, h4, h5, h8, h9])
                  · exact cert {2} {1, 3, 4, 5, 6, 8, 9} (by dsimp only [out]; decide)
                      (by simp [h2]) (by simp [Finset.forall_mem_insert, h1, h3, h4, h5, h6, h8, h9])
          · by_cases h0 : (0 : Fin 10) ∈ T
            · by_cases h7 : (7 : Fin 10) ∈ T
              · exact cert {0, 7} {1, 2, 3, 4} (by dsimp only [out]; decide)
                  (by simp [Finset.forall_mem_insert, h0, h7]) (by simp [Finset.forall_mem_insert, h1, h2, h3, h4])
              · by_cases h9 : (9 : Fin 10) ∈ T
                · exact cert {0, 9} {1, 2, 3, 4, 7} (by dsimp only [out]; decide)
                    (by simp [Finset.forall_mem_insert, h0, h9]) (by simp [Finset.forall_mem_insert, h1, h2, h3, h4, h7])
                · by_cases h8 : (8 : Fin 10) ∈ T
                  · exact cert {0, 8} {1, 2, 4, 7, 9} (by dsimp only [out]; decide)
                      (by simp [Finset.forall_mem_insert, h0, h8]) (by simp [Finset.forall_mem_insert, h1, h2, h4, h7, h9])
                  · by_cases h6 : (6 : Fin 10) ∈ T
                    · exact cert {0, 6} {2, 3, 4, 7, 8, 9} (by dsimp only [out]; decide)
                        (by simp [Finset.forall_mem_insert, h0, h6]) (by simp [Finset.forall_mem_insert, h2, h3, h4, h7, h8, h9])
                    · exact cert {0} {1, 2, 3, 4, 6, 7, 8, 9} (by dsimp only [out]; decide)
                        (by simp [h0]) (by simp [Finset.forall_mem_insert, h1, h2, h3, h4, h6, h7, h8, h9])
            · by_cases h5 : (5 : Fin 10) ∈ T
              · exact cert {5} {0, 1, 2, 3, 4} (by dsimp only [out]; decide)
                  (by simp [h5]) (by simp [Finset.forall_mem_insert, h0, h1, h2, h3, h4])
              · by_cases h7 : (7 : Fin 10) ∈ T
                · exact cert {7} {0, 1, 2, 3, 4, 5} (by dsimp only [out]; decide)
                    (by simp [h7]) (by simp [Finset.forall_mem_insert, h0, h1, h2, h3, h4, h5])
                · by_cases h9 : (9 : Fin 10) ∈ T
                  · exact cert {9} {0, 1, 2, 3, 4, 5, 7} (by dsimp only [out]; decide)
                      (by simp [h9]) (by simp [Finset.forall_mem_insert, h0, h1, h2, h3, h4, h5, h7])
                  · by_cases h8 : (8 : Fin 10) ∈ T
                    · exact cert {8} {0, 1, 2, 4, 5, 7, 9} (by dsimp only [out]; decide)
                        (by simp [h8]) (by simp [Finset.forall_mem_insert, h0, h1, h2, h4, h5, h7, h9])
                    · by_cases h6 : (6 : Fin 10) ∈ T
                      · exact cert {6} {0, 2, 3, 4, 5, 7, 8, 9} (by dsimp only [out]; decide)
                          (by simp [h6]) (by simp [Finset.forall_mem_insert, h0, h2, h3, h4, h5, h7, h8, h9])
                      · exact cert ∅ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} (by dsimp only [out]; decide)
                          (by simp) (by simp [Finset.forall_mem_insert, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
  · dsimp only [out]
    decide
  · have bound : ∀ i : Fin 10, (out i).card < (if i = 0 ∨ i = 6 then 5 else 4) := by
      dsimp only [out]
      decide
    intro i
    refine lt_of_eq_of_lt ?_ (bound i)
    apply congrArg Finset.card
    ext j
    simp

lemma five_normalized_lists (A B : Fin 5 → Finset (Fin 13))
    (ha : ∀ i, 4 ≤ (A i).card) (hb : ∀ i, 4 ≤ (B i).card)
    (h0 : 5 ≤ (A 0).card) (h1 : 5 ≤ (B 1).card) :
    ∃ a b : Fin 5 → Fin 13, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, a i ∈ A i ∧ b i ∈ B i ∧ a i ≠ b i := by
  classical
  obtain ⟨R, ker, cover, bound⟩ := five_orientation
  let L : Fin 10 → Finset (Fin 13) :=
    ![A 0, A 1, A 2, A 3, A 4, B 0, B 1, B 2, B 3, B 4]
  have enough (x : Fin 10) (_ : x ∈ (Finset.univ : Finset (Fin 10))) :
      ((Finset.univ : Finset (Fin 10)).filter (R x)).card < (L x).card := by
    apply (bound x).trans_le
    fin_cases x <;> simp [L] <;> first | exact h0 | exact h1 | apply ha | apply hb
  obtain ⟨c, hc, hp⟩ := kernel_list_color R ker Finset.univ L enough
  let u (i : Fin 5) : Fin 10 := ⟨i.val, by have := i.isLt; omega⟩
  let v (i : Fin 5) : Fin 10 := ⟨i.val + 5, by have := i.isLt; omega⟩
  have conflict {x y : Fin 10} (hne : x ≠ y)
      (h : x.val / 5 = y.val / 5 ∨ x.val % 5 = y.val % 5) : c x ≠ c y := by
    rcases cover x y hne h with hxy | hyx
    · exact hp x (Finset.mem_univ _) y (Finset.mem_univ _) hxy
    · exact (hp y (Finset.mem_univ _) x (Finset.mem_univ _) hyx).symm
  have hu : Function.Injective u := fun _ _ h => Fin.ext (congrArg (fun k : Fin 10 => k.val) h)
  have hv : Function.Injective v := by
    intro i j h
    have hval : i.val + 5 = j.val + 5 := congrArg (fun k : Fin 10 => k.val) h
    exact Fin.ext (Nat.add_right_cancel hval)
  have urow (i j : Fin 5) : (u i).val / 5 = (u j).val / 5 := by
    change i.val / 5 = j.val / 5
    have := i.isLt
    have := j.isLt
    omega
  have vrow (i j : Fin 5) : (v i).val / 5 = (v j).val / 5 := by
    change (i.val + 5) / 5 = (j.val + 5) / 5
    have := i.isLt
    have := j.isLt
    omega
  have col (i : Fin 5) : u i ≠ v i ∧ (u i).val % 5 = (v i).val % 5 := by
    constructor
    · intro h
      have abs : i.val = i.val + 5 := congrArg (fun k : Fin 10 => k.val) h
      omega
    · change i.val % 5 = (i.val + 5) % 5
      omega
  have Lu (i : Fin 5) : L (u i) = A i := by fin_cases i <;> rfl
  have Lv (i : Fin 5) : L (v i) = B i := by fin_cases i <;> rfl
  refine ⟨fun i => c (u i), fun i => c (v i), ?_, ?_, ?_⟩
  · intro i j h
    by_contra hij
    exact conflict (fun h => hij (hu h)) (Or.inl (urow i j)) h
  · intro i j h
    by_contra hij
    exact conflict (fun h => hij (hv h)) (Or.inl (vrow i j)) h
  · intro i
    exact ⟨Lu i ▸ hc (u i) (Finset.mem_univ _), Lv i ▸ hc (v i) (Finset.mem_univ _),
      conflict (col i).1 (Or.inr (col i).2)⟩

lemma five_long_lists (A B : Fin 5 → Finset (Fin 13))
    (ha : ∀ i, 4 ≤ (A i).card) (hb : ∀ i, 4 ≤ (B i).card)
    (p q : Fin 5) (hpq : p ≠ q) (hp : 5 ≤ (A p).card) (hq : 5 ≤ (B q).card) :
    ∃ a b : Fin 5 → Fin 13, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, a i ∈ A i ∧ b i ∈ B i ∧ a i ≠ b i := by
  classical
  let τ := Equiv.swap (0 : Fin 5) p
  let j := τ.symm q
  have hzero : τ 0 = p := by simp [τ]
  have hj : j ≠ 0 := by
    intro h
    have e : τ j = q := τ.apply_symm_apply q
    exact hpq (hzero.symm.trans ((congrArg τ h).symm.trans e))
  let σ := (Equiv.swap (1 : Fin 5) j).trans τ
  have hσ0 : σ 0 = p := by
    change τ (Equiv.swap 1 j 0) = p
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hj.symm]
    exact hzero
  have hσ1 : σ 1 = q := by
    change τ (Equiv.swap 1 j 1) = q
    rw [Equiv.swap_apply_left]
    exact τ.apply_symm_apply _
  obtain ⟨a, b, hia, hib, h⟩ := five_normalized_lists (fun i => A (σ i)) (fun i => B (σ i))
    (fun i => ha _) (fun i => hb _) (hσ0.symm ▸ hp) (hσ1.symm ▸ hq)
  refine ⟨a ∘ σ.symm, b ∘ σ.symm, hia.comp σ.symm.injective, hib.comp σ.symm.injective, ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)

lemma five_reserve (U V : Finset (Fin 13)) (F : Fin 5 → Finset (Fin 13))
    (hu : U.card ≤ 3) (hv : V.card ≤ 3) (hf : ∀ i, (F i).card ≤ 5) :
    ∃ t : Fin 13, t ∉ U ∧ t ∉ V ∧ ∃ p q : Fin 5, p ≠ q ∧
      (insert t (U ∪ F p)).card ≤ 8 ∧ (insert t (V ∪ F q)).card ≤ 8 := by
  classical
  have outside (X Y : Finset (Fin 13)) (h : Y.card < X.card) : ∃ t ∈ X, t ∉ Y := by
    by_contra hn
    have sub : X ⊆ Y := by
      intro t ht
      by_contra hY
      exact hn ⟨t, ht, hY⟩
    exact (Nat.not_le_of_lt h) (Finset.card_le_card sub)
  have tight (W : Finset (Fin 13)) (hw : W.card ≤ 3) (i : Fin 5) (h : ¬ (W ∪ F i).card ≤ 7) :
      (F i).card = 5 ∧ Disjoint W (F i) := by
    have add := Finset.card_union_le W (F i)
    have hi := hf i
    exact ⟨by omega, Finset.card_union_eq_card_add_card.mp (by omega)⟩
  have good (W : Finset (Fin 13)) (hw : W.card ≤ 3) (i : Fin 5) {t : Fin 13} (ht : t ∈ F i) :
      (insert t (W ∪ F i)).card ≤ 8 := by
    rw [Finset.insert_eq_of_mem (Finset.mem_union.mpr (Or.inr ht) : t ∈ W ∪ F i)]
    have add := Finset.card_union_le W (F i)
    have hi := hf i
    omega
  have one_row (W Z : Finset (Fin 13)) (hw : W.card ≤ 3) (hz : Z.card ≤ 3) (i : Fin 5) :
      ∃ t : Fin 13, t ∉ W ∧ t ∉ Z ∧ (insert t (W ∪ F i)).card ≤ 8 := by
    by_cases h : (W ∪ F i).card ≤ 7
    · have lt : (W ∪ Z).card < (Finset.univ : Finset (Fin 13)).card := by
        have add := Finset.card_union_le W Z
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨t, _, ht⟩ := outside Finset.univ (W ∪ Z) lt
      exact ⟨t, fun hW => ht (Finset.mem_union.mpr (Or.inl hW)),
        fun hZ => ht (Finset.mem_union.mpr (Or.inr hZ)),
        (Finset.card_insert_le _ _).trans (by omega)⟩
    · obtain ⟨hcard, hd⟩ := tight W hw i h
      obtain ⟨t, ht, hZ⟩ := outside (F i) Z (by omega)
      exact ⟨t, fun hW => Finset.disjoint_left.mp hd hW ht, hZ, good W hw i ht⟩
  have step : ∀ i : Fin 5, i ≠ i + 1 := by decide
  by_cases easyU : ∃ p, (U ∪ F p).card ≤ 7
  · obtain ⟨p, hp⟩ := easyU
    obtain ⟨t, htV, htU, hq⟩ := one_row V U hv hu (p + 1)
    exact ⟨t, htU, htV, p, p + 1, step p, (Finset.card_insert_le _ _).trans (by omega), hq⟩
  by_cases easyV : ∃ q, (V ∪ F q).card ≤ 7
  · obtain ⟨q, hq⟩ := easyV
    obtain ⟨t, htU, htV, hp⟩ := one_row U V hu hv (q + 1)
    exact ⟨t, htU, htV, q + 1, q, (step q).symm, hp, (Finset.card_insert_le _ _).trans (by omega)⟩
  have hardU (i : Fin 5) := tight U hu i (fun h => easyU ⟨i, h⟩)
  have hardV (i : Fin 5) := tight V hv i (fun h => easyV ⟨i, h⟩)
  have sizes (i : Fin 5) : (F i).card = 5 := (hardU i).1
  have overlap : ∃ p q : Fin 5, p ≠ q ∧ ∃ t ∈ F p, t ∈ F q := by
    by_contra hn
    have hd : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint F := by
      intro p _ q _ hpq
      change Disjoint (F p) (F q)
      rw [Finset.disjoint_left]
      intro t htp htq
      exact hn ⟨p, q, hpq, t, htp, htq⟩
    have hcard : ((Finset.univ : Finset (Fin 5)).biUnion F).card = 25 := by
      rw [Finset.card_biUnion hd]
      simp [sizes]
    have hle := Finset.card_le_card (Finset.subset_univ ((Finset.univ : Finset (Fin 5)).biUnion F))
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨p, q, hpq, t, htp, htq⟩ := overlap
  exact ⟨t, fun h => Finset.disjoint_left.mp (hardU p).2 h htp,
    fun h => Finset.disjoint_left.mp (hardV q).2 h htq, p, q, hpq, good U hu p htp, good V hv q htq⟩

lemma five_edge_budgets (P S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (f : Fin 5 → Fin 13) (hSP : S ⊆ P) (huv : u ≠ v)
    (fi : Function.Injective f) (off : ∀ i, f i ≠ u ∧ f i ≠ v)
    (shape : ∀ e, e ∈ S ↔ e = ({u, v} : Finset (Fin 13)) ∨
      (∃ i, e = {u, f i}) ∨ (∃ i, e = {v, f i}))
    (budget : ∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) :
    (F u).card ≤ 3 ∧ (F v).card ≤ 3 ∧ ∀ i, (F (f i)).card ≤ 5 := by
  classical
  have central : ({u, v} : Finset (Fin 13)) ∈ P := hSP ((shape _).mpr (Or.inl rfl))
  have left (i : Fin 5) : ({u, f i} : Finset (Fin 13)) ∈ P :=
    hSP ((shape _).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have right (i : Fin 5) : ({v, f i} : Finset (Fin 13)) ∈ P :=
    hSP ((shape _).mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
  have center_bound (z w : Fin 13) (hw : w ≠ z) (hz : ∀ i, f i ≠ z) (hf : ∀ i, f i ≠ w)
      (hc : ({z, w} : Finset (Fin 13)) ∈ P) (hs : ∀ i, ({z, f i} : Finset (Fin 13)) ∈ P) :
      (F z).card ≤ 3 := by
    let edge (i : Fin 5) : Finset (Fin 13) := {z, f i}
    have inj : Function.Injective edge := by
      intro i j h
      have hm : f i ∈ edge j := by rw [← h]; simp [edge]
      have he : f i = z ∨ f i = f j := by
        simpa only [edge, Finset.mem_insert, Finset.mem_singleton] using hm
      exact fi (he.resolve_left (hz i))
    let E := Finset.univ.image edge
    have hnot : ({z, w} : Finset (Fin 13)) ∉ E := by
      intro h
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      have hm : w ∈ edge i := by rw [he]; simp
      have heq : w = z ∨ w = f i := by
        simpa only [edge, Finset.mem_insert, Finset.mem_singleton] using hm
      exact (hf i) (heq.resolve_left hw).symm
    have hcard : (insert ({z, w} : Finset (Fin 13)) E).card = 6 := by
      rw [Finset.card_insert_of_notMem hnot]
      simp only [E, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    have sub : insert ({z, w} : Finset (Fin 13)) E ⊆ P.filter (fun b => z ∈ b) := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact Finset.mem_filter.mpr ⟨hc, by simp⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨hs i, by simp [edge]⟩
    have hdeg := Finset.card_le_card sub
    have hbudget := budget z
    omega
  refine ⟨center_bound u v huv.symm (fun i => (off i).1) (fun i => (off i).2) central left,
    center_bound v u huv (fun i => (off i).2) (fun i => (off i).1) ?_ right, ?_⟩
  · rw [Finset.pair_comm v u]
    exact central
  · intro i
    have hpos : 0 < (P.filter (fun b => f i ∈ b)).card :=
      Finset.card_pos.mpr ⟨{u, f i}, Finset.mem_filter.mpr ⟨left i, by simp⟩⟩
    have hbudget := budget (f i)
    omega

lemma five_edges_paste (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (f : Fin 5 → Fin 13) (huv : u ≠ v) (fi : Function.Injective f)
    (off : ∀ i, f i ≠ u ∧ f i ≠ v)
    (shape : ∀ e, e ∈ S ↔ e = ({u,v} : Finset (Fin 13)) ∨
      (∃ i, e = {u,f i}) ∨ (∃ i, e = {v,f i}))
    (t : Fin 13) (tu : t ∉ F u) (tv : t ∉ F v)
    (a b : Fin 5 → Fin 13) (ia : Function.Injective a) (ib : Function.Injective b)
    (mem : ∀ i, (a i ∉ insert t (F u ∪ F (f i))) ∧
      (b i ∉ insert t (F v ∪ F (f i))) ∧ a i ≠ b i) :
    ∃ c : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, c e ∉ F x) ∧
      ∀ e ∈ S, ∀ b ∈ S, e ≠ b → (e ∩ b).Nonempty → c e ≠ c b := by
  classical
  let idx (e : Finset (Fin 13)) : Fin 5 := if h : ∃ i, f i ∈ e then h.choose else 0
  have index (w : Fin 13) (hw : ∀ j, f j ≠ w) (i : Fin 5) :
      idx ({w, f i} : Finset (Fin 13)) = i := by
    have h : ∃ j, f j ∈ ({w, f i} : Finset (Fin 13)) := ⟨i, by simp⟩
    change (if h' : ∃ j, f j ∈ ({w, f i} : Finset (Fin 13)) then h'.choose else 0) = i
    rw [dif_pos h]
    apply fi
    rcases Finset.mem_insert.mp h.choose_spec with hleft | hright
    · exact (hw _ hleft).elim
    · exact Finset.mem_singleton.mp hright
  let c : Finset (Fin 13) → Fin 13 := fun e =>
    if u ∈ e then (if v ∈ e then t else a (idx e)) else b (idx e)
  have middle : c {u,v} = t := by simp [c]
  have leftRow (i : Fin 5) : c {u,f i} = a i := by
    have hv : v ∉ ({u,f i} : Finset (Fin 13)) := by simp [huv.symm, (off i).2.symm]
    simp only [c, Finset.mem_insert_self, if_true, if_neg hv, index u (fun j => (off j).1) i]
  have rightRow (i : Fin 5) : c {v,f i} = b i := by
    have hu : u ∉ ({v,f i} : Finset (Fin 13)) := by simp [huv, (off i).1.symm]
    simp only [c, if_neg hu, index v (fun j => (off j).2) i]
  have unpack (q w z : Fin 13) (h : q ∉ insert t (F w ∪ F z)) :
      q ≠ t ∧ q ∉ F w ∧ q ∉ F z := by
    simpa only [Finset.mem_insert, Finset.mem_union, not_or] using h
  have leftGood (i : Fin 5) := unpack (a i) u (f i) (mem i).1
  have rightGood (i : Fin 5) := unpack (b i) v (f i) (mem i).2.1
  have allowed (q w z : Fin 13) (hw : q ∉ F w) (hz : q ∉ F z) :
      ∀ x ∈ ({w,z} : Finset (Fin 13)), q ∉ F x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact h.symm ▸ hw
    · exact h.symm ▸ hz
  have cross (i j : Fin 5)
      (hit : (({u,f i} : Finset (Fin 13)) ∩ {v,f j}).Nonempty) : i = j := by
    obtain ⟨x, hx⟩ := hit
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · exact (huv (hl.symm.trans hr)).elim
    · exact ((off j).1 (hr.symm.trans hl)).elim
    · exact ((off i).2 (hl.symm.trans hr)).elim
    · exact fi (hl.symm.trans hr)
  refine ⟨c, ?_, ?_⟩
  · intro e he
    rcases (shape e).mp he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [middle]
      exact allowed t u v tu tv
    · rw [leftRow]
      exact allowed (a i) u (f i) (leftGood i).2.1 (leftGood i).2.2
    · rw [rightRow]
      exact allowed (b i) v (f i) (rightGood i).2.1 (rightGood i).2.2
  · intro e he d hd hne hit
    rcases (shape e).mp he with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases (shape d).mp hd with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · simpa only [middle, leftRow] using (leftGood j).1.symm
    · simpa only [middle, rightRow] using (rightGood j).1.symm
    · simpa only [leftRow, middle] using (leftGood i).1
    · intro hc
      have heq : a i = a j := by simpa only [leftRow] using hc
      exact hne (congrArg (fun k => ({u,f k} : Finset (Fin 13))) (ia heq))
    · have hij := cross i j hit
      subst j
      simpa only [leftRow, rightRow] using (mem i).2.2
    · simpa only [rightRow, middle] using (rightGood i).1
    · have hflip : (({u,f j} : Finset (Fin 13)) ∩ {v,f i}).Nonempty := by
        rwa [Finset.inter_comm]
      have hij := (cross j i hflip).symm
      subst j
      simpa only [rightRow, leftRow] using (mem i).2.2.symm
    · intro hc
      have heq : b i = b j := by simpa only [rightRow] using hc
      exact hne (congrArg (fun k => ({v,f k} : Finset (Fin 13))) (ib heq))

lemma five_hubs_colour (P S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (f : Fin 5 → Fin 13) (hSP : S ⊆ P) (huv : u ≠ v)
    (fi : Function.Injective f) (off : ∀ i, f i ≠ u ∧ f i ≠ v)
    (shape : ∀ e, e ∈ S ↔ e = ({u,v} : Finset (Fin 13)) ∨
      (∃ i, e = {u,f i}) ∨ (∃ i, e = {v,f i}))
    (budget : ∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) :
    ∃ c : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, c e ∉ F x) ∧
      ∀ e ∈ S, ∀ b ∈ S, e ≠ b → (e ∩ b).Nonempty → c e ≠ c b := by
  classical
  obtain ⟨hu, hv, hf⟩ := five_edge_budgets P S F u v f hSP huv fi off shape budget
  obtain ⟨t, tu, tv, p, q, hpq, longerU, longerV⟩ := five_reserve (F u) (F v) (fun i => F (f i)) hu hv hf
  let A (z : Fin 13) (i : Fin 5) := (Finset.univ : Finset (Fin 13)) \ insert t (F z ∪ F (f i))
  have total (z : Fin 13) (i : Fin 5) :
      (A z i).card + (insert t (F z ∪ F (f i))).card = 13 := calc
    _ = (Finset.univ : Finset (Fin 13)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    _ = 13 := by simp
  have four (z : Fin 13) (hz : (F z).card ≤ 3) (i : Fin 5) : 4 ≤ (A z i).card := by
    have h := total z i
    have union := Finset.card_union_le (F z) (F (f i))
    have ins := Finset.card_insert_le t (F z ∪ F (f i))
    have leaf := hf i
    omega
  have h1 := total u p
  have h2 := total v q
  obtain ⟨a, b, ia, ib, allowed⟩ := five_long_lists (A u) (A v) (four u hu) (four v hv)
    p q hpq (by omega) (by omega)
  apply five_edges_paste S F u v f huv fi off shape t tu tv a b ia ib
  intro i
  obtain ⟨hai, hbi, distinct⟩ := allowed i
  exact ⟨(Finset.mem_sdiff.mp hai).2, (Finset.mem_sdiff.mp hbi).2, distinct⟩

lemma one_long_hall (X : Finset (Fin 13)) (L : Fin 13 → Finset (Fin 13))
    (short : ∀ x ∈ X, X.card ≤ (L x).card + 1)
    (long : ∃ x ∈ X, X.card ≤ (L x).card) :
    ∃ b : Fin 13 → Fin 13, (∀ x ∈ X, b x ∈ L x) ∧ Set.InjOn b (X : Set (Fin 13)) := by
  classical
  let avail : {x : Fin 13 // x ∈ X} → Finset (Fin 13) := fun x => L x.val
  have total : (Finset.univ : Finset {x : Fin 13 // x ∈ X}).card = X.card := by simp
  have hall (Y : Finset {x : Fin 13 // x ∈ X}) : Y.card ≤ (Y.biUnion avail).card := by
    have contains (x : {x : Fin 13 // x ∈ X}) (hx : x ∈ Y) :
        (L x.val).card ≤ (Y.biUnion avail).card := by
      apply Finset.card_le_card
      intro k hk
      exact Finset.mem_biUnion.mpr ⟨x, hx, hk⟩
    by_cases full : Y = Finset.univ
    · obtain ⟨x, hx, hbig⟩ := long
      have hmem : (⟨x, hx⟩ : {z : Fin 13 // z ∈ X}) ∈ Y := by simp [full]
      have hle := contains ⟨x, hx⟩ hmem
      calc
        Y.card = X.card := by simpa only [full] using total
        _ ≤ (L x).card := hbig
        _ ≤ (Y.biUnion avail).card := hle
    · by_cases ne : Y.Nonempty
      · obtain ⟨x, hx⟩ := ne
        have proper : Y ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, full⟩
        have hlt := Finset.card_lt_card proper
        have hlist := short x.val x.property
        have hsub := contains x hx
        omega
      · have zero : Y.card = 0 := by
          by_contra h
          exact ne (Finset.card_pos.mp (by omega))
        omega
  obtain ⟨g, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  let b : Fin 13 → Fin 13 := fun x => if hx : x ∈ X then g ⟨x, hx⟩ else 0
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    simpa only [b, dif_pos hx, avail] using hmem ⟨x, hx⟩
  · intro x hx y hy heq
    change x ∈ X at hx
    change y ∈ X at hy
    have hxy : g ⟨x, hx⟩ = g ⟨y, hy⟩ := by simpa only [b, dif_pos hx, dif_pos hy] using heq
    exact congrArg Subtype.val (hinj hxy)

lemma six_spokes_preset (X : Finset (Fin 13)) (hx : X.card = 6) (U : Finset (Fin 13))
    (hu : U.card ≤ 3) (F : Fin 13 → Finset (Fin 13)) (cap : ∀ x ∈ X, (F x).card ≤ 5)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun z => k ∈ F z ∧ l ∈ F z)).card ≤ 4)
    (w : Fin 13) (hw : w ∈ X) (t : Fin 13) (tu : t ∉ U) (tw : t ∉ F w) :
    ∃ a : Fin 13 → Fin 13, a w = t ∧ (∀ x ∈ X, a x ∉ U ∧ a x ∉ F x) ∧
      Set.InjOn a (X : Set (Fin 13)) := by
  classical
  let W := X.erase w
  let A := (Finset.univ : Finset (Fin 13)) \ insert t U
  have hW : W.card = 5 := by simp only [W, Finset.card_erase_of_mem hw, hx]
  have hA : 9 ≤ A.card := by
    have hc : A.card + (insert t U).card = 13 := calc
      _ = (Finset.univ : Finset (Fin 13)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert t U))
      _ = 13 := by simp
    have hi := Finset.card_insert_le t U
    omega
  let L (x : ↑W) := A \ F x.val
  have hall (s : Finset ↑W) : s.card ≤ (s.biUnion L).card := by
    have hsize : s.card ≤ 5 := by
      simpa only [Finset.card_univ, Fintype.card_coe, hW] using Finset.card_le_card (Finset.subset_univ s)
    by_cases hs : s.card ≤ 4
    · by_cases hz : s.card = 0
      · rw [hz]
        exact Nat.zero_le _
      obtain ⟨x, hxS⟩ := Finset.card_ne_zero.mp hz
      have hsub : L x ⊆ s.biUnion L := by
        intro k hk
        exact Finset.mem_biUnion.mpr ⟨x, hxS, hk⟩
      have left : A.card ≤ (L x).card + (F x.val).card := Finset.card_le_card_sdiff_add_card
      have right := cap x.val (Finset.mem_erase.mp x.property).2
      have hle := Finset.card_le_card hsub
      omega
    · let D := s.biUnion L
      have forced {k : Fin 13} (hk : k ∈ A \ D) {x : ↑W} (hxS : x ∈ s) : k ∈ F x.val := by
        obtain ⟨hkA, hkD⟩ := Finset.mem_sdiff.mp hk
        by_contra hn
        exact hkD (Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_sdiff.mpr ⟨hkA, hn⟩⟩)
      have hone : (A \ D).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro k hk l hl
        by_contra hkl
        have hmap : s.card ≤ ((Finset.univ : Finset (Fin 13)).filter (fun z => k ∈ F z ∧ l ∈ F z)).card := by
          apply Finset.card_le_card_of_injOn (fun x : ↑W => x.val)
          · intro x hxS
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, forced hk hxS, forced hl hxS⟩
          · exact Subtype.val_injective.injOn
        exact hs (hmap.trans (overlap k l hkl))
      have hle : A.card ≤ (A \ D).card + D.card := Finset.card_le_card_sdiff_add_card
      change s.card ≤ D.card
      omega
  obtain ⟨f, fi, allowed⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let a (x : Fin 13) := if h : x ∈ W then f ⟨x, h⟩ else t
  have hwW : w ∉ W := by simp [W]
  have aw : a w = t := dif_neg hwW
  have ok (x : Fin 13) (h : x ∈ W) : a x ≠ t ∧ a x ∉ U ∧ a x ∉ F x := by
    have hk : a x ∈ A \ F x := by simpa only [a, dif_pos h] using allowed (⟨x, h⟩ : ↑W)
    obtain ⟨hc, hF⟩ := Finset.mem_sdiff.mp hk
    have hn : a x ∉ insert t U := (Finset.mem_sdiff.mp hc).2
    exact ⟨fun he => hn (Finset.mem_insert.mpr (Or.inl he)),
      fun hu' => hn (Finset.mem_insert.mpr (Or.inr hu')), hF⟩
  refine ⟨a, aw, ?_, ?_⟩
  · intro x hxX
    by_cases h : x = w
    · subst x
      simpa only [aw] using And.intro tu tw
    · exact (ok x (Finset.mem_erase.mpr ⟨h, hxX⟩)).2
  · intro x hxX y hyX he
    by_cases h : x = w
    · subst x
      by_contra hwy
      exact (ok y (Finset.mem_erase.mpr ⟨fun hyw => hwy hyw.symm, hyX⟩)).1 (he.symm.trans aw)
    · have hxW : x ∈ W := Finset.mem_erase.mpr ⟨h, hxX⟩
      by_cases hy : y = w
      · subst y
        exact ((ok x hxW).1 (he.trans aw)).elim
      · have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hy, hyX⟩
        have hxy : f ⟨x, hxW⟩ = f ⟨y, hyW⟩ := by simpa only [a, dif_pos hxW, dif_pos hyW] using he
        exact congrArg Subtype.val (fi hxy)

lemma two_star_paste (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (X Y : Finset (Fin 13)) (huv : u ≠ v)
    (offX : u ∉ X) (offY : u ∉ Y ∧ v ∉ Y)
    (shape : ∀ e, e ∈ S ↔ (∃ x ∈ X, e = ({u, x} : Finset (Fin 13))) ∨
      (∃ y ∈ Y, e = {v, y}))
    (a b : Fin 13 → Fin 13) (ai : Set.InjOn a (X : Set (Fin 13)))
    (bi : Set.InjOn b (Y : Set (Fin 13)))
    (aa : ∀ x ∈ X, a x ∉ F u ∧ a x ∉ F x)
    (bb : ∀ y ∈ Y, b y ∉ F v ∧ b y ∉ F y ∧
      (v ∈ X → b y ≠ a v) ∧ (y ∈ X → b y ≠ a y)) :
    ∃ c : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, c e ∉ F x) ∧
      ∀ e ∈ S, ∀ d ∈ S, e ≠ d → (e ∩ d).Nonempty → c e ≠ c d := by
  classical
  let c (e : Finset (Fin 13)) := if u ∈ e then ∑ z ∈ e.erase u, a z else ∑ z ∈ e.erase v, b z
  have cu (x : Fin 13) (hx : x ∈ X) : c {u, x} = a x := by
    have hux : u ≠ x := fun h => offX (h.symm ▸ hx)
    have hn : u ∉ ({x} : Finset (Fin 13)) := by simpa using hux
    have hm : u ∈ ({u, x} : Finset (Fin 13)) := by simp
    simp only [c, if_pos hm, Finset.erase_insert hn, Finset.sum_singleton]
  have cv (y : Fin 13) (hy : y ∈ Y) : c {v, y} = b y := by
    have huy : u ≠ y := fun h => offY.1 (h.symm ▸ hy)
    have hvy : v ≠ y := fun h => offY.2 (h.symm ▸ hy)
    have hn : v ∉ ({y} : Finset (Fin 13)) := by simpa using hvy
    have hm : u ∉ ({v, y} : Finset (Fin 13)) := by simp [huv, huy]
    simp only [c, if_neg hm, Finset.erase_insert hn, Finset.sum_singleton]
  have cross (x : Fin 13) (hx : x ∈ X) (y : Fin 13) (hy : y ∈ Y)
      (hm : (({u, x} : Finset (Fin 13)) ∩ {v, y}).Nonempty) : a x ≠ b y := by
    obtain ⟨z, hz⟩ := hm
    obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have hxy : x = v ∨ x = y := by
      rcases hp with hzu | hzx
      · rcases hq with hzv | hzy
        · exact (huv (hzu.symm.trans hzv)).elim
        · exact (offY.1 ((hzy.symm.trans hzu) ▸ hy)).elim
      · exact hq.imp (fun h => hzx.symm.trans h) (fun h => hzx.symm.trans h)
    rcases hxy with h | h
    · subst x
      exact ((bb y hy).2.2.1 hx).symm
    · subst x
      exact ((bb y hy).2.2.2 hx).symm
  refine ⟨c, ?_, ?_⟩
  · intro e he z hz
    rcases (shape e).mp he with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [cu x hx]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · simpa only [h] using (aa x hx).1
      · simpa only [h] using (aa x hx).2
    · rw [cv y hy]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · simpa only [h] using (bb y hy).1
      · simpa only [h] using (bb y hy).2.1
  · intro e he d hd hne hm
    rcases (shape e).mp he with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases (shape d).mp hd with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [cu x hx, cu x' hx']
      intro heq
      exact hne (congrArg (fun z : Fin 13 => ({u, z} : Finset (Fin 13))) (ai hx hx' heq))
    · rw [cu x hx, cv y' hy']
      exact cross x hx y' hy' hm
    · rw [cv y hy, cu x' hx']
      exact (cross x' hx' y hy (by rwa [Finset.inter_comm])).symm
    · rw [cv y hy, cv y' hy']
      intro heq
      exact hne (congrArg (fun z : Fin 13 => ({v, z} : Finset (Fin 13))) (bi hy hy' heq))

lemma mixed_preserve (U V W : Finset (Fin 13)) (m : ℕ) (hu : U.card ≤ 3)
    (hv : V.card + m ≤ 7) (hw : W.card ≤ 5) :
    ∃ t : Fin 13, t ∉ U ∧ t ∉ V ∧ (insert t (V ∪ W)).card + m ≤ 12 := by
  classical
  by_cases room : (V ∪ W).card + m ≤ 11
  · have union := Finset.card_union_le U V
    have lt : (U ∪ V).card < (Finset.univ : Finset (Fin 13)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    have ins := Finset.card_insert_le t (V ∪ W)
    exact ⟨t, fun h => ht (Finset.mem_union.mpr (Or.inl h)),
      fun h => ht (Finset.mem_union.mpr (Or.inr h)), by omega⟩
  · have union := Finset.card_union_le V W
    have size : W.card = 5 := by omega
    have dis : Disjoint V W := Finset.card_union_eq_card_add_card.mp (by omega)
    obtain ⟨t, htW, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card (show U.card < W.card by omega)
    refine ⟨t, htU, fun h => Finset.disjoint_left.mp dis h htW, ?_⟩
    rw [Finset.insert_eq_of_mem (Finset.mem_union.mpr (Or.inr htW) : t ∈ V ∪ W)]
    omega

lemma mixed_adjacent_rows (X Y : Finset (Fin 13)) (F : Fin 13 → Finset (Fin 13)) (u v : Fin 13)
    (hx : X.card = 6) (hy : Y.Nonempty) (hvX : v ∈ X)
    (bu : (F u).card ≤ 3) (bv : (F v).card + Y.card ≤ 7)
    (capX : ∀ x ∈ X, (F x).card ≤ 5) (capY : ∀ y ∈ Y, (F y).card ≤ 5)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun z => k ∈ F z ∧ l ∈ F z)).card ≤ 4) :
    ∃ a b : Fin 13 → Fin 13, Set.InjOn a (X : Set (Fin 13)) ∧ Set.InjOn b (Y : Set (Fin 13)) ∧
      (∀ x ∈ X, a x ∉ F u ∧ a x ∉ F x) ∧
      ∀ y ∈ Y, b y ∉ F v ∧ b y ∉ F y ∧ b y ≠ a v ∧ b y ≠ a y := by
  classical
  obtain ⟨w, hw⟩ := hy
  obtain ⟨t, tu, tv, preserved⟩ := mixed_preserve (F u) (F v) (F w) Y.card bu bv (capY w hw)
  obtain ⟨a, av, aa, ai⟩ := six_spokes_preset X hx (F u) bu F capX overlap v hvX t tu tv
  let bad (y : Fin 13) := insert (a y) (insert t (F v ∪ F y))
  let L (y : Fin 13) := (Finset.univ : Finset (Fin 13)) \ bad y
  have total (y : Fin 13) : (L y).card + (bad y).card = 13 := calc
    _ = (Finset.univ : Finset (Fin 13)).card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    _ = 13 := by simp
  have short (y : Fin 13) (hy : y ∈ Y) : Y.card ≤ (L y).card + 1 := by
    have hc := total y
    have fy := capY y hy
    have un := Finset.card_union_le (F v) (F y)
    have i1 := Finset.card_insert_le t (F v ∪ F y)
    have i2 : (bad y).card ≤ (insert t (F v ∪ F y)).card + 1 := Finset.card_insert_le _ _
    omega
  have long : Y.card ≤ (L w).card := by
    have hc := total w
    have i2 : (bad w).card ≤ (insert t (F v ∪ F w)).card + 1 := Finset.card_insert_le _ _
    omega
  obtain ⟨b, good, bi⟩ := one_long_hall Y L short ⟨w, hw, long⟩
  refine ⟨a, b, ai, bi, aa, ?_⟩
  intro y hy
  have ok : b y ∉ insert (a y) (insert t (F v ∪ F y)) := (Finset.mem_sdiff.mp (good y hy)).2
  rw [av]
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ok
  exact ⟨ok.2.2.1, ok.2.2.2, ok.2.1, ok.1⟩

lemma mixed_separate_rows (X Y : Finset (Fin 13)) (F : Fin 13 → Finset (Fin 13)) (u v : Fin 13)
    (hx : X.card = 6) (hy : Y.card = 4) (bu : (F u).card ≤ 3) (bv : (F v).card ≤ 4)
    (capX : ∀ x ∈ X, (F x).card ≤ 5) (capY : ∀ y ∈ Y, (F y).card ≤ 5)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun z => k ∈ F z ∧ l ∈ F z)).card ≤ 4) :
    ∃ a b : Fin 13 → Fin 13, Set.InjOn a (X : Set (Fin 13)) ∧ Set.InjOn b (Y : Set (Fin 13)) ∧
      (∀ x ∈ X, a x ∉ F u ∧ a x ∉ F x) ∧
      ∀ y ∈ Y, b y ∉ F v ∧ b y ∉ F y ∧ (y ∈ X → b y ≠ a y) := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  let bad (a : Fin 13 → Fin 13) (y : Fin 13) := if y ∈ X then insert (a y) (F v ∪ F y) else F v ∪ F y
  have base (y : Fin 13) (hyY : y ∈ Y) : (F v ∪ F y).card ≤ 9 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add bv (capY y hyY))
  have firstRow : ∃ a : Fin 13 → Fin 13, (∀ x ∈ X, a x ∉ F u ∧ a x ∉ F x) ∧
      Set.InjOn a (X : Set (Fin 13)) ∧ (bad a w).card ≤ 9 := by
    by_cases tight : w ∈ X ∧ 8 < (F v ∪ F w).card
    · obtain ⟨hwX, h9⟩ := tight
      have hsum := Finset.card_union_le (F v) (F w)
      have hw5 := capY w hw
      have dis : Disjoint (F v) (F w) := Finset.card_union_eq_card_add_card.mp (by omega)
      obtain ⟨t, htV, htU⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (F u).card < (F v).card by omega)
      have htW : t ∉ F w := Finset.disjoint_left.mp dis htV
      obtain ⟨a, haw, aa, ai⟩ := six_spokes_preset X hx (F u) bu F capX overlap w hwX t htU htW
      have hmem : a w ∈ F v ∪ F w := by rw [haw]; exact Finset.mem_union.mpr (Or.inl htV)
      exact ⟨a, aa, ai, by simpa only [bad, if_pos hwX, Finset.insert_eq_of_mem hmem] using base w hw⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hlt : (F u ∪ F p).card < (Finset.univ : Finset (Fin 13)).card := by
        have hsum := Finset.card_union_le (F u) (F p)
        have hp5 := capX p hp
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨a, _, aa, ai⟩ := six_spokes_preset X hx (F u) bu F capX overlap p hp t
        (fun h => ht (Finset.mem_union.mpr (Or.inl h))) (fun h => ht (Finset.mem_union.mpr (Or.inr h)))
      refine ⟨a, aa, ai, ?_⟩
      by_cases hwX : w ∈ X
      · have h8 : (F v ∪ F w).card ≤ 8 := Nat.le_of_not_gt (fun h => tight ⟨hwX, h⟩)
        simp only [bad, if_pos hwX]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h8)
      · simpa only [bad, if_neg hwX] using base w hw
  obtain ⟨a, aa, ai, aw⟩ := firstRow
  let L (y : Fin 13) := (Finset.univ : Finset (Fin 13)) \ bad a y
  have total (y : Fin 13) : (L y).card + (bad a y).card = 13 := calc
    _ = (Finset.univ : Finset (Fin 13)).card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    _ = 13 := by simp
  have short (y : Fin 13) (hyY : y ∈ Y) : Y.card ≤ (L y).card + 1 := by
    have hbase := base y hyY
    have hc := total y
    have hbound : (bad a y).card ≤ 10 := by
      by_cases h : y ∈ X
      · simpa only [bad, if_pos h] using (Finset.card_insert_le (a y) (F v ∪ F y)).trans (Nat.succ_le_succ hbase)
      · simp only [bad, if_neg h]
        omega
    omega
  have long : Y.card ≤ (L w).card := by have h := total w; omega
  obtain ⟨b, bb, bi⟩ := one_long_hall Y L short ⟨w, hw, long⟩
  refine ⟨a, b, ai, bi, aa, ?_⟩
  intro y hyY
  have ok : b y ∉ bad a y := (Finset.mem_sdiff.mp (bb y hyY)).2
  by_cases h : y ∈ X
  · simp only [bad, if_pos h, Finset.mem_insert, Finset.mem_union, not_or] at ok
    exact ⟨ok.2.1, ok.2.2, fun _ => ok.1⟩
  · simp only [bad, if_neg h, Finset.mem_union, not_or] at ok
    exact ⟨ok.1, ok.2, fun hyX => (h hyX).elim⟩

lemma two_star_shape (S : Finset (Finset (Fin 13))) (u v : Fin 13) (huv : u ≠ v)
    (sz : ∀ e ∈ S, e.card = 2) (cover : ∀ e ∈ S, u ∈ e ∨ v ∈ e) :
    ∃ X Y : Finset (Fin 13), u ∉ X ∧ u ∉ Y ∧ v ∉ Y ∧
      X.card = (S.filter (fun e => u ∈ e)).card ∧
      Y.card + (if v ∈ X then 1 else 0) = (S.filter (fun e => v ∈ e)).card ∧
      S.card = X.card + Y.card ∧
      (∀ e, e ∈ S ↔ (∃ x ∈ X, e = ({u,x} : Finset (Fin 13))) ∨
        (∃ y ∈ Y, e = {v,y})) := by
  classical
  let U := S.filter (fun e => u ∈ e)
  let W := S \ U
  let H := S.filter (fun e => v ∈ e)
  have subU : U ⊆ S := Finset.filter_subset _ _
  have subW : W ⊆ S := Finset.sdiff_subset
  have atU (e : Finset (Fin 13)) (he : e ∈ U) : u ∈ e := (Finset.mem_filter.mp he).2
  have atW (e : Finset (Fin 13)) (he : e ∈ W) : v ∈ e := by
    have noU := (Finset.mem_sdiff.mp he).2
    exact (cover e (subW he)).resolve_left (fun h => noU (Finset.mem_filter.mpr ⟨subW he, h⟩))
  obtain ⟨X, huX, hcX, _, _, repX⟩ := star_leaves S U u subU sz atU
  obtain ⟨Y, hvY, hcY, _, _, repY⟩ := star_leaves S W v subW sz atW
  have huY : u ∉ Y := by
    intro h
    have he : ({v,u} : Finset (Fin 13)) ∈ W := (repY _).mpr ⟨u, h, rfl⟩
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨subW he, by simp⟩)
  have exceptional (e : Finset (Fin 13)) (he : e ∈ U) (hv : v ∈ e) :
      e = {u,v} ∧ v ∈ X := by
    obtain ⟨x, hx, heq⟩ := (repX e).mp he
    have hvx : v = u ∨ v = x := by simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hv
    have same := hvx.resolve_left huv.symm
    subst x
    exact ⟨heq, hx⟩
  have inH (e : Finset (Fin 13)) : e ∈ H ↔ e ∈ W ∨ (e = {u,v} ∧ v ∈ X) := by
    constructor
    · intro he
      obtain ⟨heS, hve⟩ := Finset.mem_filter.mp he
      by_cases heU : e ∈ U
      · exact Or.inr (exceptional e heU hve)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨heS, heU⟩)
    · rintro (he | ⟨rfl, hvX⟩)
      · exact Finset.mem_filter.mpr ⟨subW he, atW e he⟩
      · exact Finset.mem_filter.mpr ⟨subU ((repX _).mpr ⟨v, hvX, rfl⟩), by simp⟩
  have hcH : Y.card + (if v ∈ X then 1 else 0) = H.card := by
    by_cases hvX : v ∈ X
    · have hp : ({u,v} : Finset (Fin 13)) ∉ W := by
        intro h
        exact (Finset.mem_sdiff.mp h).2 ((repX _).mpr ⟨v, hvX, rfl⟩)
      have hs : H = insert ({u,v} : Finset (Fin 13)) W := by
        ext e
        rw [inH, Finset.mem_insert]
        simp only [hvX, and_true]
        exact or_comm
      rw [if_pos hvX, hcY, hs, Finset.card_insert_of_notMem hp]
    · have hs : H = W := by
        ext e
        simp only [inH, hvX, and_false, or_false]
      rw [if_neg hvX, Nat.add_zero, hs, hcY]
  have hsum : W.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card subU
  refine ⟨X, Y, huX, huY, hvY, hcX, hcH, by omega, ?_⟩
  intro e
  constructor
  · intro he
    by_cases hu : e ∈ U
    · exact Or.inl ((repX e).mp hu)
    · exact Or.inr ((repY e).mp (Finset.mem_sdiff.mpr ⟨he, hu⟩))
  · rintro (hx | hy)
    · exact subU ((repX e).mpr hx)
    · exact subW ((repY e).mpr hy)

lemma two_star_leaf_degree (S : Finset (Finset (Fin 13)))
    (u v : Fin 13) (X Y : Finset (Fin 13)) (huv : u ≠ v)
    (offX : u ∉ X) (offY : u ∉ Y ∧ v ∉ Y)
    (shape : ∀ e, e ∈ S ↔ (∃ x ∈ X, e = ({u,x} : Finset (Fin 13))) ∨
      (∃ y ∈ Y, e = {v,y}))
    (z : Fin 13) (hzu : z ≠ u) (hzv : z ≠ v) :
    (S.filter (fun e => z ∈ e)).card =
      (if z ∈ X then 1 else 0) + (if z ∈ Y then 1 else 0) := by
  classical
  let U : Finset (Fin 13) := {u,z}
  let V : Finset (Fin 13) := {v,z}
  let N := S.filter (fun e => z ∈ e)
  have different : U ≠ V := by
    intro heq
    have hu : u ∈ U := by simp [U]
    have hv : u ∈ V := heq ▸ hu
    have either : u = v ∨ u = z := by
      simpa only [V, Finset.mem_insert, Finset.mem_singleton] using hv
    exact either.elim huv hzu.symm
  have desc (e : Finset (Fin 13)) : e ∈ N ↔ (z ∈ X ∧ e = U) ∨ (z ∈ Y ∧ e = V) := by
    constructor
    · intro he
      obtain ⟨heS, hze⟩ := Finset.mem_filter.mp he
      rcases (shape e).mp heS with ⟨x, hx, hxpair⟩ | ⟨y, hy, hypair⟩
      · have hzx : z = x := by
          simpa only [hxpair, Finset.mem_insert, Finset.mem_singleton, hzu, false_or] using hze
        subst x
        exact Or.inl ⟨hx, hxpair⟩
      · have hzy : z = y := by
          simpa only [hypair, Finset.mem_insert, Finset.mem_singleton, hzv, false_or] using hze
        subst y
        exact Or.inr ⟨hy, hypair⟩
    · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact Finset.mem_filter.mpr ⟨(shape U).mpr (Or.inl ⟨z, hx, rfl⟩), by simp [U]⟩
      · exact Finset.mem_filter.mpr ⟨(shape V).mpr (Or.inr ⟨z, hy, rfl⟩), by simp [V]⟩
  change N.card = _
  by_cases hx : z ∈ X <;> by_cases hy : z ∈ Y
  · have eqN : N = {U,V} := by ext e; simp [desc, hx, hy]
    simp only [eqN, Finset.card_pair different, if_pos hx, if_pos hy]
  · have eqN : N = {U} := by ext e; simp [desc, hx, hy]
    simp [eqN, hx, hy]
  · have eqN : N = {V} := by ext e; simp [desc, hx, hy]
    simp [eqN, hx, hy]
  · have eqN : N = ∅ := by ext e; simp [desc, hx, hy]
    simp [eqN, hx, hy]

lemma five_common_shape (S : Finset (Finset (Fin 13)))
    (u v : Fin 13) (X Y : Finset (Fin 13)) (huv : u ≠ v)
    (offX : u ∉ X) (offY : u ∉ Y ∧ v ∉ Y)
    (shape : ∀ e, e ∈ S ↔ (∃ x ∈ X, e = ({u,x} : Finset (Fin 13))) ∨
      (∃ y ∈ Y, e = {v,y}))
    (hvX : v ∈ X) (hc : Y.card = 5) (same : X.erase v = Y) :
    ∃ f : Fin 5 → Fin 13, Function.Injective f ∧ (∀ i, f i ≠ u ∧ f i ≠ v) ∧
      (∀ e, e ∈ S ↔ e = ({u,v} : Finset (Fin 13)) ∨
        (∃ i, e = {u,f i}) ∨ (∃ i, e = {v,f i})) := by
  classical
  let index : {y : Fin 13 // y ∈ Y} ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using hc)
  let f : Fin 5 → Fin 13 := fun i => (index.symm i).val
  have injective : Function.Injective f := Subtype.val_injective.comp index.symm.injective
  have inY (i : Fin 5) : f i ∈ Y := (index.symm i).property
  have enumerate (y : Fin 13) (hy : y ∈ Y) : ∃ i, f i = y := by
    refine ⟨index ⟨y, hy⟩, ?_⟩
    exact congrArg Subtype.val (index.symm_apply_apply ⟨y, hy⟩)
  have Ysub : Y ⊆ X := by rw [← same]; exact Finset.erase_subset v X
  refine ⟨f, injective, ?_, ?_⟩
  · intro i
    exact ⟨fun h => offY.1 (h ▸ inY i), fun h => offY.2 (h ▸ inY i)⟩
  · intro e
    rw [shape]
    constructor
    · rintro (⟨x, hx, he⟩ | ⟨y, hy, he⟩)
      · by_cases hxv : x = v
        · exact Or.inl (by simpa only [hxv] using he)
        · have hxY : x ∈ Y := same ▸ (Finset.mem_erase.mpr ⟨hxv, hx⟩ : x ∈ X.erase v)
          obtain ⟨i, hi⟩ := enumerate x hxY
          exact Or.inr (Or.inl ⟨i, by simpa only [hi] using he⟩)
      · obtain ⟨i, hi⟩ := enumerate y hy
        exact Or.inr (Or.inr ⟨i, by simpa only [hi] using he⟩)
    · rintro (he | ⟨i, he⟩ | ⟨i, he⟩)
      · exact Or.inl ⟨v, hvX, he⟩
      · exact Or.inl ⟨f i, Ysub (inY i), he⟩
      · exact Or.inr ⟨f i, inY i, he⟩

lemma two_hub_square (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13)) (u v x y : Fin 13)
    (huv : u ≠ v) (hxy : x ≠ y) (hx : x ≠ u ∧ x ≠ v) (hy : y ≠ u ∧ y ≠ v)
    (four : ∀ h ∈ ({u, v} : Finset (Fin 13)), ∀ z ∈ ({x, y} : Finset (Fin 13)),
      ({h, z} : Finset (Fin 13)) ∈ S ∧ (({h, z} : Finset (Fin 13)).biUnion F).card +
      ((S.erase {h, z}).filter (fun b => (({h, z} : Finset (Fin 13)) ∩ b).Nonempty)).card ≤ 13) :
    ∃ q : Fin 4 → Finset (Fin 13), Function.Injective q ∧ (∀ i, q i ∈ S) ∧
      (∀ i : Fin 4, (q i ∩ q (i + 1)).Nonempty) ∧ Disjoint (q 0) (q 2) ∧ Disjoint (q 1) (q 3) ∧
      ∀ i, ((q i).biUnion F).card + ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card ≤ 13 := by
  classical
  let q : Fin 4 → Finset (Fin 13) := ![{u, x}, {v, x}, {v, y}, {u, y}]
  let index (e : Finset (Fin 13)) : Fin 4 :=
    if u ∈ e then (if x ∈ e then 0 else 3) else (if x ∈ e then 1 else 2)
  have recover (i : Fin 4) : index (q i) = i := by
    fin_cases i
    · change index {u, x} = 0
      simp [index]
    · change index {v, x} = 1
      simp [index, huv, hx.1.symm]
    · change index {v, y} = 2
      simp [index, huv, hy.1.symm, hx.2, hxy]
    · change index {u, y} = 3
      simp [index, hx.1, hxy]
  have inj : Function.Injective q := by
    intro i j he
    exact (recover i).symm.trans ((congrArg index he).trans (recover j))
  have sep (a b c d : Fin 13) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
      Disjoint ({a, b} : Finset (Fin 13)) {c, d} := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with ha | hb <;> rcases hz' with hc | hd
    · exact hac (ha.symm.trans hc)
    · exact had (ha.symm.trans hd)
    · exact hbc (hb.symm.trans hc)
    · exact hbd (hb.symm.trans hd)
  have ux := four u (by simp) x (by simp)
  have vx := four v (by simp) x (by simp)
  have vy := four v (by simp) y (by simp)
  have uy := four u (by simp) y (by simp)
  refine ⟨q, inj, ?_, ?_,
    sep u x v y huv hy.1.symm hx.2 hxy, sep v x u y huv.symm hy.2.symm hx.1 hxy, ?_⟩
  · intro i
    fin_cases i
    · exact ux.1
    · exact vx.1
    · exact vy.1
    · exact uy.1
  · intro i
    fin_cases i
    · change (({u, x} : Finset (Fin 13)) ∩ {v, x}).Nonempty
      exact ⟨x, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · change (({v, x} : Finset (Fin 13)) ∩ {v, y}).Nonempty
      exact ⟨v, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · change (({v, y} : Finset (Fin 13)) ∩ {u, y}).Nonempty
      exact ⟨y, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
    · change (({u, y} : Finset (Fin 13)) ∩ {u, x}).Nonempty
      exact ⟨u, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
  · intro i
    fin_cases i
    · exact ux.2
    · exact vx.2
    · exact vy.2
    · exact uy.2

lemma two_small_square (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (X Y : Finset (Fin 13)) (huv : u ≠ v)
    (offX : u ∉ X) (offY : u ∉ Y ∧ v ∉ Y)
    (shape : ∀ e, e ∈ S ↔ (∃ x ∈ X, e = ({u, x} : Finset (Fin 13))) ∨
      (∃ y ∈ Y, e = {v, y}))
    (sz : ∀ e ∈ S, e.card = 2)
    (localBudget : ∀ z, (S.filter (fun e => z ∈ e)).card + 2 * (F z).card ≤ 12)
    (u5 : (S.filter (fun e => u ∈ e)).card ≤ 5)
    (v5 : (S.filter (fun e => v ∈ e)).card ≤ 5) (y2 : 2 ≤ Y.card)
    (hard : ∀ e ∈ S, 13 ≤ (e.biUnion F).card +
      ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card) :
    ∃ q : Fin 4 → Finset (Fin 13), Function.Injective q ∧ (∀ i, q i ∈ S) ∧
      (∀ i : Fin 4, (q i ∩ q (i + 1)).Nonempty) ∧ Disjoint (q 0) (q 2) ∧
      Disjoint (q 1) (q 3) ∧ ∀ i, ((q i).biUnion F).card +
        ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card ≤ 13 := by
  classical
  let d (z : Fin 13) := (S.filter (fun e => z ∈ e)).card
  let bad (e : Finset (Fin 13)) := (e.biUnion F).card +
    ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card
  have budget (z : Fin 13) : d z + 2 * (F z).card ≤ 12 := localBudget z
  have hub (h : Fin 13) (hh : h = u ∨ h = v) : d h + (F h).card ≤ 8 := by
    have hd : d h ≤ 5 := by
      rcases hh with H | H
      · subst h; exact u5
      · subst h; exact v5
    have hf := budget h
    omega
  have upper (h z : Fin 13) (hne : h ≠ z) (he : ({h, z} : Finset (Fin 13)) ∈ S) :
      bad {h, z} + 2 ≤ (d h + (F h).card) + (d z + (F z).card) := by
    have hn := edge_neighbours_tally S h z hne sz he
    change _ + 2 = d h + d z at hn
    have hF : (({h, z} : Finset (Fin 13)).biUnion F).card ≤ (F h).card + (F z).card := by
      simpa only [Finset.biUnion_insert, Finset.singleton_biUnion] using Finset.card_union_le (F h) (F z)
    dsimp only [bad]
    omega
  have off (z : Fin 13) (hz : z ∈ Y) : z ≠ u ∧ z ≠ v :=
    ⟨fun h => offY.1 (h ▸ hz), fun h => offY.2 (h ▸ hz)⟩
  have shared (z : Fin 13) (hz : z ∈ Y) : z ∈ X ∧ d z = 2 := by
    obtain ⟨hzu, hzv⟩ := off z hz
    have deg := two_star_leaf_degree S u v X Y huv offX offY shape z hzu hzv
    by_cases hx : z ∈ X
    · exact ⟨hx, by simpa [d, hx, hz] using deg⟩
    · exfalso
      have hone : d z = 1 := by simpa [d, hx, hz] using deg
      have he : ({v, z} : Finset (Fin 13)) ∈ S := (shape _).mpr (Or.inr ⟨z, hz, rfl⟩)
      have hhigh : 13 ≤ bad {v, z} := hard _ he
      have hupper := upper v z hzv.symm he
      have hv := hub v (Or.inr rfl)
      have hf := budget z
      omega
  have spoke (h z : Fin 13) (hh : h = u ∨ h = v) (hz : z ∈ Y) :
      ({h, z} : Finset (Fin 13)) ∈ S ∧ bad {h, z} ≤ 13 := by
    obtain ⟨hzX, htwo⟩ := shared z hz
    have hedge : h ≠ z ∧ ({h, z} : Finset (Fin 13)) ∈ S := by
      rcases hh with H | H
      · subst h
        exact ⟨(off z hz).1.symm, (shape _).mpr (Or.inl ⟨z, hzX, rfl⟩)⟩
      · subst h
        exact ⟨(off z hz).2.symm, (shape _).mpr (Or.inr ⟨z, hz, rfl⟩)⟩
    have hupper := upper h z hedge.1 hedge.2
    have hhcap := hub h hh
    have hf := budget z
    exact ⟨hedge.2, by omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp y2
  apply two_hub_square S F u v x y huv hxy (off x hx) (off y hy)
  intro h hh z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh hz
  apply spoke h z hh
  rcases hz with H | H
  · subst z; exact hx
  · subst z; exact hy

lemma even_pair_degree (P : Finset (Finset (Fin 13))) (sz : ∀ e ∈ P, e.card = 2)
    (even : ∀ z : Fin 13, ¬ Odd ((P.filter (fun e => z ∈ e)).card)) (cap : P.card ≤ 11)
    (x : Fin 13) : (P.filter (fun e => x ∈ e)).card ≤ 6 := by
  classical
  let d (z : Fin 13) := (P.filter (fun e => z ∈ e)).card
  let S := P.filter (fun e => x ∈ e)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hcenter : ∀ e ∈ S, x ∈ e := fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨X, hx, hcard, _, hpos, _⟩ := star_leaves P S x hSP sz hcenter
  change X.card = d x at hcard
  have htwo (z : Fin 13) (hz : z ∈ X) : 2 ≤ d z := by
    have hp : 1 ≤ d z := hpos z hz
    have hne : d z ≠ 1 := by
      intro heq
      apply even z
      change Odd (d z)
      rw [heq]
      exact ⟨0, rfl⟩
    omega
  have htotal : (∑ z : Fin 13, d z) = P.card * 2 := calc
    _ = ∑ e ∈ P, ((Finset.univ : Finset (Fin 13)).filter (fun z => z ∈ e)).card := by
      simpa only [d, Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (Finset.univ : Finset (Fin 13))) (t := P)
          (fun (z : Fin 13) (e : Finset (Fin 13)) => z ∈ e))
    _ = ∑ e ∈ P, e.card := by
      apply Finset.sum_congr rfl
      intro e _
      have he : (Finset.univ : Finset (Fin 13)).filter (fun z => z ∈ e) = e := by
        ext z
        simp
      rw [he]
    _ = P.card * 2 := Finset.sum_const_nat sz
  have hs : d x + X.card * 2 ≤ P.card * 2 := calc
    _ = d x + ∑ _z ∈ X, (2 : ℕ) := by simp
    _ ≤ d x + ∑ z ∈ X, d z := Nat.add_le_add_left (Finset.sum_le_sum htwo) _
    _ = ∑ z ∈ insert x X, d z := by rw [Finset.sum_insert hx]
    _ ≤ ∑ z : Fin 13, d z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = P.card * 2 := htotal
  change d x ≤ 6
  have hne : d x ≠ 7 := by
    intro heq
    apply even x
    change Odd (d x)
    rw [heq]
    exact ⟨3, rfl⟩
  omega

lemma two_ordered_colour (P S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (u v : Fin 13) (huv : u ≠ v) (hSP : S ⊆ P) (sz : ∀ e ∈ P, e.card = 2)
    (cap : P.card ≤ 11) (even : 9 < P.card → ∀ z : Fin 13, ¬ Odd ((P.filter (fun e => z ∈ e)).card))
    (budget : ∀ z, (P.filter (fun b => z ∈ b)).card + 2 * (F z).card ≤ 12)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun z => k ∈ F z ∧ l ∈ F z)).card ≤ 4)
    (cover : ∀ e ∈ S, u ∈ e ∨ v ∈ e)
    (high : 4 ≤ (S.filter (fun b => v ∈ b)).card)
    (order : (S.filter (fun b => v ∈ b)).card ≤ (S.filter (fun b => u ∈ b)).card)
    (hard : ∀ e ∈ S, 13 ≤ (e.biUnion F).card + ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card)
    (noSquare : ¬ ∃ q : Fin 4 → Finset (Fin 13), Function.Injective q ∧
      (∀ i, q i ∈ S) ∧ (∀ i : Fin 4, (q i ∩ q (i+1)).Nonempty) ∧
      Disjoint (q 0) (q 2) ∧ Disjoint (q 1) (q 3) ∧
      ∀ i, ((q i).biUnion F).card + ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card ≤ 13) :
    ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
  classical
  let d (z : Fin 13) := (S.filter (fun e => z ∈ e)).card
  change 4 ≤ d v at high
  change d v ≤ d u at order
  have mono (z : Fin 13) : d z ≤ (P.filter (fun e => z ∈ e)).card := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨h, hx⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hSP h, hx⟩
  have localBudget (z : Fin 13) : d z + 2 * (F z).card ≤ 12 :=
    (Nat.add_le_add_right (mono z) _).trans (budget z)
  have szS (e : Finset (Fin 13)) (he : e ∈ S) : e.card = 2 := sz e (hSP he)
  obtain ⟨X, Y, offX, offYu, offYv, hX, hY, size, shape⟩ := two_star_shape S u v huv szS cover
  change X.card = d u at hX
  change Y.card + (if v ∈ X then 1 else 0) = d v at hY
  have offY : u ∉ Y ∧ v ∉ Y := ⟨offYu, offYv⟩
  have y3 : 3 ≤ Y.card := by
    by_cases h : v ∈ X <;> simp only [h, if_true, if_false] at hY <;> omega
  have yne := Finset.card_pos.mp (show 0 < Y.card by omega)
  have szle := Finset.card_le_card hSP
  have dmax : d u ≤ 6 := by
    by_cases h : 9 < P.card
    · exact (mono u).trans (even_pair_degree P sz (even h) cap u)
    · omega
  by_cases small : d u ≤ 5
  · exact (noSquare (two_small_square S F u v X Y huv offX offY shape szS localBudget
      small (order.trans small) (by omega) hard)).elim
  have d6 : d u = 6 := by omega
  have x6 : X.card = 6 := hX.trans d6
  have bu : (F u).card ≤ 3 := by have := localBudget u; omega
  have leaf (z : Fin 13) (h : ∃ b ∈ S, z ∈ b) : (F z).card ≤ 5 := by
    obtain ⟨b, hb, hz⟩ := h
    have hd : 0 < d z := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hz⟩⟩
    have := localBudget z
    omega
  have capX (x : Fin 13) (hx : x ∈ X) : (F x).card ≤ 5 := by
    apply leaf x
    exact ⟨{u,x}, (shape _).mpr (Or.inl ⟨x, hx, rfl⟩), by simp⟩
  have capY (y : Fin 13) (hy : y ∈ Y) : (F y).card ≤ 5 := by
    apply leaf y
    exact ⟨{v,y}, (shape _).mpr (Or.inr ⟨y, hy, rfl⟩), by simp⟩
  have largeEven (h : S.card = 11) : ∀ z, ¬ Odd (d z) := by
    have eq : S = P := Finset.eq_of_subset_of_card_le hSP (by omega)
    have ev := even (by omega : 9 < P.card)
    intro z
    simpa only [d, eq] using ev z
  by_cases joined : v ∈ X
  · simp only [if_pos joined] at hY
    by_cases both : d v = 6
    · have yc : Y.card = 5 := by omega
      have ev := largeEven (by omega)
      have ysub : Y ⊆ X.erase v := by
        intro z hz
        have hzu : z ≠ u := fun eq => offYu (eq ▸ hz)
        have hzv : z ≠ v := fun eq => offYv (eq ▸ hz)
        have hzX : z ∈ X := by
          by_contra hzX
          have dz := two_star_leaf_degree S u v X Y huv offX offY shape z hzu hzv
          have one : d z = 1 := by simpa only [d, if_pos hz, if_neg hzX, Nat.zero_add] using dz
          exact ev z (one.symm ▸ (by decide : Odd 1))
        exact Finset.mem_erase.mpr ⟨hzv, hzX⟩
      have xe := Finset.card_erase_add_one joined
      have eq : X.erase v = Y := (Finset.eq_of_subset_of_card_le ysub (by omega)).symm
      obtain ⟨f, fi, off, model⟩ := five_common_shape S u v X Y huv offX offY shape joined yc eq
      exact five_hubs_colour P S F u v f hSP huv fi off model budget
    · have bv : (F v).card + Y.card ≤ 7 := by have := localBudget v; omega
      obtain ⟨a, b, ai, bi, aa, bb⟩ :=
        mixed_adjacent_rows X Y F u v x6 yne joined bu bv capX capY overlap
      apply two_star_paste S F u v X Y huv offX offY shape a b ai bi aa
      intro y hy
      obtain ⟨hv, hz, ht, hdiff⟩ := bb y hy
      exact ⟨hv, hz, fun _ => ht, fun _ => hdiff⟩
  · simp only [if_neg joined, Nat.add_zero] at hY
    have y4 : Y.card = 4 := by
      by_contra hn
      have y5 : Y.card = 5 := by omega
      have ev := largeEven (by omega)
      have val : d v = 5 := by omega
      exact ev v (val.symm ▸ (by decide : Odd 5))
    have bv : (F v).card ≤ 4 := by have := localBudget v; omega
    obtain ⟨a, b, ai, bi, aa, bb⟩ := mixed_separate_rows X Y F u v x6 y4 bu bv capX capY overlap
    apply two_star_paste S F u v X Y huv offX offY shape a b ai bi aa
    intro y hy
    obtain ⟨hv, hz, hdiff⟩ := bb y hy
    exact ⟨hv, hz, fun h => (joined h).elim, hdiff⟩

lemma edge_core_suffices (P : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (sz : ∀ e ∈ P, e.card = 2)
    (cap : P.card ≤ 11) (even : 9 < P.card → ∀ z : Fin 13, ¬ Odd ((P.filter (fun e => z ∈ e)).card))
    (budget : ∀ x, (P.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12)
    (overlap : ∀ k l : Fin 13, k ≠ l →
      ((Finset.univ : Finset (Fin 13)).filter (fun x => k ∈ F x ∧ l ∈ F x)).card ≤ 4)
    (core : ∀ S ⊆ P,
      (∀ e ∈ S, 13 ≤ (e.biUnion F).card + ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card) →
      3 ≤ ((Finset.univ : Finset (Fin 13)).filter (fun x => 4 ≤ (S.filter (fun b => x ∈ b)).card)).card →
      (∀ q : Fin 4 → Finset (Fin 13), Function.Injective q → (∀ i, q i ∈ S) →
        (∀ i : Fin 4, (q i ∩ q (i+1)).Nonempty) → Disjoint (q 0) (q 2) → Disjoint (q 1) (q 3) →
        ∃ i, 14 ≤ ((q i).biUnion F).card + ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card) →
      ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b) :
    ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ P, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
  classical
  have all (S : Finset (Finset (Fin 13))) : S ⊆ P →
      ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hSP
      by_cases hsoft : ∃ e ∈ S, (e.biUnion F).card +
          ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card < 13
      · obtain ⟨e, he, hs⟩ := hsoft
        obtain ⟨g, ha, hp⟩ := ih (S.erase e) (Finset.erase_ssubset he)
          ((Finset.erase_subset e S).trans hSP)
        exact edge_extend_one S F e he hs g ha hp
      have hard (e : Finset (Fin 13)) (he : e ∈ S) : 13 ≤ (e.biUnion F).card +
          ((S.erase e).filter (fun b => (e ∩ b).Nonempty)).card :=
        Nat.le_of_not_gt (fun h => hsoft ⟨e, he, h⟩)
      let K := (Finset.univ : Finset (Fin 13)).filter (fun x => 4 ≤ (S.filter (fun b => x ∈ b)).card)
      by_cases hasSquare : ∃ q : Fin 4 → Finset (Fin 13), Function.Injective q ∧
          (∀ i, q i ∈ S) ∧ (∀ i : Fin 4, (q i ∩ q (i+1)).Nonempty) ∧
          Disjoint (q 0) (q 2) ∧ Disjoint (q 1) (q 3) ∧
          ∀ i, ((q i).biUnion F).card + ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card ≤ 13
      · obtain ⟨q, inj, mem, hit, dis02, dis13, room⟩ := hasSquare
        let Q := Finset.univ.image q
        have hq : q 0 ∈ Q := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have lt : S \ Q ⊂ S := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.sdiff_subset, fun h => ?_⟩
          have hmem : q 0 ∈ S \ Q := h.symm ▸ mem 0
          exact (Finset.mem_sdiff.mp hmem).2 hq
        obtain ⟨g, oldA, oldP⟩ := ih (S \ Q) lt (Finset.sdiff_subset.trans hSP)
        exact square_extend S F q inj mem hit dis02 dis13 room g oldA oldP
      have witness (q : Fin 4 → Finset (Fin 13)) (inj : Function.Injective q)
          (mem : ∀ i, q i ∈ S) (hit : ∀ i : Fin 4, (q i ∩ q (i+1)).Nonempty)
          (dis02 : Disjoint (q 0) (q 2)) (dis13 : Disjoint (q 1) (q 3)) :
          ∃ i, 14 ≤ ((q i).biUnion F).card +
            ((S.erase (q i)).filter (fun b => (q i ∩ b).Nonempty)).card := by
        by_contra! none
        exact hasSquare ⟨q, inj, mem, hit, dis02, dis13, fun i => by have := none i; omega⟩
      by_cases many : 3 ≤ K.card
      · exact core S hSP hard many witness
      by_cases two : K.card = 2
      · obtain ⟨u, v, huv, hK⟩ := Finset.card_eq_two.mp two
        have uh : u ∈ K := hK.symm ▸ (by simp : u ∈ ({u,v} : Finset (Fin 13)))
        have vh : v ∈ K := hK.symm ▸ (by simp : v ∈ ({u,v} : Finset (Fin 13)))
        have cover (e : Finset (Fin 13)) (he : e ∈ S) : u ∈ e ∨ v ∈ e := by
          obtain ⟨x, hx, high⟩ := edge_has_high_point P S F hSP sz budget e he (hard e he)
          have hxK : x ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩
          rw [hK, Finset.mem_insert, Finset.mem_singleton] at hxK
          rcases hxK with rfl | rfl
          · exact Or.inl hx
          · exact Or.inr hx
        rcases le_total (S.filter (fun b => v ∈ b)).card (S.filter (fun b => u ∈ b)).card with ord | ord
        · exact two_ordered_colour P S F u v huv hSP sz cap even budget overlap cover
            (Finset.mem_filter.mp vh).2 ord hard hasSquare
        · exact two_ordered_colour P S F v u huv.symm hSP sz cap even budget overlap
            (fun e he => (cover e he).symm) (Finset.mem_filter.mp uh).2 ord hard hasSquare
      have small : K.card ≤ 1 := by omega
      obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp small
      apply colour_star P S F v hSP sz _ budget overlap
      intro e he
      obtain ⟨x, hxe, hx⟩ := edge_has_high_point P S F hSP sz budget e he (hard e he)
      have hxK : x ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hxv : x = v := Finset.mem_singleton.mp (hv hxK)
      exact hxv ▸ hxe
  exact all P (Finset.Subset.refl P)


lemma list_coloring_of_nonzero_coefficient {n : ℕ} (C : Finset (Fin n × Fin n))
    (t : Fin n →₀ ℕ) (L : Fin n → Finset ℤ)
    (hcoeff : (∏ p ∈ C, ((MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) - MvPolynomial.X p.1)).coeff t ≠ 0)
    (hdeg : t.degree = C.card) (hlist : ∀ i, t i < (L i).card) :
    ∃ c : Fin n → ℤ, (∀ i, c i ∈ L i) ∧ ∀ p ∈ C, c p.1 ≠ c p.2 := by
  classical
  let factor (p : Fin n × Fin n) : MvPolynomial (Fin n) ℤ := MvPolynomial.X p.2 - MvPolynomial.X p.1
  let Q := ∏ p ∈ C, factor p
  change Q.coeff t ≠ 0 at hcoeff
  have lower : t.degree ≤ Q.totalDegree := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have linear (p : Fin n × Fin n) : (factor p).totalDegree ≤ 1 := by
    simpa only [factor, MvPolynomial.totalDegree_X, max_self] using
      MvPolynomial.totalDegree_sub (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) (MvPolynomial.X p.1)
  have upper : Q.totalDegree ≤ C.card := calc
    Q.totalDegree ≤ ∑ p ∈ C, (factor p).totalDegree := MvPolynomial.totalDegree_finsetProd C factor
    _ ≤ ∑ _p ∈ C, (1 : ℕ) := Finset.sum_le_sum (fun p _ => linear p)
    _ = C.card := by simp
  have top : Q.totalDegree = t.degree := le_antisymm (upper.trans_eq hdeg.symm) lower
  obtain ⟨c, hc, hQ⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero Q t hcoeff top L hlist
  have nz : (∏ p ∈ C, (c p.2 - c p.1)) ≠ 0 := by
    simpa only [Q, factor, map_prod, map_sub, MvPolynomial.eval_X] using hQ
  refine ⟨c, hc, ?_⟩
  intro p hp he
  exact (Finset.prod_ne_zero_iff.mp nz p hp) (sub_eq_zero.mpr he.symm)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma finite_palette_from_certificate (E : List (ℕ × ℕ))
    (C : List (Fin E.length × Fin E.length)) (d : Fin E.length → ℕ) :
  let incidences {n : ℕ} (C : List (Fin n × Fin n)) (k : Fin n) : ℕ :=
    C.foldr (fun p r => (if k = p.1 ∨ k = p.2 then 1 else 0) + r) 0
  let lower {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : Fin n → ℕ :=
    fun i => if i = k then d i - 1 else d i
  let value {n : ℕ} (C : List (Fin n × Fin n)) : (Fin n → ℕ) → ℤ :=
    List.rec (motive := fun _ : List (Fin n × Fin n) => (Fin n → ℕ) → ℤ)
      (fun d => if ∀ k, d k = 0 then 1 else 0)
      (fun p ps next d => if ∀ k, d k ≤ incidences (p :: ps) k then
        (if d p.2 = 0 then 0 else next (lower d p.2)) -
        (if d p.1 = 0 then 0 else next (lower d p.1)) else 0) C
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  C.Nodup → (∀ i j, i < j → meets (E.get i) (E.get j) → (i,j) ∈ C) →
    (∑ i, d i = C.length) → (∀ i, d i < available E i) → value C d ≠ 0 → colourable E := by
  let incidences {n : ℕ} (C : List (Fin n × Fin n)) (k : Fin n) : ℕ :=
    C.foldr (fun p r => (if k = p.1 ∨ k = p.2 then 1 else 0) + r) 0
  let lower {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : Fin n → ℕ :=
    fun i => if i = k then d i - 1 else d i
  let value {n : ℕ} (C : List (Fin n × Fin n)) : (Fin n → ℕ) → ℤ :=
    List.rec (motive := fun _ : List (Fin n × Fin n) => (Fin n → ℕ) → ℤ)
      (fun d => if ∀ k, d k = 0 then 1 else 0)
      (fun p ps next d => if ∀ k, d k ≤ incidences (p :: ps) k then
        (if d p.2 = 0 then 0 else next (lower d p.2)) -
        (if d p.1 = 0 then 0 else next (lower d p.1)) else 0) C
  let polynomial {n : ℕ} (C : List (Fin n × Fin n)) : MvPolynomial (Fin n) ℤ :=
    (C.map (fun p => (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) - MvPolynomial.X p.1)).prod
  have poly_nil {n : ℕ} : polynomial ([] : List (Fin n × Fin n)) = 1 := rfl
  have poly_cons {n : ℕ} (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) :
      polynomial (p :: ps) = (MvPolynomial.X p.2 - MvPolynomial.X p.1) * polynomial ps := rfl
  have vnil {n : ℕ} (d : Fin n → ℕ) : value [] d = if ∀ k, d k = 0 then 1 else 0 := rfl
  have vcons {n : ℕ} (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (d : Fin n → ℕ) :
      value (p::ps) d = if ∀ k, d k ≤ incidences (p :: ps) k then
        (if d p.2 = 0 then 0 else value ps (lower d p.2)) -
        (if d p.1 = 0 then 0 else value ps (lower d p.1)) else 0 := rfl

  have polynomial_eq_prod {n : ℕ} (C : List (Fin n × Fin n)) :
      polynomial C = (C.map (fun p => (MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) -
        MvPolynomial.X p.1)).prod := by
    rfl

  let powers {n : ℕ} (d : Fin n → ℕ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm d

  have powers_apply {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : powers d k = d k := rfl

  have powers_lower {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
      powers (lower d k) = powers d - Finsupp.single k 1 := by
    ext i
    rw [Finsupp.tsub_apply]
    by_cases h : i = k
    · subst i
      simp [lower, powers_apply]
    · simp [lower, powers_apply, Finsupp.single_apply, h, Ne.symm h]

  have degree_bound {n : ℕ} (C : List (Fin n × Fin n)) (k : Fin n) :
      (polynomial C).degreeOf k ≤ incidences C k := by
    induction C with
    | nil => simp [poly_nil, incidences]
    | cons p ps ih =>
      have hfactor : ((MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) - MvPolynomial.X p.1).degreeOf k ≤
          (if k = p.1 ∨ k = p.2 then 1 else 0) := calc
        _ ≤ max ((MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ).degreeOf k)
            ((MvPolynomial.X p.1 : MvPolynomial (Fin n) ℤ).degreeOf k) :=
          MvPolynomial.degreeOf_sub_le k _ _
        _ ≤ _ := by
          simp only [MvPolynomial.degreeOf_X]
          by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2 <;> simp [h1, h2] <;> split <;> decide
      exact (MvPolynomial.degreeOf_mul_le k
        ((MvPolynomial.X p.2 : MvPolynomial (Fin n) ℤ) - MvPolynomial.X p.1)
        (polynomial ps)).trans (Nat.add_le_add hfactor ih)

  have coefficient_zero_of_overshoot {n : ℕ} (C : List (Fin n × Fin n)) (d : Fin n → ℕ)
      (overshoot : ¬ ∀ k, d k ≤ incidences C k) : (polynomial C).coeff (powers d) = 0 := by
    by_contra h
    apply overshoot
    intro k
    have hmon := MvPolynomial.monomial_le_degreeOf k (MvPolynomial.mem_support_iff.mpr h)
    exact hmon.trans (degree_bound C k)

  have value_eq_coeff {n : ℕ} (C : List (Fin n × Fin n)) (d : Fin n → ℕ) :
      value C d = (polynomial C).coeff (Finsupp.equivFunOnFinite.symm d) := by
    change value C d = (polynomial C).coeff (powers d)
    induction C generalizing d with
    | nil =>
      have hiff : (0 : Fin n →₀ ℕ) = powers d ↔ ∀ k, d k = 0 := by
        constructor
        · intro h k
          have hk := congrArg (fun e : Fin n →₀ ℕ => e k) h
          simpa only [Finsupp.zero_apply, powers_apply] using hk.symm
        · intro h
          ext k
          simpa only [Finsupp.zero_apply, powers_apply] using (h k).symm
      simp only [vnil, poly_nil, MvPolynomial.coeff_one, hiff]
    | cons p ps ih =>
      by_cases ok : ∀ k, d k ≤ incidences (p :: ps) k
      · have term (k : Fin n) : (if d k = 0 then 0 else value ps (lower d k)) =
            ((MvPolynomial.X k : MvPolynomial (Fin n) ℤ) * polynomial ps).coeff (powers d) := by
          rw [MvPolynomial.coeff_X_mul']
          by_cases hz : d k = 0
          · have hn : k ∉ (powers d).support := fun h => (Finsupp.mem_support_iff.mp h) hz
            rw [if_pos hz, if_neg hn]
          · have hm : k ∈ (powers d).support := Finsupp.mem_support_iff.mpr hz
            rw [if_neg hz, if_pos hm, ih, powers_lower]
        rw [vcons, if_pos ok, poly_cons, sub_mul, MvPolynomial.coeff_sub, term p.2, term p.1]
      · rw [vcons, if_neg ok]
        exact (coefficient_zero_of_overshoot (p :: ps) d ok).symm


  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  have colourable_of_witness (E : List (ℕ × ℕ))
      (C : List (Fin E.length × Fin E.length)) (d : Fin E.length → ℕ)
      (hn : C.Nodup) (cover : ∀ i j, i < j → meets (E.get i) (E.get j) → (i,j) ∈ C)
      (hsum : ∑ i, d i = C.length) (hb : ∀ i, d i < available E i)
      (hv : value C d ≠ 0) : colourable E := by
    classical
    intro L hL
    let t := Finsupp.equivFunOnFinite.symm d
    have ht (i) : t i = d i := rfl
    have hdeg : t.degree = C.toFinset.card := by
      rw [Finsupp.degree_eq_sum, List.toFinset_card_of_nodup hn]
      simpa only [ht] using hsum
    have hc : (∏ p ∈ C.toFinset, ((MvPolynomial.X p.2 : MvPolynomial (Fin E.length) ℤ) -
        MvPolynomial.X p.1)).coeff t ≠ 0 := by
      rw [List.prod_toFinset _ hn, ← polynomial_eq_prod, ← value_eq_coeff]
      exact hv
    obtain ⟨c,hMem,hCol⟩ := list_coloring_of_nonzero_coefficient C.toFinset t L hc hdeg
      (fun i => (hb i).trans_le (hL i))
    exact ⟨c,hMem, fun i j hij hm => hCol (i,j) (List.mem_toFinset.mpr (cover i j hij hm))⟩

  exact colourable_of_witness E C d

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_1 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 3), (0, 4), (0, 5), (1, 3), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7)] := by
  apply finite_palette_from_certificate _ [(8, 10), (7, 10), (6, 10), (9, 10), (0, 6), (4, 6), (5, 6), (2, 7), (7, 8), (7, 9), (5, 9), (8, 9), (3, 8), (1, 2), (0, 2), (2, 3), (1, 3), (0, 3), (1, 4), (0, 1), (0, 4), (0, 5), (4, 5)] ![4, 3, 1, 2, 3, 3, 1, 1, 3, 2, 0] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_2 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)] := by
  apply finite_palette_from_certificate _ [(2, 3), (1, 3), (0, 3), (3, 7), (1, 2), (2, 4), (0, 2), (1, 9), (1, 8), (1, 7), (0, 1), (7, 9), (7, 8), (6, 9), (8, 9), (5, 8), (0, 6), (0, 4), (0, 5), (4, 6), (5, 6), (4, 5)] ![4, 2, 1, 0, 3, 3, 1, 2, 3, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_3 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)] := by
  apply finite_palette_from_certificate _ [(0, 1), (1, 7), (1, 9), (1, 2), (1, 3), (1, 8), (6, 9), (7, 9), (8, 9), (0, 4), (0, 6), (0, 5), (0, 3), (0, 2), (4, 6), (5, 6), (4, 5), (4, 7), (2, 4), (7, 8), (2, 7), (2, 3), (5, 8), (3, 5), (3, 8)] ![1, 0, 3, 3, 4, 3, 3, 4, 3, 1] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_4 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6)] := by
  apply finite_palette_from_certificate _ [(1, 5), (0, 5), (3, 5), (2, 5), (5, 10), (4, 5), (1, 9), (1, 6), (1, 4), (0, 1), (1, 10), (1, 2), (1, 3), (4, 9), (6, 9), (9, 10), (6, 10), (3, 4), (2, 4), (0, 4), (7, 8), (0, 8), (3, 8), (6, 8), (6, 7), (0, 6), (0, 7), (2, 7), (2, 3), (0, 2), (0, 3)] ![5, 1, 4, 4, 3, 0, 4, 3, 3, 1, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_5 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5)] := by
  apply finite_palette_from_certificate _ [(0, 3), (2, 3), (1, 3), (3, 7), (0, 1), (0, 6), (0, 5), (0, 4), (0, 2), (1, 8), (1, 7), (1, 4), (1, 2), (2, 5), (7, 8), (4, 7), (5, 6), (4, 5), (4, 6), (4, 8), (6, 8)] ![1, 2, 3, 0, 4, 3, 3, 2, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_6 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)] := by
  apply finite_palette_from_certificate _ [(1, 3), (1, 2), (0, 1), (1, 7), (1, 8), (1, 4), (3, 6), (2, 3), (3, 8), (0, 3), (6, 8), (7, 8), (4, 8), (5, 7), (4, 7), (2, 7), (4, 5), (4, 6), (0, 4), (0, 6), (5, 6), (0, 5), (2, 5), (0, 2)] ![4, 0, 4, 1, 3, 4, 4, 2, 2] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_7 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6)] := by
  apply finite_palette_from_certificate _ [(5, 9), (2, 5), (0, 5), (5, 6), (4, 5), (5, 10), (3, 6), (0, 6), (4, 6), (1, 8), (1, 2), (1, 3), (1, 7), (0, 1), (1, 4), (8, 10), (9, 10), (2, 10), (7, 8), (4, 8), (2, 9), (7, 9), (4, 7), (0, 4), (0, 2), (2, 3), (0, 3)] ![4, 0, 4, 3, 4, 0, 1, 2, 3, 3, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_8 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6)] := by
  apply finite_palette_from_certificate _ [(1, 2), (0, 1), (1, 3), (1, 8), (1, 7), (1, 4), (8, 10), (4, 8), (7, 8), (4, 7), (3, 7), (4, 6), (4, 5), (0, 4), (2, 9), (2, 5), (2, 10), (0, 2), (2, 3), (0, 3), (0, 6), (0, 5), (5, 6), (6, 9), (9, 10), (5, 9), (5, 10)] ![4, 0, 1, 3, 3, 4, 3, 2, 1, 3, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_9 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 5)] := by
  apply finite_palette_from_certificate _ [(1, 3), (3, 6), (2, 3), (0, 3), (2, 5), (5, 9), (4, 5), (0, 5), (5, 6), (5, 7), (1, 2), (2, 9), (2, 7), (0, 2), (7, 8), (4, 7), (1, 7), (7, 9), (8, 9), (1, 8), (4, 8), (1, 4), (0, 1), (0, 4), (0, 6), (4, 6)] ![4, 4, 2, 0, 4, 0, 3, 3, 3, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_10 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)] := by
  apply finite_palette_from_certificate _ [(3, 8), (1, 3), (0, 3), (3, 6), (2, 3), (3, 10), (4, 5), (5, 9), (5, 7), (5, 6), (0, 5), (2, 5), (4, 8), (1, 4), (4, 7), (4, 6), (0, 4), (9, 10), (7, 9), (2, 9), (6, 10), (8, 10), (6, 8), (0, 6), (0, 2), (0, 1), (1, 8), (7, 8), (2, 7), (1, 2), (1, 7)] ![4, 4, 4, 0, 1, 0, 4, 4, 4, 3, 3] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma palette_for_shape_11 :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] := by
  apply finite_palette_from_certificate _ [(4, 5), (4, 8), (1, 4), (4, 7), (0, 4), (4, 6), (0, 5), (2, 5), (5, 9), (5, 6), (5, 7), (0, 3), (0, 6), (0, 2), (0, 1), (6, 9), (6, 8), (3, 6), (1, 8), (1, 3), (1, 2), (1, 7), (3, 8), (7, 8), (8, 9), (3, 9), (2, 3), (2, 7), (2, 9), (7, 9)] ![2, 4, 4, 4, 0, 1, 3, 4, 4, 4] <;> decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma eleven_graphs_colour (E : List (ℕ × ℕ)) (member : E ∈ ([
      [(0,1), (0,3), (0,4), (0,5), (1,3), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,5), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,5), (3,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
    ] : List (List (ℕ × ℕ)))) :
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  colourable E := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact palette_for_shape_1
  · exact palette_for_shape_2
  · exact palette_for_shape_3
  · exact palette_for_shape_4
  · exact palette_for_shape_5
  · exact palette_for_shape_6
  · exact palette_for_shape_7
  · exact palette_for_shape_8
  · exact palette_for_shape_9
  · exact palette_for_shape_10
  · exact palette_for_shape_11

lemma certified_shapes_colour (E : List (ℕ × ℕ)) (member : E ∈ ([
      [(0,1), (0,3), (0,4), (0,5), (1,3), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (2,5), (2,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,5), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,6), (3,5), (3,6)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,5), (3,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)],
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
    ] : List (List (ℕ × ℕ))))
    (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
    (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ) (vinj : Function.Injective v)
    (represented : ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧
      (idx i).val = {x,y})
    (budget : ∀ x, (S.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) :
    ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
  let meets (a b : ℕ × ℕ) : Bool :=
    a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

  let endpointDegree (E : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
    (E.filter (fun e => e.1 == x || e.2 == x)).length

  let available (E : List (ℕ × ℕ)) (i : Fin E.length) : ℕ :=
    let (x,y) := E.get i
    13 - (12 - endpointDegree E x) / 2 - (12 - endpointDegree E y) / 2

  let colourable (E : List (ℕ × ℕ)) : Prop :=
    ∀ L : Fin E.length → Finset ℤ, (∀ i, available E i ≤ (L i).card) →
      ∃ c : Fin E.length → ℤ, (∀ i, c i ∈ L i) ∧
        ∀ i j, i < j → meets (E.get i) (E.get j) → c i ≠ c j

  have transfer_with_degrees (E : List (ℕ × ℕ)) (col : colourable E)
      (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
      (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ)
      (represented : ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧
        (idx i).val = {x,y})
      (degrees : ∀ x, (S.filter (fun b => x ∈ b)).card = endpointDegree E (v x))
      (budget : ∀ x, (S.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) :
      ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
    classical
    let A (i : Fin E.length) := (Finset.univ : Finset (Fin 13)) \ (idx i).val.biUnion F
    let code (k : Fin 13) : ℤ := k.val
    have hinj : Function.Injective code := by
      intro a b h
      exact Fin.ext (Int.ofNat_inj.mp h)
    let L (i : Fin E.length) := (A i).image code
    have hL (i : Fin E.length) : available E i ≤ (L i).card := by
      obtain ⟨x,y,hx,hy,hed⟩ := represented i
      have upper : ((idx i).val.biUnion F).card ≤ (F x).card + (F y).card := by
        simpa [hed] using Finset.card_union_le (F x) (F y)
      have comp : (A i).card + ((idx i).val.biUnion F).card = 13 := by
        simpa [A] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((idx i).val.biUnion F))
      change 13 - (12-endpointDegree E (E.get i).1)/2 - (12-endpointDegree E (E.get i).2)/2 ≤
        ((A i).image code).card
      rw [Finset.card_image_of_injective _ hinj, ← hx, ← hy, ← degrees x, ← degrees y]
      have bx := budget x
      have by' := budget y
      omega
    obtain ⟨c,cmem,cneq⟩ := col L hL
    have pickable (i) : ∃ k ∈ A i, code k = c i := Finset.mem_image.mp (cmem i)
    choose pick hp heq using pickable
    have intersects (i j) (x : Fin 13) (hi : x ∈ (idx i).val) (hj : x ∈ (idx j).val) :
        meets (E.get i) (E.get j) = true := by
      obtain ⟨a,b,ha,hb,hi'⟩ := represented i
      obtain ⟨d,e,hd,he,hj'⟩ := represented j
      simp only [hi', hj', Finset.mem_insert, Finset.mem_singleton] at hi hj
      rw [show E.get i = (v a,v b) from Prod.ext ha.symm hb.symm,
        show E.get j = (v d,v e) from Prod.ext hd.symm he.symm]
      rcases hi with hx | hx <;> rcases hj with hy | hy <;>
        simp [meets, ← hx, ← hy]
    have proper (i j) (hij : i ≠ j) (x : Fin 13) (hi : x ∈ (idx i).val) (hj : x ∈ (idx j).val) :
        pick i ≠ pick j := by
      intro h
      have same : c i = c j := (heq i).symm.trans ((congrArg code h).trans (heq j))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact cneq i j hlt (intersects i j x hi hj) same
      · exact cneq j i hgt (intersects j i x hj hi) same.symm
    let g (e : Finset (Fin 13)) := if h : e ∈ S then pick (idx.symm ⟨e,h⟩) else 0
    refine ⟨g, ?_, ?_⟩
    · intro e he x hx bad
      let i := idx.symm ⟨e,he⟩
      have hi : (idx i).val = e := by simp [i]
      have hge : g e = pick i := by simp [g, he, i]
      exact (Finset.mem_sdiff.mp (hp i)).2 (Finset.mem_biUnion.mpr ⟨x,hi.symm ▸ hx,hge ▸ bad⟩)
    · intro a ha b hb hab hm
      obtain ⟨x,hx⟩ := hm
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      let i := idx.symm ⟨a,ha⟩
      let j := idx.symm ⟨b,hb⟩
      have hi : (idx i).val = a := by simp [i]
      have hj : (idx j).val = b := by simp [j]
      have hij : i ≠ j := by
        intro h
        exact hab (hi.symm.trans ((congrArg (fun k => (idx k).val) h).trans hj))
      simpa [g, ha, hb, i, j] using proper i j hij x (hi.symm ▸ hxa) (hj.symm ▸ hxb)

  have endpoint_degree_transfer (E : List (ℕ × ℕ)) (S : Finset (Finset (Fin 13)))
      (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ)
      (hmap : ∀ i x, x ∈ (idx i).val ↔ v x = (E.get i).1 ∨ v x = (E.get i).2) :
      ∀ x, (S.filter (fun b => x ∈ b)).card = endpointDegree E (v x) := by
    classical
    intro x
    let inc (e : ℕ × ℕ) : Bool := e.1 == v x || e.2 == v x
    let J := (List.finRange E.length).filter (inc ∘ E.get)
    have test (i : Fin E.length) : inc (E.get i) = true ↔ x ∈ (idx i).val := by
      rw [hmap]
      simp only [inc, Bool.or_eq_true_iff, beq_iff_eq]
      exact or_congr eq_comm eq_comm
    have memJ (i : Fin E.length) : i ∈ J.toFinset ↔ x ∈ (idx i).val := by
      simpa only [J, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply] using test i
    have hcard : J.toFinset.card = (S.filter (fun b => x ∈ b)).card := by
      apply Finset.card_bij (fun (i : Fin E.length) _ => (idx i).val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(idx i).property, (memJ i).mp hi⟩
      · intro i _ j _ he
        exact idx.injective (Subtype.ext he)
      · intro b hb
        obtain ⟨hbS, hxb⟩ := Finset.mem_filter.mp hb
        obtain ⟨i, hi⟩ := idx.surjective (⟨b, hbS⟩ : ↥S)
        refine ⟨i, (memJ i).mpr ?_, congrArg Subtype.val hi⟩
        rw [hi]
        exact hxb
    calc
      (S.filter (fun b => x ∈ b)).card = J.toFinset.card := hcard.symm
      _ = J.length := List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)
      _ = (((List.finRange E.length).map E.get).filter inc).length := by
        simp only [J, List.filter_map, List.length_map]
      _ = (E.filter inc).length := congrArg (fun es : List (ℕ × ℕ) => (es.filter inc).length) (List.map_get_finRange E)
      _ = endpointDegree E (v x) := rfl
  have transfer_colouring (E : List (ℕ × ℕ)) (col : colourable E)
      (S : Finset (Finset (Fin 13))) (F : Fin 13 → Finset (Fin 13))
      (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ) (vinj : Function.Injective v)
      (represented : ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧
        (idx i).val = {x,y})
      (budget : ∀ x, (S.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12) :
      ∃ g : Finset (Fin 13) → Fin 13, (∀ e ∈ S, ∀ x ∈ e, g e ∉ F x) ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
    have incidence (i : Fin E.length) (x : Fin 13) :
        x ∈ (idx i).val ↔ v x = (E.get i).1 ∨ v x = (E.get i).2 := by
      obtain ⟨a,b,ha,hb,he⟩ := represented i
      rw [he, Finset.mem_insert, Finset.mem_singleton, ← ha, ← hb]
      exact or_congr vinj.eq_iff.symm vinj.eq_iff.symm
    exact transfer_with_degrees E col S F idx v represented
      (endpoint_degree_transfer E S idx v incidence) budget
  exact transfer_colouring E (eleven_graphs_colour E member) S F idx v vinj represented budget


theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1.H1 := by
  classical
  intro residual extendPairs n L hsize hlin hcover hcritical hrange
  by_cases rest : n ≤ 12 ∨ 33 ≤ L.card ∨ (∃ b ∈ L, 6 ≤ b.card) ∨
      2 ≤ (L.filter (fun b => 4 ≤ b.card)).card
  · exact residual n L hsize hlin hcover hcritical hrange rest
  have hn : n = 13 := by
    rcases hrange with small | ⟨hn, _⟩
    · exact (rest (Or.inl small)).elim
    · exact hn
  subst n
  have small : L.card ≤ 32 := by
    by_contra! h
    exact rest (Or.inr (Or.inl (by omega)))
  have sizes : ∀ b ∈ L, 2 ≤ b.card ∧ b.card ≤ 5 := by
    intro b hb
    refine ⟨hsize b hb, ?_⟩
    by_contra! h
    exact rest (Or.inr (Or.inr (Or.inl ⟨b, hb, by omega⟩)))
  let P := L.filter (fun b => b.card = 2)
  let T := L.filter (fun b => b.card = 3)
  let Q := L.filter (fun b => 4 ≤ b.card)
  let O := L.filter (fun b => 3 ≤ b.card)
  have hQ : Q.card ≤ 1 := by
    by_contra! h
    exact rest (Or.inr (Or.inr (Or.inr (by change 2 ≤ Q.card; omega))))
  obtain ⟨hP, hind, _, _, hQmax⟩ :=
    block_geometry L sizes hlin hcover small hQ
  have tmem {b} (hb : b ∈ T) : b ∈ L := (Finset.mem_filter.mp hb).1
  obtain ⟨c, hct, hcf, hcr⟩ := group_triples T (fun _ hb => (Finset.mem_filter.mp hb).2)
    (fun a ha b hb => hlin a (tmem ha) b (tmem hb))
  have parts : O = T ∪ Q := by
    ext b
    simp only [O, T, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hlarge⟩
      have bound := (sizes b hb).2
      rcases (show b.card = 3 ∨ 4 ≤ b.card by omega) with he | he
      · exact Or.inl ⟨hb,he⟩
      · exact Or.inr ⟨hb,he⟩
    · rintro (⟨hb,he⟩ | ⟨hb,he⟩) <;> exact ⟨hb, by omega⟩
  have sep : Disjoint T Q := by
    apply Finset.disjoint_left.mpr
    intro b ht hq
    have ht' : b.card = 3 := (Finset.mem_filter.mp ht).2
    have hq' : 4 ≤ b.card := (Finset.mem_filter.mp hq).2
    omega
  obtain ⟨f, hf, hcap⟩ := color_large_parts O T Q parts sep hQ c hct hcf
    (fun hne => hcr ((hQmax hne).trans (by decide : 22 ≤ 24)))
  let F (x : Fin 13) := (O.filter (fun b => x ∈ b)).image f
  have bound (x : Fin 13) :
      (P.filter (fun b => x ∈ b)).card + 2*(F x).card ≤ 12 := by
    have hc : (F x).card ≤ (O.filter (fun b => x ∈ b)).card := Finset.card_image_le
    have hd : (P.filter (fun b => x ∈ b)).card + 2 * (O.filter (fun b => x ∈ b)).card ≤ 12 :=
      point_budget L hlin hcover x
    omega
  have hol {b} (hb : b ∈ O) : b ∈ L := (Finset.mem_filter.mp hb).1
  have overlap := overlap_budget O f (fun a ha b hb => hlin a (hol ha) b (hol hb)) hcap
  have szP : ∀ e ∈ P, e.card = 2 := fun _ hb => (Finset.mem_filter.mp hb).2
  have pairCap : P.card ≤ 11 := by
    rcases hP with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.trans (by decide : 9 ≤ 11)
    · exact h
  have pairEven (big : 9 < P.card) (z : Fin 13) : ¬ Odd ((P.filter (fun e => z ∈ e)).card) := by
    intro hz
    let V := (Finset.univ : Finset (Fin 13)).filter (fun x => Odd ((P.filter (fun e => x ∈ e)).card))
    have mem : z ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have pos := Finset.card_pos.mpr (show V.Nonempty from ⟨z, mem⟩)
    rcases hP with ⟨h, _⟩ | ⟨_, h⟩
    · exact (Nat.not_le_of_gt big) h
    · change V.card = 0 at h
      omega
  obtain ⟨g, avoid, hg⟩ := edge_core_suffices P F szP pairCap pairEven bound overlap
    (by
      intro S sub hard many _noSquare
      have budgetS (x : Fin 13) : (S.filter (fun b => x ∈ b)).card + 2 * (F x).card ≤ 12 := by
        have mono : (S.filter (fun b => x ∈ b)).card ≤ (P.filter (fun b => x ∈ b)).card := by
          apply Finset.card_le_card
          intro b hb
          obtain ⟨h,hx⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨sub h,hx⟩
        exact (Nat.add_le_add_right mono _).trans (bound x)
      have threshold (x y : Fin 13) (ne : x ≠ y) (he : ({x,y} : Finset (Fin 13)) ∈ S) :
          3 ≤ (S.filter (fun b => x ∈ b)).card / 2 + (S.filter (fun b => y ∈ b)).card / 2 := by
        have adj := edge_neighbours_tally S x y ne (fun e h => szP e (sub h)) he
        have needs := hard {x,y} he
        have forbidden : (({x,y} : Finset (Fin 13)).biUnion F).card ≤ (F x).card + (F y).card := by
          simpa using Finset.card_union_le (F x) (F y)
        have bx := budgetS x
        have by' := budgetS y
        omega
      obtain ⟨E,mem,idx,v,vinj,represented⟩ := extendPairs P S szP pairCap pairEven sub threshold many
      exact certified_shapes_colour E mem S F idx v vinj represented budgetS)
  have old {b} (hb : b ∈ L) (h : b.card ≠ 2) : b ∈ O := by
    have lower := hsize b hb
    exact Finset.mem_filter.mpr ⟨hb, by omega⟩
  have forbidden {b x} (hb : b ∈ O) (hx : x ∈ b) : f b ∈ F x :=
    Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hx⟩, rfl⟩
  refine ⟨fun a => if a.val.card = 2 then g a.val else f a.val, ?_⟩
  intro A B hne hit
  have hAB : A.val ≠ B.val := fun he => hne (Subtype.ext he)
  by_cases ha : A.val.card = 2
  · by_cases hb : B.val.card = 2
    · simp only [if_pos ha, if_pos hb]
      exact hg A.val (Finset.mem_filter.mpr ⟨A.property,ha⟩) B.val
        (Finset.mem_filter.mpr ⟨B.property,hb⟩) hAB hit
    · simp only [if_pos ha, if_neg hb]
      obtain ⟨x,hx⟩ := hit
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      intro eq
      exact avoid A.val (Finset.mem_filter.mpr ⟨A.property,ha⟩) x hxa
        (eq.symm ▸ forbidden (old B.property hb) hxb)
  · by_cases hb : B.val.card = 2
    · simp only [if_neg ha, if_pos hb]
      obtain ⟨x,hx⟩ := hit
      obtain ⟨hxa,hxb⟩ := Finset.mem_inter.mp hx
      intro eq
      exact avoid B.val (Finset.mem_filter.mpr ⟨B.property,hb⟩) x hxb
        (eq ▸ forbidden (old A.property ha) hxa)
    · simp only [if_neg ha, if_neg hb]
      exact hf A.val (old A.property ha) B.val (old B.property hb) hAB hit

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2
