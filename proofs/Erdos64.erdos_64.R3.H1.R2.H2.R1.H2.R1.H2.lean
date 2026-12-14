import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1
import Mathlib

/-! The marked bipartite step follows from a two-mark theorem through order 65.
A kernel-checked finite census through order 21 supplies the numerical input. -/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

private def forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x else if i = 1 then y else x + y

private def edgeValue {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
  forms (w (e.1, 0)) (w (e.1, 1)) e.2

private noncomputable def edgePoly {R : Type*} (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)

private theorem edge_degree {R : Type*} (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
  unfold edgePoly
  split_ifs
  · simp
  · simp
  · exact (totalDegree_add _ _).trans (by simp)

private theorem eval_edge {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
    eval w (edgePoly e) = edgeValue w e := by
  unfold edgePoly edgeValue forms
  split_ifs <;> simp

private noncomputable def badTest {R : Type*} (U : Finset (R × Fin 3)) :
    MvPolynomial (R × Fin 2) (ZMod 2) :=
  (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e

private theorem test_degree {R : Type*} (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
  classical
  have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le (fun e _ => edge_degree e)
  have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro T hT
    calc
      _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
      _ = 2 := by simp [(mem_powersetCard.mp hT).2]
  exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)

private theorem eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private theorem eval_test {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
    let S := U.filter (fun e => edgeValue w e ≠ 0)
    eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
  classical
  intro S
  simp only [badTest, map_add, map_sum, map_prod, eval_edge]
  congr 1
  · calc
      _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases h : edgeValue w e = 0
        · simp [h]
        · simp [eq_one_of_ne_zero _ h]
      _ = _ := sum_boole _ _
  · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
        (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
      by_cases h : T ⊆ S
      · rw [if_pos h]
        exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
      · rw [if_neg h]
        obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
        have hz : edgeValue w e = 0 := by
          by_contra! hn
          exact notS (mem_filter.mpr ⟨hT he, hn⟩)
        exact prod_eq_zero he hz
    calc
      _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro T hT
        exact prod_indicator T (mem_powersetCard.mp hT).1
      _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
      _ = _ := by
        have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
          ext T
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
        rw [hSet, card_powersetCard]

private theorem right_support (x y : ZMod 2) :
    ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
      if x = 0 ∧ y = 0 then 0 else 2 := by
  decide +revert

private theorem exists_assignment {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ∈ T,
      eval w (badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  let test (l : L) := badTest (U l)
  have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
    calc
      _ ≤ ∑ _l ∈ T, (2 : ℕ) := sum_le_sum (fun l _ => test_degree (U l))
      _ < _ := by
        rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
        change T.card * 2 < Fintype.card R * 2
        omega
  have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
  let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
  let zero : Sol := ⟨0, by
    intro l _
    have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
      unfold edgeValue forms
      split_ifs <;> simp
    simpa [test, he] using (eval_test (U l) (0 : R × Fin 2 → ZMod 2))⟩
  have many : 1 < Fintype.card Sol := by
    have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
    obtain ⟨k, hk⟩ := even
    simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
    change Nat.card Sol = 2 * k at hk
    omega
  let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨s, different⟩ := exists_ne zero
  exact ⟨s.val, fun h => different (Subtype.ext h),
    fun l hl => s.property l hl⟩

private theorem degree_zero_or_at_least_three (d : ℕ)
    (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
  by_contra! bad
  have small : d = 1 ∨ d = 2 := by omega
  rcases small with h | h
  · subst d
    exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
  · subst d
    exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval

/-- Select pairs from the right triples, requiring selected degree zero or at
least three at each member of a strictly smaller constrained left set. -/
theorem exists_even_pairs_on {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ∈ T, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  obtain ⟨w, wne, roots⟩ := exists_assignment triples T strict
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩
    have root : eval w (badTest (U l)) = 0 := roots l hl
    have hEval := eval_test (U l) w
    change eval w (badTest (U l)) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) at hEval
    rw [root, hCard] at hEval
    exact degree_zero_or_at_least_three _ hEval.symm

/-- At equal color-class sizes, at most one left vertex needs exemption. -/
theorem exists_even_pairs_away_from {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a : L) (balance : Fintype.card L ≤ Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  have smaller : ((univ : Finset L).erase a).card < Fintype.card R := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨pairs, nonempty, subset, size, degree⟩ := exists_even_pairs_on triples _ smaller
  exact ⟨pairs, nonempty, subset, size, fun l h => degree l (mem_erase.mpr ⟨h, mem_univ _⟩)⟩

/-- With strictly more right triples, all used left vertices have degree at
least three. -/
theorem exists_even_pairs {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (strict : Fintype.card L < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  obtain ⟨pairs, nonempty, subset, size, degree⟩ :=
    exists_even_pairs_on triples univ (card_univ.trans_lt strict)
  exact ⟨pairs, nonempty, subset, size, fun l => degree l (mem_univ _)⟩

end Erdos64Polynomial

/-
# Parity obstruction for cubic bipartite Erdős–Gyárfás counterexamples

A nonempty set of left vertices with even incidence at each right vertex
yields a once-subdivided cubic multigraph. A parallel pair gives a square.
In the simple case the contraction is a smaller cubic counterexample.
This applies the same length doubling as Ducoffe and Dumitru, arXiv:2609.28594,
Theorem 3.8, preserving cubic regularity.
-/

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

/-- Interleave two disjoint injective cyclic vertex sequences to lift a cycle. -/
theorem interleave_cycle {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] (front back : Fin m → V)
    (front_inj : Function.Injective front) (back_inj : Function.Injective back)
    (apart : ∀ i j, front i ≠ back j)
    (first : ∀ i, G.Adj (front i) (back i))
    (second : ∀ i, G.Adj (back i) (front (i + 1))) : cycleGraph (2 * m) ⊑ G := by
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then front idx else back idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := front_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · exact (apart _ _ hab).elim
    · exact (apart _ _ hab.symm).elim
    · have hidx := back_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact first _
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact second _
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact second _
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- The simple bipartite graph on the disjoint union of the incident types. -/
def incidenceGraph {L R : Type*} (rel : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r => rel l r
    | .inr r, .inl l => rel l r
    | _, _ => False
  symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel) := by
  classical
  let G := incidenceGraph rel
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four (G := G) (a := Sum.inl a) (b := Sum.inr r)
      (c := Sum.inl b) (d := Sum.inr t) (mem_filter.mp (included r ar)).2
      (mem_filter.mp (included r br)).2 (mem_filter.mp (included t bt)).2
      (mem_filter.mp (included t at')).2
      (fun e => hab (Sum.inl.inj e)) (fun e => ne (Sum.inr.inj e)))
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ ∃ r, a.val ∈ pairs r ∧ b.val ∈ pairs r
    symm := ⟨fun _ _ ⟨h, r, ha, hb⟩ => ⟨h.symm, r, hb, ha⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have other (a : S) (r : R) (ar : a.val ∈ pairs r) :
      ∃! b : S, b ≠ a ∧ b.val ∈ pairs r := by
    have cardRest : ((pairs r).erase a.val).card = 1 := by
      rw [card_erase_of_mem ar, pairSize r ⟨a.val, ar⟩]
    obtain ⟨b, hb⟩ := card_eq_one.mp cardRest
    have bmem : b ∈ (pairs r).erase a.val := by rw [hb]; simp
    obtain ⟨bne, br⟩ := mem_erase.mp bmem
    have bS := (mem_filter.mp (included r br)).1
    refine ⟨⟨b, bS⟩, ⟨fun h => bne (congrArg Subtype.val h), br⟩, ?_⟩
    intro c ⟨cne, cr⟩
    have cMem : c.val ∈ (pairs r).erase a.val :=
      mem_erase.mpr ⟨fun h => cne (Subtype.ext h), cr⟩
    exact Subtype.ext (by simpa only [hb, mem_singleton] using cMem)
  have degree (a : S) : Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun r hr => (other a r (mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro r hr
      have spec := (other a r (mem_filter.mp hr).2).choose_spec.1
      exact (Q.mem_neighborFinset ..).mpr ⟨spec.1.symm, r, (mem_filter.mp hr).2, spec.2⟩
    · intro r hr t ht same
      have h1 := (other a r (mem_filter.mp hr).2).choose_spec.1
      have h2 := (other a t (mem_filter.mp ht).2).choose_spec.1
      exact unique_pair (fun h => h1.1 (Subtype.ext h.symm))
        (mem_filter.mp hr).2 h1.2 (mem_filter.mp ht).2 (same ▸ h2.2)
    · intro b hb
      obtain ⟨ne, r, ar, br⟩ := (Q.mem_neighborFinset ..).mp hb
      let hr : r ∈ univ.filter (fun t => a.val ∈ pairs t) := mem_filter.mpr ⟨mem_univ _, ar⟩
      exact ⟨r, hr, (other a r ar).unique (other a r ar).choose_spec.1 ⟨ne.symm, br⟩⟩
  refine ⟨Q, degree, ?_⟩
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : Q.Adj (c i) (c (i + 1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => (step i).2
  have midInj : Function.Injective mid := by
    intro i j e
    have ar : (c i).val ∈ pairs (mid j) := e ▸ hfirst i
    have br : (c (i+1)).val ∈ pairs (mid j) := e ▸ hsecond i
    have contains (x : S) (hx : x.val ∈ pairs (mid j)) :
        x = c i ∨ x = c (i+1) := by
      by_cases eq : x = c i
      · exact Or.inl eq
      · exact Or.inr ((other (c i) (mid j) ar).unique ⟨eq, hx⟩ ⟨(step i).ne.symm, br⟩)
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i + 1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j + 1 = i := c.injective e2
        have twozero : (1 : Fin m) + 1 = 0 := add_left_cancel
          (show i + (1 + 1) = i + 0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have val : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val twozero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
        omega
      · have e3 : j + 1 = i + 1 := c.injective e2
        exact (add_right_cancel e3).symm
  exact interleave_cycle G hm (fun i => Sum.inl (c i).val) (fun i => Sum.inr (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (Sum.inl.inj eq)))
    (fun _ _ eq => midInj (Sum.inr.inj eq))
    (fun _ _ eq => by cases eq)
    (fun i => (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (mem_filter.mp (included (mid i) (hsecond i))).2)


end Erdos64Parity

/-
# Projecting a bipartite graph with two marked degree defects

Two suppliers of degree two can share one artificial third neighbor. The
polynomial constraint at this neighbor rules out its selection. At most
32 suppliers suffice, so deleting a possible leaf from the contracted
graph leaves at most 21 vertices.
-/


namespace Erdos64MixedMarks
open Finset SimpleGraph
open scoped Classical
universe u

/-- A supplier with two neighbors costs one binary variable; an ordinary supplier costs zero
from the full variable budget of twice the number of suppliers. -/
theorem select_weighted_pairs {L R : Type u} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let A := (Bool × L) ⊕ ↥D
  let : DecidableEq A := Classical.decEq _
  let tag (b : Bool) : L ↪ A := ⟨fun l => Sum.inl (b,l), fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩
  let pad (q : Bool × R) : Finset A := if h : q.2 ∈ D then insert (Sum.inr ⟨q.2,h⟩) ((N q.2).map (tag q.1))
    else (N q.2).map (tag q.1)
  have disjoint (d : D) (q : Bool × R) : Sum.inr d ∉ (N q.2).map (tag q.1) := by simp [tag]
  have cap (q : Bool × R) : 3 ≤ (pad q).card := by
    by_cases h : q.2 ∈ D
    · simp only [pad, dif_pos h, card_insert_of_notMem (disjoint _ _), card_map]
      exact Nat.succ_le_succ (two _)
    · simpa [pad,h] using ordinary _ h
  have choices (q : Bool × R) : ∃ e : Fin 3 ↪ A, ∀ i, e i ∈ pad q := by
    obtain ⟨U, inU, size⟩ := exists_subset_card_eq (cap q)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans size)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => inU (e i).prop⟩
  choose triple allowed using choices
  let T := ((univ : Finset A).erase (tag false a)).erase (tag true a)
  have diff : tag true a ≠ tag false a := fun h => Bool.noConfusion (Prod.mk.inj (Sum.inl.inj h)).1
  have enough : T.card < Fintype.card (Bool × R) := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    change (((univ : Finset A).erase (tag false a)).erase (tag true a)).card < _
    rw [card_erase_of_mem (mem_erase.mpr ⟨diff,mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]
    change Fintype.card ((Bool × L) ⊕ ↥D) - 1 - 1 < _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  obtain ⟨P, used, sub, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on triple T enough
  have inside {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ pad q := by
    obtain ⟨i, _, e⟩ := mem_image.mp (sub q h)
    exact e ▸ allowed q i
  have only {q : Bool × R} (d : D) (h : Sum.inr d ∈ P q) : q.2 = d.val := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (congrArg Subtype.val (Sum.inr.inj ((mem_insert.mp hx).resolve_right (disjoint _ _)))).symm
    · rw [show pad q = (N _).map (tag _) from dif_neg hd] at hx
      exact (disjoint _ _ hx).elim
  have noDummy (q : Bool × R) (d : D) : Sum.inr d ∉ P q := by
    intro h
    have hz : Sum.inr d ∈ T := by simp [T,tag]
    have flag := degrees (Sum.inr d) hz
    dsimp only at flag
    have upper : (univ.filter (fun q => Sum.inr d ∈ P q)).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro p hp q hq eq
      exact Prod.ext eq ((only _ (mem_filter.mp hp).2).trans (only _ (mem_filter.mp hq).2).symm)
    have positive := card_pos.mpr (show (univ.filter (fun q => Sum.inr d ∈ P q)).Nonempty from
      ⟨q, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp only [card_univ, Fintype.card_bool] at upper
    omega
  have real {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ (N q.2).map (tag q.1) := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (mem_insert.mp hx).resolve_left (fun e => noDummy q _ (e ▸ h))
    · simpa [pad,hd] using hx
  obtain ⟨⟨b, r₀⟩, used₀⟩ := used
  let pairs (r : R) := (N r).filter (fun l => tag b l ∈ P (b,r))
  have sz (r : R) : (pairs r).card = (P (b,r)).card := by
    apply Finset.card_bij (fun l _ => tag b l)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ e => (tag b).injective e
    · intro y hy
      obtain ⟨l, hl, e⟩ := mem_map.mp (real hy)
      exact ⟨l, mem_filter.mpr ⟨hl,e ▸ hy⟩,e⟩
  refine ⟨pairs, ⟨r₀,card_pos.mp ((sz r₀).symm ▸ card_pos.mpr used₀)⟩,
    (fun r => filter_subset _ _), ?_, ?_⟩
  · intro r hr
    rw [sz]
    exact shape _ (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l ne
    have keep : tag b l ∈ T := mem_erase.mpr
      ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2,
       mem_erase.mpr ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2, mem_univ _⟩⟩
    have count : (univ.filter (fun r => l ∈ pairs r)).card = (univ.filter (fun q => tag b l ∈ P q)).card := by
      refine Finset.card_bij (fun r _ => (b,r)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      · exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hr).2).2⟩
      · rintro ⟨b',r⟩ h
        have hp := (mem_filter.mp h).2
        obtain ⟨l',hl',eq⟩ := mem_map.mp (real hp)
        have e' : (b',l') = (b,l) := Sum.inl.inj eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
        exact ⟨r,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hl',hp⟩⟩,rfl⟩
    rw [count]
    exact degrees _ keep


end Erdos64MixedMarks

namespace Erdos64BipartiteBudget

open Finset SimpleGraph
open scoped Classical
universe u

private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]

/-- Each supplier contributes at most one projected edge, including after leaf removal. -/
theorem contract_budget {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      H.edgeFinset.card ≤ Fintype.card R ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  obtain ⟨Q, count, liftIncidence⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have lift (m : ℕ) (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (liftIncidence m hm hc).trans contained
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  obtain ⟨z, normal⟩ : ∃ z : S, ∀ l ≠ z, 3 ≤ Q.degree l := by
    by_cases ha : a ∈ S
    · let z : S := ⟨a, ha⟩
      exact ⟨z, fun l h => other l (fun e => h (Subtype.ext e))⟩
    · exact ⟨hS.some, fun l _ => other l (fun e => ha (e ▸ l.prop))⟩
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
    have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (pairSize r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have edgeBound : Q.edgeFinset.card ≤ Fintype.card R := by
    rw [Q.sum_degrees_eq_twice_card_edges] at total
    omega
  by_cases enough : 2 ≤ Q.degree z
  · exact ⟨S, inferInstance, Q, inferInstance, z, edgeBound, enough, normal, lift⟩
  have one : Q.degree z = 1 := by have := positive z; omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let U : Set S := {x | x ≠ z}
  let b : U := ⟨y, adj.ne.symm⟩
  let H := Q.induce U
  have atMark : 2 ≤ H.degree b := by
    change 2 ≤ (Q.induce {x | x ≠ z}).degree b
    have eq := degree_remove_vertex Q z b
    rw [if_pos adj.symm] at eq
    have h := normal y adj.ne.symm
    have h' : 2 ≤ Q.degree b.val - 1 := by change 2 ≤ Q.degree y - 1; omega
    exact h'.trans (eq.symm.trans (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have away (w : U) (hw : w ≠ b) : 3 ≤ H.degree w := by
    have nd : ¬ Q.Adj w.val z := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {x | x ≠ z}).degree w
    have eq := degree_remove_vertex Q z w
    rw [if_neg nd] at eq
    exact (normal w.val w.prop).trans (eq.symm.trans
      (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))).le
  have embed := SimpleGraph.Embedding.induce (G := Q) U
  have edgeCount := Fintype.card_le_of_embedding embed.toCopy.mapEdgeSet
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at edgeCount
  exact ⟨U, inferInstance, H, inferInstance, b, edgeCount.trans edgeBound, atMark, away,
    fun m hm h => lift m hm (h.trans (SimpleGraph.Embedding.induce U).isContained)⟩



theorem sum_excess {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (z : W) (low : H.degree z = 2) (away : ∀ w ≠ z, 3 ≤ H.degree w) :
    3 * Fintype.card W + ∑ w, (H.degree w - 3) = 2 * H.edgeFinset.card + 1 := by
  classical
  have one (w : W) : 3 + (H.degree w - 3) = H.degree w + if w = z then 1 else 0 := by
    by_cases h : w = z
    · subst w; simp [low]
    · have := away w h
      simp [h]; omega
  have hs := sum_congr (s₁ := (univ : Finset W)) rfl (fun w _ => one w)
  simpa [sum_add_distrib, Nat.mul_comm, H.sum_degrees_eq_twice_card_edges] using hs



end Erdos64BipartiteBudget

/- A quantitative projection allowing two marked vertices of either color. -/
namespace Erdos64MarkedBounds
open Finset SimpleGraph
open scoped Classical
universe u

/-- From a larger supplier class, one of two exceptional suppliers may be omitted.
When the sides are balanced, choose the orientation with at most one exception. -/
theorem choose_suppliers {R : Type u} [Fintype R] (m : ℕ) (D : Finset R)
    (enough : m ≤ Fintype.card R) (count : D.card ≤ 2)
    (room : m < Fintype.card R ∨ D.card ≤ 1) :
    ∃ U : Finset R, U.card = m ∧ ((univ : Finset U).filter (fun r => r.val ∈ D)).card ≤ 1 := by
  classical
  obtain ⟨pool,hcap,hfew⟩ : ∃ pool : Finset R, m ≤ pool.card ∧ (pool ∩ D).card ≤ 1 := by
    by_cases one : D.card ≤ 1
    · exact ⟨univ, by simpa using enough, by simpa using one⟩
    · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < D.card by omega)
      have strict := room.resolve_right one
      refine ⟨univ.erase r, by simpa using (show m ≤ Fintype.card R - 1 by omega), ?_⟩
      have sub : univ.erase r ∩ D ⊆ D.erase r := by
        intro x hx
        obtain ⟨notr,hd⟩ := mem_inter.mp hx
        exact mem_erase.mpr ⟨(mem_erase.mp notr).1,hd⟩
      have := card_le_card sub
      rw [card_erase_of_mem hr] at this
      omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq hcap
  refine ⟨U,sz,le_trans ?_ hfew⟩
  apply card_le_card_of_injOn (fun r : U => r.val)
  · exact fun r hr => mem_inter.mpr ⟨sub r.prop,(mem_filter.mp hr).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq

/-- At most half the order, rounded down, is needed in projected edges. -/
theorem project {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
      H.edgeFinset.card ≤ Fintype.card V / 2 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      (choice : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ b ≠ C s) :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (z : W),
        H.edgeFinset.card ≤ Fintype.card V / 2 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
        ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
    let N (r : V₁ b) : Finset (V₀ b) := univ.filter (fun l => G.Adj l.val r.val)
    let D : Finset (V₁ b) := univ.filter (fun r => r.val = s ∨ r.val = t)
    have deg (r : V₁ b) : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      · exact fun l h => (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
      · intro v hv
        have edge := (G.mem_neighborFinset ..).mp hv
        have other : C v ≠ b := fun e => C.valid edge (r.prop.trans e.symm)
        exact ⟨⟨v, other⟩, mem_filter.mpr ⟨mem_univ _, edge.symm⟩, rfl⟩
    have all2 (r : V₁ b) : 2 ≤ (N r).card := by
      rw [deg]
      by_cases hs : r.val = s
      · exact hs ▸ ds
      by_cases ht : r.val = t
      · exact ht ▸ dt
      exact (by decide : 2 ≤ 3).trans (ordinary _ hs ht)
    have regular (r : V₁ b) (outside : r ∉ D) : 3 ≤ (N r).card := by
      rw [deg]
      apply ordinary <;> intro e <;> exact outside (by simp [D,e])
    have count : D.card ≤ 2 := by
      apply le_trans _ (Finset.card_insert_le s {t} |>.trans (by simp))
      apply card_le_card_of_injOn (fun r : V₁ b => r.val)
      · intro r hr
        change r.val ∈ ({s, t} : Finset V)
        simpa only [mem_insert, mem_singleton] using (mem_filter.mp hr).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    have selectRoom : Fintype.card (V₀ b) < Fintype.card (V₁ b) ∨ D.card ≤ 1 := by
      rcases choice with lt | outside
      · exact Or.inl lt
      · have only (r : V₁ b) (hr : r ∈ D) : r.val = t :=
          ((mem_filter.mp hr).2).resolve_left (fun eq => outside (r.prop.symm.trans (congrArg C eq)))
        exact Or.inr (Finset.card_le_one.mpr
          (fun r hr q hq => Subtype.ext ((only r hr).trans (only q hq).symm)))
    obtain ⟨U,size,selected⟩ := choose_suppliers _ D balance count selectRoom
    have hU := (Fintype.card_coe U).trans size
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have few : D'.card ≤ 1 := by
      convert selected using 1
      apply congrArg Finset.card
      ext r
      simp [D']
    have room : 2 * Fintype.card (V₀ b) + D'.card < 2 * Fintype.card U + 2 := by
      omega
    obtain ⟨P, active, sub, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs
      (fun r : U => N r.val) D' a (fun r => all2 r.val)
      (fun r hr => regular r.val (fun hd => hr (mem_filter.mpr ⟨mem_univ _,hd⟩))) room
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    obtain ⟨W,fw,H,dh,z,cap,low,away,lift⟩ := Erdos64BipartiteBudget.contract_budget
      G front back apart a P active (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
    exact ⟨W,fw,H,dh,z,cap.trans (by omega),low,away,lift⟩
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le (Or.inl lt)
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    apply go (!b) (by omega) (Or.inr ?_)
    change (!b) ≠ b
    cases b <;> decide


/-- Every bounded one-defect result through L transfers to a two-mark bipartite
result through 2 floor((3L+1)/2) + 1. The returned cycle length is explicit. -/
theorem marked_of_near {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (L : ℕ)
    (size : Fintype.card V ≤ 2 * ((3*L+1)/2) + 1)
    (near : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ L → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H ∨ cycleGraph 16 ⊑ H) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases four : cycleGraph 4 ⊑ G
  · exact Or.inl four
  obtain ⟨W,fw,H,dh,z,edges,low,away,lift⟩ := project G s t C ds dt ordinary four
  have bound : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card + 1 := by
    by_cases two : H.degree z = 2
    · have eq := Erdos64BipartiteBudget.sum_excess H z two away
      omega
    · have three (w : W) : 3 ≤ H.degree w := by
        by_cases eq : w = z
        · subst w; omega
        · exact away w eq
      have : 3 * Fintype.card W ≤ 2 * H.edgeFinset.card := calc
        _ = ∑ _w : W, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ w, H.degree w := sum_le_sum (fun w _ => three w)
        _ = _ := H.sum_degrees_eq_twice_card_edges
      omega
  rcases near W H z (by omega) low away with h | h | h
  · exact Or.inr (Or.inl (lift 4 (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (lift 8 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (lift 16 (by decide) h)))

end Erdos64MarkedBounds

namespace Erdos64SmallEnumeration

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A simple path given by its vertices in path order. -/
def VertexPath (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj

/-- Only the length of a longest path is used in the search. -/
def LongestPath (p : List V) : Prop :=
  VertexPath G p ∧ ∀ q, VertexPath G q → q.length ≤ p.length

theorem VertexPath.length_le_card [Fintype V] {p : List V} (h : VertexPath G p) :
    p.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_univ p.toFinset

theorem exists_longestPath [Fintype V] (v : V) :
    ∃ p, LongestPath G p ∧ p ≠ [] := by
  classical
  let Good (n : ℕ) := ∃ p : List V, VertexPath G p ∧ p.length = n
  have singleton : Good 1 := ⟨[v], by simp [VertexPath], rfl⟩
  have card_one : 1 ≤ Fintype.card V :=
    VertexPath.length_le_card G (p := [v]) (by simp [VertexPath])
  obtain ⟨p, hp, hlen⟩ := Nat.findGreatest_spec (P := Good) card_one singleton
  refine ⟨p, ⟨hp, fun q hq ↦ ?_⟩, ?_⟩
  · rw [hlen]
    exact Nat.le_findGreatest (VertexPath.length_le_card G hq) ⟨q, hq, rfl⟩
  · intro he
    have hpos : 1 ≤ Nat.findGreatest Good (Fintype.card V) :=
      Nat.le_findGreatest card_one singleton
    simp [he] at hlen
    omega

theorem LongestPath.mem_of_adj_head {v w : V} {tail : List V}
    (h : LongestPath G (v :: tail)) (edge : G.Adj v w) : w ∈ v :: tail := by
  by_contra missing
  have extends_path : VertexPath G (w :: v :: tail) := by
    exact ⟨List.nodup_cons.mpr ⟨missing, h.1.1⟩,
      List.isChain_cons_cons.mpr ⟨edge.symm, h.1.2⟩⟩
  simpa using h.2 _ extends_path

theorem rotated_longest {p : List V} (h : LongestPath G p)
    {first : Fin p.length} {tail : List (Fin p.length)}
    (nodup : (first :: tail).Nodup) (length : (first :: tail).length = p.length)
    (chain : (first :: tail).IsChain (fun i j ↦ G.Adj (p.get i) (p.get j))) :
    LongestPath G (p.get first :: tail.map p.get) := by
  have hinj : Function.Injective p.get :=
    (List.nodup_iff_injective_get.mp h.1.1)
  refine ⟨⟨?_, (List.isChain_cons_map p.get).2 chain⟩, ?_⟩
  · exact nodup.map hinj
  · intro q hq
    simpa using (h.2 q hq).trans_eq length.symm

/-- A full-length path using labels already on the original longest path
certifies that the neighbors of its first vertex are all among those labels. -/
theorem rotated_endpoint_closed {p : List V} (h : LongestPath G p)
    {first : Fin p.length} {tail : List (Fin p.length)}
    (nodup : (first :: tail).Nodup) (length : (first :: tail).length = p.length)
    (chain : (first :: tail).IsChain (fun i j ↦ G.Adj (p.get i) (p.get j)))
    {w : V} (edge : G.Adj (p.get first) w) :
    ∃ j : Fin p.length, p.get j = w := by
  have hw := LongestPath.mem_of_adj_head G (rotated_longest G h nodup length chain) edge
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (show w ∈ (first :: tail).map p.get from hw)
  exact ⟨j, hj⟩

/-- For a certified endpoint, counting its neighbors among the original path
labels gives its degree in the entire graph. -/
theorem degree_eq_comap [Fintype V] [DecidableRel G.Adj]
    {p : List V} (hp : p.Nodup) (i : Fin p.length)
    [DecidableRel (G.comap p.get).Adj]
    (closed : ∀ w, G.Adj (p.get i) w → ∃ j : Fin p.length, p.get j = w) :
    G.degree (p.get i) = (G.comap p.get).degree i := by
  let f : Fin p.length ↪ V := ⟨p.get, List.nodup_iff_injective_get.mp hp⟩
  let neighbors := (G.comap p.get).neighborFinset i
  have map_eq : neighbors.map f = G.neighborFinset (p.get i) := by
    ext w
    simp only [neighbors, Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨j, hj, hw⟩
      exact (show p.get j = w from hw) ▸ hj
    · intro hw
      obtain ⟨j, hj⟩ := closed w hw
      exact ⟨j, hj.symm ▸ hw, hj⟩
  rw [← G.card_neighborFinset_eq_degree, ← map_eq, Finset.card_map,
    ← (G.comap p.get).card_neighborFinset_eq_degree]

/-- Distinct labels with the cyclic successor edges give a cycle in the
ambient graph. -/
theorem cycle_of_successors {p : List V} (hp : p.Nodup) {k : ℕ}
    (label : Fin (k + 2) ↪ Fin p.length)
    (edges : ∀ i, G.Adj (p.get (label i)) (p.get (label (i + 1)))) :
    cycleGraph (k + 2) ⊑ G := by
  let f : Fin p.length ↪ V := ⟨p.get, List.nodup_iff_injective_get.mp hp⟩
  refine ⟨⟨⟨f ∘ label, ?_⟩, f.injective.comp label.injective⟩⟩
  intro a b h
  rcases cycleGraph_adj.mp h with h | h
  · have hb := sub_eq_iff_eq_add.mp h
    rw [Function.comp_apply, Function.comp_apply, hb, add_comm (1 : Fin (k + 2))]
    exact (edges b).symm
  · have hb := sub_eq_iff_eq_add.mp h
    rw [Function.comp_apply, Function.comp_apply, hb, add_comm (1 : Fin (k + 2))]
    exact edges a

/-- An endpoint of a simple path using all the available labels. -/
def HasEndpoint {n : ℕ} (Q : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ tail : List (Fin n), (v :: tail).Nodup ∧ (v :: tail).length = n ∧
    (v :: tail).IsChain Q.Adj

theorem HasEndpoint.mono {n : ℕ} {A Q : SimpleGraph (Fin n)} {v : Fin n}
    (h : HasEndpoint A v) (sub : A ≤ Q) : HasEndpoint Q v := by
  obtain ⟨tail, hn, hl, hc⟩ := h
  exact ⟨tail, hn, hl, hc.imp (fun _ _ h ↦ sub h)⟩

/-- The checked search may assume that the edges of the numbered path are
already present, and imposes minimum degrees only at certified endpoints. -/
def FiniteClaim (cap : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ cap →
  ∀ (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj],
    (List.finRange n).IsChain Q.Adj →
    (∀ v, HasEndpoint Q v → (if v.val = 0 then 2 else 3) ≤ Q.degree v) →
    cycleGraph 4 ⊑ Q ∨ cycleGraph 8 ⊑ Q ∨ cycleGraph 16 ⊑ Q

/-- Soundness at an endpoint whose known degree is below the required degree.
An exhaustive choice may branch on one of its missing incident edges. -/
theorem forced_edge {n : ℕ} (A Q : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel Q.Adj] {v mark : Fin n}
    (sub : A ≤ Q) (endpoint : HasEndpoint A v)
    (degrees : ∀ w, HasEndpoint Q w → (if w = mark then 2 else 3) ≤ Q.degree w)
    (deficit : A.degree v < (if v = mark then 2 else 3)) :
    ∃ w, Q.Adj v w ∧ ¬ A.Adj v w := by
  by_contra! no_missing
  have same : A.neighborFinset v = Q.neighborFinset v := by
    ext w
    simpa only [SimpleGraph.mem_neighborFinset] using
      (show A.Adj v w ↔ Q.Adj v w from ⟨fun h ↦ sub h, no_missing w⟩)
  have eqdegree : A.degree v = Q.degree v := by
    rw [← A.card_neighborFinset_eq_degree, ← Q.card_neighborFinset_eq_degree, same]
  have enough := degrees v (endpoint.mono sub)
  omega

/-- A branch may supply the entire deficit of a certified endpoint in one
step, without assuming the endpoint has its minimum possible degree. -/
theorem forced_neighbors {n : ℕ} (A Q : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel Q.Adj] {v mark : Fin n}
    (sub : A ≤ Q) (endpoint : HasEndpoint A v)
    (degrees : ∀ w, HasEndpoint Q w → (if w = mark then 2 else 3) ≤ Q.degree w) :
    ∃ W : Finset (Fin n), W.card = (if v = mark then 2 else 3) - A.degree v ∧
      ∀ w ∈ W, Q.Adj v w ∧ ¬ A.Adj v w := by
  have nsub : A.neighborFinset v ⊆ Q.neighborFinset v := by
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact sub hw
  have capacity : (if v = mark then 2 else 3) - A.degree v ≤
      (Q.neighborFinset v \ A.neighborFinset v).card := by
    rw [Finset.card_sdiff_of_subset nsub, Q.card_neighborFinset_eq_degree,
      A.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (degrees v (endpoint.mono sub)) _
  obtain ⟨W, hW, hcard⟩ := Finset.exists_subset_card_eq capacity
  refine ⟨W, hcard, fun w hw ↦ ?_⟩
  simpa only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] using hW hw

theorem of_finiteClaim [Fintype V] [DecidableRel G.Adj] {cap : ℕ}
    (checked : FiniteClaim cap) (r : V) (size : Fintype.card V ≤ cap)
    (root_degree : 2 ≤ G.degree r) (other_degree : ∀ v, v ≠ r → 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  classical
  obtain ⟨p, hp, hne, at_root⟩ :
      ∃ p : List V, LongestPath G p ∧ p ≠ [] ∧
        ∀ (i : Fin p.length) (tail : List V),
          LongestPath G (p.get i :: tail) → p.get i = r → i.val = 0 := by
    by_cases hr : ∃ tail, LongestPath G (r :: tail)
    · obtain ⟨tail, htail⟩ := hr
      refine ⟨r :: tail, htail, by simp, fun i _ _ hi ↦ ?_⟩
      have hget : (r :: tail).get ⟨0, by simp⟩ = r := rfl
      exact congrArg Fin.val (List.nodup_iff_injective_get.mp htail.1.1
        (hi.trans hget.symm))
    · obtain ⟨p, hp, hne⟩ := exists_longestPath G r
      refine ⟨p, hp, hne, fun i tail htail hi ↦ False.elim (hr ⟨tail, ?_⟩)⟩
      rwa [hi] at htail
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  let Q : SimpleGraph (Fin p.length) := G.comap p.get
  have chain : (List.finRange p.length).IsChain Q.Adj := by
    apply (List.isChain_map p.get).mp
    rw [← List.ofFn_eq_map, List.ofFn_get]
    exact hp.1.2
  have degrees (i) (hi : HasEndpoint Q i) : (if i.val = 0 then 2 else 3) ≤ Q.degree i := by
    obtain ⟨tail, nodup, len, hpath⟩ := hi
    have degree_eq : Q.degree i = G.degree (p.get i) := by
      exact (degree_eq_comap G hp.1.1 i
        (fun _ edge ↦ rotated_endpoint_closed G hp nodup len hpath edge)).symm
    rw [degree_eq]
    split_ifs with h
    · by_cases hi : p.get i = r
      · rw [hi]
        exact root_degree
      · exact (by decide : 2 ≤ 3).trans (other_degree _ hi)
    · exact other_degree _ (fun hi ↦
        h (at_root i _ (rotated_longest G hp nodup len hpath) hi))
  rcases checked p.length hpos ((VertexPath.length_le_card G hp.1).trans size)
      Q chain degrees with h | h | h
  all_goals
    have sub : Q ⊑ G := ⟨⟨⟨p.get, fun x ↦ x⟩, List.nodup_iff_injective_get.mp hp.1.1⟩⟩
    first | exact Or.inl (h.trans sub) | exact Or.inr (Or.inl (h.trans sub)) |
      exact Or.inr (Or.inr (h.trans sub))

section Checker

variable {n : ℕ}

private def position (u v : Fin n) : ℕ := n * u.val + v.val

private theorem position_injective {a b u v : Fin n} (h : position a b = position u v) :
    a = u ∧ b = v := by
  have hmod := congrArg (fun x => x % n) h
  simp only [position, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt v.isLt] at hmod
  have hdiv := congrArg (fun x => x / n) h
  have hpos := Nat.zero_lt_of_lt a.isLt
  simp only [position, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at hdiv
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private theorem position_transpose {a b u v : Fin n} :
    position a b = position u v ↔ position b a = position v u := by
  constructor <;> intro h <;> obtain ⟨rfl, rfl⟩ := position_injective h <;> rfl

private theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

/-- The raw adjacency row is a short mask indexed by the other endpoint. -/
def rowMask (mask : ℕ) (u : Fin n) : ℕ :=
  (mask >>> (n * u.val)) % (2 ^ n)

theorem rowMask_testBit (mask : ℕ) (u v : Fin n) :
    (rowMask mask u).testBit v.val = mask.testBit (position u v) := by
  simp [rowMask, position, v.isLt]

/-- A symmetric adjacency graph even for an arbitrary packed matrix. -/
def edgeBit (mask : ℕ) (u v : Fin n) : Bool :=
  (u != v) && (mask.testBit (position u v) || mask.testBit (position v u))

theorem edgeBit_of_row (mask : ℕ) {u v : Fin n} (diff : u ≠ v)
    (row : (rowMask mask u).testBit v.val = true) : edgeBit mask u v = true := by
  rw [rowMask_testBit] at row
  simp [edgeBit, diff, row]

def graph (n : ℕ) (mask : ℕ) : SimpleGraph (Fin n) where
  Adj u v := edgeBit mask u v = true
  symm.symm := by
    intro u v hu
    simpa [edgeBit, Bool.or_comm, ne_comm (a := v) (b := u)] using hu
  loopless.irrefl := by simp [edgeBit]

instance (mask : ℕ) : DecidableRel (graph n mask).Adj :=
  fun u v => inferInstanceAs (Decidable (edgeBit mask u v = true))

def addEdge (mask : ℕ) (u v : Fin n) : ℕ :=
  mask ||| (1 <<< position u v) ||| (1 <<< position v u)

def SymmetricMask (n mask : ℕ) : Prop :=
  ∀ u v : Fin n, mask.testBit (position u v) = mask.testBit (position v u)

theorem symmetric_zero (n : ℕ) : SymmetricMask n 0 := by
  intro u v
  simp

theorem addEdge_symmetric {mask : ℕ} (h : SymmetricMask n mask) (u v : Fin n) :
    SymmetricMask n (addEdge mask u v) := by
  intro a b
  have flip (i j : Fin n) :
      (position i j == position a b) = (position j i == position b a) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using
      (position_transpose : position i j = position a b ↔ _)
  simp only [addEdge, Nat.testBit_or, singleBit, h a b, flip u v, flip v u]
  rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (position v u == position b a)]

theorem edgeBit_eq_row (mask : ℕ) (h : SymmetricMask n mask) {u v : Fin n} (diff : u ≠ v) :
    edgeBit mask u v = (rowMask mask u).testBit v.val := by
  simp [edgeBit, diff, rowMask_testBit, h u v]

theorem addEdge_le {mask : ℕ} {Q : SimpleGraph (Fin n)} {u v : Fin n}
    (sub : graph n mask ≤ Q) (edge : Q.Adj u v) : graph n (addEdge mask u v) ≤ Q := by
  intro a b hb
  change edgeBit (addEdge mask u v) a b = true at hb
  simp only [edgeBit, addEdge, Nat.testBit_or, singleBit, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨different, ((original | added) | flipped) | ((original | added) | flipped)⟩ := hb
  · apply sub
    change edgeBit mask a b = true
    simpa only [edgeBit, Bool.and_eq_true, Bool.or_eq_true] using
      And.intro different (Or.inl (b := mask.testBit (position b a) = true) original)
  · obtain ⟨rfl, rfl⟩ := position_injective added
    exact edge
  · obtain ⟨rfl, rfl⟩ := position_injective flipped
    exact edge.symm
  · apply sub
    change edgeBit mask a b = true
    simpa only [edgeBit, Bool.and_eq_true, Bool.or_eq_true] using
      And.intro different (Or.inr (a := mask.testBit (position a b) = true) original)
  · obtain ⟨rfl, rfl⟩ := position_injective added
    exact edge.symm
  · obtain ⟨rfl, rfl⟩ := position_injective flipped
    exact edge

def degreeBits (mask : ℕ) (v : Fin n) : ℕ :=
  (List.finRange n).countP (edgeBit mask v)



private theorem degreeBits_eq (mask : ℕ) (v : Fin n) :
    degreeBits mask v = (graph n mask).degree v := by
  have h : ((List.finRange n).filter (edgeBit mask v)).toFinset =
      (graph n mask).neighborFinset v := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      SimpleGraph.mem_neighborFinset]
    rfl
  rw [degreeBits, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), h,
    SimpleGraph.card_neighborFinset_eq_degree]

def chainBits (mask : ℕ) : List (Fin n) → Bool
  | a :: b :: rest =>
    (a != b) && (rowMask mask a).testBit b.val && chainBits mask (b :: rest)
  | _ => true

private theorem chainBits_sound (mask : ℕ) (p : List (Fin n))
    (checked : chainBits mask p = true) : p.IsChain (graph n mask).Adj := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [chainBits, Bool.and_eq_true] at checked
      have diff : a ≠ b := by simpa using checked.1.1
      exact List.isChain_cons_cons.mpr
        ⟨edgeBit_of_row mask diff checked.1.2, ih checked.2⟩

/-- Check a proposed endpoint order, including all its edges. -/
def endpointBits (mask : ℕ) (p : List (Fin n)) : Bool :=
  decide (p.length = n) && decide p.Nodup && chainBits mask p

private theorem endpointBits_sound {mask : ℕ} {i : Fin n} {tail : List (Fin n)}
    (h : endpointBits mask (i :: tail) = true) : HasEndpoint (graph n mask) i := by
  simp only [endpointBits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨tail, h.1.2, h.1.1, chainBits_sound _ _ h.2⟩

def cycleBits (mask : ℕ) (p : List (Fin n)) : Bool :=
  if h : 0 < p.length then
    decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
      (List.finRange p.length).all (fun i =>
        edgeBit mask (p.get i) (p.get ⟨(i.val + 1) % p.length, Nat.mod_lt _ h⟩))
  else false

theorem cycleBits_sound {mask : ℕ} {p : List (Fin n)}
    (h : cycleBits mask p = true) :
    cycleGraph 4 ⊑ graph n mask ∨ cycleGraph 8 ⊑ graph n mask ∨
      cycleGraph 16 ⊑ graph n mask := by
  unfold cycleBits at h
  split at h
  next hpos =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, forall_true_left] at h
    have copy (k : ℕ) (hlen : p.length = k + 2) : cycleGraph (k + 2) ⊑ graph n mask := by
      let e : Fin (k + 2) → Fin n := fun i => p.get (Fin.cast hlen.symm i)
      have ei : Function.Injective e :=
        (List.nodup_iff_injective_get.mp h.1.2).comp (Fin.cast_injective _)
      have forwards (i : Fin (k + 2)) : (graph n mask).Adj (e i) (e (i + 1)) := by
        change edgeBit mask (p.get _) (p.get _) = true
        convert h.2 (Fin.cast hlen.symm i) using 3
        apply Fin.ext
        simp [Fin.val_add, hlen]
      refine ⟨⟨⟨e, ?_⟩, ei⟩⟩
      intro a b hab
      rcases cycleGraph_adj.mp hab with hab | hab
      · have eq := sub_eq_iff_eq_add.mp hab
        rw [eq, add_comm (1 : Fin (k + 2))]
        exact (forwards b).symm
      · have eq := sub_eq_iff_eq_add.mp hab
        rw [eq, add_comm (1 : Fin (k + 2))]
        exact forwards a
    rcases h.1.1 with len | len | len
    · exact Or.inl (copy 2 len)
    · exact Or.inr (Or.inl (copy 6 len))
    · exact Or.inr (Or.inr (copy 14 len))
  next => cases h

def HasForbidden {X : Type*} (Q : SimpleGraph X) : Prop :=
  cycleGraph 4 ⊑ Q ∨ cycleGraph 8 ⊑ Q ∨ cycleGraph 16 ⊑ Q

theorem HasForbidden.mono {X : Type*} {A Q : SimpleGraph X}
    (h : HasForbidden A) (sub : A ≤ Q) : HasForbidden Q := by
  have hcopy : A ⊑ Q := ⟨⟨⟨id, fun e ↦ sub e⟩, fun _ _ h ↦ h⟩⟩
  rcases h with h | h | h
  · exact Or.inl (h.trans hcopy)
  · exact Or.inr (Or.inl (h.trans hcopy))
  · exact Or.inr (Or.inr (h.trans hcopy))

/-- An edge can be pruned only with a sound reason that adding it would
produce one of the forbidden cycles. -/
structure BulkPruner (n : ℕ) where
  blocked : ℕ → Fin n → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n}, (blocked mask u).testBit v.val = true →
    HasForbidden (graph n (addEdge mask u v))

structure Pruner (n : ℕ) where
  rejects : ℕ → Fin n → Fin n → Bool
  sound : ∀ {mask : ℕ} {u v : Fin n}, rejects mask u v = true →
    HasForbidden (graph n (addEdge mask u v))
  bulk : Option (BulkPruner n) := none

/-- Endpoint choices are validated when used by the checker. -/
structure Guidance (n : ℕ) where
  endpoint : ℕ → Option (List (Fin n))
  pruner : Pruner n

def witnessPruner (find : ℕ → Fin n → Fin n → Option (List (Fin n))) : Pruner n where
  rejects mask u v :=
    match find mask u v with
    | none => false
    | some witness => cycleBits (addEdge mask u v) witness
  sound := by
    intro mask u v h
    split at h
    · cases h
    · exact cycleBits_sound h

def rejects (guide : Guidance n) : ℕ → Fin n → Fin n → Bool := guide.pruner.rejects

private theorem rejects_sound (guide : Guidance n) {mask : ℕ} {u v : Fin n}
    (h : rejects guide mask u v = true) : HasForbidden (graph n (addEdge mask u v)) :=
  guide.pruner.sound h

def eligible (guide : Guidance n) (mask : ℕ) (u : Fin n) : List (Fin n) :=
  let known := rowMask mask u
  match guide.pruner.bulk with
  | none => (List.finRange n).filter
      (fun v => (u != v) && ! known.testBit v.val && ! rejects guide mask u v)
  | some bulk =>
    let blocked := bulk.blocked mask u
    (List.finRange n).filter (fun v => (u != v) && ! known.testBit v.val && ! blocked.testBit v.val)

private theorem eligible_nodup (guide : Guidance n) (mask : ℕ) (u : Fin n) :
    (eligible guide mask u).Nodup := by
  unfold eligible
  split <;> exact (List.nodup_finRange n).filter _

def addBatch (guide : Guidance n) (u : Fin n) (mask : ℕ) : List (Fin n) → Option ℕ
  | [] => some mask
  | v :: tail =>
    if rejects guide mask u v then none else addBatch guide u (addEdge mask u v) tail

private theorem addBatch_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
    {mask : ℕ} {u : Fin n} (vertices : List (Fin n))
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ vertices, Q.Adj u v) :
    ∃ next, addBatch guide u mask vertices = some next ∧ graph n next ≤ Q := by
  induction vertices generalizing mask with
  | nil => exact ⟨mask, rfl, sub⟩
  | cons v tail ih =>
    have sub' := addEdge_le sub (edges v (by simp))
    have allowed : rejects guide mask u v = false := by
      cases h : rejects guide mask u v
      · rfl
      · exact (nocycle ((rejects_sound guide h).mono sub')).elim
    obtain ⟨next, hs, ht⟩ := ih sub' (fun v hv ↦ edges v (by simp [hv]))
    exact ⟨next, by simpa [addBatch, allowed] using hs, ht⟩

/-- The first neighbor has already survived the eligibility check. -/
def addNeighborhood (guide : Guidance n) (u : Fin n) (mask : ℕ) :
    List (Fin n) → Option ℕ
  | [] => some mask
  | v :: tail => addBatch guide u (addEdge mask u v) tail

private theorem addNeighborhood_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
    {mask : ℕ} {u : Fin n} (vertices : List (Fin n))
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ vertices, Q.Adj u v) :
    ∃ next, addNeighborhood guide u mask vertices = some next ∧ graph n next ≤ Q := by
  cases vertices with
  | nil => exact ⟨mask, rfl, sub⟩
  | cons v tail =>
    exact addBatch_safe guide tail nocycle (addEdge_le sub (edges v (by simp)))
      (fun w hw ↦ edges w (by simp [hw]))


def target (u : Fin n) : ℕ := if u.val = 0 then 2 else 3

private def setBits (n bits : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits.testBit i.val

/-- Subtract one unit per set bit, stopping as soon as the deficit is zero. -/
def missingBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | need + 1, bits =>
    if bits = 0 then need + 1 else missingBits need (bits % (1 <<< bits.log2))

private theorem missingBits_eq (n need bits : ℕ) (bound : bits < 2^n) :
    missingBits need bits = need - (setBits n bits).card := by
  induction need generalizing bits with
  | zero => simp [missingBits]
  | succ need ih =>
    by_cases empty : bits = 0
    · subst bits
      simp [missingBits, setBits]
    · let i : Fin n := ⟨bits.log2, (Nat.log2_lt empty).2 bound⟩
      have hi : i ∈ setBits n bits := by simpa [i, setBits] using Nat.testBit_log2 empty
      have cut : setBits n (bits % (1 <<< bits.log2)) = (setBits n bits).erase i := by
        ext j
        simp only [setBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨lt, found⟩
          exact ⟨fun eq => (show j.val ≠ i.val from Nat.ne_of_lt lt) (congrArg Fin.val eq), found⟩
        · rintro ⟨diff, found⟩
          have le := (Nat.le_log2 empty).2 (Nat.ge_two_pow_of_testBit found)
          exact ⟨lt_of_le_of_ne le (fun eq => diff (Fin.ext eq)), found⟩
      have small := (Nat.mod_le bits (1 <<< bits.log2)).trans_lt bound
      have card := Finset.card_erase_add_one hi
      simp only [missingBits, if_neg empty, ih _ small, cut]
      omega

/-- Include a possible diagonal bit in the budget to omit loops from the degree. -/
def rowDeficit (mask : ℕ) (u : Fin n) : ℕ :=
  let row := rowMask mask u
  missingBits (target u + (if row.testBit u.val then 1 else 0)) row

private theorem rowDeficit_eq (mask : ℕ) (sym : SymmetricMask n mask) (u : Fin n) :
    rowDeficit mask u = target u - (graph n mask).degree u := by
  let row := rowMask mask u
  have bound : row < 2^n := Nat.mod_lt _ (by positivity)
  have neigh : (setBits n row).erase u = (graph n mask).neighborFinset u := by
    ext v
    by_cases eq : u = v
    · subst v
      simp
    · simp only [Finset.mem_erase, setBits, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      change (_ ∧ _) ↔ edgeBit mask u v = true
      rw [edgeBit_eq_row mask sym eq]
      simp [Ne.symm eq, row]
  have card := congrArg Finset.card neigh
  rw [SimpleGraph.card_neighborFinset_eq_degree] at card
  unfold rowDeficit
  rw [missingBits_eq n _ _ bound]
  change target u + (if row.testBit u.val then 1 else 0) -
    (setBits n row).card = target u - (graph n mask).degree u
  cases bit : row.testBit u.val with
  | true =>
    have mem : u ∈ setBits n row := by simp [setBits, bit]
    have := Finset.card_erase_add_one mem
    simp only [if_true]
    omega
  | false =>
    have absent : u ∉ setBits n row := by simp [setBits, bit]
    rw [Finset.erase_eq_of_notMem absent] at card
    simp [card]

def refute (guide : Guidance n) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, mask =>
    match guide.endpoint mask with
    | some (u :: tail) =>
      let deficit := target u - degreeBits mask u
      endpointBits mask (u :: tail) && decide (0 < deficit) &&
        ((eligible guide mask u).sublistsLen deficit).all (fun vertices =>
          match addNeighborhood guide u mask vertices with
          | none => true
          | some next => refute guide fuel next)
    | _ => false

private theorem realized_group {mask : ℕ} {Q : SimpleGraph (Fin n)}
    [DecidableRel Q.Adj] {u : Fin n}
    (sub : graph n mask ≤ Q)
    (degrees : ∀ v, HasEndpoint Q v → target v ≤ Q.degree v)
    (endp : HasEndpoint (graph n mask) u)
    (candidates : List (Fin n)) (nodup : candidates.Nodup)
    (covers : ∀ v, Q.Adj u v → ¬ (graph n mask).Adj u v → v ∈ candidates) :
    ∃ group ∈ candidates.sublistsLen (target u - degreeBits mask u),
      ∀ v ∈ group, Q.Adj u v := by
  let mark : Fin n := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  have mark_eq (v : Fin n) : v = mark ↔ v.val = 0 :=
    ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  obtain ⟨W, hcard, hW⟩ := forced_neighbors (v := u) (mark := mark)
    (graph n mask) Q sub endp (fun v hv ↦ by simpa [target, mark_eq] using degrees v hv)
  have len : W.card = target u - degreeBits mask u := by
    simpa [target, mark_eq, degreeBits_eq] using hcard
  let group := candidates.filter (fun x ↦ decide (x ∈ W))
  have group_set : group.toFinset = W := by
    ext w
    simp only [group, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨covers w (hW w h).1 (hW w h).2, h⟩⟩
  have group_length : group.length = W.card := by
    have hnod : group.Nodup := nodup.filter _
    rw [← List.toFinset_card_of_nodup hnod, group_set]
  refine ⟨group, List.mem_sublistsLen.mpr ⟨List.filter_sublist, group_length.trans len⟩,
    fun v hv ↦ ?_⟩
  have hmem : v ∈ group.toFinset := List.mem_toFinset.mpr hv
  rw [group_set] at hmem
  exact (hW v hmem).1

private theorem realized_child (guide : Guidance n) {mask : ℕ}
    {Q : SimpleGraph (Fin n)} [DecidableRel Q.Adj] {u : Fin n}
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (degrees : ∀ v, HasEndpoint Q v → target v ≤ Q.degree v)
    (endp : HasEndpoint (graph n mask) u) :
    ∃ group ∈ (eligible guide mask u).sublistsLen (target u - degreeBits mask u),
      ∃ next, addNeighborhood guide u mask group = some next ∧ graph n next ≤ Q := by
  have all_allowed (v : Fin n) (edge : Q.Adj u v) (missing : ¬ (graph n mask).Adj u v) :
      v ∈ eligible guide mask u := by
    have missing' : (rowMask mask u).testBit v.val = false := by
      cases h : (rowMask mask u).testBit v.val
      · rfl
      · exact (missing (edgeBit_of_row mask edge.ne h)).elim
    cases bulk : guide.pruner.bulk with
    | none =>
      have ok : rejects guide mask u v = false := by
        cases h : rejects guide mask u v
        · rfl
        · exact (nocycle ((rejects_sound guide h).mono (addEdge_le sub edge))).elim
      simp [eligible, bulk, edge.ne, missing', ok]
    | some pruner =>
      have ok : (pruner.blocked mask u).testBit v.val = false := by
        cases h : (pruner.blocked mask u).testBit v.val
        · rfl
        · exact (nocycle ((pruner.sound h).mono (addEdge_le sub edge))).elim
      simp [eligible, bulk, edge.ne, missing', ok]
  obtain ⟨group, group_member, edges⟩ := realized_group sub degrees endp _
    (eligible_nodup guide mask u) all_allowed
  obtain ⟨next, added, sub'⟩ := addNeighborhood_safe guide group nocycle sub edges
  exact ⟨group, group_member, next, added, sub'⟩

theorem refute_sound (guide : Guidance n) (fuel : ℕ) {mask : ℕ}
    (yes : refute guide fuel mask = true) (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (sub : graph n mask ≤ Q) (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) :
    HasForbidden Q := by
  induction fuel generalizing mask with
  | zero => simp [refute] at yes
  | succ fuel ih =>
    by_contra nocycle
    cases eq : guide.endpoint mask with
    | none => simp [refute, eq] at yes
    | some path =>
      cases path with
      | nil => simp [refute, eq] at yes
      | cons u tail =>
        simp only [refute, eq] at yes
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at yes
        have endp := endpointBits_sound yes.1.1
        obtain ⟨group, group_member, next, added, sub'⟩ :=
          realized_child guide nocycle sub degrees endp
        have child := yes.2 group group_member
        rw [added] at child
        exact nocycle (ih child sub')

def initialMask (n : ℕ) : ℕ :=
  (List.finRange n).foldl (fun mask i ↦
    if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) 0

theorem initialMask_symmetric (n : ℕ) : SymmetricMask n (initialMask n) := by
  unfold initialMask
  have general (labels : List (Fin n)) : ∀ m, SymmetricMask n m →
      SymmetricMask n (labels.foldl (fun mask i ↦
        if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) m) := by
    induction labels with
    | nil => exact fun _ h => h
    | cons i rest ih =>
      intro m sub
      rw [List.foldl_cons]
      split
      · exact ih _ (addEdge_symmetric sub _ _)
      · exact ih _ sub
  exact general _ _ (symmetric_zero n)

theorem initialMask_le {Q : SimpleGraph (Fin n)}
    (chain : (List.finRange n).IsChain Q.Adj) : graph n (initialMask n) ≤ Q := by
  have step (i : Fin n) (h : i.val + 1 < n) : Q.Adj i ⟨i.val + 1, h⟩ := by
    have edge := (List.isChain_iff_getElem.mp chain) i.val (by simpa using h)
    simpa using edge
  unfold initialMask
  have general (labels : List (Fin n)) : ∀ m, graph n m ≤ Q →
      graph n (labels.foldl (fun mask i ↦
        if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask) m) ≤ Q := by
    induction labels with
    | nil => exact fun _ h => h
    | cons i rest ih =>
      intro m sub
      rw [List.foldl_cons]
      split
      · rename_i h
        exact ih _ (addEdge_le sub (step i h))
      · exact ih _ sub
  apply general
  intro a b h
  simp [graph, edgeBit] at h

/-- Fuel bounds the search depth. It has no effect on the soundness of a
successful check. -/
theorem finiteClaim_of_refute (cap : ℕ) (guide : (n : ℕ) → Guidance n) (fuel : ℕ → ℕ)
    (checked : ∀ n, 0 < n → n ≤ cap → refute (guide n) (fuel n) (initialMask n) = true) :
    FiniteClaim cap := by
  intro n hpos hle Q _ chain degrees
  exact refute_sound (guide n) (fuel n) (checked n hpos hle) Q (initialMask_le chain) degrees

private def rowLabels (n : ℕ) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | fuel + 1, bits =>
    if bits = 0 then [] else
      let position := Nat.log2 (bits ^^^ (bits - 1))
      let more := rowLabels n fuel (bits &&& (bits - 1))
      if valid : position < n then
        if bits.testBit position then ⟨position, valid⟩ :: more else more
      else more


/-- Construct the list of neighbors by taking one set bit at a time. -/
def rowNeighbors (mask : ℕ) (u : Fin n) : List (Fin n) :=
  (rowLabels n n (rowMask mask u)).filter (fun v => u != v)


/-- Depth-first search for a witness that an edge closes a forbidden cycle.
The final checker independently validates any list the search returns. -/
private def findClosingPath (rows : Array (List (Fin n))) (finish : Fin n) :
    ℕ → Fin n → ℕ → List (Fin n) → Option (List (Fin n))
  | fuel, u, used, path =>
    if u == finish then
      if fuel == 12 || fuel == 8 || fuel == 0 then some path else none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        rows[u.val]!.findSome? (fun v =>
          if used.testBit v.val then none
          else findClosingPath rows finish fuel' v (used ||| (1 <<< v.val)) (v :: path))

private def candidateRows (n mask : ℕ) : Array (List (Fin n)) :=
  Array.ofFn (rowNeighbors (n := n) mask)

def closingPath (mask : ℕ) (u v : Fin n) : Option (List (Fin n)) :=
  let low := min u.val v.val
  let high := max u.val v.val
  let dist := high - low
  if dist == 3 || dist == 7 || dist == 15 then
    some ((List.finRange n).filter (fun j => low ≤ j.val && j.val ≤ high))
  else
    findClosingPath (candidateRows n mask) v 15 u (1 <<< u.val) [u]

private def rotateHead (mask : ℕ) (p : List (Fin n)) : List (List (Fin n)) :=
  match p with
  | [] => []
  | u :: _ =>
    let row := rowMask mask u
    ((List.range p.length).drop 2).filterMap (fun i =>
      (p[i]?).bind (fun v =>
        if row.testBit v.val then some ((p.take i).reverse ++ p.drop i) else none))

private def oriented (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some u, some v => if u.val ≤ v.val then p else p.reverse
  | _, _ => p

private def remember (p : List (Fin n)) (found : List (List (Fin n))) : List (List (Fin n)) :=
  if found.any (fun other => other.head? == p.head?) then found else p :: found

private def findRotations (mask stopAfter : ℕ) :
    ℕ → List (List (Fin n)) → List (List (Fin n)) → List (List (Fin n)) →
      List (List (Fin n))
  | 0, _, _, found => found.reverse
  | _ + 1, [], _, found => found.reverse
  | fuel + 1, p :: pending, seen, found =>
    let found := remember p.reverse (remember p found)
    if stopAfter ≤ found.length then found.reverse else
      let extend := (rotateHead mask p ++ rotateHead mask p.reverse).foldl
        (fun (pending, seen) q =>
          let q := oriented q
          if seen.contains q then (pending, seen) else (pending ++ [q], q :: seen))
        (pending, seen)
      findRotations mask stopAfter fuel extend.1 extend.2 found


private def endpointAt (n mask rotationFuel choice : ℕ) : Option (List (Fin n)) :=
  let p := List.finRange n
  (findRotations mask (choice + 1) rotationFuel [p] [p] [])[choice]?



/-- A packed stream of endpoint choices. Each block stores its length followed
by its bits, with the lowest five bits containing the first choice. -/
abbrev Trace := List (ℕ × ℕ)

private def readToken (base : ℕ) : Trace → Option (ℕ × Trace)
  | [] => none
  | (0, _) :: tail => readToken base tail
  | (1, bits) :: tail => some (bits % base, tail)
  | (k + 2, bits) :: tail => some (bits % base, (k + 1, bits / base) :: tail)









/-- A collector may stop at the supplied mask of wanted forbidden endpoints.
The soundness condition still applies to each endpoint it reports. -/
structure NeededPruner (n : ℕ) where
  collect : ℕ → Fin n → ℕ → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n} {need : ℕ},
    (collect mask u need).testBit v.val = true → HasForbidden (graph n (addEdge mask u v))
  pair : Pruner n

/-- Node tokens contain a five-bit endpoint choice followed by the blocked
mask. Each candidate group of two or more vertices has a one-bit child token. -/
structure ProgramTrace (α : Type) where
  nodes : α
  children : Trace


private def offered (mask : ℕ) (u : Fin n) (blocked : ℕ) : List (Fin n) :=
  let known := rowMask mask u
  (List.finRange n).filter (fun v => (u != v) && ! known.testBit v.val && ! blocked.testBit v.val)

private def addAll (u : Fin n) (mask : ℕ) : List (Fin n) → ℕ
  | [] => mask
  | v :: rest => addAll u (addEdge mask u v) rest

private theorem addAll_le (group : List (Fin n)) {Q : SimpleGraph (Fin n)}
    {u : Fin n} {mask : ℕ} (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ group, Q.Adj u v) : graph n (addAll u mask group) ≤ Q := by
  induction group generalizing mask with
  | nil => exact sub
  | cons v rest ih =>
    exact ih (addEdge_le sub (edges v (by simp))) (fun w h ↦ edges w (by simp [h]))

private theorem addAll_symmetric (group : List (Fin n)) (u : Fin n)
    {mask : ℕ} (sym : SymmetricMask n mask) : SymmetricMask n (addAll u mask group) := by
  induction group generalizing mask with
  | nil => exact sym
  | cons v rest ih => exact ih (addEdge_symmetric sym u v)

private def childStep (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (group : List (Fin n)) (trace : ProgramTrace α) : Option (Option ℕ × ProgramTrace α) :=
  if group.length ≤ 1 then some (some (addAll u mask group), trace) else
    match readToken 2 trace.children with
    | none => none
    | some (flag, tail) =>
      let trace := {trace with children := tail}
      if flag = 0 then some (some (addAll u mask group), trace)
      else if (addNeighborhood guide u mask group).isNone then some (none, trace)
      else none

private theorem childStep_realizes (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (group : List (Fin n)) {Q : SimpleGraph (Fin n)}
    (nocycle : ¬ HasForbidden Q) (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ group, Q.Adj u v)
    {trace rest : ProgramTrace α} {child : Option ℕ}
    (checked : childStep guide u mask group trace = some (child, rest)) :
    child = some (addAll u mask group) := by
  unfold childStep at checked
  split at checked
  · exact (congrArg Prod.fst (Option.some.inj checked)).symm
  · cases e : readToken 2 trace.children with
    | none => simp [e] at checked
    | some data =>
      obtain ⟨flag, tail⟩ := data
      simp only [e] at checked
      split at checked
      · exact (congrArg Prod.fst (Option.some.inj checked)).symm
      · obtain ⟨next, ok, _⟩ := addNeighborhood_safe guide group nocycle sub edges
        simp [ok] at checked

private def runGuidedChildren
    (advance : List (Fin n) → ProgramTrace α → Option (Option ℕ × ProgramTrace α))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α)) :
    List (List (Fin n)) → ProgramTrace α → Option (ProgramTrace α)
  | [], trace => some trace
  | group :: rest, trace =>
    match advance group trace with
    | none => none
    | some (none, trace) => runGuidedChildren advance visit rest trace
    | some (some next, trace) =>
      match visit next trace with
      | none => none
      | some remaining => runGuidedChildren advance visit rest remaining

private theorem runGuidedChildren_success
    (advance : List (Fin n) → ProgramTrace α → Option (Option ℕ × ProgramTrace α))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α)) {groups : List (List (Fin n))}
    {trace rest : ProgramTrace α} (ok : runGuidedChildren advance visit groups trace = some rest)
    {group : List (Fin n)} (mem : group ∈ groups) {next : ℕ}
    (realizes : ∀ before child after, advance group before = some (child, after) →
      child = some next) :
    ∃ before after, visit next before = some after := by
  induction groups generalizing trace with
  | nil => simp at mem
  | cons first tail ih =>
    simp only [runGuidedChildren] at ok
    rcases List.mem_cons.mp mem with rfl | mem
    · cases h : advance group trace with
      | none => simp [h] at ok
      | some data =>
        obtain ⟨child, remaining⟩ := data
        have equal := realizes trace child remaining h
        subst child
        cases v : visit next remaining with
        | none => simp [h, v] at ok
        | some after => exact ⟨remaining, after, v⟩
    · cases h : advance first trace with
      | none => simp [h] at ok
      | some data =>
        obtain ⟨child, remaining⟩ := data
        cases child with
        | none => exact ih (by simpa [h] using ok) mem
        | some m =>
          cases v : visit m remaining with
          | none => simp [h, v] at ok
          | some after => exact ih (by simpa [h, v] using ok) mem

structure ProgramPruner (n : ℕ) where
  collect : ℕ → Fin n → ℕ → ℕ
  sound : ∀ {mask : ℕ} {u v : Fin n} {program : ℕ},
    (List.finRange n).IsChain (graph n mask).Adj →
    (collect mask u program).testBit v.val = true → HasForbidden (graph n (addEdge mask u v))
  pair : Pruner n



private theorem addAll_contains (u : Fin n) (group : List (Fin n)) (mask : ℕ) :
    graph n mask ≤ graph n (addAll u mask group) := by
  induction group generalizing mask with
  | nil => exact le_rfl
  | cons v rest ih =>
    have step : graph n mask ≤ graph n (addEdge mask u v) := by
      intro a b h
      change edgeBit mask a b = true at h
      change edgeBit (addEdge mask u v) a b = true
      simp only [edgeBit, addEdge, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      tauto
    exact step.trans (ih _)

def defaultEndpoint (n mask choice : ℕ) : Option (List (Fin n)) :=
  endpointAt n mask 100 choice

/-- A decoder may certify its chosen endpoint directly from the base-path invariant. -/
structure EndpointOracle (n : ℕ) where
  get : ℕ → ℕ → Option (Fin n)
  sound : ∀ {mask code : ℕ} {u : Fin n},
    (List.finRange n).IsChain (graph n mask).Adj →
    get mask code = some u → HasEndpoint (graph n mask) u

/-- A decoder supplying a whole vertex list uses the general path validator. -/
def checkedEndpoint (endpoint : ℕ → ℕ → Option (List (Fin n))) : EndpointOracle n where
  get mask code := do
    let u :: tail ← endpoint mask code | none
    if endpointBits mask (u :: tail) then some u else none
  sound := by
    intro mask code u _ done
    cases e : endpoint mask code with
    | none => simp [e] at done
    | some p =>
      cases p with
      | nil => simp [e] at done
      | cons v tail =>
        simp only [e] at done
        change (if endpointBits mask (v :: tail) then some v else none) = some u at done
        split at done
        next ok => cases done; exact endpointBits_sound ok
        next => cases done

instance : Coe (ℕ → ℕ → Option (List (Fin n))) (EndpointOracle n) := ⟨checkedEndpoint⟩

def runCertifiedProgramStep (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : EndpointOracle n)
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    (mask : ℕ) (trace : ProgramTrace α) : Option (ProgramTrace α) :=
  match read trace.nodes with
  | none => none
  | some (choice, program, nodes) =>
    match endpoint.get mask choice with
    | none => none
    | some u =>
      let deficit := rowDeficit mask u
      if 0 < deficit then
        let blocked := pruner.collect mask u program
        let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
        runGuidedChildren (childStep guide u mask) visit
          ((offered mask u blocked).sublistsLen deficit) {trace with nodes := nodes}
      else none

theorem runCertifiedProgramStep_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α))
    (endpoint : EndpointOracle n)
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : runCertifiedProgramStep n pruner read endpoint visit mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u)
    (visit_sound : ∀ {m : ℕ} {before after : ProgramTrace α}, visit m before = some after →
      (List.finRange n).IsChain (graph n m).Adj → SymmetricMask n m → graph n m ≤ Q →
      HasForbidden Q) : HasForbidden Q := by
  by_contra nocycle
  cases r : read trace.nodes with
  | none => simp [runCertifiedProgramStep, r] at yes
  | some data =>
    obtain ⟨choice, program, nodes⟩ := data
    cases e : endpoint.get mask choice with
    | none => simp [runCertifiedProgramStep, r, e] at yes
    | some u =>
      simp only [runCertifiedProgramStep, r, e] at yes
      change (if 0 < rowDeficit mask u then _ else none) = some rest at yes
      rw [rowDeficit_eq mask sym u, ← degreeBits_eq mask u] at yes
      split at yes
      next test =>
        have endp := endpoint.sound base e
        let blocked := pruner.collect mask u program
        have covers (v : Fin n) (edge : Q.Adj u v) (missing : ¬ (graph n mask).Adj u v) :
            v ∈ offered mask u blocked := by
          have known' : (rowMask mask u).testBit v.val = false := by
            cases h : (rowMask mask u).testBit v.val
            · rfl
            · exact (missing (edgeBit_of_row mask edge.ne h)).elim
          have allowed : blocked.testBit v.val = false := by
            cases h : blocked.testBit v.val
            · rfl
            · exact (nocycle ((pruner.sound base h).mono (addEdge_le sub edge))).elim
          simp [offered, edge.ne, known', allowed]
        have nodup : (offered mask u blocked).Nodup := (List.nodup_finRange n).filter _
        obtain ⟨group, mem, edges⟩ := realized_group sub degrees endp _ nodup covers
        let guide : Guidance n := ⟨fun _ => none, pruner.pair⟩
        obtain ⟨before, after, checked⟩ := runGuidedChildren_success
          (childStep guide u mask) (visit) yes mem
          (fun _ _ _ ok => childStep_realizes guide u mask group nocycle sub edges ok)
        have base' := base.imp (fun _ _ h => addAll_contains u group mask h)
        exact nocycle (visit_sound checked base' (addAll_symmetric group u sym) (addAll_le group sub edges))
      next => cases yes

def runProgramStep (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : ℕ → ℕ → Option (List (Fin n)))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    (mask : ℕ) (trace : ProgramTrace α) : Option (ProgramTrace α) :=
  runCertifiedProgramStep n pruner read (checkedEndpoint endpoint) visit mask trace

theorem runProgramStep_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α))
    (endpoint : ℕ → ℕ → Option (List (Fin n)))
    (visit : ℕ → ProgramTrace α → Option (ProgramTrace α))
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : runProgramStep n pruner read endpoint visit mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u)
    (visit_sound : ∀ {m : ℕ} {before after : ProgramTrace α}, visit m before = some after →
      (List.finRange n).IsChain (graph n m).Adj → SymmetricMask n m → graph n m ≤ Q →
      HasForbidden Q) : HasForbidden Q := by
  exact runCertifiedProgramStep_sound pruner read (checkedEndpoint endpoint) visit yes Q base sym sub degrees visit_sound

def refuteProgramWith (n : ℕ) (pruner : ProgramPruner n) (read : α → Option (ℕ × ℕ × α))
    (endpoint : ℕ → ℕ → Option (List (Fin n))) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, _, _ => none
  | fuel + 1, mask, trace =>
    runProgramStep n pruner read endpoint (refuteProgramWith n pruner read endpoint fuel) mask trace

theorem refuteProgramWith_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (endpoint : ℕ → ℕ → Option (List (Fin n))) (fuel : ℕ)
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : refuteProgramWith n pruner read endpoint fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) : HasForbidden Q := by
  induction fuel generalizing mask trace rest with
  | zero => simp [refuteProgramWith] at yes
  | succ fuel ih =>
    exact runProgramStep_sound pruner read endpoint _ yes Q base sym sub degrees
      (fun ok b s sub => ih ok b s sub)

def refuteProgramTrace (n : ℕ) (pruner : ProgramPruner n) (read : α → Option (ℕ × ℕ × α)) :=
  refuteProgramWith n pruner read (defaultEndpoint n)

theorem refuteProgramTrace_sound (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (fuel : ℕ)
    {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : refuteProgramTrace n pruner read fuel mask trace = some rest)
    (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj]
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (sym : SymmetricMask n mask) (sub : graph n mask ≤ Q)
    (degrees : ∀ u, HasEndpoint Q u → target u ≤ Q.degree u) : HasForbidden Q :=
  refuteProgramWith_sound pruner read (defaultEndpoint n) fuel yes Q base sym sub degrees

def checkProgramTrace (n : ℕ) (pruner : ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (empty : α → Bool) (trace : ProgramTrace α) : Bool :=
  match refuteProgramTrace n pruner read (n*n+1) (initialMask n) trace with
  | some ⟨nodes, []⟩ => empty nodes
  | _ => false

theorem finiteClaim_of_programTraces (cap : ℕ) (pruner : (n : ℕ) → ProgramPruner n)
    (read : α → Option (ℕ × ℕ × α)) (empty : α → Bool) (traces : ℕ → ProgramTrace α)
    (base : ∀ n, (List.finRange n).IsChain (graph n (initialMask n)).Adj)
    (checks : ∀ n, 0 < n → n ≤ cap → checkProgramTrace n (pruner n) read empty (traces n) = true) :
    FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  have checked := checks n pos bound
  unfold checkProgramTrace at checked
  split at checked
  next eq =>
    exact refuteProgramTrace_sound (pruner n) read (n*n+1) eq Q (base n)
      (initialMask_symmetric n) (initialMask_le chain) degrees
  next => cases checked

end Checker

end Erdos64SmallEnumeration

/- Verification of simple paths described by intervals of an ordered path
and a list of directed chords between them. -/

namespace Erdos64SmallEnumeration.ChordPaths

open SimpleGraph

variable {n : ℕ}

def intervalSize (a b : Fin n) : ℕ :=
  max a.val b.val - min a.val b.val + 1

def intervalBits (a b : Fin n) : ℕ :=
  (2 ^ intervalSize a b - 1) <<< min a.val b.val

theorem intervalBits_testBit (a b x : Fin n) :
    (intervalBits a b).testBit x.val = true ↔
      min a.val b.val ≤ x.val ∧ x.val ≤ max a.val b.val := by
  simp only [intervalBits, intervalSize, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  have h : min a.val b.val ≤ max a.val b.val :=
    (min_le_left _ _).trans (le_max_left _ _)
  omega

private def ascending (a b : Fin n) (h : a.val ≤ b.val) : List (Fin n) :=
  List.ofFn (fun i : Fin (b.val - a.val + 1) =>
    ⟨a.val + i.val, by have h' := b.isLt; have hi := i.isLt; omega⟩)

private theorem ascending_head (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).head? = some a := by
  rw [List.head?_eq_getElem?]
  simp [ascending]

private theorem ascending_last (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).getLast? = some b := by
  rw [List.getLast?_eq_getElem?]
  simp only [ascending, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn]
  split
  · congr 1
    apply Fin.ext
    simp [Nat.add_sub_of_le h]
  · omega

private theorem ascending_nodup (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j eq
  apply Fin.ext
  have same := congrArg Fin.val eq
  simp only at same
  omega

private theorem ascending_between {a b x : Fin n} {h : a.val ≤ b.val}
    (mem : x ∈ ascending a b h) : a.val ≤ x.val ∧ x.val ≤ b.val := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp mem
  have bound := i.isLt
  rw [← hi]
  simp only
  omega

private theorem base_edge {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) (h : a.val + 1 = b.val) :
    Q.Adj a b := by
  have hb := b.isLt
  have edge := (List.isChain_iff_getElem.mp base) a.val (by simpa using (show a.val + 1 < n by omega))
  have first : (List.finRange n)[a.val]'(by simp) = a := by
    apply Fin.ext
    simp
  have second : (List.finRange n)[a.val + 1]'(by simp; omega) = b := by
    apply Fin.ext
    simpa using h
  rwa [first, second] at edge

private theorem ascending_chain {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).IsChain Q.Adj := by
  unfold ascending
  apply List.isChain_ofFn.mpr
  intro i hi
  apply base_edge base
  simp only
  omega

private def straight (a b : Fin n) : List (Fin n) :=
  if h : a.val ≤ b.val then ascending a b h
  else (ascending b a (by omega)).reverse

private theorem straight_head (a b : Fin n) : (straight a b).head? = some a := by
  unfold straight
  split
  · exact ascending_head _ _ _
  · rw [List.head?_reverse, ascending_last]

private theorem straight_last (a b : Fin n) : (straight a b).getLast? = some b := by
  unfold straight
  split
  · exact ascending_last _ _ _
  · rw [List.getLast?_reverse, ascending_head]

private theorem straight_nodup (a b : Fin n) : (straight a b).Nodup := by
  unfold straight
  split
  · exact ascending_nodup _ _ _
  · exact List.nodup_reverse.mpr (ascending_nodup _ _ _)

private theorem straight_length (a b : Fin n) : (straight a b).length = intervalSize a b := by
  unfold straight intervalSize
  split
  · next h => simp [ascending, max_eq_right h, min_eq_left h]
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simp [ascending, max_eq_left h', min_eq_right h']

private theorem straight_mem_bit {a b v : Fin n} (mem : v ∈ straight a b) :
    (intervalBits a b).testBit v.val = true := by
  apply (intervalBits_testBit _ _ _).mpr
  unfold straight at mem
  split at mem
  · next h => simpa [min_eq_left h, max_eq_right h] using ascending_between mem
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simpa [min_eq_right h', max_eq_left h'] using ascending_between (List.mem_reverse.mp mem)

private theorem straight_chain {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) :
    (straight a b).IsChain Q.Adj := by
  unfold straight
  split
  · exact ascending_chain base _ _ _
  · exact List.isChain_reverse.mpr ((ascending_chain base _ _ _).imp (fun _ _ h => h.symm))

def validSize (l : ℕ) : Bool := l == 4 || l == 8 || l == 16

def checkFrom (mask : ℕ) (finish : Fin n) :
    Fin n → ℕ → ℕ → List (Fin n × Fin n) → Bool
  | start, used, accumulated, [] =>
    (used &&& intervalBits start finish) == 0 &&
      validSize (accumulated + intervalSize start finish)
  | start, used, accumulated, (a, b) :: tail =>
    let bits := intervalBits start a
    (used &&& bits) == 0 && edgeBit mask a b &&
      checkFrom mask finish b (used ||| bits) (accumulated + intervalSize start a) tail

/-- Check a simple path encoded by its directed chords. Walking within an
interval uses the edges of the ordered path. -/
def check (mask : ℕ) (start finish : Fin n) (chords : List (Fin n × Fin n)) : Bool :=
  (start != finish) && checkFrom mask finish start 0 0 chords

private structure Realized (Q : SimpleGraph (Fin n)) (start finish : Fin n)
    (used accumulated : ℕ) where
  path : List (Fin n)
  head : path.head? = some start
  last : path.getLast? = some finish
  nodup : path.Nodup
  chain : path.IsChain Q.Adj
  size : validSize (accumulated + path.length) = true
  fresh : ∀ v ∈ path, used.testBit v.val = false

private theorem clear_bit {used bits : ℕ} (none : (used &&& bits) = 0) {v : Fin n}
    (mem : bits.testBit v.val = true) : used.testBit v.val = false := by
  have h := congrArg (fun m : ℕ => m.testBit v.val) none
  simpa [mem] using h

private theorem checkFrom_sound (mask : ℕ) (finish : Fin n)
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (chords : List (Fin n × Fin n)) (start : Fin n) (used accumulated : ℕ)
    (yes : checkFrom mask finish start used accumulated chords = true) :
    Nonempty (Realized (graph n mask) start finish used accumulated) := by
  induction chords generalizing start used accumulated with
  | nil =>
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at yes
    refine ⟨⟨straight start finish, straight_head _ _, straight_last _ _, straight_nodup _ _,
      straight_chain base _ _, ?_, fun v hv => clear_bit yes.1 (straight_mem_bit hv)⟩⟩
    simpa only [straight_length] using yes.2
  | cons chord tail ih =>
    obtain ⟨a, b⟩ := chord
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at yes
    obtain ⟨⟨clear, edge⟩, yes⟩ := yes
    obtain ⟨rest⟩ := ih b _ _ yes
    have prior (v : Fin n) (mem : v ∈ rest.path) :
        used.testBit v.val = false ∧ (intervalBits start a).testBit v.val = false := by
      simpa only [Nat.testBit_or, Bool.or_eq_false_iff] using rest.fresh v mem
    refine ⟨⟨straight start a ++ rest.path, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [List.head?_append, straight_head]
    · simp [List.getLast?_append, rest.last]
    · refine List.nodup_append.mpr ⟨straight_nodup _ _, rest.nodup, ?_⟩
      intro v hleft w hright same
      subst w
      have h := straight_mem_bit hleft
      rw [(prior v hright).2] at h
      cases h
    · apply List.IsChain.append (straight_chain base _ _) rest.chain
      intro x hx y hy
      simp only [straight_last, rest.head, Option.mem_some_iff] at hx hy
      subst x
      subst y
      exact edge
    · simpa only [List.length_append, straight_length, Nat.add_assoc] using rest.size
    · intro v hmem
      rcases List.mem_append.mp hmem with h | h
      · exact clear_bit clear (straight_mem_bit h)
      · exact (prior v h).1

theorem graph_le_addEdge (mask : ℕ) (start finish : Fin n) :
    graph n mask ≤ graph n (addEdge mask start finish) := by
  intro u v h
  change edgeBit mask u v = true at h
  change edgeBit (addEdge mask start finish) u v = true
  simp only [edgeBit, addEdge, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  tauto

theorem addEdge_adj (mask : ℕ) {start finish : Fin n} (different : start ≠ finish) :
    (graph n (addEdge mask start finish)).Adj start finish := by
  change edgeBit (addEdge mask start finish) start finish = true
  simp [edgeBit, addEdge, different, Nat.testBit_shiftLeft]

theorem initialMask_base (n : ℕ) : (List.finRange n).IsChain (graph n (initialMask n)).Adj := by
  let push (mask : ℕ) (i : Fin n) : ℕ :=
    if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask
  have push_mono (mask : ℕ) (i : Fin n) : graph n mask ≤ graph n (push mask i) := by
    unfold push
    split
    · exact graph_le_addEdge _ _ _
    · exact le_rfl
  have fold_mono (labels : List (Fin n)) (mask : ℕ) :
      graph n mask ≤ graph n (labels.foldl push mask) := by
    induction labels generalizing mask with
    | nil => exact le_rfl
    | cons a tail ih => exact (push_mono mask a).trans (ih _)
  have edge_in_fold (labels : List (Fin n)) (mask : ℕ)
      (i : Fin n) (next : i.val + 1 < n) (mem : i ∈ labels) :
      (graph n (labels.foldl push mask)).Adj i ⟨i.val + 1, next⟩ := by
    induction labels generalizing mask with
    | nil => simp at mem
    | cons a tail ih =>
      rcases List.mem_cons.mp mem with rfl | hm
      · apply fold_mono tail (push mask i)
        have hne : i ≠ (⟨i.val + 1, next⟩ : Fin n) := by
          intro h
          have bad := congrArg Fin.val h
          simp only at bad
          omega
        simpa only [push, dif_pos next] using addEdge_adj mask hne
      · exact ih (push mask a) hm
  apply List.isChain_iff_getElem.mpr
  intro i next
  have hi : i + 1 < n := by simpa using next
  have forward := edge_in_fold (List.finRange n) 0 ⟨i, Nat.lt_of_succ_lt hi⟩ hi (by simp)
  have first : (List.finRange n)[i] = (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) := by
    apply Fin.ext
    simp
  have second : (List.finRange n)[i+1] = (⟨i+1, hi⟩ : Fin n) := by
    apply Fin.ext
    simp
  simpa only [first, second, initialMask, push] using forward


private theorem closed_cycle_bits (mask : ℕ) {path : List (Fin n)} {start finish : Fin n}
    (head : path.head? = some start) (last : path.getLast? = some finish)
    (nodup : path.Nodup) (chain : path.IsChain (graph n mask).Adj)
    (len : validSize path.length = true) (closing : (graph n mask).Adj finish start) :
    cycleBits mask path = true := by
  simp only [validSize, Bool.or_eq_true, beq_iff_eq] at len
  have length : path.length = 4 ∨ path.length = 8 ∨ path.length = 16 := by
    tauto
  have pos : 0 < path.length := by rcases length with h | h | h <;> omega
  unfold cycleBits
  rw [dif_pos pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left]
  refine ⟨⟨length, nodup⟩, fun i => ?_⟩
  change (graph n mask).Adj (path.get i)
    (path.get ⟨(i.val + 1) % path.length, Nat.mod_lt _ pos⟩)
  by_cases next : i.val + 1 < path.length
  · simpa only [List.get_eq_getElem, Nat.mod_eq_of_lt next] using
      (List.isChain_iff_getElem.mp chain i.val next)
  · have wrap : (i.val + 1) % path.length = 0 := by
      have h : i.val + 1 = path.length := by have hi := i.isLt; omega
      simp [h]
    have head' : path[0] = start := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at head
      exact Option.some.inj head
    have last' : path[i.val] = finish := by
      have h : i.val = path.length - 1 := by have hi := i.isLt; omega
      rw [List.getLast?_eq_getElem?, ← h, List.getElem?_eq_getElem i.isLt] at last
      exact Option.some.inj last
    simpa only [List.get_eq_getElem, wrap, head', last'] using closing

theorem check_sound (mask : ℕ) {start finish : Fin n} {chords : List (Fin n × Fin n)}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (yes : check mask start finish chords = true) :
    HasForbidden (graph n (addEdge mask start finish)) := by
  simp only [check, Bool.and_eq_true, bne_iff_ne] at yes
  obtain ⟨path⟩ := checkFrom_sound mask finish base chords start 0 0 yes.2
  have chain := path.chain.imp (fun _ _ h => graph_le_addEdge mask start finish h)
  have len : validSize path.path.length = true := by simpa using path.size
  exact cycleBits_sound <| closed_cycle_bits (addEdge mask start finish)
    path.head path.last path.nodup chain len (addEdge_adj mask yes.1).symm

end Erdos64SmallEnumeration.ChordPaths

/- Recover the endpoints of all dyadic closures represented by short chord programs. -/
namespace Erdos64SmallEnumeration.ChordScorer

open SimpleGraph ChordPaths
variable {n : ℕ}

private def singleHit (root : Fin n) (used bits index : ℕ) : ℕ :=
  if index < n && root.val != index && (used &&& bits) == 0 then 1 <<< index else 0

private def atTarget (root last : Fin n) (used acc top : ℕ) : ℕ :=
  if top < acc then 0 else
    let d := top - acc
    let ones := (1 <<< (d+1)) - 1
    let high := singleHit root used (ones <<< last.val) (last.val+d)
    if last.val < d || d == 0 then high else
      let low := last.val - d
      high ||| singleHit root used (ones <<< low) low

private def scoreFrom (mask : ℕ) (root : Fin n) :
    Fin n → ℕ → ℕ → List (Fin n × Fin n) → ℕ
  | last, used, acc, [] =>
    atTarget root last used acc 3 ||| atTarget root last used acc 7 |||
      atTarget root last used acc 15
  | last, used, acc, (a,b) :: rest =>
    let bits := intervalBits last a
    if (used &&& bits) == 0 && edgeBit mask a b then
      scoreFrom mask root b (used ||| bits) (acc + intervalSize last a) rest else 0

private theorem single_sound {root w : Fin n} {used bits index : ℕ}
    (yes : (singleHit root used bits index).testBit w.val = true) :
    w.val = index ∧ root ≠ w ∧ (used &&& bits) == 0 := by
  unfold singleHit at yes
  split at yes
  next good =>
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at yes
    have e : w.val = index := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at good ⊢
    exact ⟨e, fun h => good.1.2 ((congrArg Fin.val h).trans e), good.2⟩
  next => simp at yes

private theorem target_sound {root last w : Fin n} {used acc top : ℕ}
    (size : validSize (top+1) = true)
    (yes : (atTarget root last used acc top).testBit w.val = true) :
    root ≠ w ∧ (used &&& intervalBits last w) == 0 ∧ validSize (acc + intervalSize last w) := by
  unfold atTarget at yes
  split at yes
  next => simp at yes
  next enough =>
    dsimp only at yes
    have finish (h : w.val = last.val+(top-acc) ∨
          (top-acc ≤ last.val ∧ w.val = last.val-(top-acc)))
        (ne : root ≠ w)
        (bits : (used &&& (((1 <<< ((top-acc)+1))-1) <<< min last.val w.val)) == 0) :
        root ≠ w ∧ (used &&& intervalBits last w) == 0 ∧ validSize (acc + intervalSize last w) := by
      have len : intervalSize last w = (top-acc)+1 := by
        unfold intervalSize
        rcases h with hi | ⟨_,lo⟩ <;> omega
      refine ⟨ne, ?_, ?_⟩
      · simpa only [intervalBits,len,Nat.one_shiftLeft] using bits
      · rwa [len, show acc + (top - acc + 1) = top + 1 by omega]
    have high (h : (singleHit root used (((1 <<< (top-acc+1))-1) <<< last.val)
          (last.val+(top-acc))).testBit w.val = true) := by
      obtain ⟨eq,ne,bits⟩ := single_sound h
      exact finish (Or.inl eq) ne (by rwa [min_eq_left (by omega)])
    split at yes
    · exact high yes
    next both =>
      rw [Nat.testBit_or, Bool.or_eq_true] at yes
      rcases yes with hi | lo
      · exact high hi
      · obtain ⟨eq,ne,bits⟩ := single_sound lo
        simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,not_or] at both
        exact finish (Or.inr ⟨by omega,eq⟩) ne (by rwa [min_eq_right (by omega),eq])

private theorem score_sound (mask : ℕ) (root w : Fin n) (codes : List (Fin n × Fin n))
    (last : Fin n) (used acc : ℕ)
    (yes : (scoreFrom mask root last used acc codes).testBit w.val = true) :
    root ≠ w ∧ checkFrom mask w last used acc codes = true := by
  induction codes generalizing last used acc with
  | nil =>
    simp only [scoreFrom, Nat.testBit_or, Bool.or_eq_true] at yes
    obtain ⟨ne,h,sz⟩ := yes.elim
      (fun t => t.elim (fun h => target_sound (top := 3) (by decide) h)
        (fun h => target_sound (top := 7) (by decide) h))
      (fun h => target_sound (top := 15) (by decide) h)
    exact ⟨ne, by simp [checkFrom, h, sz]⟩
  | cons ab rest ih =>
    obtain ⟨a,b⟩ := ab
    simp only [scoreFrom] at yes
    split at yes
    next good =>
      obtain ⟨ne,h⟩ := ih _ _ _ yes
      simp only [Bool.and_eq_true] at good
      exact ⟨ne, by simp [checkFrom, good.1, good.2, h]⟩
    next => simp at yes

private def highestMatrixBit (bits : ℕ) : ℕ :=
  [256,128,64,32,16,8,4,2,1].foldl (fun offset step =>
    if bits >>> (offset+step) == 0 then offset else offset+step) 0

def bitPairs (n : ℕ) : ℕ → ℕ → List (Fin n × Fin n)
  | 0, _ => []
  | fuel+1, bits =>
    if bits == 0 then [] else
      let i := highestMatrixBit bits
      let a := i / n
      let b := i % n
      let rest := bitPairs n fuel (bits ^^^ (1 <<< i))
      if ha : a < n then if hb : b < n then (⟨a,ha⟩, ⟨b,hb⟩) :: rest else rest else rest

def unpack (dictionary : Array (Fin n × Fin n)) (radix : ℕ) :
    ℕ → ℕ → List (Fin n × Fin n) → List (List (Fin n × Fin n))
  | 0, _, reversed => [reversed.reverse]
  | fuel+1, value, reversed =>
    if value == 0 then [reversed.reverse] else
      let digit := value % radix
      let next := value / radix
      if digit == 0 then reversed.reverse :: unpack dictionary radix fuel next [] else
        match dictionary[digit-1]? with
        | some e => unpack dictionary radix fuel next (e :: reversed)
        | none => []

def collectCodes (mask : ℕ) (root : Fin n) (hits : ℕ) (codes : List (List (Fin n × Fin n))) : ℕ :=
  codes.foldl (fun found code => found ||| scoreFrom mask root root 0 0 code) hits

def Safe (mask : ℕ) (root : Fin n) (hits : ℕ) : Prop :=
  ∀ w : Fin n, hits.testBit w.val = true → HasForbidden (graph n (addEdge mask root w))

theorem collectCodes_safe (mask : ℕ) (root : Fin n)
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (hits : ℕ) (safe : Safe mask root hits) (codes : List (List (Fin n × Fin n))) :
    Safe mask root (collectCodes mask root hits codes) := by
  induction codes generalizing hits with
  | nil => exact safe
  | cons c cs ih =>
    apply ih
    intro w h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with old | fresh
    · exact safe w old
    · obtain ⟨ne,yes⟩ := score_sound mask root w c root 0 0 fresh
      exact check_sound mask (chords := c) base (by simp [check,ne,yes])

private def explore (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n)) :
    ℕ → Fin n → ℕ → ℕ → ℕ
  | 0, last, used, acc =>
    if acc > 15 || used.testBit last.val then 0 else scoreFrom mask root last used acc []
  | fuel+1, last, used, acc =>
    if acc > 15 || used.testBit last.val then 0 else
      dictionary.foldl (fun hits edge =>
        let bits := intervalBits last edge.1
        if (used &&& bits) != 0 || !edgeBit mask edge.1 edge.2 then hits else
          hits ||| explore mask root dictionary fuel edge.2 (used ||| bits)
            (acc + intervalSize last edge.1)) (scoreFrom mask root last used acc [])

private theorem fold_property {α : Type} {P : ℕ → Prop} (f : ℕ → α → ℕ) (xs : List α)
    (preserve : ∀ a x, P a → P (f a x)) (init : ℕ) (h : P init) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h
  | cons x rest ih => exact ih _ (preserve _ x h)

private theorem explore_sound (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n))
    (fuel : ℕ) (last : Fin n) (used acc : ℕ) :
    ∀ w : Fin n, (explore mask root dictionary fuel last used acc).testBit w.val = true →
      ∃ c, root ≠ w ∧ checkFrom mask w last used acc c = true := by
  induction fuel generalizing last used acc with
  | zero =>
    intro w yes
    simp only [explore] at yes
    split at yes
    · simp at yes
    · exact ⟨[], score_sound mask root w [] last used acc yes⟩
  | succ fuel ih =>
    simp only [explore]
    split
    · intro w; simp
    · refine fold_property (P := fun hits => ∀ w : Fin n, hits.testBit w.val = true →
          ∃ c, root ≠ w ∧ checkFrom mask w last used acc c = true) _ dictionary ?_ _ ?_
      · intro hits ab good w yes
        split at yes
        · exact good w yes
        next viable =>
          rw [Nat.testBit_or, Bool.or_eq_true] at yes
          rcases yes with old | new
          · exact good w old
          · obtain ⟨c,ne,valid⟩ := ih _ _ _ w new
            simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, not_not,
              Bool.not_eq_false] at viable
            exact ⟨ab::c, ne, by simp [checkFrom,viable.1,viable.2,valid]⟩
      · intro w yes
        exact ⟨[], score_sound mask root w [] last used acc yes⟩

private def cheapHits (n cheap mask : ℕ) (u : Fin n) (chords : List (Fin n × Fin n)) : ℕ :=
  explore mask u chords cheap u 0 0

private theorem cheapHits_safe {cheap mask : ℕ} {u : Fin n} (chords : List (Fin n × Fin n))
    (base : (List.finRange n).IsChain (graph n mask).Adj) :
    Safe mask u (cheapHits n cheap mask u chords) := by
  intro w hw
  obtain ⟨c,ne,checkOK⟩ := explore_sound mask u chords cheap u 0 0 w hw
  exact check_sound mask (chords := c) base (by simp [check,ne,checkOK])

def collect (n cheap mask : ℕ) (u : Fin n) (program : ℕ) : ℕ :=
  let chords := bitPairs n (n*n) (mask ^^^ initialMask n)
  let extra := unpack chords.toArray (max 2 (chords.length+1)) (n*n+1) program []
  collectCodes mask u (cheapHits n cheap mask u chords) extra

theorem collect_sound {cheap mask program : ℕ} {u v : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (h : (collect n cheap mask u program).testBit v.val = true) :
    HasForbidden (graph n (addEdge mask u v)) := by
  unfold collect at h
  exact collectCodes_safe mask u base _ (cheapHits_safe _ base) _ v h

def pruner (n cheap : ℕ) : ProgramPruner n where
  collect := collect n cheap
  sound := collect_sound
  pair := witnessPruner closingPath


private def smallerEndFirst (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some a, some b => if a.val ≤ b.val then p else p.reverse
  | _, _ => p

private def rotate : ℕ → ℕ → List (Fin n) → List (Fin n)
  | 0, _, p => p
  | fuel+1, code, p =>
    if code == 0 then p else
      let radix := 2*n+1
      let instr := code % radix - 1
      let path := if instr < n then p else p.reverse
      let i := instr % n
      let rotated := smallerEndFirst ((path.take i).reverse ++ path.drop i)
      rotate fuel (code / radix) rotated

def endpointFromCode (n : ℕ) (_mask code : ℕ) : Option (List (Fin n)) :=
  let moves := code / 2
  let path := rotate (n*n+1) moves (List.finRange n)
  some (if code % 2 == 0 then path else path.reverse)

end Erdos64SmallEnumeration.ChordScorer

/-! Specialize the one-chord search to disjoint numeric intervals. -/
namespace Erdos64SmallEnumeration.ChordWindows

open SimpleGraph ChordScorer ChordPaths
variable {n : ℕ}

private def inWindow (lo hi k : ℕ) : ℕ :=
  if lo ≤ k && k < hi then 1 <<< k else 0

private theorem inWindow_sound {lo hi k i : ℕ}
    (ok : (inWindow lo hi k).testBit i = true) :
    lo ≤ i ∧ i < hi ∧ i = k := by
  unfold inWindow at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at ok
    omega
  next => simp at ok

private def atLength (lo hi last used length : ℕ) : ℕ :=
  if length < used then 0 else
    let d := length-used
    let right := inWindow lo hi (last+d)
    if last < d then right else right ||| inWindow lo hi (last-d)

private theorem atLength_sound {lo hi used length : ℕ} {last w : Fin n}
    (ok : (atLength lo hi last.val used length).testBit w.val = true) :
    lo ≤ w.val ∧ w.val < hi ∧ used + intervalSize last w = length+1 := by
  unfold atLength at ok
  split at ok
  · simp at ok
  · next fits =>
    dsimp only at ok
    have right (h : (inWindow lo hi (last.val+(length-used))).testBit w.val = true) :
        lo ≤ w.val ∧ w.val < hi ∧ used + intervalSize last w = length+1 := by
      obtain ⟨l,r,e⟩ := inWindow_sound h
      refine ⟨l,r,?_⟩
      unfold intervalSize
      omega
    split at ok
    · exact right ok
    · next lower =>
      rw [Nat.testBit_or, Bool.or_eq_true] at ok
      rcases ok with h | h
      · exact right h
      · obtain ⟨l,r,e⟩ := inWindow_sound h
        refine ⟨l,r,?_⟩
        unfold intervalSize
        omega

private def window (lo hi last used : ℕ) : ℕ :=
  atLength lo hi last used 3 ||| atLength lo hi last used 7 ||| atLength lo hi last used 15

private theorem window_sound {lo hi used : ℕ} {last w : Fin n}
    (ok : (window lo hi last.val used).testBit w.val = true) :
    lo ≤ w.val ∧ w.val < hi ∧ validSize (used + intervalSize last w) = true := by
  simp only [window, Nat.testBit_or, Bool.or_eq_true] at ok
  rcases ok with (h | h) | h <;>
    obtain ⟨l,r,size⟩ := atLength_sound h <;> exact ⟨l,r,by rw [size]; decide⟩

private theorem bit_in_interval (a b : Fin n) (i : ℕ) :
    (intervalBits a b).testBit i = true ↔ min a.val b.val ≤ i ∧ i ≤ max a.val b.val := by
  simp only [intervalBits, intervalSize, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  have h : min a.val b.val ≤ max a.val b.val := (min_le_left _ _).trans (le_max_left _ _)
  omega

private theorem separate {a b c d : Fin n}
    (left : max a.val b.val < min c.val d.val) : intervalBits a b &&& intervalBits c d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  by_contra h
  simp only [not_or, Bool.not_eq_false] at h
  have ab := (bit_in_interval a b i).mp h.1
  have cd := (bit_in_interval c d i).mp h.2
  omega

private def single (mask : ℕ) (root a b : Fin n) : ℕ :=
  if !edgeBit mask a b then 0 else
    let low := min root.val a.val
    let high := max root.val a.val
    let used := high-low+1
    if b.val < low then window 0 low b.val used else
      if high < b.val then window (high+1) n b.val used else 0

private theorem single_safe (mask : ℕ) (u a b : Fin n)
    (base : (List.finRange n).IsChain (graph n mask).Adj) : Safe mask u (single mask u a b) := by
  intro v ok
  have finish (edge : edgeBit mask a b = true) (diff : u ≠ v)
      (disjoint : intervalBits u a &&& intervalBits b v = 0)
      (length : validSize (intervalSize u a + intervalSize b v) = true) :
      HasForbidden (graph n (addEdge mask u v)) :=
    check_sound mask (chords := [(a,b)]) base (by simp [check, checkFrom, diff, edge, disjoint, length])
  unfold single at ok
  split at ok
  · simp at ok
  · next edge =>
    have existsEdge : edgeBit mask a b = true := by simpa using edge
    dsimp only at ok
    split at ok
    · next left =>
      obtain ⟨_,right,len⟩ := window_sound ok
      apply finish existsEdge _ _ len
      · intro e; subst v; omega
      · rw [Nat.and_comm]
        apply separate
        omega
    · split at ok
      · next right =>
        obtain ⟨left,_,len⟩ := window_sound ok
        apply finish existsEdge _ _ len
        · intro e; subst v; omega
        · apply separate
          omega
      · simp at ok

private def scan (mask : ℕ) (u : Fin n) (hits : ℕ) (chords : List (Fin n × Fin n)) : ℕ :=
  chords.foldl (fun found (a,b) => found ||| single mask u a b) hits

private theorem scan_safe {mask hits : ℕ} {u : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (good : Safe mask u hits) (chords : List (Fin n × Fin n)) :
    Safe mask u (scan mask u hits chords) := by
  induction chords generalizing hits with
  | nil => exact good
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    apply ih
    intro w ok
    rw [Nat.testBit_or, Bool.or_eq_true] at ok
    exact ok.elim (good w) (single_safe mask u a b base w)

def collectFrom (n : ℕ) (chords : List (Fin n × Fin n)) (mask : ℕ) (u : Fin n)
    (program : ℕ) : ℕ :=
  let extra := unpack chords.toArray (max 2 (chords.length+1)) (n*n+1) program []
  collectCodes mask u (scan mask u (collectCodes mask u 0 [[]]) chords) extra

theorem collectFrom_sound {mask program : ℕ} {u v : Fin n} {chords : List (Fin n × Fin n)}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (h : (collectFrom n chords mask u program).testBit v.val = true) :
    HasForbidden (graph n (addEdge mask u v)) :=
  collectCodes_safe mask u base _ (scan_safe base (collectCodes_safe mask u base _
    (fun _ h => by simp at h) _) _) _ v h

def chordsAt (n mask : ℕ) : List (Fin n × Fin n) :=
  bitPairs n (n*n) (mask ^^^ initialMask n)

def pruner (n : ℕ) : ProgramPruner n where
  collect mask := collectFrom n (chordsAt n mask) mask
  sound := collectFrom_sound
  pair := witnessPruner closingPath

def prunerWithChords (n : ℕ) (chords : List (Fin n × Fin n)) : ProgramPruner n where
  collect := collectFrom n chords
  sound := collectFrom_sound
  pair := witnessPruner closingPath

end Erdos64SmallEnumeration.ChordWindows

/- Independent kernel checks for subtrees of a longest-path refutation. -/

namespace Erdos64SmallEnumeration.ProgramCuts

open SimpleGraph

variable {n : ℕ} {α : Type}

structure Config (n : ℕ) (α : Type) where
  pruner : ProgramPruner n
  read : α → Option (ℕ × ℕ × α)
  endpoint : EndpointOracle n
  empty : α → Bool

/-- A seed mask cannot occur in a graph with the required endpoint degrees
and none of the three forbidden cycles. -/
def Block (n seed : ℕ) : Prop :=
  ∀ (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj],
    (List.finRange n).IsChain (graph n seed).Adj →
    SymmetricMask n seed →
    graph n seed ≤ Q →
    (∀ u, HasEndpoint Q u → target u ≤ Q.degree u) → HasForbidden Q

/-- Certified cut masks consume no tokens. Their proofs can be checked in
separate declarations, outside the reduction of the surrounding stream. -/
def replay (config : Config n α) (cut : ℕ → Bool) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, mask, trace => if cut mask then some trace else none
  | fuel + 1, mask, trace =>
    if cut mask then some trace else
      runCertifiedProgramStep n config.pruner config.read config.endpoint
        (replay config cut fuel) mask trace

theorem replay_sound (config : Config n α) (cut : ℕ → Bool)
    (cutSound : ∀ mask, cut mask = true → Block n mask)
    (fuel : ℕ) {seed : ℕ} {trace rest : ProgramTrace α}
    (yes : replay config cut fuel seed trace = some rest) : Block n seed := by
  intro Q _ base sym sub degrees
  induction fuel generalizing seed trace rest with
  | zero =>
    cases h : cut seed with
    | false => simp [replay, h] at yes
    | true => exact cutSound seed h Q base sym sub degrees
  | succ fuel ih =>
    cases h : cut seed with
    | true => exact cutSound seed h Q base sym sub degrees
    | false =>
      simp only [replay, h, Bool.false_eq_true, if_false] at yes
      exact runCertifiedProgramStep_sound config.pruner config.read config.endpoint _ yes
        Q base sym sub degrees (fun checked b s g => ih checked b s g)

def checkMasked (config : Config n α) (fuel seed : ℕ) (cut : ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  match replay config cut fuel seed trace with
  | some ⟨nodes, []⟩ => config.empty nodes
  | _ => false

theorem checkedBlock (config : Config n α) (fuel seed : ℕ) (cut : ℕ → Bool)
    (trace : ProgramTrace α) (cuts : ∀ mask, cut mask = true → Block n mask)
    (yes : checkMasked config fuel seed cut trace = true) : Block n seed := by
  unfold checkMasked at yes
  split at yes
  next eq => exact replay_sound config cut cuts fuel eq
  next => cases yes


theorem checkedBlock_of_list (config : Config n α) (fuel seed : ℕ) (cuts : List ℕ)
    (trace : ProgramTrace α) (blocks : ∀ mask ∈ cuts, Block n mask)
    (yes : checkMasked config fuel seed cuts.contains trace = true) : Block n seed :=
  checkedBlock config fuel seed cuts.contains trace
    (fun mask h => blocks mask (by simpa using h)) yes

theorem finiteClaim_of_blocks (cap : ℕ)
    (base : ∀ n, (List.finRange n).IsChain (graph n (initialMask n)).Adj)
    (blocks : ∀ n, 0 < n → n ≤ cap → Block n (initialMask n)) : FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  exact blocks n pos bound Q (base n) (initialMask_symmetric n)
    (initialMask_le chain) degrees

end Erdos64SmallEnumeration.ProgramCuts

/- Certified Pósa endpoint programs with one pivot-edge test per rotation. -/

namespace Erdos64SmallEnumeration.Rotations

variable {n : ℕ}

/-- One bit per previously visited vertex. -/
def fresh (seen : ℕ) : List (Fin n) → Bool
  | [] => true
  | a :: tail => !seen.testBit a.val && fresh (seen ||| (1 <<< a.val)) tail

private theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega


def orient (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some a, some b => if a.val ≤ b.val then p else p.reverse
  | _, _ => p

def turn (mask i : ℕ) (p : List (Fin n)) : Option (List (Fin n)) :=
  match p.take i, p.drop i with
  | a :: pre, b :: post =>
    if edgeBit mask a b then some (orient ((a :: pre).reverse ++ b :: post)) else none
  | _, _ => none

def run (mask : ℕ) : ℕ → ℕ → List (Fin n) → Option (List (Fin n))
  | 0, _, p => some p
  | fuel+1, code, p =>
    if code == 0 then some p else do
      let radix := 2*n + 1
      let digit := code % radix - 1
      let q ← turn mask (digit % n) (if digit < n then p else p.reverse)
      run mask fuel (code / radix) q

/-- Same base-(2n+1) instructions and final orientation bit as the producer. -/
def endpoint (n mask code : ℕ) : Option (Fin n) := do
  let p ← run mask (n*n+1) (code / 2) (List.finRange n)
  if code % 2 == 0 then p.head? else p.getLast?

private def Spanning (mask : ℕ) (p : List (Fin n)) :=
  p.Perm (List.finRange n) ∧ p.IsChain (graph n mask).Adj

private theorem reverse_chain {mask : ℕ} {p : List (Fin n)}
    (h : p.IsChain (graph n mask).Adj) : p.reverse.IsChain (graph n mask).Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private theorem reverse_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask p.reverse :=
  ⟨(List.reverse_perm _).trans h.1, reverse_chain h.2⟩

private theorem orient_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask (orient p) := by
  unfold orient
  split
  · split <;> first | exact h | exact reverse_spanning h
  · exact h

private theorem turn_spanning {mask i : ℕ} {p q : List (Fin n)} (h : Spanning mask p)
    (done : turn mask i p = some q) : Spanning mask q := by
  have cut := List.take_append_drop i p
  cases hp : p.take i with
  | nil => simp [turn, hp] at done
  | cons a xs =>
    cases hs : p.drop i with
    | nil => simp [turn, hp, hs] at done
    | cons b ys =>
      rw [hp, hs] at cut
      simp only [turn, hp, hs] at done
      split at done
      next edge =>
        cases done
        apply orient_spanning
        have chain := h.2
        rw [← cut] at chain
        refine ⟨?_, (reverse_chain chain.left_of_append).append chain.right_of_append ?_⟩
        · exact ((List.reverse_perm (a :: xs)).append_right (b :: ys)).trans (cut ▸ h.1)
        · simp only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff]
          rintro _ rfl _ rfl
          exact edge
      next => cases done

private theorem run_spanning {mask : ℕ} (fuel code : ℕ) {p q : List (Fin n)}
    (h : Spanning mask p) (done : run mask fuel code p = some q) : Spanning mask q := by
  induction fuel generalizing code p q with
  | zero => cases done; exact h
  | succ fuel ih =>
    simp only [run] at done
    split at done
    next => cases done; exact h
    next =>
      let digit := code % (2*n+1) - 1
      let path := if digit < n then p else p.reverse
      cases step : turn mask (digit % n) path with
      | none => simp [digit, path] at step; simp [step] at done
      | some v =>
        have before : Spanning mask path := by
          dsimp only [path]; split <;> first | exact h | exact reverse_spanning h
        have after := turn_spanning before step
        dsimp only [digit, path] at step
        simp only [step] at done
        exact ih _ after done

private theorem head_endpoint {p : List (Fin n)} {u : Fin n} {mask : ℕ}
    (h : Spanning mask p) (head : p.head? = some u) : HasEndpoint (graph n mask) u := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp head
  exact ⟨tail, h.1.nodup_iff.mpr (List.nodup_finRange n),
    h.1.length_eq.trans List.length_finRange, h.2⟩

theorem endpoint_sound {mask code : ℕ} {u : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (done : endpoint n mask code = some u) : HasEndpoint (graph n mask) u := by
  have baseGood : Spanning mask (List.finRange n) := ⟨.refl _, base⟩
  unfold endpoint at done
  cases route : run mask (n*n+1) (code / 2) (List.finRange n) with
  | none => simp [route] at done
  | some p =>
    simp only [route] at done
    have good := run_spanning _ _ baseGood route
    split at done
    · exact head_endpoint good done
    · exact head_endpoint (reverse_spanning good) (List.head?_reverse.trans done)

/-- Direct validation for use as the endpoint field of a program checker. -/
def oracle (n : ℕ) : EndpointOracle n where
  get := endpoint n
  sound := endpoint_sound

end Erdos64SmallEnumeration.Rotations

/- Transport a checked longest-path refutation across a relabeling of its seed graph. -/

namespace Erdos64SmallEnumeration.ProgramCuts

open SimpleGraph

/-- A Hamiltonian path remains Hamiltonian under a graph isomorphism. -/
theorem endpoint_of_iso {n : ℕ} {A Q : SimpleGraph (Fin n)} (e : A ≃g Q)
    {v : Fin n} (h : HasEndpoint A v) : HasEndpoint Q (e v) := by
  obtain ⟨tail, distinct, len, chain⟩ := h
  refine ⟨tail.map e, distinct.map e.injective, by simpa using len, ?_⟩
  exact (List.isChain_cons_map e).2 (chain.imp (fun _ _ edge => e.map_rel_iff.mpr edge))

/-- All ambient completions of the new mask pull back to completions of the old mask.
Only preservation of the distinguished endpoint's degree target is required. -/
theorem rebase_of_target {n prior current : ℕ} (p : Fin n ≃ Fin n)
    (targets : ∀ v, target v ≤ target (p v))
    (edges : ∀ a b, (graph n prior).Adj a b → (graph n current).Adj (p a) (p b))
    (base : (List.finRange n).IsChain (graph n prior).Adj) (sym : SymmetricMask n prior)
    (checked : Block n prior) : Block n current := by
  classical
  intro Q _ _ _ sub degrees
  let e := SimpleGraph.Iso.comap p Q
  have contained : graph n prior ≤ Q.comap p := fun {a b} h => sub (edges a b h)
  have lower (v : Fin n) (h : HasEndpoint (Q.comap p) v) :
      target v ≤ (Q.comap p).degree v := by
    have d := (targets v).trans (degrees (p v) (endpoint_of_iso e h))
    exact d.trans_eq (e.degree_eq v)
  have bad := checked (Q.comap p) base sym contained lower
  have copy : Q.comap p ⊑ Q := e.toEmbedding.isContained
  rcases bad with h | h | h
  · exact Or.inl (h.trans copy)
  · exact Or.inr (Or.inl (h.trans copy))
  · exact Or.inr (Or.inr (h.trans copy))

/-- A permutation fixing vertex zero preserves the degree target at every label. -/
theorem rebase {n prior current : ℕ} [NeZero n] (p : Fin n ≃ Fin n) (fixes : p 0 = 0)
    (edges : ∀ a b, (graph n prior).Adj a b → (graph n current).Adj (p a) (p b))
    (base : (List.finRange n).IsChain (graph n prior).Adj) (sym : SymmetricMask n prior)
    (checked : Block n prior) : Block n current := by
  apply rebase_of_target p _ edges base sym checked
  intro v
  by_cases h : v = 0
  · simp [h, fixes]
  · have src : v.val ≠ 0 := fun h0 => h (Fin.ext h0)
    have dst : (p v).val ≠ 0 := by
      intro h0
      have eq : p v = 0 := Fin.ext h0
      exact h (p.injective (eq.trans fixes.symm))
    simp [target, src, dst]

end Erdos64SmallEnumeration.ProgramCuts

/- Hamiltonian relabeling witnesses for cached root masks. -/

namespace Erdos64SmallEnumeration.RebaseStream

open SimpleGraph

/-- The numbered path with its two final-vertex chords. -/
def seed (n i j : ℕ) : ℕ :=
  if h : 0 < n ∧ i < n ∧ j < n then
    let last : Fin n := ⟨n-1, by omega⟩
    addEdge (addEdge (initialMask n) last ⟨i,h.2.1⟩) last ⟨j,h.2.2⟩
  else initialMask n

private def checkPath (n mask i j : ℕ) (path : List (Fin n)) : Bool :=
  if h : 0 < n ∧ i < n ∧ j < n ∧ path.length = n then
    let label (k : Fin n) := path[k.val]'(h.2.2.2.symm ▸ k.isLt)
    let last : Fin n := ⟨n-1, by omega⟩
    decide path.Nodup && decide ((label ⟨0,h.1⟩).val = 0) &&
      decide (path.IsChain (graph n mask).Adj) &&
      edgeBit mask (label last) (label ⟨i,h.2.1⟩) &&
      edgeBit mask (label last) (label ⟨j,h.2.2.1⟩)
  else false

private theorem checkPath_sound {n mask i j : ℕ} {path : List (Fin n)}
    (checked : ProgramCuts.Block n (seed n i j)) (ok : checkPath n mask i j path = true) :
    ProgramCuts.Block n mask := by
  unfold checkPath at ok
  split at ok
  next h =>
    let : NeZero n := ⟨by omega⟩
    let f (k : Fin n) := path[k.val]'(h.2.2.2.symm ▸ k.isLt)
    let last : Fin n := ⟨n-1, by omega⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨unique, zero⟩, chain⟩, left⟩, right⟩ := ok
    have inj : Function.Injective f := by
      intro u v eq
      have e : (⟨u.val, h.2.2.2.symm ▸ u.isLt⟩ : Fin path.length) =
          ⟨v.val, h.2.2.2.symm ▸ v.isLt⟩ := List.nodup_iff_injective_get.mp unique eq
      exact Fin.ext (congrArg (fun k : Fin path.length => k.val) e)
    let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    have fixed : p 0 = 0 := Fin.ext zero
    have mapped : (List.finRange n).map p = path := by
      apply List.ext_getElem
      · simp [h.2.2.2]
      · intro k hk hk'
        simp [p, f, Equiv.ofBijective]
    have initial : graph n (initialMask n) ≤ (graph n mask).comap p := by
      apply initialMask_le
      exact (List.isChain_map p).mp (mapped.symm ▸ chain)
    have src : 0 < n ∧ i < n ∧ j < n := ⟨h.1,h.2.1,h.2.2.1⟩
    have base := ChordPaths.initialMask_base n
    apply ProgramCuts.rebase p fixed _ _ _ checked
    · intro a b e
      rw [seed, dif_pos src] at e
      have li : ((graph n mask).comap p).Adj last ⟨i,h.2.1⟩ := left
      have lj : ((graph n mask).comap p).Adj last ⟨j,h.2.2.1⟩ := right
      exact addEdge_le (addEdge_le initial li) lj e
    · rw [seed, dif_pos src]
      exact base.imp fun _ _ e =>
        ChordPaths.graph_le_addEdge _ _ _ (ChordPaths.graph_le_addEdge _ _ _ e)
    · rw [seed, dif_pos src]
      exact addEdge_symmetric (addEdge_symmetric (initialMask_symmetric n) _ _) _ _
  next => cases ok

private def lowest (bits : ℕ) : ℕ := (bits ^^^ (bits-1)).log2

private def labels : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits =>
    if bits == 0 then [] else lowest bits :: labels fuel (bits &&& (bits-1))

/-- Forced continuations leave the code untouched. A two-way choice consumes a bit. -/
private def choose (n bits code : ℕ) : Option (ℕ × ℕ) :=
  if bits == 0 then none else
    let second := bits &&& (bits-1)
    if second == 0 then some (lowest bits, code) else
      let more := second &&& (second-1)
      if more == 0 then
        some (lowest (if code % 2 == 0 then bits else second), code / 2)
      else
        let options := labels n bits
        options[code % options.length]?.map (fun k => (k, code / options.length))

private def available {n : ℕ} (mask used : ℕ) (v : Fin n) : ℕ :=
  rowMask mask v &&& (((1 <<< n)-1) ^^^ used)

private def decode {n : ℕ} (mask : ℕ) :
    ℕ → Fin n → ℕ → ℕ → Option (List (Fin n))
  | 0, v, _, _ => some [v]
  | fuel+1, v, used, code =>
    match choose n (available mask used v) code with
    | none => none
    | some (index, next) =>
      if h : index < n then
        if (available mask used v).testBit index then
          (decode mask fuel ⟨index,h⟩ (used ||| 1 <<< index) next).map (v :: ·)
        else none
      else none

private theorem available_sound {n mask used : ℕ} {v w : Fin n}
    (cur : used.testBit v.val = true)
    (ok : (available mask used v).testBit w.val = true) :
    (graph n mask).Adj v w ∧ used.testBit w.val = false := by
  simp only [available, Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, decide_eq_true w.isLt, Bool.true_xor,
    Bool.and_eq_true, Bool.not_eq_true'] at ok
  have diff : v ≠ w := fun e => by subst w; simp [cur] at ok
  exact ⟨edgeBit_of_row mask diff ok.1, ok.2⟩

private theorem decode_sound {n mask fuel : ℕ} {v : Fin n} {used code : ℕ}
    {path : List (Fin n)} (cur : used.testBit v.val = true)
    (ok : decode mask fuel v used code = some path) :
    ∃ tail, path = v :: tail ∧ tail.length = fuel ∧ path.Nodup ∧
      path.IsChain (graph n mask).Adj ∧ ∀ w ∈ tail, used.testBit w.val = false := by
  induction fuel generalizing v used code path with
  | zero =>
    have ident : [v] = path := Option.some.inj ok
    subst path
    exact ⟨[], rfl, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    simp only [decode] at ok
    cases c : choose n (available mask used v) code with
    | none => simp [c] at ok
    | some pair =>
      obtain ⟨label, next⟩ := pair
      simp only [c] at ok
      split at ok
      next bound =>
        let w : Fin n := ⟨label,bound⟩
        split at ok
        next found =>
          have ⟨vw, fresh⟩ := available_sound (w := w) cur found
          have marked : (used ||| 1 <<< label).testBit w.val = true := by
            simp [w, Nat.testBit_shiftLeft]
          cases d : decode mask k w (used ||| 1 <<< label) next with
          | none => simp [d, w] at ok
          | some rest =>
            have e : v :: rest = path := by simpa [d, w] using ok
            obtain ⟨more, rfl, len, unique, chain, avoids⟩ := ih marked d
            subst path
            have old {x : Fin n} (mem : x ∈ more) : used.testBit x.val = false := by
              have avoid := avoids x mem
              simp only [Nat.testBit_or, Bool.or_eq_false_iff] at avoid
              exact avoid.1
            have allFresh (x : Fin n) (mem : x ∈ w :: more) : used.testBit x.val = false := by
              rcases List.mem_cons.mp mem with rfl | mem
              · exact fresh
              · exact old mem
            refine ⟨w :: more, rfl, by simp [len], ?_, ?_, allFresh⟩
            · refine List.nodup_cons.mpr ⟨fun mem => ?_, unique⟩
              have impossible := allFresh v mem
              simp [cur] at impossible
            · exact List.isChain_cons_cons.mpr ⟨vw, chain⟩
        next => simp at ok
      next => simp at ok

private def finalEdges (n mask i j : ℕ) (path : List (Fin n)) : Bool :=
  match path[n-1]?, path[i]?, path[j]? with
  | some last, some a, some b => edgeBit mask last a && edgeBit mask last b
  | _, _, _ => false

def validCut (n mask payload : ℕ) (allowed : ℕ → ℕ → Bool) : Bool :=
  if h : 0 < n then
    let i := payload / n % n
    let j := payload % n
    allowed i j && match decode mask (n-1) ⟨0,h⟩ 1 (payload / n / n) with
    | none => false
    | some path => finalEdges n mask i j path
  else false

theorem validCut_sound {n mask payload : ℕ} {allowed : ℕ → ℕ → Bool}
    (previous : ∀ i j, allowed i j = true → ProgramCuts.Block n (seed n i j))
    (ok : validCut n mask payload allowed = true) : ProgramCuts.Block n mask := by
  unfold validCut at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨allow, good⟩ := ok
    split at good
    next => cases good
    next path e =>
      obtain ⟨tail, rfl, len, unique, chain, _⟩ := decode_sound Nat.testBit_one_zero e
      let i := payload / n % n
      let j := payload % n
      have hi : i < n := Nat.mod_lt _ h
      have hj : j < n := Nat.mod_lt _ h
      have plen : ((⟨0,h⟩ : Fin n) :: tail).length = n := by simp; omega
      have kl : n-1 < ((⟨0,h⟩ : Fin n) :: tail).length := by rw [plen]; omega
      have ki : i < ((⟨0,h⟩ : Fin n) :: tail).length := plen.symm ▸ hi
      have kj : j < ((⟨0,h⟩ : Fin n) :: tail).length := plen.symm ▸ hj
      apply checkPath_sound (previous i j allow)
      rw [checkPath, dif_pos ⟨h,hi,hj,plen⟩]
      change finalEdges n mask i j (⟨0,h⟩ :: tail) = true at good
      unfold finalEdges at good
      rw [List.getElem?_eq_getElem kl, List.getElem?_eq_getElem ki,
        List.getElem?_eq_getElem kj] at good
      simpa [unique, chain, i, j] using good
  next => cases ok

end Erdos64SmallEnumeration.RebaseStream

/- Check a stream that can cite an earlier Hamiltonian-path case at any node. -/
namespace Erdos64SmallEnumeration.RebaseStream

open SimpleGraph
variable {n : ℕ} {α : Type}

def replay (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, _, _ => none
  | fuel+1, mask, trace => do
    let (tag, payload, nodes) ← config.read trace.nodes
    if tag == 0 then
      if cut mask payload then some {trace with nodes := nodes} else none
    else
      runCertifiedProgramStep n config.pruner (fun _ => some (tag-1, payload, nodes))
        config.endpoint (replay config cut fuel) mask trace

theorem replay_sound (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool)
    (cutSound : ∀ mask payload, cut mask payload = true → ProgramCuts.Block n mask)
    (fuel : ℕ) {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : replay config cut fuel mask trace = some rest) : ProgramCuts.Block n mask := by
  induction fuel generalizing mask trace rest with
  | zero => simp [replay] at yes
  | succ fuel ih =>
    cases read : config.read trace.nodes with
    | none => simp [replay,read] at yes
    | some info =>
      obtain ⟨tag,payload,nodes⟩ := info
      simp only [replay,read] at yes
      change (if tag == 0 then
          if cut mask payload then some {trace with nodes := nodes} else none
        else runCertifiedProgramStep n config.pruner (fun _ => some (tag-1,payload,nodes))
          config.endpoint (replay config cut fuel) mask trace) = some rest at yes
      split at yes
      · split at yes
        next good => exact cutSound _ _ good
        next => cases yes
      · intro Q _ base sym sub degrees
        exact runCertifiedProgramStep_sound config.pruner _ config.endpoint _ yes
          Q base sym sub degrees (fun checked b s g => ih checked Q b s g degrees)

def checkWith (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  match replay config cut fuel mask trace with
  | some ⟨nodes, []⟩ => config.empty nodes
  | _ => false

theorem checkedWith (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α)
    (sound : ∀ m p, cut m p = true → ProgramCuts.Block n m)
    (ok : checkWith config fuel mask cut trace = true) : ProgramCuts.Block n mask := by
  unfold checkWith at ok
  split at ok
  next h => exact replay_sound config cut sound fuel h
  next => cases ok

def check (config : ProgramCuts.Config n α) (fuel mask : ℕ) (allowed : ℕ → ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  checkWith config fuel mask (fun m p => validCut n m p allowed) trace

theorem checked (config : ProgramCuts.Config n α) (fuel mask : ℕ) (allowed : ℕ → ℕ → Bool)
    (trace : ProgramTrace α)
    (previous : ∀ i j, allowed i j = true → ProgramCuts.Block n (seed n i j))
    (ok : check config fuel mask allowed trace = true) : ProgramCuts.Block n mask :=
  checkedWith config fuel mask _ trace (fun _ _ h => validCut_sound previous h) ok

end Erdos64SmallEnumeration.RebaseStream

/-! Retain the sorted chord dictionary while traversing the same packed tape.
Only candidate rejection can use the retained dictionary, and scoring checks
every edge it uses against the current graph mask. -/
namespace Erdos64SmallEnumeration.ChordReplay

open SimpleGraph ChordWindows
variable {n : ℕ} {α : Type}

private def before (a b : Fin n × Fin n) : Bool :=
  if a.1.val == b.1.val then b.2.val ≤ a.2.val else b.1.val < a.1.val

private def insert (edge : Fin n × Fin n) : List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => [edge]
  | a :: rest => if before edge a then edge :: a :: rest else a :: insert edge rest

private def update (old fresh : ℕ) (chords : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  let added := ChordScorer.bitPairs n 4 (old ^^^ fresh)
  added.foldl (fun previous edge => insert edge previous) chords

def replay (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool) :
    ℕ → ℕ → List (Fin n × Fin n) → ProgramTrace α → Option (ProgramTrace α)
  | 0, _, _, _ => none
  | fuel+1, mask, chords, trace => do
    let (tag, payload, nodes) ← config.read trace.nodes
    if tag == 0 then
      if cut mask payload then some {trace with nodes := nodes} else none
    else
      runCertifiedProgramStep n (prunerWithChords n chords) (fun _ => some (tag-1, payload, nodes))
        config.endpoint (fun m => replay config cut fuel m (update mask m chords)) mask trace

theorem replay_sound (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool)
    (cutSound : ∀ mask payload, cut mask payload = true → ProgramCuts.Block n mask)
    (fuel : ℕ) {mask : ℕ} {chords : List (Fin n × Fin n)} {trace rest : ProgramTrace α}
    (yes : replay config cut fuel mask chords trace = some rest) : ProgramCuts.Block n mask := by
  induction fuel generalizing mask chords trace rest with
  | zero => simp [replay] at yes
  | succ fuel ih =>
    cases read : config.read trace.nodes with
    | none => simp [replay,read] at yes
    | some info =>
      obtain ⟨tag,payload,nodes⟩ := info
      simp only [replay,read] at yes
      change (if tag == 0 then
          if cut mask payload then some {trace with nodes := nodes} else none
        else runCertifiedProgramStep n (prunerWithChords n chords) (fun _ => some (tag-1, payload, nodes))
          config.endpoint (fun m => replay config cut fuel m (update mask m chords)) mask trace) = some rest at yes
      split at yes
      · split at yes
        next good => exact cutSound _ _ good
        next => cases yes
      · intro Q _ base sym sub degrees
        exact runCertifiedProgramStep_sound (prunerWithChords n chords) _ config.endpoint _ yes
          Q base sym sub degrees (fun checked b s g => ih checked Q b s g degrees)

def check (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  match replay config cut fuel mask (chordsAt n mask) trace with
  | some ⟨nodes, []⟩ => config.empty nodes
  | _ => false

theorem checked (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α)
    (sound : ∀ m p, cut m p = true → ProgramCuts.Block n m)
    (ok : check config fuel mask cut trace = true) : ProgramCuts.Block n mask := by
  unfold check at ok
  split at ok
  next h => exact replay_sound config cut sound fuel h
  next => cases ok

end Erdos64SmallEnumeration.ChordReplay

namespace Erdos64SmallEnumeration.ChordReplay

variable {n : ℕ} {α : Type}

def checkRebased (config : ProgramCuts.Config n α) (fuel mask : ℕ)
    (allowed : ℕ → ℕ → Bool) (trace : ProgramTrace α) : Bool :=
  check config fuel mask (fun m p => RebaseStream.validCut n m p allowed) trace

theorem checkedRebased (config : ProgramCuts.Config n α) (fuel mask : ℕ)
    (allowed : ℕ → ℕ → Bool) (trace : ProgramTrace α)
    (previous : ∀ i j, allowed i j = true → ProgramCuts.Block n (RebaseStream.seed n i j))
    (ok : checkRebased config fuel mask allowed trace = true) : ProgramCuts.Block n mask :=
  checked config fuel mask _ trace (fun _ _ h => RebaseStream.validCut_sound previous h) ok

end Erdos64SmallEnumeration.ChordReplay

namespace Erdos64SmallFiniteCertificate
open Erdos64SmallEnumeration

private def readN (x : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if x ≤ 1 then none else
  let h := x % 16; let x := x / 16
  if h < 4 then
    let s := 16 ^ (h + 1); some (0, x % s, x / s)
  else
    let (tn, x) := if h < 15 then (h - 3, x) else (x % 16, x / 16)
    let h2 := x % 16; let x := x / 16
    let (pn, x) := if h2 < 15 then (h2, x) else (x % 256, x / 256)
    let st := 16 ^ tn; let t := x % st; let x := x / st
    let sp := 16 ^ pn; some (t, x % sp, x / sp)

private def cfg (n : ℕ) : ProgramCuts.Config n ℕ :=
  ⟨ChordWindows.pruner n, readN, Rotations.oracle n, (· == 1)⟩

private def maskOf : List ℕ → ℕ
  | [] => 0
  | e :: r => maskOf r ||| (1 <<< (e % 512))

private theorem testBit_maskOf {l : List ℕ} {k : ℕ} (h : (maskOf l).testBit k = true) :
    ∃ e ∈ l, e % 512 = k := by
  induction l with
  | nil => simp [maskOf] at h
  | cons e r ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hr | he
    · obtain ⟨x, hx, rfl⟩ := ih hr; exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
    · simp only [Nat.testBit_shiftLeft, ge_iff_le, Nat.testBit_one_eq_true_iff_self_eq_zero,
        Bool.and_eq_true, decide_eq_true_eq] at he
      exact ⟨e, List.mem_cons_self, by omega⟩

private def checkEntry (n : ℕ) (es : List ℕ) (k : ℕ) : Bool :=
  match es[k]? with
  | none => false
  | some e =>
    let ij := e % 512
    let seen := maskOf (es.take k)
    ChordReplay.checkRebased (cfg n) (n * n + 1) (RebaseStream.seed n (ij / n) (ij % n))
      (fun a b => decide (a < n ∧ b < n) && seen.testBit (a * n + b)) ⟨e / 512, []⟩

private theorem entries_sound (n : ℕ) (hn : 0 < n) (es : List ℕ)
    (hall : ∀ k < es.length, checkEntry n es k = true) :
    ∀ k (hk : k < es.length),
      let e := es[k]
      ProgramCuts.Block n (RebaseStream.seed n (e % 512 / n) (e % 512 % n)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hck := hall k hk
    simp only [checkEntry, List.getElem?_eq_getElem hk] at hck
    refine ChordReplay.checkedRebased (cfg n) (n * n + 1) _ _ _ (fun a b hab => ?_) hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
    obtain ⟨⟨ha, hb⟩, hbit⟩ := hab
    obtain ⟨e', he', hmod⟩ := testBit_maskOf hbit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    have hlt : j < k := by
      have := List.length_take_le k es; omega
    have hjn : j < es.length := lt_trans hlt hk
    rw [List.getElem_take] at hmod
    have hdiv : es[j] % 512 / n = a := by
      rw [hmod, Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hrem : es[j] % 512 % n = b := by
      rw [hmod, Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simpa [hdiv, hrem] using ih j hlt hjn

private theorem block_of_entries (n : ℕ) (hn : 0 < n) (es : List ℕ) (rt : ProgramTrace ℕ)
    (hall : ∀ k < es.length, checkEntry n es k = true)
    (hr : ProgramCuts.checkMasked (cfg n) (n * n + 1) (initialMask n)
      (es.map (fun e => RebaseStream.seed n (e % 512 / n) (e % 512 % n))).contains rt = true) :
    ProgramCuts.Block n (initialMask n) := by
  refine ProgramCuts.checkedBlock_of_list (cfg n) (n * n + 1) (initialMask n) _ _ ?_ hr
  intro m hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact entries_sound n hn es hall k hk

private def rtSmall : ℕ → ProgramTrace ℕ
  | 1 => ⟨0x100f,[]⟩
  | 2 => ⟨0x100f,[]⟩
  | 3 => ⟨0x1104,[]⟩
  | 4 => ⟨0x1104,[]⟩
  | 5 => ⟨0x1104,[(1,1)]⟩
  | _ => ⟨1,[]⟩

private theorem okSmall : ∀ n : Fin 5,
    ProgramCuts.checkMasked (cfg (n.1 + 1)) ((n.1 + 1) * (n.1 + 1) + 1) (initialMask (n.1 + 1))
      ([].map (fun e => RebaseStream.seed (n.1 + 1) (e % 512 / (n.1 + 1)) (e % 512 % (n.1 + 1)))).contains
      (rtSmall (n.1 + 1)) = true := by
  intro n; fin_cases n <;> decide +kernel

private def es6 : List ℕ := [0x3ba2803,0x3a0801]
set_option maxHeartbeats 0 in
private theorem ok6_0 : ∀ i : Fin 2, checkEntry 6 es6 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt6 : ProgramCuts.checkMasked (cfg 6) (6 * 6 + 1) (initialMask 6)
    (es6.map (fun e => RebaseStream.seed 6 (e % 512 / 6) (e % 512 % 6))).contains
    ⟨0x1104,[(3,1)]⟩ = true := by
  decide +kernel
private theorem blk6 : ProgramCuts.Block 6 (initialMask 6) :=
  block_of_entries 6 (by omega) es6 ⟨0x1104,[(3,1)]⟩ (fun k hk => ok6_0 ⟨k, hk⟩) rt6

private def es7 : List ℕ := [0x3a2c2a0b,0x3a342a09,0x3be2804,0x2783e0801]
set_option maxHeartbeats 0 in
private theorem ok7_0 : ∀ i : Fin 4, checkEntry 7 es7 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt7 : ProgramCuts.checkMasked (cfg 7) (7 * 7 + 1) (initialMask 7)
    (es7.map (fun e => RebaseStream.seed 7 (e % 512 / 7) (e % 512 % 7))).contains
    ⟨0x1104,[(6,17)]⟩ = true := by
  decide +kernel
private theorem blk7 : ProgramCuts.Block 7 (initialMask 7) :=
  block_of_entries 7 (by omega) es7 ⟨0x1104,[(6,17)]⟩ (fun k hk => ok7_0 ⟨k, hk⟩) rt7

private def es8 : List ℕ := [0x3a302a15,0x3a382a13,0x3a302a0d,0x232a5a3c2a0a]
set_option maxHeartbeats 0 in
private theorem ok8_0 : ∀ i : Fin 4, checkEntry 8 es8 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt8 : ProgramCuts.checkMasked (cfg 8) (8 * 8 + 1) (initialMask 8)
    (es8.map (fun e => RebaseStream.seed 8 (e % 512 / 8) (e % 512 % 8))).contains
    ⟨0x1104,[(6,17)]⟩ = true := by
  decide +kernel
private theorem blk8 : ProgramCuts.Block 8 (initialMask 8) :=
  block_of_entries 8 (by omega) es8 ⟨0x1104,[(6,17)]⟩ (fun k hk => ok8_0 ⟨k, hk⟩) rt8

private def es9 : List ℕ := [0x3a342a21,0x3a3c2a1f,0x3a342a18,0x3a262a04,0x3244e2c03,0x2dea0e89222815]
set_option maxHeartbeats 0 in
private theorem ok9_0 : ∀ i : Fin 6, checkEntry 9 es9 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt9 : ProgramCuts.checkMasked (cfg 9) (9 * 9 + 1) (initialMask 9)
    (es9.map (fun e => RebaseStream.seed 9 (e % 512 / 9) (e % 512 % 9))).contains
    ⟨0x1104,[(10,593)]⟩ = true := by
  decide +kernel
private theorem blk9 : ProgramCuts.Block 9 (initialMask 9) :=
  block_of_entries 9 (by omega) es9 ⟨0x1104,[(10,593)]⟩ (fun k hk => ok9_0 ⟨k, hk⟩) rt9

private def es10 : List ℕ := [0x3a382a2f,0x3a402a2d,0x2286c84da382a25,0x22c3664da402a0f,0x236a5a2a2a07,0x2330e408ba2a2a05,0x222fa5168d2542a03,0x235b06d48c50e5a442a22,0x22765e1a442a0e,0x2e42e622a0a01,0x222ee39c8c36544a330e448a4467d844ca2a0a04]
set_option maxHeartbeats 0 in
private theorem ok10_0 : ∀ i : Fin 11, checkEntry 10 es10 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt10 : ProgramCuts.checkMasked (cfg 10) (10 * 10 + 1) (initialMask 10)
    (es10.map (fun e => RebaseStream.seed 10 (e % 512 / 10) (e % 512 % 10))).contains
    ⟨0x1104,[(15,593)]⟩ = true := by
  decide +kernel
private theorem blk10 : ProgramCuts.Block 10 (initialMask 10) :=
  block_of_entries 10 (by omega) es10 ⟨0x1104,[(15,593)]⟩ (fun k hk => ok10_0 ⟨k, hk⟩) rt10

private def es11 : List ℕ := [0x3a3c2a3f,0x3a442a3d,0x3a2e2a08,0x3479b362c9a3c2a34,0x3da10762c9a442a1c,0x24305a3c2a13,0x24005a442a11,0x223b13ce7d4ec62a5a482a31,0x230e4383a482a1b,0x23f648ae27c4d22280d,0x3a2b22c25424a2e0a05,0x26ae430862e8a64a0c04,0x3b0eae4c4cea4e44c4c21f20d9b8a3492582a0f,0x26a845a4451e2522420e24fb114563001,0x23d243fe442a462a4223a482a10]
set_option maxHeartbeats 0 in
private theorem ok11_0 : ∀ i : Fin 15, checkEntry 11 es11 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt11 : ProgramCuts.checkMasked (cfg 11) (11 * 11 + 1) (initialMask 11)
    (es11.map (fun e => RebaseStream.seed 11 (e % 512 / 11) (e % 512 % 11))).contains
    ⟨0x1104,[(21,590417)]⟩ = true := by
  decide +kernel
private theorem blk11 : ProgramCuts.Block 11 (initialMask 11) :=
  block_of_entries 11 (by omega) es11 ⟨0x1104,[(21,590417)]⟩ (fun k hk => ok11_0 ⟨k, hk⟩) rt11

private def es12 : List ℕ := [0x3a402a15,0x22498e4da402a51,0x24d60da482a4f,0x3aa3a8d88da402a45,0x2e94f4bf9c91a482a2b,0x223b13ce8e4ec7625a4c2a42,0x23b64563a4c2a2a,0x2432298e8c50a5a402a21,0x24c245225a322a09,0x27b668668c480b2642a07,0x22e0a2260c320a03,0x32a029c123d05e102540bb21401,0x248e44d65a482a1f,0x2486471647145a582a1b,0x274a4843a502a11,0x2d53ac79eac500b5e0a320a05,0x235c8ca62e84ee0304e402559ec7648d25c2a1d,0x3002422fc8e48c7625a4c2a12,0x24a444d44504476243e3a4c2a1e,0x270246fc46fa5a5c2a0e]
set_option maxHeartbeats 0 in
private theorem ok12_0 : ∀ i : Fin 20, checkEntry 12 es12 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt12 : ProgramCuts.checkMasked (cfg 12) (12 * 12 + 1) (initialMask 12)
    (es12.map (fun e => RebaseStream.seed 12 (e % 512 / 12) (e % 512 % 12))).contains
    ⟨0x1104,[(28,76087889)]⟩ = true := by
  decide +kernel
private theorem blk12 : ProgramCuts.Block 12 (initialMask 12) :=
  block_of_entries 12 (by omega) es12 ⟨0x1104,[(28,76087889)]⟩ (fun k hk => ok12_0 ⟨k, hk⟩) rt12

private def es13 : List ℕ := [0x2e94fb507491a4c2a3c,0x246e4783a502a3b,0x2b0858602a5c05a4c2a2f,0x2322206f8a722d560e32b2a4da442a24,0x2614c28824684a247144da542a13,0x3bd57aad2f0cef0cf2d34370aa555f4b2ecccc45e86c07,0x282364a366c4a8645b33562e04,0x22a9e724ab6ec245a64c4067e86c35b2ad88da4c2a63,0x39797d6054ea22feb3c8c5bdec9f8ac5b4e548ba442a58,0x3b0eae4c54ea23b15107cae2e544bcf589c864cccc4606a2d,0x2bc8cc0448e2edfc8a04cc6f44247104da502a21,0x289c4423a542a20,0x24c0a32324ab564330e4c8ba362a08,0x2535cae142ca214c2046c6a84a42c0e89690ae8e47ce6c03,0x35044508baa36b2a8c5b7df2d46af01a435b2ad08da442a65,0x25504b6fc258aac680a8645a5c2a11,0x2834482c5a642a0f,0x25565282423b13cea04ec8b65a502a55,0x27f244d3222da94349e8a730a44ea99c43d6ca244cb2602a31,0x25aa46125a442a17,0x255845a6460e5a4c2a15,0x2550456a486448625a5c2a2b,0x2946477e4368bb7f8995045e92cad84b40422364baac22c0a,0x37437c3802360a01,0x254e484e436e433448648c8465a602a1d,0x27f2482649a045be49984562600a2e]
set_option maxHeartbeats 0 in
private theorem ok13_0 : ∀ i : Fin 26, checkEntry 13 es13 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt13 : ProgramCuts.checkMasked (cfg 13) (13 * 13 + 1) (initialMask 13)
    (es13.map (fun e => RebaseStream.seed 13 (e % 512 / 13) (e % 512 % 13))).contains
    ⟨0x1104,[(36,19403440721)]⟩ = true := by
  decide +kernel
private theorem blk13 : ProgramCuts.Block 13 (initialMask 13) :=
  block_of_entries 13 (by omega) es13 ⟨0x1104,[(36,19403440721)]⟩ (fun k hk => ok13_0 ⟨k, hk⟩) rt13

private def es14 : List ℕ := [0x2de4c6868c23afe6b7cceef2868c6e8ce94e234ecc93a502a4f,0x2cde5aa2a648a6be5a502a41,0x2e86463d87e947374b7e21ec3b1976728e53649e3a542a4e,0x2338ecdc157e596a2fcdf946bcedb0eae4c58ea2fd27ef4718ee2e584bcf589c974cccc4646a3f,0x357b22da68ea23afe6b7cc6ee330e80c8d17c145305d6b356c6e5cc808ac45d0548ba582a31,0x235c5940a92ec62386c2a69e42480c4da582a23,0x2fc103a8b14116674ca30683a8ad7f68ba5bc2ee4322508bcf6b4450cbacea2c09,0x3bd7a46aa6cc68243cca6cf8cdc596a6110d874ca622cc4bec46e07,0x32208c37e870616a33a06ceaac86f063aabcf589cbb84cfcf7b5860cb21a2b2b0a3205,0x263246324370860fc32348248f04cb75508f0ac35b2c188da502a79,0x39d21a6159e17f5a681feab76afe0576730ec1a218ab932eb7493aebc8cea988e2edfc8b34cc8264248084da542a32,0x2301f5aa9438fea2c835bf2bc2e8cc242dd8508ac52432504b26c2a25,0x265c893397cce4f62504eb024c4a52fe432604b26c2a21,0x2702dda4fa5ac66e8c938fa6c52ccc8d540faf5a3691081c4c9925a682a1f,0x2632466a47125a502a17,0x238d57fcf6263b6af232778d92baa54fe87d47591bcd040be2aacacd6d2313db707e8d72c30522f28ce1a271ef743403,0x266243ae458ad04c66249ce49cc5a602a3d,0x3ca22c3b4eb9cae448204c3ac384c97a49725a6c2a10,0x32844ebe88e541cf864cac604cf728e2c84ec58a4367caf3a4f47194e23b010c64eba1a75fb622806ce534203f77a69cd0c2768ed382652ba482a43,0x35d4520ebfd25f412f06575b92aa257cd64e752d1c281cecd8fd360ce692b26642a43868aad9fe3e6946ec27b4532ce329a482a35,0x3a9c70e254ea23b23eece6ed3a6d0f654ea5b7df75e2aef358c24ebe8eec604f4e2c848d59052c4435b2c108da482a7b,0x32e5909d6afcd8ac4f1ce5baa7b18e97cd74ed9fe3e6c84ed7830cf88dd3bcae80cccf6245de588a6a65a482a6d,0x25b4cacacd29288dc34528ed364242b2b06526a647165a482a27,0x262a4662469a49ce49cc5a602a13,0x266e468a46fa47165a3a2a0b,0x2de3a890e78c4ce25767221ee445ba4ac3018ac1bc792eb6ece1a1b4c676daa2a2a99fa927b812968ac7a0e86b95167634f72646e06c908d8b48849fa442a6acb72ac89fb428b74af2756573dd6e010e23b13ceb34eca265a542a6a,0x2d0e8c7ed14ec7d665ed9e906a29e37a77662ce81258e91690d948012e52ca04c9b64406433449748c9ae5a642a2e,0x30e24c6645b50648a68446bc46f44a264823a542a40,0x292b4080ee9c822bfbdabec52ede62530b777db2e20426cc8c3bfaad1a3025376d9d2d7997cdaee49d6c54aa337cda4e38a00366ad464e91413fbebf595ddd04d94c6af66cd2cd145cf5b3054caade5334440be0454ca3a0a08,0x268a46a646fa47165a482a19,0x263046a046f44a2642e3a542a16,0x2ac257085fc7a748ac1ebba1bc06c66cdacb979874aa4ac897cdaae5f599351c652b6bf865874ea38ec8dce7e754a3a0a9b250040be2aacacd6d23f79e23aca3e45634562f21a2b2b0a3204,0x2c9c540e586c82cae64ae44ade4c9c52e652e042623b0871064eb2702a12,0x3ac3ae3b43b63ba23a0a01]
set_option maxHeartbeats 0 in
private theorem ok14_0 : ∀ i : Fin 32, checkEntry 14 es14 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok14_32 : ∀ i : Fin 2, checkEntry 14 es14 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt14 : ProgramCuts.checkMasked (cfg 14) (14 * 14 + 1) (initialMask 14)
    (es14.map (fun e => RebaseStream.seed 14 (e % 512 / 14) (e % 512 % 14))).contains
    ⟨0x1104,[(45,8815496462929)]⟩ = true := by
  decide +kernel
private theorem blk14 : ProgramCuts.Block 14 (initialMask 14) :=
  block_of_entries 14 (by omega) es14 ⟨0x1104,[(45,8815496462929)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok14_0 ⟨k, h0⟩
    · have := ok14_32 ⟨k - 32, by simp [es14] at hk; omega⟩; rwa [show 32 + (k - 32) = k by omega] at this) rt14

private def es15 : List ℕ := [0x265c89374e0ce23b15a36caf5d3c6b183e34902644a981db4da0bd6e718ca140c32644a8e4706a33,0x22281bc1e62ac4f6d5de280509cbac4f8d4eb655244f0192e42ea64ce765aa2a688a93f89636389d6362e01b2634b72f48fa542a55,0x276e54e940905cadf54c58c084c76e42ca9001b078ee509ec088d6caac088da642a51,0x3902445c4708a5ac47b24aa5bbea6710b59d336d08fa542a37,0x2bc32648a30687768c4e644a2ad4cfe4e71b0fa03e648a83487768db3ee4967730e616df79b7a2c87b25a542a64,0x2ae2e6bcf130384b78e9001ecb53d83a36cfc103e8a51c5529949d92c7dca30683e8a32284c69efbb36d53cc306e548a51c4cf1510a0807dcaeba5cf6b4454cbaec62c0a,0x271c471c4b6d664c97f094306aa088d782ec34665ec967764306aa088c7765a542a91,0x221f2636d09d03b8bbb2213284a6b2df808682c8986c3ecba60d606e2a1fecced77d0734ec274d556fe9ffb6e78e56af350dbfe90ebc8d1abc8e2edfc8c74cdfe05801e8edd11cd71771a30d56111f384f8249104da582a45,0x38d5e806ea2ec939f4bceea30cd59706caa35763bc2e916df34a45943a9d21cb8c23ef58b9964c4aec330e9148c8a3a5c2a44,0x2668474e616337090ffa8d0f8f0abb43a753a7ee596c2156e9531f076ac4bcd481ae62c8752d1c2924ed5b93185be7006d8a224ea0133224db193e8ef42dd8d747cf4869ddf7a1c03a38828ddc4da4c2a48,0x3728e7728c204ceb68dd59866af36a656ae38c3fc7dace6f69574e6bb3c4f12223e85f0427b90ab5ae652c60e4c83a582a63,0x304942271c24ee86b75fa7c692a2284cf728e2ddcec6684367caf3a4f84654e2fd0e8cb0692a92ce7790587aa37d2a51b52fd66fafc5eb0fa37dd6fd2ee754c33a91a4de5eaf56cd861c92d3eec203f77a6af50c2768ed382692ba4c2a57,0x271c5a5bec5b5db58966e3a49caaf5a4754a2ebd0c4d78754ae94e346f5492776482a5a542a28,0x271a530db8752a5f273530b7d1b82da21e93440fb0ffafe758bda48bc2c876e47aa4b544b525a642a24,0x29cc434668e41fd05c75aec938fa6e22cc23be7460aa57b43c88c4c8fb7855447c0eb3a5109284cafa4af25a702a21,0x2750476e4b544b525a642a15,0x231c7c58be3b7a5c878ef025ec34789c605b05d6a23ade7acacc38d40cfe2945cefb1ce253d2a90d0c16c9b1d11e23ee57052bff4d5c360b84e8fdcebd8628580328aea7d24676f0db0eae4c5cea2fd27ef8464ee5a92a690fccc74cc796b6076eec2e5c4bcf589ca94cccc4686a53,0x336a55519209e6e3f4a5b347c8ac6252024307a708a863314e94556c97c2a5c909518f063aeaced49ee70ea3a3e4a54704a3edc7884a7d2ae4180e03,0x2269eb29b32ee54c2077fc4eb2ec2ab862285b6670ea7da87a08da7bbcac347aee2ce8dc4fe6a43b30ce622ae35c5940e68ec8838702a7ae4330e9148da5c2a35,0x2252e6e4c06ef54c2d84275eada73e4a309023dcfc9d68e8afef7c3428d02b1628a7aede52e21f678e6def2a594e12e938fa6e78ccb1c4b145a6c2a31,0x2783fbc90fb08636a0969b4d1ac8cd6ad5538d0e8fcce4fc5c243ebd570e2cd621ec60dc9eb7b7281e7dca254b074e8369b17d358386cd68c4075d65d751145fc3ae82a47dbfb28a63603e8a8a2cc5c2f407009,0x27724790421786991fa8de43287b64249144dc324833e588adf0c26f18d0ee34a884da5c2a17,0x2ef35e7caaa62205a369fae095fa9e307286f493fa1c64e63239ca0da7d4ab5608403830ec76dc8a4d206a5caa22ee7c08ceb642bf61e914cc330e5c8a243cb0796525d6aa9e4330fb28ba3e2a08,0x3c82436ea6a6ca9c431c2ad450d8f7e84a6aec3e27c00052f4ec3bd163cb6b4e41f9d3e3eea4c369ad105420066793dd2dd6a6d4a3052745b29121a6d3623e3404,0x39065c32465756745aeb120ebf77aeea4323d13a8e224551e5faa421f6757b2e3e70ea27b4532ce3287b645e855a244eada2783fcb224a784da4c2a39,0x271c4758477647d0482a5a542a19,0x244326bcd6bc696b00c7590423858e2f2c5647ca9084bd400c90cd81a7c29ea275a6484b21d42692b59f63e8a384c3c1872f4914ab8437f2ce2876759b98787cea2eeab367c0ed2040be2a6d3623ed5064a3e8a5ba722b4745b3106d7328a8aeb26d34627943053b28bd13e0e05,0x36e2424d0db41a3c78a55142e018209dc78a55088ee3b568e4322e4a8c77a5ad05456da547c0eda6e47eee829a9310caf3713589d3c798b48660c7cca71a4745a2110595f0e276723d52e4b2da3e2a0c,0x2224486e03591cbcef3d9395761df663a95bc0df88d5d3f179d7a34845e64db0f8ce23b4c14e74ec95a4d3309b183084b19a18c88ec52df84cb3a471a5a03f18dc8f803f530c88ec3344a948cb325a682a41,0x258e567233dc31dfac758c60c550da026be752a2ab8633fe13b2f0cfaae439e98b874ea20446684ace423865aa74ea77a430529108c503a582a27,0x27205d59610710e4596b24347efc94eefaee4557151ca0af566421257830e588c5c850205322a8bb4654ee2b460658ca77a5a4c2a93,0x2e92572259b2f02ec9e4c9c4c9644bc6484dfef48e1a4a9644d97e9ea03292742a23,0x27204500caed6701b311263d58e8709fc05d6ad8fd059d18d3f2f2e5909d6afcd8b1ca1ce93d730117082e87abfbe32338421fe821057830e588c882292e3834aae0d3aae422feddc8c7b65a4c2a84,0x2e72478a4eed5205d3743114f5a255a84eed52185497f214e20767bc8c71054503157c8f90fd715d286796b0004e9467348c32f3e5f90d0c4b6cb6b5a28a66122e8b8ce4460748678ea81222813,0x2720479847b64810482e5a4c2a2a,0x271a4f9d77e13c35e51024454df189e1b2efa14e224475d7013d1cad0ed7444248905e749b92ee5e47565da5b8ee64cc75658a654b728ed898d06b6f35b944216bbe1db259a919974314272d373f28f23d103c98e2423b13cec74ecbb25a582a81,0x277a47984810482e5a4c2a1b,0x271a4756479247ce480a4bb24aa3a582a54,0x2ae04adc4ada4ad44ad25a742a11,0x271a4756479247ce480a4bb24323a582a18,0x3e83a764d8b6cd176ec72c77208c4aec70c2e3e623865bc78ea244437591e4ff03f23f43f823e0a01,0x2712474e478a4b3a4b364b344b3242a3a682a14]
set_option maxHeartbeats 0 in
private theorem ok15_0 : ∀ i : Fin 32, checkEntry 15 es15 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok15_32 : ∀ i : Fin 10, checkEntry 15 es15 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt15 : ProgramCuts.checkMasked (cfg 15) (15 * 15 + 1) (initialMask 15)
    (es15.map (fun e => RebaseStream.seed 15 (e % 512 / 15) (e % 512 % 15))).contains
    ⟨0x1104,[(55,9578964704625233)]⟩ = true := by
  decide +kernel
private theorem blk15 : ProgramCuts.Block 15 (initialMask 15) :=
  block_of_entries 15 (by omega) es15 ⟨0x1104,[(55,9578964704625233)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok15_0 ⟨k, h0⟩
    · have := ok15_32 ⟨k - 32, by simp [es15] at hk; omega⟩; rwa [show 32 + (k - 32) = k by omega] at this) rt15

private def es16 : List ℕ := [0x361ceb2be9c0ee3b8c38db17ca0f5dac7614d508c5cecf1fb88d514c32ed84c2ebc7a89b7fac54e448824d50cde87d34d50cda682a67,0x30ce42fd2809ebd8ef4134eedebd8ee5a94ee77f4fe14d02684a981db4da0bd6fe18dcb3c2c32684a8e4746a47,0x30486a286cea631afb3b5ad5f6208a6c25ea3bd5e3eaa990b6582f0552df8086a2c8ec72a155e6036908e5aa2a6c8a93f89636389d64382a1b3cf8b6db528cfa582a6b,0x3c8e445c4748a68e48d64aa5bbea6750b59d371048fa582a4b,0x2b3231302bb674f23efa300aca209a95052cf26b30cc526737c143531d4e36db552dc0fd14c208a7b085ea27cf4306ab308c208746f1432f1d4f689643dc6b308c8965a582aab,0x2779d3054ad8e6259d6e8f14779e3eebf8086a2c8835fe18e690b4cf29b794243ecc552bc32688a8e27a9df012790bf788b8fd0cc8d65a582a7b,0x2ef381ea8312254d4501b2c65ec808bfcdf0b280eb8965c72df874cb95580f1169c7059dac5ba4808a47a169340d9b2c5bd6f361e6d1b4c5bd713a962d1b4c2074808b222814,0x22bf0590d7087c64a2e9c752a80a9157caea9f3bdc83eea35763bc2e8873782a835c5940fd8ec790a870ab8742bc285b6ea3ae09c9224744a4467d8a2ccda602a49,0x3414bae470eb0239c3804553154e28570a3cad56241f9e710adbc41dc70ea26cc4ffa36f454ccf728f2fc8ec752d1c2a3ced5b93185be700718a2b8718133224db1da4ceeace45bda870aa35caf448da502a5d,0x3a9ca9a470eb1861b304128a463c86cfbe68abfca414f55a4fa5f985f43a92e1a708acf728e2fd8ec218be239018c278ab8590ae1c0f54fe21fe84467d8a2ccd4b69e7ae7dc36917c145305d6dc56c22fe6964bbda7768a223e93a46208a28ec45de5c8ba602a59,0x28284428428e4e5f81635234ee51e30a40ac3324ee88cc964c8e5a742a34,0x3cba48712d217222fd56dcb247a585470ca2ab26f6d8ef488a348274d556fe9fe8c187b19456af350c20c3d1120ef3275110ee2edfc8dc4ccb0f6e2bc249927821fe9a9243052a288da5c2a5a,0x241ed5aeb47b12c41ed5aeb4272a3b6eab897ba796a54c003eabda0dca2c84b0fa4717534b98f6683a49caaf5a4794a2ebd0c4d78794ae94e41662c9289649565a582a3b,0x22e609dc4d752914e86b75fa7c6d2b068515f27c700f452c7564367caf3a4fc8c14e2fd0e8cb06d2aca54e7610690c2366ff6c8c6b8f247c8be38833a91a4de70c2d6c3c33d84ec43ecd933a37dd6fd2efe54c931c8bf705decc2dac4e033e5ba52aa021ba9d0203f77a6c2d0c2768ed3826d2ba502a6d,0x255b763a332f53b96e48df497fcad50e228420f8c6c306d8c4a6570e73ab9eebfd556317e88a6b008b44b244ba4e600c3cd15959fca4e618d94c828826ba646e970e0f53fdb558e938fa6fe8cccba4cb25a702a45,0x289248b24ae6a4933073ad020ef1d054f58be45d6bd56c23865aa7cea8da424a2c4d3469296af708388833e5c8adf0c81f4f04ee45d0bb88da602a29,0x23cf19a76b04f68f7c317cc59308ad93cc5144691d26b934c238cc302e8a7597a633ca1a41a9c9b2229b2ed0ab4f5d6c27646353f9488e88e4cf646e4f19017f03c0221fe84f6455643300bc08da682a27,0x226de5f9b0690c7a14be9459d768207ad439fa42b6ab894dba6610a3fc3c6cbc3f2a8d73cd82e864e4cda53f62a2c8c80a1428a28ec202f95325d0a23ae860aaf58f0531720b05d8db0eae4c60ea2fd27efc8c0ee3801078189477d57421b4023f07d119de827927780221e82e604a26cd32d8ebc52ccc46c6a69,0x284e488e48ce4cf642e048f0fd8f48369c3728ef38d4765ace1ff0cd0b90ae8328556510bc04da682a37,0x3ae55e2b1e812a3d5172b6e97e0746cb15ceeb5ae9704dee20ce5711565ae7c9458cb22846d24f398dc02bbf493c5c8a6b0cd0765ad633658ca53d7da98f35d0f0d6445cc83458ea20d673a4623e3aea98042dd50b6dc81aa2039b4cca9b0376ce9468148d22281b,0x3bda87b09575135331aec1ef2a574fe52cecadc5e3b02b4f2c70448bffb4d0e3b8c39009f688fe5ac4da458dd84caba46cea7d480dd985c9c9ce4b19a18dd8ec52f604ccda547e2ceefe4ec61de1da9c51c4621b41d1a03f4f108f803f530dd8ec44555abc4cccd25a6c2a56,0x3d0e51933f042bbbbd73a5243d5172a20ef0f028451d736a492cc76509643ad101458eae5248764c7650f6515644322588a76327c2a2b,0x289248d24464e96ee08814b62187730d20276abc122888da424a2c4c7c2ea00e370a269c7b2aa434827b299a01f4f054e34bb84da602a19,0x23ef0c4680ebae419cdd2812bae263e8fc812a61110d6c95625029433f0c38b46406b1783dcf9f4dea2437e26ea75be4a4c324a38b4633a360cb4cd95071ca5b45fd47792ef054b5095ce4a30eba25cbe7ec945992d826432051c1223b21f5b3202d7edb786d1f6c308a638ba7d0becf2371a35871caae5144d222815,0x2c645b6a834be8d5058ece364843a4a2364f4e2289d59866af36a696a3a526cfdb56a43ecc8f386e46d6427b90ab5afd52c6f64f63a5c2a7a,0x32284ed0f2ab5588a416dc92423b395274ea24d0eb6e5af49262a2fd6e98e708fe74ea23785c9e72ce32d0b0f1acd0590dd426ea4440bda08ae6b5a262c19e7875ab83746a48c47f1962c88da46ce58b44e00c6f631d45cf24322ba88da502a4d,0x3260d8dce96ed4dc3db4b10274a27b4530223288ba48da420b264b0a033ade1b3fd65afe764230c788a6ac4f5646825c33678aae00c6f631d45cf224ba84da502a3d,0x266e567233dc31dfadc58c6f4550da026be792a30b26940e81b3fd650fe76439e98b878ea268467a489a43052a288c763a5c2a3a,0x308a48ac4eed5205d363250495263ec67af6fdbf1b9e87025ea785eea1642b2a9928c84d2328207620ef090e5647564202a68360708a2299fcbc24bd54c3ee8372ee826864134f0799f6b82c1fee734ee49d70e3cb1ddaf140b9ee9ecc81c5cc1fc7568b93ac2b3762a84bc94295cef485aa084f882498ab45280d9229edab5477c2c2b2a4d94c583432927c2a25,0x287a489a58b9c489a6eb07989002e9e324293f21106eaa496caf3713589d3c7d8b48660c80ca5ff6f342ac5a818a6f453c5164d6e973b8b7cc810a379e9f3d469cf2f3db16ff4a80ee2a3585a5dc36b4735cc8e36ee5aaea631e7b25cff492f44022c9a502a1d,0x283a474987db568c4117a5a3330821f492269a91334e44c43ecbd93e44df6fd91c5ccc07531423eed61c23478403261aa2548d7c08986214f07a57830fc88c87a48da5a502a9d,0x30ac5a6e42065fd648ee764e744e6e4b16a24fade10d2c231cd068ed0ac58da42adfa2af4f110e21c2c894f6f6bc58c6e23b087106ceb2782a36,0x2c7a4c764c744c6e4c6c5a782a23,0x283a566cf4faf1cac25a33309b4ace43ad57d1812425d8a523d043ecbcb3eba4a317397153150f874504657830fc88c87a489a5a502aad,0x23c2a69720a4e80ea9cb36d7b6928818a6f64e1c96885c3a65c2868ff538880eae2fb8aee20d891043f424746061eabb8ba25e8c1a44968dfc5cdc5ac2886204e179e0718faa58743a31e8701a071a046d4b2e831a734cda570e58cda274ab3a595a436245ce8265cea4525a89c240777b7d2ecb451ee3125d587c818a3625d89f3aba5d2a232582ae2c532d3238f73ae3a22efc494fc89e2819ac2364e3a53a4f6403aea33a06794ad22281a,0x289a48ba493a495a5a502a2d,0x283443a5a62ac54df189e1b243ecc953e5a4f5a44248905e7862d2f04648745da5b8efd4cc8744763a62b2aa49043eab9126ba87c536421d415020a1de46bb90c6a5a62a8ce39268c187b134365a6384664c6bd2a020c3d11c6c423b13cedc4ecd5a5a5c2a9a,0x2e34486c4cda4cd65e3a5e34562a43c5a6d8d3e7e022107d8a36804acd25a6c2a16,0x2834487448b448f449344d5a4d63a5c2a6a,0x2e2a58524661368985a5852479d9a7f66f4734aff81fec46061f87cebc3458565b2b7bc87bd3c9e738e384a665e2f9b667d2ae2846612268a228444a49261ed27c99d8e20b89d15967fe1a8dfeff98c4564342e96e5a48c3d5b4c1979a1cd07c1fea452445a4763eff88c452422a433a06394ad222812,0x2834487448b448f449344d5a4563a5c2a2a,0x282c486c48ac4cda4cd64cd44cd244e3a6c2a26]
set_option maxHeartbeats 0 in
private theorem ok16_0 : ∀ i : Fin 32, checkEntry 16 es16 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok16_32 : ∀ i : Fin 10, checkEntry 16 es16 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt16 : ProgramCuts.checkMasked (cfg 16) (16 * 16 + 1) (initialMask 16)
    (es16.map (fun e => RebaseStream.seed 16 (e % 512 / 16) (e % 512 % 16))).contains
    ⟨0x1104,[(55,9578964704625233)]⟩ = true := by
  decide +kernel
private theorem blk16 : ProgramCuts.Block 16 (initialMask 16) :=
  block_of_entries 16 (by omega) es16 ⟨0x1104,[(55,9578964704625233)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok16_0 ⟨k, h0⟩
    · have := ok16_32 ⟨k - 32, by simp [es16] at hk; omega⟩; rwa [show 32 + (k - 32) = k by omega] at this) rt16

private def es17 : List ℕ := [0x361ceb2a239bcf0a9924e1bedf78d90d41fec7614ea88c5cecf1fb88ea94c45df0488c2ebc7a89b624ce150448824ea8cde87d34ea8cda6c2a7f,0x2b68b2de8d51b18a5cca67f492dead59e05c8b764a3b2decd51b18a5cca6a71a614622dcbe953cf5b305ccba462a0c,0x239e17346cea2fd28089c4ed30e42fd280823bf4f14134eec23bf4f09114cbab91acb161ad59e06c8aafcbb13fc477188b16021ec8e7ec748d59e06c8a8e4786a5d,0x3aac41ec8cea3b066e9022ec4838e299e2617f30525324cfc10468a455e1c0d4652a306f4c588e5ac1d892364e81635238d0c7846ea26ce8b85a652bb2de2c0a,0x2266e4ca20b1614cba276bebac851112d49c246de42518ec32470a3052c748de87d3446cba6c2a08,0x2fe24451c3a71564d676c2c0dd4f3cafc5685de9d2df2c25725e58d670d53b2788a5490652decc32784b28c2a05,0x23a35f624ca36b435523efa300aca25dc55052cf26c68cdac6ea6e1ca8990218e9c36958fa3151518c208a7b0af239a8f4306ac688c208746f7f1de1ccf71f3a05e7bde85882377c1ff03dc6c688c9c332810125d0398c3dcec688da5c2ac7,0x224d271dec6224b697544c23eb8fe89d94c34c964ffdb6642d76d75728e29da69076ae710aecd8a56dea46ea26d13cde12df2cced77ad0aeec5425e1aacce994d81a602a0b,0x2fe442160929cff6c7829da7d0dea74b48c3d6a8daa3be537470ea23326e328eda443b076fcf42eef56a4f4f9a51a774f419d335562dc76cf28e4e7e6c07,0x301e87a98c84cc61242798f8a46ea40be2ad10cc5186d2dead75556c6439230d4831a3028c44882446ca44882446caa1a7c2a04,0x2331419f2eb4476b96c55b48a0ce4103d32decc3f96a40afc4d820afb1b239917deb88f454c78d4808b2760608ee079b10d9c5c475287ef1ff0e503cd2b6aae217bd1680ea60c2468b2c4e2c03,0x3414bae474ea2df567db8a2939019ae28570b64ad56241f9e750adbc41dc74ea26cc4ffa370bd4ccf728f3148ec752d1c2b64ed5b93185be700758a9e367eb0533224db022840f0c4845bda874aa35cb0bc8da542a74,0x29205b2242056645c4788a7805fa642bef95128b99f1f9ad4b525018c4f214c26784aa965a5c2a61,0x292043d923e47abbe95e3147025eadb22926ee8b5ee8dc5fef4e389a21e8714c3413b4ef48a5aca99186eebe8abb31dc1fece161d22889ca493f89636389d6531e41b3cf8b6dfeaccfa5c2a83,0x29cc58f288e42a5beb7b0592cc5b5779d1f90da48ff38b70274d950df0c874b68ec2fc4e5f81638f28ee51e30b68ac33250588ce4e4e465a782a49,0x22e609dc4d78f8d4f7fa02ed5e48716b2a2515f27c7010bd2c8544367caf3a4e2148d504010e7e8ffc716a5d5a590c0aea34841970591656cef41cd6dbe4d1f18c33a91a4de70d756c3c33d84ec53957932d46f5cbb7c6c5b165cc931c8bf705decd75ac4e033e5ba52aa0271f5d0203f77a6d750c34cd95d70ae716ba542a85,0x2b32c646b0f29500fb156c823743505bdec7caa2d3062ca297900aec81da0dca2c84b0fa47831255e8f69224adc222d580567daa851858089b0a7d8ae94e5097c4929ca4a965a5c2a50,0x291c5fa25a9ca9a474eaee700c42750a6cfbe68abe2162550291f24770fbe40534dd2e1a748acf728e3158ec886063b6e7fb104a756a67b91352a82efe7226fd421f04467d8b54ccbc9a9682cf90d17c145305d6f256c25126cf8ad3a46208b50ec45de608ba642a70,0x3bda87b095751390c5af7ae0eb1a76216c150228420f8c6c31f58d82cd6a00019705bf0fcd96317e8b4d71dcb4564456c4fc80c2d2ab997623b028bd393a2b1628a7b72a02569362bce646e970e0f53e2295990938fa7168cce744e6c5a742a5b,0x29204d5e8243efc990ad6fe33a5c88f082a02f632ca65217c22c329c902aea96ca8b9eac26f23a8b6826c8a2eefe11dccdfa242ab0b81b5fe6d6a3b41edcbcade0539565b236406bc326c8aa03f788b9150cca0e5a5c2a94,0x25443ea8862f48d944d9a42af401d0ec3b4a8027b9098983289c24a064eb4491e42e2fb46b489a08e595436a569eb0207cea612510d004da6c2a4c,0x291e42084640427a127ac6acf252c207c67a585474ca7a5de36ca14b2a55d1795d4c273a57058e53f4c211d490274d556fe9feb6d6f3d94f6d8eedc54260815020a662edfc8f24cc4534dd7a28814b5cb661f83a4fc26fd1b1771a30c2fa2016f8cfa3052b508da602a71,0x3bda87b09575139035aec1ef2a5751652cecadc5e48f554f2c70448be24d7110a9924e52d835dd11641fec58e458f384cc3246cea7d480dd984215a5d04b19a18f38ec6e130d88ce9646a914b70271654c61de1da9c51c4627185d0873484b8bd4ef803f530f38ec5ba722c2d050c2d173b47c2227211709f4672eec7f4d918d10f384da702a6d,0x27b77ff0b6a7addd35aea96596f8991d4cced0f2ab5588b696c2a48cde52d1d54c3582bc678ea8545baa4252a6533f44b9eb692cb623054788aa1247c45bfa427e03692e63e087d524322ce88da542a63,0x291849a049c24eb445aa1cc6ef08b0bc295d7690d713e0225e85ac461243300d008da6c2a3b,0x3bde50d44b6232784a854576834678ca7c448f6b8623e09fec16e3b07732d18ec35c4dd8ee8480417119aed21a5a66eb6f7acc4d97e9eca3283ee44ccee824b2652be2adc9da20079ca27ada78ab94a2ef28d496c8a2c92842a27,0x291c455d13902c3572cef50e88dbacbf1beeb414488278ea7f2123e8db28c43be6431ad5e8adac3ffe6390d592e0b700528842a25ea2aa0881f150796a3e26a99af6f1a7b6faea035763bc2e9fa2445110ac0f09b4251024cac3688ebf078aba9d657fc994ee5b351588dfa65fea5bf2424784a4467d8b54cda642a5f,0x275e5b26596e4982445a80f24cc37106940e81b224fa910227e64d97e9eae7d2a2d448544e1e46529981487d2a9ce43052b508ca03a602a4f,0x291c49c649e84ae6a4933073ad02635dd054f58be45d6d156c65299a918812aa12424b544c861d0ae4211c510833e608adf0c81f8bc8ee45d0cf88da642a3d,0x291e46c3b8b6dc5603578c4d4b1cec978571beaa3b3f304690789ba82883d87a251586dabe3b55d425e0ef18374328bda48be2c9bb05c16420c46f1a46d27655b2d012c45d06c8a7ee5283a602a93,0x277a39c326f28b31002fac329ae2f5df92b712c20166a027a559a80ca9a849ca4a304a965a5c2a3f,0x2d9a48a2d8cc37883576d608f8a39b946136cc5b58beee98b95175beea35cba7dae86e2f4493ee8c2d82603e1ff0d8db490bc9c7c265ca97a522eab1ba278792afc8998ce0f17e28873c4e9653f62b548c80a1428b50ec202f9532610a23ae864aae6643801078189477d5742718423f05927a3b38ed4c65bd4391e429ec8e90648a26cd32d8ed052ccc4706a81,0x28b00e67b45ece85ab3d99550aab752dfea4da4d63e25c3e34c252675ff68509af9c5d8b2a4876ec839bd242ae0854a25ae66cc21300b76c8e5dcaeab66fdc9beefa945c21eb3c1427ac897209f3c2ea714911a1bd46a82dac4e33c4c37ec88dfdfbd2f1eeee8baeaacda21db9552936a23002cc24c06c0489aa5cea9611629d2eb3c5c542eca26427723aa890e445d8bf3ea334af154e6a8c920522282e,0x245130c2da5643578d2177b9b261489071cb5daad9a367f0f1d89ae58075f0b50ec2bfd43d234dfa72601feb267b7868f049685aa5c2b41009d66355661aadea0e882079b24ca92856b5b095578c6d97bd882298c23f1a7b491ddb0892cda91c2ea254665807658b50ec3e85727caa6616ba7ca1ca9f08e4247d66b508c524220ee8612a35c481e169318562e1fea2c57bd075487a70e2e21ea5c3dd952c2fab0616b436a66ef2cc4c968162d8e336b8e926900c81452e259e43578e6b2d22282d,0x269052cb1d4ec35be754ee8cfd1b382362af142970928c24fd54798a2230b5024fd547f3a20feb5022ee2889f04a124250064b0a033ade1b224fa9b0227e62edd2c7cca7a054f04e00c6f63e087cf224ce84da542a52,0x222a4785b7c7160190a54e500eea243633a51399445aae1841dd350eef4292c17092f886df53a64d788389b837ae991d50c480d1c0f6a39cefc94ce355e2ec348563220458141c440fd55901829eed61c23478403265aa6a2c6e645c5dc9858f2b4578311488c9ac4a125a542ab8,0x2d9452ea5df24206424fa89106e506c50664b16a24faf410d2c231cd1f0ed2ea5c224dee8ecf99f8bd54e6023ad304252d8d05cc9823b0871070eb27c2a4b,0x291c49c64a0a4efc45a3a642a2c,0x32c6543b41aa969a8f89aacd0ba2e9bfa5c0042a81cec749028490b41b220762635c9104c4854475c48360748a2299fcbc24d154c7c85bfa47d05cf6b5ef44cd2c65c005bf84da23b0871074eacc4806a39,0x2e304e2c4e2a4e244e225a7c2a37,0x236c679ed8863c5bcee5b25cdf3da614a22a469e24f1b79f90a4ee223a62b042c042a2c1c4b91d52dd3fc0c5f0f290052524325053955d734ce7f8792c34822c67d06d22ac9f90194fbb6527e578311488c9ac49ce5a542ac9,0x2d33ac65fdc3574c8e2e786b74ecce513d49f154ce71cab6cc28c4968516b2047c56c23f22761629e850a4d250a3a90f05af4af4854e5aff76f6b24806bb57d64702bea3f3b1c765a2e1616f2a5b58ec88121b19aad507a848ba7b491ddb089714303c2ea37326338eb162656716a650bcd061220cf950769bd9ec8916479d14e9dd4c48f225fc81ff05823bbf29a32ea2226b805076701dede3b2b0a3a2d709e27010c3a70fc83e8bb1ac4f8e21ecc238cdce445ae85aa599895a12e4423faa763e6748d222829,0x29ce49f04a784a9a5a542a41,0x29ac49ce4a784a9a5a542a30,0x23f8a683d786084ea3f8a6dec42b161eb127b72cdec47ab28ca580e8436d2a5b38ec8228bc7e84eb60617556850b1cb0360d3064e252e1f821ee61110dac838ef8e92ff683ed6e602b1277b000e5b7f3eb9b03f8a65b96848a48731128d2c65bf845dd234386752a5223bc7900d108756bdd98183e70c81456e6e06e6a8c3f92791869a71319532e3f8a6dec43181a3aaa22eed5a8cdec5bd5ea3eabda2338cd2cd222828,0x296254a75c3b66f29b6f5874283282260716046a2cbbeb8bc5c9918f27e49a6427b90ab771552c9a65fee43bceadde8f283cdccfe2e83d7863fa667a69761d8ae2608170203262fd27ae9ef252cf1e5a602ab5,0x23f9262b05fea44c98fc005870c4d242b045a3948c4c4e390eedea0e883adc0b880eb8ea1a6a611792c6e070028db9a4a9a5c3e5f45877ed6c0643c2a1fea544649cadc1cf6b9025a5baabddc40ccf4423ec228304d38f32f6142a21ebb8a55414808a4f6420af03197bf1fc3f91a2164427f08b338fc85f5bbba2e1fea37f0c231726854c29ca63c4663bd2b80684ec5064571784ceedf080aa8bf929b178ec936a22e6acd222825,0x291e496249a649ea4a2e4a724f1e5063a602a82,0x2bcc5dcc42301cd2fb8240fee43e223ec2502637c2703f997ea547d9aecb5ac6029ea254667e28db24a138612b2a1dc4ec8d9249d3c6f21ca4148b5acb677cc4e810a4c14b9faaa865978cd9d3c003bcbfe919fcd3c3c23ec8a6a1ed7cb1e30e808c7e460eb833316f079d0c5024d04d621c8fcb2c59c6b0508f0d2f25caa47d53d258ba4616ada2526a52ae52f25336537a5caa47e222604a91e4f0560f2c963f4b49668c3eca61fe1e986e1031bface94e8948c6122283e,0x23fba63fb263fae62b1f88870812a3fb262b0574a208d0869f2c24fa6373a637367ce4179963858b6bf9fa7027ea610e54ec8d924384baa8804f482276c8af88a1458a7021ea373a678e31a6768714a822a481d19f0c9165c1c5c1a47db708c9da8716b399a93556b081c33cb5de5f017dbecef78cd924d9c5b264920436c6725d7f8fd1483a5c701feab5608c2246786e96e7e2e9468188db62429126f580f41e8ed924c583592ae6f0c36f70a7488eda31acdce9811a16ee848a4c5669008d5f0c602083a]
set_option maxHeartbeats 0 in
private theorem ok17_0 : ∀ i : Fin 32, checkEntry 17 es17 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok17_32 : ∀ i : Fin 18, checkEntry 17 es17 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt17 : ProgramCuts.checkMasked (cfg 17) (17 * 17 + 1) (initialMask 17)
    (es17.map (fun e => RebaseStream.seed 17 (e % 512 / 17) (e % 512 % 17))).contains
    ⟨0x1104,[(66,0x220a2080484890251)]⟩ = true := by
  decide +kernel
private theorem blk17 : ProgramCuts.Block 17 (initialMask 17) :=
  block_of_entries 17 (by omega) es17 ⟨0x1104,[(66,0x220a2080484890251)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok17_0 ⟨k, h0⟩
    · have := ok17_32 ⟨k - 32, by simp [es17] at hk; omega⟩; rwa [show 32 + (k - 32) = k by omega] at this) rt17

private def es18 : List ℕ := [0x23a35f624ca43a6b552b35672ceb97a2ba319052cf26db0cdac6ea6e1ca89d4158e9c36958fa3152e18c208a7b0e1d8074f4306adb08c208746e20a439094f91f3a05e7bde858828f681ff03dc6db08c9c332810125d1b98c3dcedb08da602ae5,0x27910e7b1dd2b34c8c18f2b96af1936d05823c1922f71038c4874288d206a7caad25b5b31b087f252bd48329c48ab3310c10d751411e8acb530d390ad3606c265e0b13aef04d53b27c8a79f5a965563b03a8327c4acc4906a18,0x29cc5d30c8e42a5beb7b1d92cc5b5779d3910c88a986f3df7a02d3bdb0df0c874ca0ec2b86d60a2639110e5f8163d30cee51e30ca0ac33251d88c2ebac4717c2d3bd50a6d811f12af0ce9591b5fdd4ee227f4cedc8ec33251d88c425656cf716ac55e045b3111d84da7c2a60,0x2f604ff05320969630ca6f0ef634fe8c652ead623b877f4e47a069114cbab91acb2f1ad59e0708a4aa964c7b355681019e43019ccafcbb13fc477188b2f021ed963120dbccd59e0708a8e47c6a75,0x25f5d1857933f1802aa2621ee4b5221266eecbcaa27ceb0fae42a2f1b31f5401fedba49ea96ac23b23e346aec963ab23e510b2cb0a42050c383a4405fc0daea9924e1bedf78d925c1fec76150108cb0a447bec65d4b00699b62ba3c23f175554adbccc2e6d29b4dc40dbd8c2ebc7a89b62a72d50448825010cc47113ef0c49e22130595c0e21f5e87d35010cda702a99,0x26e618413519dcc7dcaa21ca7fb273091b1e01fed8916888a7589703ef229eaf51117c888bdbee68237b350237fb6895b65c35b53067daab6b3ea8a21027cb6890a433c2e8a35d1ae0ee8c4d051a09d0432b3ac936a230f6cd05871b20d2832238d058776fdbec52238c2b462088cb5005c54f047603b2a54043534dd1934d22283c,0x24e18fa12db8616b2b0c66094ea4878287fce10c6529421eadf04134d310f295ab85f39e60ca3b184a8aa2b49d85c394c3c3ac2077f6e60ea30684a8a2cc40c646647e20b7633b4ae286233ec299a9a060ea3b184a8a9913881e2207dc2aa7bd038d0cac4aea4322608a27056305e7684b8b59668372ff335f6ca08341484b0a48420873495732e4322608bb51a2c0d,0x2263f1daed7835178c32f29ca71b408f4e99db5e0d5bf6798a6a46a264bf5174da3d08aef115174c2613aef59ce594c2e87b365490c7735281fec432231726905f4ecf19896f2c2830e4e21f1414bae478ea2df567db8a293d40dae63a38a00f729683854f623ecd1bc584c9ced56241f9e790a4769ca6b20794a26cc4ffa372454ccf728f32d8ec96249e436aa852367caf3a5c27e2550533f44baac9d2d4ce31f244cc3d58a1a238754a23b012678eba582a8d,0x2a3a56f85e7a57bb8f13ed9f416dc9cd4ee7dabe47d2be904245a645c47c8a88245ed754f4d8d1451a2fd3c21f047106307c4aea3d67961090ccbea5a602a79,0x297181aa9556ef34457f409d123a418192f165b78bb62b757512df88444038944608cd8393c70f2991eab73a8b2f2e82f6674bc19d963643e21ec5b60908a7846913a448894c33f0c882e8b0a45ee567ca76ec3b80807bea836865299e272912a37a69e14aa772dd5ef0e70ac91757da90ea2f8c3f2312c0a9e2ba3c1ff03062dbc8da5bf89908e6da428e7fa348e512da702a1b,0x2a3a53679b7eca4ec3daa62ed39173e4dcd4d4b8589ca0e7135cbe07ca4a35a221e86c06d32f022a39304f2704c4b2f144993752c23b23fc80ea4b0fa4620f33b888f9555d21ca86ecc024adc222d5805681aa2681eea86cc851858089b0a818ae94e6240dc92b124bea5a602a67,0x2304e65bd8896b0ae754c7750b8fa151b4d644a21ea257938ba7e894a76abb8d96cdc0e4e45f3c599ae118f649cf480cc8d96cdb5c9bbbb4b57cb6833e2e17d427f2dc24d6afb73bfcd28230c41fed507274d4890a2b45eed96cd0aa90b265cbe84baa4c247d8c9ad974c8b248b24445d15930f0cd978dc48ab34b1590c456a342aad972cfe0214e7e78f0f2d961fec20ce58eb42b3156c2fb15ba4aea2a894413daf7ee5ae8c6a627ed657e7e4aca3b3d51a8d2942a03,0x2aae3be3c63b84538d4aea468ac70ccef34630c2b55b7547b2a04b6e7614a8e8c32a67bda87b0957513d4c1af7ae0eb1a7626a7d50228420f8c6c338d8d82cd6a00019769c047d596317e8e8f79f0b437b6669e13650c17538d8c62a42d1404c8abc7b233a10870d2a7b22d2ab99763427d2483d3a2b1628a7bf9c48649363132646e970e0f53e27f4d90938fa72f8cd04a420bdbce53b701f91921fed17a0e0f257430231aa067d61427f28cee085d020ee3052eec8da782a73,0x31be5f8dfe0106ff660fe5910e25ec49254b2d1641d825367421efbde43622042948b52a557245f59968b787d52e3b0745c70ea789bb96b9724ce9b10e21ecced777910eed761ca187d4ce5425b3109eeb034f65c0a3b1b6392dfd523f4d5c7eceb544baa37d1250a324b4af39628e50cc4467d89572cf7555583172ad025b7a3172ab0e45350800ecf764a42800ecea1c14c72637ad3b51a2c09,0x3bf242b104e414f626afdad036c207553edfc42fe621ec4872948b1d24465e39cd00794abd7ee66aeb44b6a76be84fe6cce9b0fe68d968c5278ca8179419c591fbf04a1febb0127c198500a8351a1fec307b86b48e4d190a6e9e4c958ad50832ec97fe8479cb3992489d3a83f44bcb0575cf0e790b0a2ecf23d88d095aa79a464224b0a2f054c39322cd2477a1419d8954b2fca94fdc18e4b8b1a241010951acccc471c88a7207,0x2f03a2cac80df8c018e55b86558a770c25f3a2f0e6c696a4d0a13febc21f70f5245d105830c86f0f4a4238a7bad041508328a504de62a0f2690b5538d0ddccc3dd0872c44e1e15004225e849ae81c66156046ffe225e84ed00db38692b1ee51e84317b42670987f6b6e2039d745e7d4776c37ca68b817e72b3d37ec23e034222de845803dcaad242540990266f4f7b32213dd50432327c8d2902a1d,0x2a3a4559e1bf41e48d829fd7d02ad4306d89c30e4f37f28641dec73c2365f4fc7431ea41a75d288cb0519a7f9710cf6549dcc2e61b17ad8274b45a5a161d2288237662e609dc4d7ff714e267064973e22031b50cb9243f6a8656e48f2275b20f374ecb125a55ee3c067382a6653e601ff3cf8b6c24fe0d1a602a9d,0x24d0d60ae5d5174c24ff1ad4e796314e21789bc7cead7f3579516ec43227263769374042a310309e69074ca1cc4bf662a48cde52d36d4c3582bc67cebed85f2045836043d1c9e9ddf2d821eced0f2ab551aca16ce6230547c8a962427e037cc24590d8d53d67963088cc88dc76c8c8ca4456627fbacdef7753427e03692e64c57dd524322e388da582a7b,0x2f606cd70e4a874c33a7ec4ee2d8bf16f3703ba8316fef066194ee8cffe43db50e6e5043ab0d1726da56fdad457da3f4a64a4518a826550b040be2ae60cca3246da427b217e0f82117d5032ba79150d1ae9fc192ece2305301c8d75de04a76cc26951d2a86ec890d34108f86493b48e0ce2be586493a4aca230282a8303a802a17,0x234a3e2c396fcafd8cccdcc8c7908b5c863cc260a72f24ae12512f53f0c4bc5464f130c42fec6110d894cab164b3a42c93172d35e0b40457e21ec224e81549246b8e6deafc25ed4df4d7e74870d55a446bf741050c482963fb0317d61fcc1cfd863c21fec2140832dec2d07487ccf8874a44727fe28205fe39322c29f34c251655314874c2eefdc3a566cd3a4a2a0f,0x24774b7f870bb51b8c25e2401782b858c941fea2e826b661ffefa605a3a032c25f29a9dce4acac6eafa7632d8958a32282bc1fb70e069ca52a37bde7e783237ac7e33e84c4b0be085085351acc216782967456698a3609c933625a2078d663fd64aca5f0cdff5b40a747f51a21ec24d04a72c27d2b4e9eeaa908477e55f142df4cbd902bfbf6f9ae308d5c6b9ae355fc6df51a27ec34cd9a8c66e615fff72392ad881c7f75551bcc26681cd47b8a6dc2ad681e1ff44ea95c41fd2374cd50de655c671754b5257e91e7ee66b0e5ec83c71754a29f226cd3504a692ad50895c68ea7da1be064b0ad50893068eb65c196bed84b4a4419ab34ba694a7da1be064b0a305255468fb88f42e0b,0x2a4e473d54966f6822369717b45cacbed9eb22ebe1fed04a440be38ca4ccffe4c35b10b9eddc5f609421ea3d2ab1e255a11270951a23ec763511867af83172b91355d2dea2b5fa95abfe62cbfda32f2cd4820151acc33244a8a5096c72dbae7c9f6c9423ead84b849d944a8638c6c202fcdd0530b1158db18c042bef6da45232e4c7dac2068c509e4a8a5c5086b2e1bea9302de4c7b0c42fec4e86685989ea7832e958aa6365af78a3a3cac9421ea5fbe013340be093c22a6392bbc29f233244a8ba802a05,0x2a3e4237a62e609dc4d7d3794f96257fa02ed5e48756b500515f27c7012452cb165e76451f662c62a31b95f014e126021ec242bf21f35a43e4b71e7427eab271ad9d198044844a28bbce25f22aba308ae9c756a3bea295d1f0add6c37b662b4ce11cdd4bd2eb8cf75dd81ab8252f41fecef41cd6dbe4d3898c3eb9fd3791550fa3c9be597e5465c35992d46f5cbb7c6c5b2f5cc24cfb87bd0754a59e54cecccda582a9f,0x32e2cb7434541fdbab904fb9b87fdeb1dc2afefdd2e83be3dce4f4852b66ebb22b8cb31e33dc474f097948c3df7d78602a36bd1d21df622b228e0b51e02a2c1508e32966cf4faf1cac29c7f251b4dda4d24f1c4cda8e806641feaea3b1c265c33cf227127d06d22ac9fd40d4e34843564f9d8b032d8ec2bdff016956acd6da145c025f820d63fa9558c2e487d83e5f27cf24421ed3825f20474e87d6d2450c367db3083821039502b58ba64cab165a582ae7,0x2a3a4aa66a31af5597ff71aebbbcfa26ca422a39706747ed01842f4bf2f3d3051280b63c820833748cb124b5a58b7e30c8690cbcec4ca76ec2dc6634794089bc8ffd6c88be64f58017a9817caf4ae00a622de83daa6218e52affced48660c90cba602a1f,0x28734861466ecd762aa92acae543d873afea938de7643b4ecbc7fd74a938c7aa3f8b3f8c1cf620c3c1ff0b76b00ba30ca31029a7d084531b569b43b15a43125a2ff18b12baa76bae0c270d33a1ff236e58014785ddd4292efb8e22197796b0a9ad5bc12608c96642fd7314692f52c237a6dc2436f6670ddfde570a92c6e132608d06e437ef1b5c26e554c9a7f727ac2482e55ac7f1c093342bd293024df0167c4d617b7762d03825f05997c2cfcc2ace55ac3c643b0a84c3fd51e1f304bc312b9b0a12c0862c75ef02d0cdd1c58f9d4b1b8716ee9cd110a84da742a86,0x27c65c0e491f932080371ad722cbe221f078264b2156cb23ae2a21ea971484e2a52af0cd6432e7f5565a02e3ca60621eda86d779d6a392d4925582c946854a4c1a30c875026366262e6298c6ca0240dce91a3129ad0e5b94fb0c1cf990221e84872908ac19f8c7126c4030c87b0361c1b1241042e20a9dd0eaa122003493d4dc064cd643cfb05cf653eca39ac6c6bc4c9d1df51b8d479b6e2c9e7243daca5e82b6f71097346b82c6f9fb5c6635222be84b25836d181ee91aa5425e1aacd0014c3e3a642a1e,0x304a47cb23f4ca4ec356457de7c348e1132b7fd3a58e253e7a6a4227c20cca4ec33252708cffe421f9c6e7b90cbb0a2e21eb0fa44a92e7b20a4ee84c5805d396f874e60cc356433252708de724222273a55d0901ced2363848096301d6c2e1ec3d3a4ce509f2708c2da262eca700e295919c86253fd9061c433252708da802a4d,0x22953360cb8474b92d5ee2e0141f227ac568711d443663791d39312262bed7dd6acc8ca21f3b87544f030cb3b0de0da604aceeeaeaa24ca5c5e6e4248a6481e7a083a298d0952c564d15bde92be9dd3763706118c2239e880ed221444b03dbbfb3b3d81712e5cc7a585478ca6393a62af034de70d59bd24bf6722c006443befcf343f92f634a2bd1550293a15af52ca2bad9909a2291c2d278f045b4c20160d58fabaf7ebfc2f28e2ff0cc57133e261192eb53b89d4f6d8eedc542bd155024ae62edfc9094cd0fe5a642a8a,0x2a364a5a5e6e4d5d75c7eb51c52ebd3d1c75b389ab280c8512e81fecd838cfa8309af104585cc43b1c269d9710594ce52e8ec2484644784aa3e441d6698fa63b6e7fb104a796a67b91352a82efe722ce7021f04467d8c8ccd143a682a89,0x2a325e6a5762424ae63afb13039a23eca5ac2dde0af243f8728bbcc5149447fe0f48388cf6a84c068da072d763fabb12c98021fdffc3c87a55ce80cab0a4b524a3a4a5e4b5a43300dbc8ca324b7f619e7ca5d2bf8ca5c446ea62e2fb46b48c75d97d54356569eb02080ea6da510e504da702a63,0x2b164b3a4457ae08bcdf3ed7a86e7d2421f4a8246b97a4708a843ac9c1ff229766ed2a5fb46b82c019702a5f4156369c6cca9cd386443df130f29d86c84ee6423ec9a238ef67e6c852abee5a582a57,0x24c204f422031b50cf89a225f0cc24202f8ac50a8425eb8064751e79c28e30b6716aeead28425ea6dbf64c948204ce857b9b5388cf6656e48d2aee4b12446c213ddea6bce06bae43ff89a1444a836d80ec19898cca5848faf206ce5b1d834c16da21d59fdb2d0032ffc1fedb91a350bd62f582e3ae35e1d16eafef38cffc1feda490b20eec2c0195150648ac43906f7b5e852abea5a602a55,0x2a3a4a5e423766238e6d5e8243efc9d4a96f4ea4aa22eefe1374ccaca4b5a5a602aaf,0x3e9652dc423b50aedf2645dd5c8004712aa5c5151ef325df485d2bfcc478a65eea5336c55f92424ce70fa42654c52e50ed3e704be725f265f924fda50fa46d2767952e512c45d0708a8f655e3a642aae,0x2f3a4fca4253e6299a7a56f1f7baaca54d55a557e560e42dd8588b286527e4c02cc4806a69,0x3526446e6632f2e88fe0f4eb6c302666e4b97eb06f17775541fecb96456544aed2d5264b2c4eed5205d364cf2f953f745f7a4790ba5a47f12a3a5950c81ff22b7e3c2c018d12624962496642299fcbc24e654c8f4433ba633b462e784bf7448d65cf6b5f0b4cc7a9a734d7cfcabf400479cb3538ef8ee822acb7d751eef6c6921627e83dda68360328a3cf03862bc7f7e3c8cc4846a4f,0x247ae678e31a7e42814accea2771ee260e81cb2a824a7f5b69163171bd177ca1daf9381829f603171a25f03054866f81c9485e4a26abd08f5a63c34fc9c8029eab1ba1e87d115692dac46ea708c5aacd66680ebc9e4c62445a81094cc237a6240a626c664d97e9eae812b0fe4ce3a642a66,0x2a564ae64b0a508e508c5a702a51,0x2f364f4e538655590fccaccd47e550e557a560a42dd8608b47e4fda550e5adf8e460caaca52304aa32882a43,0x22124621226211e6689aaf88c7d6598e46de261282ff495b9349f58e9f6865ed45a8c7d443dce32857b8916a589dbdc945796107089c23ec65ed2aa8c219f53a159c321b8c23ac71f242a82d4f321b0c3442890ab046dda90ca3442918aac2283adec67264c2a9021ea790f9416e6854a2c243442906aac2a827ea74aaec5b9adcacb1a6f2065b96cce25f0a44c32d43ecb8fda2c37730b3eaae6033cae41223ee5c75a96ed51b2c5a933826ea914bf0a4d89502c6c092ab243fcf8e2a2d222816,0x31e44f5e42660b51aad00e0f5d9ef7ca8020199442720dad82201b3322b642c23439297c5239052a8f0d51b4d5966836fce3eea3f70f567c9c239297d136a24f20cc6feea3f71a1672637a32239c761ecb6946e4eb036e509f51a8c2b4420f27dff83550e2c65774d3d60d0886b0b342c22ca902439297cf2265f672637ab276671436928c6f3041064f5a3e2d1774d37b0c72637b32c1b17aaab0886b0b342b442fb48c84aea27f75928c6ed1a3172a3001,0x2a364a5a57404246671757e3066d302f84e21e82d9664bf669ed6cca018be2fb3b902886624833d5723e638835763f27ceab788a64e5cea386b0470d4f752239c6391c722646f4837b6646e6641e66289668e24826a27a9d657e21448f05b352e88c23a0623e87f6c4247c4aa3e44467d8c8ccda682a77,0x2a5a4b0e4b324a3e48464b5e424c8c4ca3645f5899172472a4666d826538d0ea3038483eee858a833e648a6de445d0e488da682a53,0x33a571f6659a4fb5a7821ea4a58a09d3932679ab345c2ff93e6c30654d05d24503566bd67d3c4d8fdbee68f364a2e56517d7ca58cf143a2c4e09e9250c45f6010ee837f76d21c26b851ce83625ea9e22a9f8daba5c896a3efe3ad7b013c2fcc3623eaad1c3c67b7d1c89aaf36485598249f945024a86a43629ebcdbc34c464979403761001ff26df70668c2dc7adf6ca3f96801b1124fc43a1feaf36437ce6422e869f931343baa48146cfd6cd6ce54de5b63ef8b8775493077cc51e42f5c9d1110772c4608ca688ea6122283d,0x2a3e52bbf0203d671acfc82376641d6625003ef6202b8cb5037b6652f5751e8cd142a36bb1446561da10862c8ace4af24b5e5a582ad5,0x2a3e4af24b164bca4bee5a582a45,0x31be44b27920da3be695ab59c4c29f26f83172b104f1ccd7fe652a2b105b0bd8b1ab82c62b4fa25f099cb82f1c444269c7006623ee202e7a04322648b47c45ab729df7c381514f2ca23ec2eeb2b710c954b50c5554559c4399acd895e4b4b37bf119464c3172b70202e7a04322648b47c4277155662539a2b62f3b00942deba04322648a27997126f90656b3f284a8a56cc357a324b4a551fc2f2fb021065cb59806cc17db2cb6dda293d7aec654a331c3172a90279c2964aebf2c45a3b0f7e6ecf0fe5e1b51a2c0c,0x2a364a5a43a249820edd773af8823766fd246360b3038b760b6014fa27e9e5375fb63a04e5e81734464231aaada011e758b16febd8804c93a14761fed61da10762c8b0e50da545843ccd91f2a44add6c33ac757af55e74ea202e65d9c9664cba682a9b,0x3e2c81d02939e4f880955223ef44e45dd3fc70d4fb2c23767efa4ffe4a2a4a4e511b2184a26a7910533884c8664b2c506e506a4237a6239e6240a7c9e4bee511c5982e6d6eb87ae5421ec36804ac63a742a62,0x2a364a5a4b0e4b5650da4a384aec46de434e484da682a41,0x31d6476f75d1ebd93f44a3172a21f17534091313136d6fbcee0e427ee2606626026489c948a4876c4210ceaf2ff0244e08eddc0e6af3a7e3042c4a2dea78844fae850a2616746c5e8c4a4c4260662602625fe62042944a26166a4c425fe620204946a5abfb197e6afd4cd9de762424dcacb88421ea43e669b2edf082928421ea22cd8a46839510daac1243e27eec5f0e5ee41951b6c636e4a8b2fca94fdbc144b8a25fa4da91da5c8703188427ea6aae555b824b4a48ef437dc7177088957221ee74dd28dfa151b4d2ab6620a950a4edea59413717db128423ea4de72b6b099c5623d5b29a72637a2df22765920b6afd2c60e2a0c04,0x2a384a5543fa9b9cf6832a667e9674b3fea82ba86f02f3a6c3e4c5e96c2022a527b0b307ea3e03288b250941f0f10441bcb1561d244026538f06de4306ae488c237864a1663944a93ff28fc4f7c7065c3481ff226a6738646a2cbbeb8bc421445914da4aec427b90ab772e52caec4bc9a962ce490d323f612dff44e498dd511dbf7d7870d59b73458488b6695e27727c6c0dea65c0f9526ba87c53642d2795020a1de46e490c37b8686d6698166be92cf8eb53b899445066477a67a69761d8ae2bd1570243462fd27ae9f0952d0fe5a642ad2,0x27ce42372626367e664ed665a6b33bd0c18c262862b39290aa263468f44cde4737ae0a545d8eef722a21eccf68657df938e204221e82626750da026be912b06a4a384aec46da43e24467d8e54cd0664363a742a1a,0x2a5442616626106260662600620489c948aae44b2c506e506a4ffc4aba429e0e550c80d84b86537ec4399b1d924e906d84b85b14a7439c4bd92bc44710a257ede2151b8cbc791f4af9a77f751a1fec2db85c41f858d8c4561fec48533d68e32f2da824297fef01a42074c3a4a4b066521a742a08,0x2a284fde4fda4440e4eec823767e68595642484de22e8150678cf364276a74ffb8a0684fd61fec518460230442a8fd64518432643e60bfadf0f48223634151a948951108b3d822fe832e43364509f3088cfce5a842a3a,0x2a385e684241e70fe4bbbf1893686214457024166afc165cee846e86c18072e15a6013276792a627ec2bab6ffed63e34206c6c87a0b21633ec23806288865284c77828833052e48c2376646e8638c46944357c22bd15103dcc6290e1d6f2813197d909423ec8ac549255888cab7c4bc450fe4863a642a42,0x34744822287f28f1a3c7936ddbee68f364f364f4e44c6a7178ae2a51475883aa65a27e8238e67422278f59bcdd5873a1fe89e7509f97c49a8cad34e3611a31e82076a5c8d9565f9e5ee242447319ea283f4c7a26110e026caa30451644c7462944745a50583dce41a1c758aa305f9e48226612368af3648425fe8576406570e3bcaf3e4a384a5bce9eb9418936b2ba21ed597dbe7ede5345f6ee96e88c8c5204a2842944715c5c23a4b87cc5c7421ea8a382841abb1e474a516447eeeae26cc6122283e,0x2a5c4aa44aec4b344b7c4bc450fe4aa3a642a54,0x2a384a5c4aa44aec4b344b7c4bc450fe53a3a642a9c,0x2a544a9c4ae44b2c506e506a506850664a23a742a50]
set_option maxHeartbeats 0 in
private theorem ok18_0 : ∀ i : Fin 32, checkEntry 18 es18 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok18_32 : ∀ i : Fin 29, checkEntry 18 es18 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt18 : ProgramCuts.checkMasked (cfg 18) (18 * 18 + 1) (initialMask 18)
    (es18.map (fun e => RebaseStream.seed 18 (e % 512 / 18) (e % 512 % 18))).contains
    ⟨0x1104,[(78,0x20220a2080484890251)]⟩ = true := by
  decide +kernel
private theorem blk18 : ProgramCuts.Block 18 (initialMask 18) :=
  block_of_entries 18 (by omega) es18 ⟨0x1104,[(78,0x20220a2080484890251)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok18_0 ⟨k, h0⟩
    · have := ok18_32 ⟨k - 32, by simp [es18] at hk; omega⟩; rwa [show 32 + (k - 32) = k by omega] at this) rt18

private def es19 : List ℕ := [0x23a35f624ca52c63553feb12ceeae325c31f4dd052cf26f08cdac6ea6e1ca8821f59909c36958fa3154818c208a7b11f8f4e0f4306af088c208746e2bced4decf8331ec3ad0ebcaaa6ea2efc425f03dc6f088c9c332810125d3498c3dcef088da642b05,0x254327d349d0bc2752bacdcb512e85388e4ecbed0b891171b952deb09c25ea21b7867a09e9642f8e22997eca18754a3cca089f06734a76eb874be14b9029d8a33cb504ff4fe62a1753334c4cbae5d70f05f76f07cfbc25ee59f2e9cb50ce7c5027edb88c414b53771a30c4eeb6c96a60e8fb7762c0a,0x227148446f98469a1172e01f505c988ee5d875efd8cd3d251fbec9a8074f7778cfdec02dcf751fb93801fedc723988c86c2d2b0ad69074004f6b280749f4b8ec24c1d75df3315f6c8fe67b1f18eed5b6f663fdc4eca636f7768d29c2a07,0x23edde94ee9f7da51f3122ff65c16b623ec43fb1beb78edc72f86914aec5ac0438ed8f834c7c684302810b28090f44aea6110d82c8256186fc810a4236b85462c055314b4a7776810bc48ab3312410c793a2df33790c203f7d5d5390d3606c2c18cb037e7f058accab6ca080eb69e507c735d4f210c69d3b414ac32804acc4946a2d,0x30fa51465c42492e63ea4c56882ab91b02fd28082f4bcf0890e6e6336cdafe6221e86250eee9720f242adb60e22be86859d7661a2f4bd519d2437fb91de3214901fed59e0748a9c5e20c63b07804f83e227e9824d07040104345b5fcf555e231e9f49b0bbe9678dacba149025ed963120f14cd59e0748a8e4806a8f,0x3146520bafdfa4d4a2f5f590fe07b7962c55396c9d47ee4b2839fbe07e0df421f24530852e65ec77cd6223e8f38555a1a664ca400cfca7c2f4bd3034a37feb69386daabaf2025ece76a44aaa33a46a2a2083697dea0686c7d60f37bb8f13ed9f416f21cc99454b525018c52114c2dd8648b4dc4cc4806a93,0x2b564555fbbfa1773696c8991ff7e3add439a17b0213385181b5f4529cddb246e970d084662f5f590c5b5779d5390c5b2431d35b0a01a7c39d161a23ede88056a0c4c65d2833b7021f0df0c874de8ec3f04e5f816221e40f0e92f6dcde8ec33253688d212520a5a802a79,0x34121f774a47e89daa20d1a1dc690a780e47dd25375078d95fdf068ca217b75068ea8fe63b4919e2236cfc1639e8e917ff926834c312c5f8b01d2d6f4860dcef98ee6f04c31cc21f20d66102ddff505e7855a1ec8b514350621ec4078067ee5ac316c577c621403db897a89d507cd4046b9d21a520e8ac25559b4e744b64444eadd10c30b033c68ea2765ca2724932d69ed7dc68ea471523c1becdfe033cbc8225cfbc31ee406a654a60694a2a12c7405bd876f685d6f427ed69edd8e68ebf3d964571a8c53b616f423ec406a64e9b0694a242224da4e2a0d,0x259891e9c39e8f1151af024eca2a62669fbfa5fefb581b89374fd6327f58c4f4a8fe65ffcd2e0d818d0769c29ea7e33e81cdd50c41a7eba775ee9351ada7c452c222edcf633a39e8ed080944305ec2ef2807453776eda7bbcac222ecc5f22d4684f2a4d8936fcd530e146bccfcdc3cf0bc891707ecfcfbc27ee3c6c5643bf37776ca594b4062230cdb6921e4eeaeed42d1debf57778c729b3049c2b43065591d9edd46da1a6c2a0c,0x276a5e6b373bb2c550720c2a94956b8e987a654472a27b9098983297ae428e7fa37ef252c3940ef56bc9e4f6c4223e87ae4276c4c9fb6099cfc221e8d1bdfa04431954c518a82c0f4b028e7bf99afc12c330d6646ca1290d8c6e527ef7c39456221fe87ae427b217e0f8263b9504cf68a4444e3e35267aa2406841ffc476b8169208624bf5917b6430531948d5fb3934870ec33415a0a7ba3623c87abf1f316440f195ad79bd0f14c31954c88cc2aba0907ae595f82c26454d02074c2a24c90f1112304c5a3a842a2c,0x33b796ef6bd52392c79063e116d25dc7d8c21ccbd98cab0b7432ca8047118a6470e3d1efc9b8db04f7e7f693b8cc60f688568005b3023423696b621eca68bbf46486d2d0b2c8701085a3898fe1be51b2635499ac32804aa80576834680cb692ae2a8a4895b5e22e4ce366e582600c1ff08eb4808a4f16f6bfefc92d6ea49e70a6ee5d1212d5ac88dede88c68d8f9a21b30f02783e88b690594c32804b7824b125e06e77f73718c364f8362aade94c22fe681a0b093487d09867c21eb6ccb2c88d9d3355480eacc48c6a53,0x272c0ef9875d463973d5b3c86777633edc61eaac7756b6b2a4e21ea9f5af92334a7c2a5a1b05b45fea52644cf35208c449f9e41d11b490beb9446921433f30ea93393b459fdda7e2bd6425f15583045d30527c115296842160929ac801782d529d055416d02c93c3969a39e8e23f0d1058c6dc4d77676177623ed72a04e8a5cc304c21b4472aebda8d8a4d242b0fd32ee667a6cff2e8d4bb16efd328ea22eb597c79f2c22d4d6009d0a2299fc7679c7c14f0a2017a25538bf18b904419ac8c76df54c5f148eb27a8d4a3b0874714f6ee2d620634cc4ac4faa4f16c1d1a4692153318864223f6ed509908c04f0b6b62c977828d4a48d41461de58b14a4e21ea25e33f78ec439e8f70320c7ea5be7786c31cd4cb2e2a45481a9cfc49c25ea6aa16a455a4934d51af024ecb2f8a2c04,0x299b8126db544b6a204566b653a303a86d776b7d9f71f94251501ff045fdc31c3882e0984223e82f3a4f4714f1706ce958678925102a39ea2210f6331c7ddeb2221e83bb12617cbb002c825b031dcc8f75fd3afc9a2a23ea7c8ed80e352f23a8583da23396f0cc37420caf5cded4c44ce62ed39173e4f254d73645d7908bb8db0023c87c7066c06d32f027f05304f4084c4b2f1449951d2c23b23fc84ea4b0fa462c30568b8f8c3e403cab0cb23a8f224adc222d5805685aac3e94cb140d4a3a8851858089b0a858ae94e76a13492c6e4d525a642a80,0x2c360aa610e804327d01b22ad5366871263513da10762c8aa66a31af559624f7db0bbbcfa26ca427f05716953121004f48dbbc4e62eeb966fde2c8208351c8cc6e458263586936ccfa8386eb900c8e44f6a3cc4b27ee750c6a84474c9c92102bed068e5516e84d12d7f2d483dba8d99b3a1dbc954a5f941365c83df4c59e4e5792a40437ab8c5331985319d2c941fea229c09ca32af836c302102998328246de812b212a67a1fe98b5f8cd2d31663a89336870a4bef356c34794089bc91756c4055392ee8a70e377942d863443cd69dcdbb5ebc36948660c94cba642a34,0x38ea44755c61e637c78db2aa398f9b9166889ab670454f2c1e317a3705827014e9e89e894bdbee684da91435596a34c5b19b7624471b2767cc866289bebf9c45c9492821ee32f1c6cf6e36a36c2077688eb551d007211d4767ccb6e548896a30c7564892a54aab0952b630864cf453826cfad7832888aaac3a1b17cc940ef281fedd7d092599fe956a58321b3b702890a48a9a88c65ec93325196787b531225ec3db38e456ec2f6a909cb998a2f2aef3614e6ac5dbf8688ca3e463db9dd3768359c5c544eec7adfbf6c84418cc69240956bfed911a82372a79cea0928952a65ed3b68c2307838f7ccf7891ed2d4ec950a460545f31eed22282b,0x2b5c4b5c578243ef7e884c430a0950c6647ccd0f065119c232c349da8c29ee2d842898238af891e9423ea40bd6723c2cc5701acde4cb4d6b994a27aa5f5cf34096c235f6221e82f1884c2737e186dbea38a9f1a227e96a442c9b53651890d7824c6642fd3d14013f52cc6657327e6ac64ee278aa3c8036c02ad0b34998227e85daeb7fcafa8823c82ebc7a89b630a095028e7fc3951892c5b8512fd80bbe473ee3c8d5242077f5afb0ede87d35188cda742ab5,0x2bb04c484c6e4cc3ed49008994b5c9bcb62311437a92f3264d9934ce89bdcc5e1b75256a6e229bdcccba7c657236e998ba15b640f5105a2baa68316c93313d82babb13fdcf472112ce726682862b7342a3e3625eaaea008d3dfcc6fa7f21023ec6496a10e792001c48a1fec45704b4796d32c23ebdb42e82e21f9bfa8994a510120e74c4ce99aa9465f55bda1ea99aa93b02d43709f79a14b11b65cee01cc7b7c544c1c8629a981fea3906f7b5e329a642a21,0x225c8b3d01af33664e1fea3e4919bcc6c1f0e7832a6c229ede9b91e2742598097d9af275e2becd0d396dab3c052e4e1feacd05bbcaf122898bf1442076e8854c10be309d2ae7a3019ddf1f064fca24af62be83a3be2168823ea2a7249612ed75c9dca5157cb30c4584f8a235db48d05a68c028821eb0ea9339178d58c0c288d333625f25c57724eafef1c884692ad12802c105026ad845521e5772ee81305805026cc7657724e91619a72e7199cfbdae802b8e49026cc4dff0ae9f5672c55c290d5519283e2df43794e4de8c4f4a8fb2df50e984f6a3d4d4106f0120219e9c23eac9718b74502896acad65c48d3336f32c302c05,0x2367fce43a8b83c7879bb7e21f36bd16b5982f48214e11abb2e6397c8260d68f087c5f68881fea7f365a0e42f2a5ae427b4532ce328c484c6e56cf3285c4ff757a3b61fed8f1f3ed62fa18af08106c227ec79d788ee1ecef99b5ace2882beb1f005c229f38f888c6abb9d2987a936ebca50dc7cf02a1168e20c882bea89f9d3676268d85f92f838882dea94c0b53a0f283503a7b17e3ad0d6e860639e3719ff7888c6abbb91bbef6a423818968d353ddda21e9ac6292acd034898b585a8368188276acbe09e52d3322f8a3889b8b57853ec927437e2a25f180d0720d28e588a19725888288d525a642a6d,0x2b5c5e0fcf1f7f0954b5d66748419509caebae4cb9f534d7e956b4dc35a8682274a8dd4c092798a41a4496b41ff22fb45ac7b002a1f1716a44332c626b0b0d6ea06944bcbda10762c8c6ac31a2d83124dcaea1fee35c7b6aee8b9e424a1883175b48c4cf1a33f22e278b69a4331a68417871b5e14916c21f20d65f2348c6648de4c2243062f148c32a47ae428e7fa348fb12da742a30,0x396c12b1492c614ebac2a73314ae010c44b0622d895bd4f17f86841fea4f4cdf24d28856aefcee008c45c6288ba04ba04d5f268684ea33535b6ec84b903c8331c638d075104d24c850a2628d86f52452c3b9a721a93d837084996df144b998f5c4c2a25eae8860b951b55521a7d421ec204228844a6e1e70be231419cc22d86277112484ea36fc3a04022b4a44344138dff61b6c599bff429748490dac2d7b4ff3cf9c388582cc4986a19,0x241a0ce63220f571159e91b4426264f1d9e58dcc8b5e698a5041cf76725c91138a3312a4cc30d21504f1b79e21fecf15c85a27d90e537f5e424f75d1039223ccb5475ce8649948429ec93245ff62c305694d183ac4258f230e8a0ef7515cd66cf4faf1cac2c9d2435b4f844445715034eb4fd2cda6825eaea3b1c27ab6dcf3a153e3c7a26ebd1953d06d22ac9e21f51503c443d254ec15c6b34792cb6195463260262657038cb353c4491481c4e6825ea735ddd8696ff095e6821ea34776be446676ffa17245137a3aed47355144634ec3026265103ecb0129c30696a2e7ebd0441238221eb5d178254eb65c66f3dd2c21f264f9e623073aca76c5c72d34021ec9e044d0ab68e62280ca1db958367db2ad1826265502b460668cba5c2b07,0x2a15c527a527dcd1360fa2120bcec2d6e5902430669a6c4b6178c7cb23f4decec3d2461f27c348e1132b7e21ee190298a639dd82d6e4b0623379458ded2c33254088d1ec421f265988be8c6ecad93a75e21ecf3b835f637f15112f644a92e7b20a4ee85cfd25d396f874fc0cc3d2433254088cfb506932f802691e221e86800691c92c8170024bf421f037edf89c851954c33dc6645225d45195cc74b228a69e92305c3cc2e1ec221ee0d0509f4088c40ee64dace1494c2221e8a828075b636d2318d00e295919c862ad79908f2aead68b72a37d1446bda1427f3cd71418351efd46ebca9d233254088da842a65,0x28ce52c188688a8f67485ac90f8d28ee86851cbceed9db885e7062d8458559102621ea4f3c833ae65e645a874823ec24d17dd6d831fb35030210299832826bbf73125586fa854fc69810eb36e9add64c0d7084adbd434ae9e9ba855046227bc2a94ea44f88c232ea9fc9f9f2022e3b8a23e95822e9f5e43d02de25ba036eb170ae830c3eb1efd16c57c669b72f5494ea3b3fcc0a50d5230a95b17fa460244b041214cdf5c45715474d88fc471236eb021f09b7467be28e77548e0095ca7460354c309f91046b9d21d3bb17179ac683a682a33,0x22a5665746711b721129d1adcfbc25ee53b24135805f20469a11d22e1262ad3c37c58679f6c43236da8c53c93d3737b7c75c586e2a29ea2d905bfe9c3e8589c846a05425f231d11b820d9f6e703cc2c3ba202943e91ba3438a9a9c2fea3d975fbb00de8d425c9c25ea35431863b55dfb19f6da23ec2a5c6b1047028c336c003d40ac255595454e350bb753a8a8bb65bd23af61cb5924d4bd37ae3d2b14dc1b6db4d847828c322f837c9f049a4d3b609c25ea906e3e2061256a37e21e84b53cc9238cf0ac16cddb4509773dfef831457e9c23eb285a2f7969022442f0c6d7d965a25406a21f259dcf9a894cd4d568bb65a21f23af8412e65dfa2f797b0578676fc6ce2f796d0e7243199b51da9e8d3559709c27ea785ec6d4e52f9af69c21eb5f23582099e94785da3a2f0ff2f04c3021ec577662f01b07a456db4dd82b1c7045cb2cc5ce603a205558220c794336c9139896db4c432247b0dc93a4e2a10,0x275386ab171ddb99a1fe952fb967bdd1c06daa3bad15d1e36336bc3c466246897f1fe6a6d6b6a843044f14428942656a85146500a216973f06d4d49b57299852194c4ed00db386d2b41e5418541652942a32,0x2b8a4bb04bd7de915c7167e621fe82beef93376ed238471b02e609dc4d624f7d502af46da2275b20f51cecc6e45b8432ce7a55ee3c067382a67a23801ff3cf8b6c2a924d1a642ab9,0x2550716c930846f6c2790668d88f58c786998a6d044fb36409c3515ccd989edf65af0dd20a82acc4994a4586a762432821e67e9d4eadacf673456221e820e4753487ee27d29107be1da704c5c9e3c8c84ee96d4536e27c8db06df39a2a6b032a58c5425b3109f3414c5e7f1675d84d8ffdd0dcfb827ee35ae63be932956a029a32d73a59d2e00d8c2d4c2eaa50403cf0c26be707d7544099aa54ce766df0512cffa2528d26e21ff22a3116b3f742a23fca203acda2888f8a2e7b0a5ba77c73b79a21f2373e61d7717271e9d2477567627f276c4416fcfc9494822f3c822de831fb05ffb1d231f0d2225e8d7ff42b1490714c2a80677c64e6c176a6874221e9e53e78b4dfbcd292081fec2a840f498ea8b305a89fe424fe981feb506f5d9701b273d0c9823ea3d48eafdf6c57bfc82275f8d837b9425703421ec3d780ba2990a8b8426baae921448a33aa3906f7b5e329a5c2a23,0x2278462e8a6463839ce46be41dcdc7425ea34757e4f7d9f58eba21fed7ec76f86fb10c45cc834392baf0555665bd708890c93f6e8602ebe8988af07934b3043cf4d6f04b4ca014125b50e602ebe8988b6f0430526c0732856cfcd2b03b1c2a27eb7fa443ff9de7db8f156c45d02f274eab5c510056f057ae57fa4433c368a314538e09ebcf236998b52528fc8d4122281d,0x33c844509df03cf67d6addeeb386ef3ea22645ca5421f2ab4630d633bf9ae4980902dc582bf02f839f13bd7ede58cc1a4515f16e247daa2f8ee2f0a91a15650037b5f3843872678e31a6cbe7d4aaea02082066fa82329823ea21e273c2157ec88b05f0d160accf9cfdacc168d276227f23d43db74eb2832efd41fecf163d0fed63337b50791d0e4b835514c3442898aa27be627ae6460748698eb0f64c3fa01bc66a36d27482ba3625f0b6059a8552529048cb824447d12fa505e4e7cdcc3888634b7c864adea243567cebf2045ecab907cea95b30006dd7cbca21af1eebf294fc1de4345d61ca2029efe78e6983acde54c42b0dc9887d2a3ee6f6fe8c6f9b1322281b,0x3e90dffcab2c5196419e381e9c27f27cd5bb2924e65c1aa456db423f28fee348a1cc7d3e7e82761425f09a62c0ef83dc392bb9074ea7057022052ef8ef618643a0038ba38c24e46411297c9b7d738602e80ba229ec2725493b02ef78c2a8d276223f22426ca69cf914ee2394b1fe27ee894dc9fd518ba36c4ec2c4d58c0c76bc4db4e38c201a1ac6dc5317ec58bc3629ea3ce5cc4346e8d6a7910c741d31eb4c21f20d636e3493f84a9cb6df83585bb02564e4dc420324437ec35d065046c2c8c790f01ec716ab4d0220de89728a8d8a8149261c2c93f449feb30d714c22b8a87f7119e9e7ed72cda2a25eb7f2cdb6c8d0b6985a07ac441144b2d50f09c0623292982a17,0x33c6454ca707922789cea202389c1a7776ed0cee81171f36e4280b29625ed9a10214cf5364d5d7282ecec27f0b3ae39dc3f97240487823ead4efa60aa835229dcb8a65d1c4eea21f20d7624c314c2967812eb958711a653224ba2b8f34e3b7f3f99592679f8cae480fef967da2a2b72021ff25ff598f00336564fca2765cb2872972c35c6fdadb44f4a70524351f325f91999e3a8bac3031ed3923f2ee7c83b679cbcf589d776cc2a587f59af64e64f54741c8c587223f27b2456bedd2efb50d1f0ed5e4be4f65ed377623ed0ec327db2b06798aa0eec9f627750ea60fcf33d43c293e6cb67790f977a9c2feaa80ea9bab6ec798a81a8585616dbf73cab81fef85f2d7eeb21335cd732e23edad9314b152f84938cec2cdc3a4f0a8139484e13e22e04e1fea24e7b2251d94793f7d63b9fda14c3025ec70e5d9e2226da39e8e3009,0x2b8a4bb042212622f66234268750f0f97136c821ff5d02dfa6da23d297f670f51d4c45d0748ac224cba5a642acc,0x240e8640e67dc4749caa452093cbfa6f191a7c21ea32ac440b1919fce27bd77627ec61110dac9074f8db7e35de33b1fa21ec65192ee7a9382d4463cc1d64663ab7763bed447589ff2eaa844265b87caa4d0d604dadca214e475a83fda5872526a439e8e25f1558079cfb6de54c4c13d807ceb4a18b08c6f9ad285955da096829d8a311775915cf9259be589c27ea5d8cba5946ce9a0a421eac6dc4941d6c6d05a35a84a27ea21bd0168d9b479f8c30535385d7d98033f7fd0a0383a4222ed51af004eca3bd6dcb5d051fb6c2d81c7caab534bca20ae276a481648c6f9b336c652078ba7c8abd58198e1a2c5f84a1fea375247bbd4fea4394cbd021bd0168d9b479f8c4f9c9039b6989e4bdfce3bfa98d6d6c4936d51af004ecaa1358215323408,0x2b684b8e5c6e4b269cf6bd63a3f9efc833dc29ed83b0c9b412ab02be85b475b96c2422ca65bd833dcac28ee634b9d8ff8792aa805b9d7ebae8cce282c3f5d055d6a6bac1cbe79aa2772521fb80da69d730cfa22de883cf933561849308fae1b1f7042fec3960530b2c3074b13bafc22be85ba77fb9630354c3e3a62b4ce11cc2200930b8cf75dc1aab9f54941fec464863f66ca4920df53023ec33a91a4de710356c213dbe0e327e34b56223e85efe8fbf65c2d989e422b60d497f3823de9a3c9be597e547ab6f99221383d750d83f2e035d49427ec931c8bf705ded035adc5b4e898e9d3f96d2f642c62a31b95f014e13f821ec203f77a70350c4c3c1bfc932796ba5c2abb,0x2b684b8e427867203cf05fee0f2f12a8ba3d223f24c5c6290e843c6d7526c82b9b224ff1b082a383cd502c5c62df567db8a29221f51b043e663cb063ce4cdd976c7d6b75a4cf728f3478eca8050efa528340929b290efd636a2dc5990ed0f2abaa88de56d76223b01267ceba5c2aa8,0x2227e622ca776241ed7af4821e19317e043eb4c5f13410cc9844507e561885118b174e623ec36ef85b6945e1187c3ae30b54233e8a8246b97a4708a852cc6c1ff3ab24446c05d23470356ced2a5fb46b832585702a5f4156369c6cdf1cd5cc42fceab9cdbacaf7ce8362fc42becca3719f2253ad6896ad565a5c2a6f,0x311a513255cc55590fcdf4cd6f857905802589a42dd8648b6f851c657905adf8e464cac2254644da2cc48c6a5a,0x2b684b8e5a08443951a6c7d773453ede823ec263d4633fa5b8c74303dd1770233e83e17f65a21b3110ed0f10703910596c47b5da26c812ac264cbe4d565a5c2a95,0x391c6dd60229bc75ab8e753063b6ec4cc451c73c0b9cd3a346ed3c4623f85b4b6d040cb64ba5aa8b5c8625f3f7a2a874ca3a38fc062fef0823899107a92ee63b0ac64c80a3ae20a68827ea2e3e75ce02a1cbeb2758bccba1dcea9b183575f207d868831ea44ea1f8cb86a736ddbf6693c466056e8229285beeeaca27aca95241e8896a2d8062e3e644e9072663a756aca2db795628f6f87089ca5b33a890f6421f862e742515a272aca224aa165edc2c898ab5c510056f057ae459f2cc36cb36e815acc59348f962a21ec237065d9c9674cab10f3cb9b9296048c8823ea931a507ae961a75aaf3a4aa680adf2f91561fec96929782eb1df463ac8fc0ca1222869,0x244106a6cc6891c28ca0bc441d61fe835dc2ba242435d2741fea32d87392c00b17ed71a387421ea21ec673b87d0af80368bae421ec622aa6234271a052f642654c52fb0ed3e744a21ec622126220a697644cf87a304a1f9153f54c234271c652f646d2767952fb12c45d0748aa0e5983a682acb,0x2b684624321075edb6f2e72b67eb3ebe1682d0e0f5142bec74d31102f09139b1f49d55aa285ca24cf15196374827846321233f8850a2f7e632aa5ac13ac89b1f3b4ebcc4433c856ab1a636a5f45225ed4e865972e42ee5b51698427b288c82328c984cbe427ae6284662b4e62edd2c84cad565a5c2a82,0x2b8e4c4c4c72427aa62b78639eb53b960df54c9a89d77791726c90341fec3d75c61421b3d102a92199fff2f0358c24a451f3bd0654cde313c88b8b28d2ad565a5c2a5c,0x2b8e4c004c264c4c4cbe5a5c2af4,0x2b6256a29fd8c1bd0eb8e82fda8027ee504865b4fa64b22ae085b0a7c25ea6ba87bd74b6f54c3b6f69dd699fd7a835fc62169e44edd2a7c33cb6aa43dde1084cedb56f5ad01f79b7a2c8bae4220e628cc6506e7a100e99ad2152c331a680ed2266a8b062e2ec1dc1e5869c748423eca3ec6b727d0a5827c1a83b82dec0e1f77e2be901274dd4de49f9e0e8fc225e828d9da78cd2eac50ce225e87c4668274635bc301a00127033a1dd071a53f4c2c0ec906509121a151a0c614ceebe303986239e8cc57133e2611932b1df95d58b66dbfe4646232259b028f262edd1d214cd2fa5a682aa5,0x314c4b429ad9deb1da376b3b1dbee6827dc79b8b59b880ce292ba80223ec603362b2c5ac814aaa07821ea27d6620776883b9473b4a5a76e854fc654f4650d4b518d4954ba7b491ddb083e747915c0e84a952a27e46b1bac1cc275e879aa54f462a1d98462d822295ca48a8268a62d7fdc0270a2bb761514430c27e262c5a176c9ade798bc9e9a2c1dd3ab4c89363368c5fa45ba9d917908174dd8d3f2ac0b7185b193d3aa27ecc45eb7478792a68a42a8ab5a4452264e2470a32eba2e2b8ffb7ca3b4b701fec5dd3fb6d16bf2d14c44f0f1d423bff22fc74d1f6782dea60442ddb32864cdda1076f82cce8481ae0714434c364db983e3f2af467821eb83af3e575300eeb8c4e252808a02ee6d154fe3e4a81f77abce2ee00dfe42e4b6aed0851b8fa79e1e0eea21ec2b58bb32ecd22282f,0x2b5c4b824c1a4c664cb2528452825a742a7c,0x2223c622386223663f64827e26224073ec4873c7d8fcd96896d3f043e264a223e6223c622306222e75414948a223c6b5c422306222e75414948a5fa45fc4608460a4576884c304433a36c2998c7fe95ca300460c4662ae6ac4c602460446084ae43c4d222815,0x2b604bac421e662232643e66d8f17ed2b4ec53191d4430ebc84196b40882bead4868f26fb3515669ff2e29e823a7a926e2e40b21770865de63d30033ec4c0c63ce48825ea4f0662d2e6330bd3ff20e3682eefdd350cc220e64f02728242a1af8042e5c4289ca387263e9be43260cf59ada71715c7de2dee70da6971749d6308db3ac3dd2350c74541992890a28c6622fb2b48d2d4438726fb036d329c506f621fe825c309c2e2c0dd3032ab91f25417a3ec8821ea833e688a7b2445d0fa88da6c2a6b,0x2b60451f8679e438a4e36e28e33aeb33968d245631f26548f89a2d1393d375ce2a9475cc421981c7b6984c62691dd1104633a3d724113dde2c82c25f16ba4f39977d8c452a6021fe961fd6f88cbac4c1e52d454a3a6c2aa4,0x2b624639b93074df4d5a197582ca8a25f4f834dc3db4ab4334a5c26d47b5b9e481fee2a856c23f4da3d025b30b16aa5f80914d730bc06b2d1f223edf79b7a2c896e44f50728244238e438d1579e048421ea22367ffe4f82445a81214cc27ae6284662b4e64d97e9eae852b2fa5003a682a7f,0x2b584b7e4b58438706389663ec477ae0eb1a762c66950228420f8c6c35358ca8446ec46f442d2c84c2786629c1404afb01b2ea6a0700e979c383ecf0239102fec26b2c98cf44433ee646e970e0f53e2dd9190938fa7498cd23c52345a7c2a8d,0x2220a64f607c1827c24f66170423ed0486a09ee82fc47911bb7770374a2085ff401f677b2f67c932229ec313cafa5d4f72c3145f788b82c827aa622a271ec4b7a4ba0511b2184a2c665106e135308c976427ae6284676a254c2425e77c70d42c3f5502b38284ab262525e4de0880264a81cc1e8421eabae47ae47b2454ce6556662ec55e41502856a5ba722c2fb50cf83a782a7b,0x29504c62523c5236523456a257864234e66f13dea774252298cd56437ee8a5fe0fb54c8d8c6dfaa136dd051cc452284c4322788ba7c2a67,0x2220676c64e7c06eba8423cc47c1feb56a2a62cea4fe34e8ab9f463c6a88897adb52fb15b73032ddfa5d428c2beba028507e8e8ab6e937fdba8933ac2e22a7729aee8dde41f2a627674c655746e1ec3db28dca337c6251c84f55f190e5b336890f4575e494291c8722f2eaa7c1feaa336f59b16ab2d76644e20c4d1e15f214e2822658bde897aa4b68488c2422eca452cfc20c359316a8c21eb0c7b3ce318ccad98d8e8842df5015d2ec58333c13b30d0f44b62565dee621478d0d3fcc7dc9a10ce4788ac959787d8aa79178d589052d0f4510e25b9ac071eb6c3d45431ab0763e4e287c25ea21ea62074c70212ec5d89fc3eca81222854,0x22a9466cab8764630b0449f0dafd429ec2a88643ca0df58d90d2c0774b425ed0e59492ff5a590a6221e82a22768ed382992a52107286f352ef7daba38c448ae266937f3cc2dcc46ac6448ae268586e1b7c88bc4d623354dea86d0451530c7433351cc3b806769b0b64ad8023e95822e8c9042a9462a90622367104b42cbd351283c9a37ade594b12196c2a3df318498cb2d451004090a90384d3bd321425ec45be6795d39684692a39c444ffac5221a47c9cd674c25ec2001e72c95f3b4821fe87b243070fa88da6c2a1f,0x2b864bac427aa62b02694849e843536d3ecd6f5256c27d66282269c0445df3508d2d4452a8775a4b353053f4bd431fed90c4647b243070fa88da6c2ab7,0x2b604b864bac5a08428a6632f26473a6472a62df665816757ae9e9524ec47a17155c812ac1e4cb652d45a6c2a91,0x2b864bac4c6a4cb652d44285aee3037b92897e21e86e78bdfbb404388c4647b2434fa84da6c2a58,0x254da6443359ffb913b6b123e25e8bbd758f0ca76f56c46b47c1eec8dee3121215ac89014140baa814be9af002581b6f0f582308389663ec463ebc66824c9850467e3520cc9c64702becd7a71e8f0bb1be27e88ceb195cb1651b285d0227e961d24402c0dcf07b24306afa88c3504662af79cb2d317502e29ea4d5f11b9fe2bce52abb07b0c231e852a8652986a93ff28fc4f7c707ab6e81ff22b2c75cc47752b20f20186de4266a821f175a4c4657467eb3b2a94856cc464988a66c3ca7cd6d027b3391843816829f0ec3a9ad01bc00f0316889d46b8f6b3e2a90306090f2229e83e3a64cde6992a6b939e4a2322591044867d0ac650606033a1d71a4dd4c4f38aadd81ae4d80521addfee23fe89658698166be92cf92b1df95944d0464fc27a2ada48b47c82c4322581ff0287262a4078a2b2152d2fa5a682af1,0x22a8062a8464e4e2b46eef31b6c8026cb3c441234823b13cf714ed1ca51c644dc414f226383fd503a043a8421f272fa429126a469cf4ae530fc58c3b04509f4a88d1c24778c45232350c520065b62383fc903a0525e52624b4233dc6645225d8b235cc3a843b04509f4a88d1ba5a882a51,0x2b5a4b5a44c3a6fa168c626928f03e4a6c1ef2a5557052c2d52775a4236bdcdbdf43226d70c3e471242b55b7547802644d70592284c2786644f8d5625aeef53fd686ff8a25f31eac942492ac1df66a28c4a2e27f24f0262737e181f249d35a224227e82b2c775a4c3e42fd7314694952cc3e5262476cc6634879ab063226c1ff04c120b8594f12298c4982662abb63fe1542b32281fec9cc3d96206d34b32e337bc23f07b2456bedd2efb50d25a5a782aa1,0x24fb066dfe4db81af6d88dca2e8d2712996f54c802a2c1508e3283153249c384ac03227dd028405e85ada552f2379822e2de962abe3836d592767ac90f8d296e82784621e273629b60414d0e7883227c21f0806110d82c82784627aa6df7be55409bf1e891825d23f567a633c51524322595044f2674e931d18921345072b21427ec9c054925588ccacde4d2a52fa4b43a682a59,0x2b624bae4bfa4c464c924cde4d2a52fa4da3a682a6c,0x224f0624e8624e46448e6447e62396e848a46e19061674f82882fea24e0624d862076c2c8d98c5f3c4448a632237340f1af15f74ed0d08827ebf4044873688b524253a66388f1c089aa44182b7f15a276a27ae6460548a98eab6244629dbb0d56594db0fd0c25d6e282bee22a664985970bca8896a33926c273eabcb2d6898a27b66b52422b268bc42fc53ec53f043a2320a76cccfca78705e8c2464e25ec32842ac715b062cae37aa2fc59a44d823be3098874ecb5a54044429f17d4fa3f4a30059a843274473cac27b66e4c45b16767ec66054c4608ca698eaa020818,0x378e57da42821ee0d007868d2763b2452664626cf67b5eb96806392bbd023e666e38b4e6f12696a27be62a886970e2216e827b662bf630f96328b6f290a6827ea3e2e9e1b40e315ae5d653fe829ee2a2b0984a8bc53ec53ee53f443033c3c23ec96f648b846c4c9cb7e6fffafb119e2629eb872423e664225cc805c52692b742421ea623e6693d5567d3b6ac69ab10656f65742578e57da58265872423e664223418468ab78e599966d6fc0d1205ee97a5291a321435ed58419932fab225839904226e5613c32b4696ab6242864ca40434ac56c8b05ea32fb046eba1222820,0x23004302430842a5865786631346266f7051682e06f5054e2654dc7acc613ff6727724981feba145028585c0c694fece5788626028bf0ff1bc9941066625ec28251aad9e921db582099e1ff4f844f3fcac5ec2ce330e8d33369230c43104312431844e0a01,0x2220663b7a6502768876cbaf63ddd1a045c421fee5ee677978b65e431ea1fed7986250bc1bbe14f7cc310480407513e2e8ba6494e4c3e5262525e42784627aa62b06622b07fae4a22368c4b25a5a782a55,0x2445262dd26c70f6d2aef921f0781feaa23660fdb3d03b72c2208632f46ca32e9a1f7ca552898a45266452276d04451e6639c391c549dbdd43ee7827ea302610e54ec93e552e07a92ee4c57d2af5776f102e16645226c75bfaa04792a22506e79a8181539dbf65136c0087839ea87e3b734be2ef0610e556c8384baa106b74839eb420fbdef4a227a64fd06ca27aca952422e896b73a44fd063fe2b87864a2ec89cb742422ec9d3a7008e4847821ea4fd0671930ef43040e89aaa237a290f642079b143790896a5574650d4943cda894aca23af533159abbe89aa7960745911e1289aa61110c26cab5a498fe483451d073fa3323227ea45226710bb2538f449e33ca3087e5272f9b6aec0f83227ea285a77d2421ea62d7e6c382b121f624338ac382b121f614338ace36be0c4fd063925bf63d6794a709364e767cd237aa7310d623f34043aa840b09823f2a2255e1ec6ebc7113b7ac234e6234a6b62423467a2e19ed8790a220877864285467db96dd91e4896aa020868,0x30ee598c5fd653f05f46497653c3c236c88bc53ec42e16645266451e65b19f3012068f479ca92643033c3c23ec827bc68b8598c5f36433053c3c2226cab5a43b7c6230782fcfd3e998a27ba688d26bc7af51bb1197633ca30279542a0368d932e3d4347cb0a9a4b25e0a1fef7d2421ea630b736af9e44054917244205fc71a77b3d6e3636be0d6ee4234e64ce569b9e4bc1d094efb425ec3a2290b684b20794b0f6431043044b6259a84ae99c4c3144308430242fc4ae8644c2122281c,0x2b624b884bae4bfa4c464c924cde4d2a52fa5723a682ab8]
set_option maxHeartbeats 0 in
private theorem ok19_0 : ∀ i : Fin 32, checkEntry 19 es19 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok19_32 : ∀ i : Fin 32, checkEntry 19 es19 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok19_64 : ∀ i : Fin 7, checkEntry 19 es19 (64 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt19 : ProgramCuts.checkMasked (cfg 19) (19 * 19 + 1) (initialMask 19)
    (es19.map (fun e => RebaseStream.seed 19 (e % 512 / 19) (e % 512 % 19))).contains
    ⟨0x1104,[(91,0x240820220a2080484890251)]⟩ = true := by
  decide +kernel
private theorem blk19 : ProgramCuts.Block 19 (initialMask 19) :=
  block_of_entries 19 (by omega) es19 ⟨0x1104,[(91,0x240820220a2080484890251)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok19_0 ⟨k, h0⟩
    by_cases h1 : k < 64
    · have := ok19_32 ⟨k - 32, by omega⟩; rwa [show 32 + (k - 32) = k by omega] at this
    · have := ok19_64 ⟨k - 64, by simp [es19] at hk; omega⟩; rwa [show 64 + (k - 64) = k by omega] at this) rt19

private def es20 : List ℕ := [0x225c35986d170c203023d6d170cb4da6d16ac23b23fd942ed16ff623b2ae0b218021fed2ea68ec199ac644df593feb12ceeae325c38d79d052cf27070cdc041e4e3cd6b4d803cdac6ea6e1ca882724d909c36958fa3156318c5d648c2ff468446433b1d2b356736116f03733590306b0708dbfeed56e8907eb803ccc32f88089f5c8271a9b1bcc910804e9d1f58dcc331ec3ad0ebcaaa6ea358f025f03dc70708c9c349a0aad098038dbccdad15c41abf4e9cc3dcf0708da682b27,0x356c2230c85ed132bc797425ede666c5701a72714dcfa6e41ff48f6946f76a64349371cf7b605637ecd250ab0eed6950429ab90b5e6363b9f30ca6cb261611e6c80a41fea4530eb94d4dd10f6b8d023ed3b9f24c601338fde052006bbccfc2e528b9dfef0833a5503963b88b21ff4398ec45acdee3f4ea02c7e307cecfc1043492902136fde5cde852ac7833d2d4f82c22161cf02f835f6bfa6b6418d1c434e51a7ebcc4cc8ca427eac3c228b0930536a76be85576cde40014d9bf9f34c36020005738847a3ae4261ff2376f363f63244d4f9cd59da4349290c2a049182161d10461f2a7e689707cbb7734a42bebcf8b759f2cd37da1239f44a21c72d7423ed2770a67d4fdb8aaa41fea27ca498f342161d51707c2da782a0b,0x24519995dc229e1950494b5e72d4b4f1819f221ec909da44a404536afeb4963a8e2ba890a30bc83d3d3d9f225ec32f218fe2e6406a7704d97e9ecaa52badac0cb7a614e176e96089c3be9da37039908a5b198e2f77ff3ca421ea4d94c9068d752c5a662f784f3580a56b225229ea34c0320f8810998bfde2e478e0ec695ed2c588406a751e0a4c43d5e0412621ac41ff03b0746888ebcb292227e963b2e2e003d3a53606cf8e01fec53742be5ffcfe349575b3b6f0e74ad750c60f66695dbee1e6a54a35fa45483bc186d9f21fec283041f782f07ebafae34b7a98d2fa59f38ca8c8d4e9f5d24a5aa3ecdc508563c95137c665addac9f0ed75cd11423c0eab1bea725221ea405b1a6df18aeae0205f221f02d7ac4727992563c9593b2e62c07,0x3333ada6c2dde698b333c774aca28698ae0012e12311a698a20c526a219f5f3497a0538a3bc62c33754696a2be4f9f2ac21fb9b084532b21a981239f30db9d4087d6997d03fe2a563c9427f374f9bb6504a627ddb9823e6b604427f9b4e43acda9468eabad35a1b45446c81ce8b79b4e42dc8688a34ea37b997a536ae009f30cfe2eea39fbb0571ef7a9e3b505229eb9c172a79ea50db9dc0ebb4ac8ccebf9f30c21403db897a847b9dc0ebd4b803760cec14a61b4327c27ebf7d03868cbbd5770240707b04d920eb429b9dc0eaf4301e06b49279aed308ad7427ec2e54e5b8b6135c9b5bce418976996532a2dd8688aece5b8062c0f,0x22b55a2e0462ce76c22766e1cda388c75bc2070b0854a42e9dd965156ed6928423ea7fe8338ee97e335bfa38ecf3a7e0b06982d73a241fecb71b58315570c5bd71470b84af4c810aa672fda531377cd05823c18ea036ab8c2cceafbbc8b4f46f094ca25ec34922042492856a355140405bca858a5ac042ef60a54a4874288931a5068a4208aa64bfb244de6256186fc850a3cc1621edeb461ab19621ecc04242d08cc1c5e841fea6b2983ab1cb1c48ab3313d10d05854d3a3b204346b9146e456a6c055196c5bd4cbfb2b6f14cb700d39b7ce82b377cd3606c325c8b037e7f1d0accab6ca084eb76c2adf95ec610f421ae209c7d2a858a7aaeb9c76e2a66150335bc4ccc4986a44,0x22bccd02a4ea7cba3caf4a52ac274b3fca50a536c2111c9093d18b3d6a52a5311380e79b5635fc5aa65d0cf423fa2ec94cd9a4c536bfaea38309cec2111c10a4bd2e4aa50b5104d2905632ed122c1c1faa8b8f800546a425ea4b52a9405632ed13e0088a4bda534a5130d1e4ac8824db34b6f2546d62b0b48a52b5104d290dcf9d3d1566090568c7cba3cb08a52a20170a0480f4c19059b28671225f598694a19bb208348bcdb247ee62b9be6aa4ea2eea895056ed3484f1677193d3dca58a8fe7e9180f4dcf9d3d749dc279f6a50a9f3b29e52ea613667056cda982a03,0x29f5ba4c4fbfecdcf9e7db4735f585285821e249021ea3a7fb175d58bd223fcc5157cb30c456538a4eb81b1ae850d33f71e12ccd74653f54bfa8a941c823f4be606a4e60ee6352a05ab6bca56a642733290078f8c4a421ea877d238630952d82ae16fcda7b706d741fec2c10090aa79daab21d7da2fa97d33c6a606aee49b7e980c1149109f39f225ec4dd33e5ffab37fbd6a423ea2b39ed74ac4c78bcdc3f963656342dd27d95081c1c914a761121e6a50bbb0c3bd18f6a56a8a2c8090ca2b39e21ac4b02a180fd417802ac531e5227eb3f7c884a4ea99b525732ca2cc09d9f223ec2d181c89d6143c0a34d7425ecc5f22c47843493302670843ff621ac550b7436e4314d393f3d1d02225eec574cd007ab0d758c2e2d690aa3b450d73bf2a56a68d3219d6c914ad90018490eb4b4c25d657bded1258f931ed4376c21ac5b04a524bb19e2c05,0x3492f65cd1656bf6c378fc2175cb106199150925ea58bc26c1be939f32dd2b6dca5d75bd59f3cd17674d82ada264617cc22bc3ca28ac0428a41feafc2e528abb42917cde52cd9c3f39118242dec8f6b3cb84862175d7109377953cf4434937028a550bdf2cbfe8064349223f09cc2d7e21e62d1f2ca423ea24b7fe8f2cf88a5aafd5e06470a534b7181c2efaead756caa5c562aa014246521fea3581a034322c970521feadf0bca76beec283db8d1216bf4c280d71011268e3fb9df42a1ff559da2175c90589d64c8f47b9d0b39f223ec7ca8b4fa18ddc195357ca429ea46fce761af2d2cee5a16c623f0d59da43492905d0fc35b8fee6e944349221f039a4ff8051843161c0a8a522bea46f0aeac17a9a136e5e34a87c96092aa5ca22d7396e417c0053cbd699896becca594c92423f0cafa48696530a59dd381e4d9f34dfd8e623eac83b8e52aa20a577089a86e0846c8201ca1ff96f2c2da702a0d,0x275a61ab0558a0512d3db0c88bdc4284d75dbe8c227742ff0287b3a96520dc79aa699a47900440d558c86d01b260c572c931c8bfa12d70d55ac23b00cfaad91648f4a4c1252c949b80c02229e973fea355563eb8d1ac565baaf8de52068942c1d252a1739d100b1230d65d040130801e792b34853b6f32fe0135079aa3f497696be4598aa530bd3b7d7bc0a2776f4e26ac4b1623f2c59a8f34427dc570a76ce421f292e63ea4c568830d65b02fd280835e28f191646882dffd82eba2fc87ae89bcaf4fc49bc849a0eb96c7848d29d4128f4f8d031ed7797ec2285a98674316aa25ec8907711320b739e2221e85b8514d8822f11126250e36f2aaa294a41c383fc582bf10febfa121e20f6b506859d7661a35e29519d2437fb91de3216401fed59e0788a3a3c144262870d1731821ec994aeb25b443b01d709c5e20c1cf6cd8061478d027ec7b355681019e43319cdf49b0bbe9678dacba164025ed96312107ccd59e0788a8e4846aab,0x35ea5c222d11b4f06fefcd8d7025ec2e752b182320d730894f09d3c46cdf6df1fc1cf2fece858a451a522dcbe0b0515a91f60842fea227e97021ac0f08c33d5b7c91f6d4283cd566bc8522021fe9650e79c890b012c21fe85d875f148cd2d642803c281f617c46323381ff0239c266ec507b1a170899d5016d3a47327bfc5f7cc90f36d0bf850ffe756a21ec476c5485fa348398f360a0f1d14c7828b49654702c3c190c79dd95460ec8c52b7b1db38d96c840b98842ee3d873c555216c26d67c7b0e484ca2d18ba2985b493bf6a0f8d012858a2ef664a12d29063c956b8dc1f4887af3114835ac4a12cd7569774cb8c487428860f66f707d2a94791ec9e7cd079174e2e90a209e617bf235f8d9078e7ee8218c987d06236229e87b978dfd3c890fa9532db88d448c92ee8fc7b689a5927cdcc890fa827f2b66e27328903370c4d2a02a1c,0x3352414c04e9db6214c87de29827f2bf341aa4cc42e067abe82177c27f25fd85d089e3e4c5519ac2a901277f75063402021f0af254c78e7fc026cb931d272e8503ee6a3438eedb026655aa71e50d11e6a5f08cec6f793081ea621c629e68bc21f3917c706373d12c2c48644984ba56428e7fd8ef08d2c4ebf0b5aef0536de8815b46f408b8b8d3d6618cb31a2ecf2992a88e4644b4af978dcac2e1fe8ad5d7016b0f07ca21fe82838cc29588063a1b02e0db8d1bdfa044331d4c518a832528b028e7bf99b1312cab7b60a18f5072ab817b2d9b8fbfe21b440ff590d3065717a03823fd2c83c62a412ad9e091888e427b217e0f82be05504cf68a4444e3e35ad0bea4aeb41ffc476b816920862a3c1914164305331c8c6c71ad52eab4f59542d0f1421f4a6a38e84a0ceb3d1ac3ee4ab298ea7abf1f316440f31dad79bd0f14c331d4d95fdde30d74d088e595f82c2bea8d027b28901a22a46551113c04c883a882a43,0x2bbf7beb632d47104c22c7db03639c98b54258a6d41a8c816a926d472da84305b38f2cb9328c58e9e0aab90bd2432394e8c739b78c408a54a569f03e606ceb4d75cc565d35a3db2ad70a3057242c25f2566674764262e563c95b3facfdb9f9f57ff1c5f69dc1d4e35547e39ee4b26a76ebefbaa5aa30184f576fcc5b3ad7421ec3585a638f6c294a54afab52b586ecd54a5cbceccd846a1b9d8dab5567f732726ba6573dcd9320ee754681aefd6998994ecc2eea710f3071ff4a5f13e57576c21f358ff2b87cecd5de770bbbd28bafeabf3b6e48430735a6227d94fcc41ed7aeec2b02297342ce1d8812a4896f60bff270a42feafa0e84e5a26fbf27e2aba56e25f320ee75594eedd69988aab90ad311a875058566bce41f7d07dfc9e930fc50c0a41feb2eef79f25081a34b8efdd05324499743c72b0d38d0857b9d8daa37f4fab48491543242a5ca6de339528eceba5c2a78ace23f32a88c9f886e16657710dd27b78e3b826bf4d12bafceccd846a0be974ebbbd431517a681b6e432394e8da70ed7df16578aad5221403db897a846578aadd3d6998994ecc350f0a848e180550f286f28023f421a749e8c65f94f8c3be1671309594f6c7ab02b8c66563c9553a522a11,0x3e1b76754a9e68f94cd5423ec99977232e7b686f6ba2423ecf8a2146ac570c5dd66cbd25824279af023b00cfaad34852ca4336347d3e586fa835f701ff0fe07b7962c56f16cfbef081c357e897fd8696995427f264a4e5ae3fa0f0718c021ed0f6555a1a668ca55d1668298a35e297191e5033299a0ce32cb95039966346eec7dd70324817093fe498d0890c259e77dea068822958f37bb8f13ed9f417089ccab643af7d66172b7b3a1ac2dd8688b7364cc4846aaf,0x244efaea8537956c9e6aab8e3527adc782a182277550cb847964579664d0baac9b85bc74e3094cfa8ccb842bca66ff5dabc973889aeccab90aa25f2578a6991fa1c34328213385181b5f4641fedb246e970d0846635f7190c5b5779d6f10c65653a46d90f40ec678432e834308492d9ee221e89ebd34265df135657463ac5427f027b2a9d854f414c476425a264bd1885a902712550e92f6dcf40ec33255088d41e54165a842a94,0x2ca242bca641a0ce636ce05b5159e91b442bca0f1d9e58dcc8b5e6d8a5041cf76890f69138a3312a4cc37915504f1b79e272e8f182e5a27d90e537f5e42a771d1f4e5039223ccb5475ce8649963429ec93245ff63a6feef551821f531960388652902724423f0312b7552f6292c258f230e8a0ef76cdcc5028d66c434b0f745011879823f4287fb82bca0d0445715034eb4fd2cda6c25eaea3b1c292b3bcf3a153e3c7a284d9e15252a86c7cde27e27245b0448550fa1f917fb8b4a36391cd284f82939c7c271a1b07c494b00f5852d4ec15c6b36292c2bce6b61954632602bca17038cb353c4491481c4e6c25ea735ddd8696ff095e6c21ea9569e452674168e63f1b245137a3b2c662b9144634ec302bca1103ecb0129c306d6a8466e8411d7e83d2271a021f1a2854eb65c66f5852c5d75682ec8426f75104193917177a1b23a3ac2c23f05f166b10ed4ba1fe14498c2ada4f516a2bca150287f9f0966d2a2ce86db6381db75703520eaef9986064d5b14e10da602b29,0x2c964c9642f186549cfc1833fe08c6436501ff232387a2858724232a6375d530dd6555930f75b82bdf950a61bc78e349a406e6d6227e873673108c28d87a2843ef7e884c4375d550dd6427ade68671502bdf990eca61f0f00cb8a5e7469827ea40bd6723c2cc58d1ace295876614583ab4ea25091a9fc2bf2de04bfe2a3b4f02f3104c2bce7a5642050c383a44042a3b5b05cecf1f5c73114d916468bfe9147227ae271b9d02c9b53653110da284dd642fd3d140159d2cdd6447bec65d4ab620d0a38d8423f175554b07ccc2e6d29b4dc4107d8c8516b8f22786375d59028e7fc3953112c47b951f21edf3121aca621fff161d2c882b56227e8302c9fce36b83a86d90ece42077f5b120eddfa5b5310cda782ad3,0x32ca42ad4a20f4ea8b80ea08425eb5ba762706af9841f2bb0258a6394b32754a28e56d39f7ea27ed94d35ed46c734bf8cff0fdfd081e856bc1140c2c92de4bae4580ab2243e70c39214fee5ef48220ec515287432e224664ea56b9f4c7351d64a44ffa8d61fe9b7aeb556277483ab68eee2070c284dbaa84b1a67de14e0cd1bb1863661fed5f4ebf8d4c4b4b82adffaa7ca502a21fe98fe1be51b2635649ac32844abae4bb2427d267dc1de16850a4f16f6bff1392d593dce271a859cb8d98849e70a6ee5d12146dac88def408c68d8f9a26decf0422f7066162431d1ac32844ba28427d26364f8362aaf414c26de681a0b093487d09868021eb6ccb4608d9d3355484eacc4906a6c,0x2230b09080081456482db2746e095f8f42f4c4c938d7b0a80ac655b92ddc0f8facd10c401fbe2cc2dc729e4349221f026e03a23f8a56482d72226673c5c4aec8bae9abf6f3d0c3cb0ba73c1e816a24dd86a4acef681aaf23f3a1468bf0e2226e57b59f2ccbf1e380caa52a230a21ac49085e49e786532bc723c73b4d6ab7303febae04e2c8738563c941ff2565cee5b5fb4af9394dcfa6e425f43b565ab30423253aabecc0a4e2f0273990cfd58942c0214ddd028f41cd8eb48a58a22733008823f2c325e5b418532a3be15ee8db7a3ef6e2c0dd8d8adc26c124cf9f32c38da27bf5d8cbb6ad628027ea2a6be8b40b79f36d51df2052ca2af6c46e266e4a5aac9c72aac2f836ba53d800522bea451dbdc5e10214dd7163b0ded97057bded522769678355f4f02f0262efa632282abfe8dd7081cbe6695fa28d7d61942e1fec2ee662b376a4aa2d352133cc2825273a563c9425f2222fc119f28c77e515ce9f5a6d1cfaea6cbdc04ca6b472a41fea2b14f92e810a222fc179f28d2d742c09,0x2c9e5a36afab74bfa489aae5580c5e1d4c75a58480dc1c25f2af58195aa9214090562a96425f12ef36e6501405575c1923c04545076a063ed3592fe7bcb20850bce2f441fedd7d5d351e075d5626a8825ea3bb12617cbb0032cb9b0e2970e365949afa87d066f41bfc65d5ebe8492036a627eca7be0b8c08f7b4ad54528829eb3d42c4f903687e082dc227e8863da23398c0cc2bca624833f8e611e3fced903c1d0715108d2d943ef76c8892aa10061cfc2610f45ac8a0666c06d32f02dc0130ec252663402896b28fb0e95498af458c9643d1a7e892ac8e4b6d75b08c35cb6d48c64e4c8e44b0fa463a6feeeb8f87c534d11ebf40efc82634666bd08aa2da1fe8ea418f0895f426f7b2450a222fe92824adc222d5805689aa237dbfda2954df1e25417a28025f4851858089b0a898ae94e8dfb8c92dde4ece5a682a9b,0x3459c109cac28e7881109aeaf5c3d3d025ec2ebd0c4d78994bfc6497081548990a883a4aa8c988b4d55a3554452be369f3abcf2258a6259e6aa66a31af55962a779b0259a6bbbcfa26ca42dc01704cb9aac68a3ad1d9ac8632b14f0e8cea20836d48cdde42bc67f95f7889beffabc90b3a025ec7b796eb29faa41c3e4c41ff02bda69750502259ded3a1ad023657116f1e54c4c6711fab653872e1fe8e6a36102804e0c6cd14e79b4c6235e9033080a55f3a14c338de67a6333d16c27485921ad6f68c769c21b4b33579462a23ea3a7f8d385d95f14e3e21ea2bc6d315c28ffe2342225e82a7893498ea4042da9377b8fd4e1fe8248240a60932b74502e23ead536840b9ccc4e021fe84b1669336870a4bf09d6c34794089bc92fd6d21e28321e0f6f8889809366da956b9066338222de84c566484b3456d2fd2db7a12e1a990ba682a4b,0x2c8e464e4c924a15c527a63fdfd1360fa2120bcec33d819025a26474e766dec630f65707cb23f4f44ec456425a266c926801c2d3514163dc271cc1ff02e12648cc2a2137ec94bbb0bdb4623379458f452c33255b08d3f64a5d868fd2d9a4df8cf59e2c09821f032e0db4a2782385e782743c2c0982ff0f3b835f63f7491150e44a92e7b20a4ee8703585d396f875130cc4565e87d355b0cc64e58324548465df2feb026c53edd24c65fae0f06329a8f033dc6645225d4531dcc2af26b18e31f88b8d1259e22a3c025f0ced169531cec509f5b08c64e5e7254664387f701c4bc0f002a4641ff13a4955d3c0ec41d233b17c17d73e6a7733202bec7dfff63128f5a7e7c7e84d96827f2bce7e5870a559f28174b41ff233255b08da882a7f,0x3b40b27e3bf2d756c52af5ea5e224adae23623eaff25feb7d2e7e559321feda30ce78d9f30c47f66a67593a44ef82d10611d6f9f22dec6e8bbc7517f09f59e0d4d227ed1ea718a707cc2eeea9a67c29eb9b148b2cae2d221ac5b045224c7f3cd87e45f47c25eba1174db53a7b6a21ac5d03b9864929d84789b93df54d221ec7f74529f774d34c880ab3937871172580c80c434922df03bd6dcb9034563c957247f6627786481f9ada2e521fea322822cd0185f14d3cc5310a90b762fe39147c23eafdeaaff9f2f3ac67c1fea3d2c3cbf0b345257a84349225f036c6358a5b821d34d21fecd740c4a697811590cae82719f225ed3f66cd982973a43e7c21ea60cdf1da421ac4f02ef26290dd4e26b7833df6d7423ec2eee62d7a0715f01ca58a74f1e6a2639f0f111ca0bd68b4a8107c21eae0cdf1dbfb9e410af58b1d604a5fe6db2dd74a427eb2113ef0d9b74d32d618448b00f0bc48eb0605221eaadae46c2b4a61359f21fedcf589c7cca6f9d4677ec20c7daa24e949894334c37a0f368522beb61fd32eb2555b9e410b95173f1656374cd22ef665feb321242b8fcac7833d3536edc690ac78333236d62d0e54d32c8139506f01008ca7c1fea8f0051ad22c3d4614ce1a094d22fec3986ff2187a11257d94f30a42dea2924b482884cf4ccf679f28c2157c100a,0x22282622746226e6ec06a48a26de63ddaeb4024c3c21ac5b026d66524cbad6850a3fe2dfcbb1f9c56360db30b1a2d5774267df2149656360c29f35fa4ccdc54e21ac570c2d6e0e2b10936f4adfc729bada26a5ab8b1de59132b04b8579e563c9427f39df98bcddda854ea41feb4c7d38a8c203ab8c46feb54f32d9f225ed204f184f6ae852a7a586b636683fdd88a1fec8296c632f410d603b0872a56360cf29e2ad9e52ebf643e09347233521a4349223f1c56f76592532bc4a0007f9f30d9a141b47a4bb738bac4072b31ab4af6b0d54a425ebe151c1b8ac7832d3938598859d85a28460f4636142022046efaef401fec26de6209a5463b08536ad8f87913966a434939026d6720840a2ef462ef262eee62a77672a4eaab9faa1208,0x29e64f8dfdd407d1414c543c45f0e4fc42a6d9b04ea6621a8d22f8d196358c2e0b2d0d21f4548cc2a6d823f027ce6543670f1e1cf02c11db16721ce0016156358c2f667c354193e8b6996b2d8f364002391515037ac913bb4674498cb39a9b0c692eb0d337be263d81d442a3e4c5d02f7663de2cb7a2be15114b54a88d4132d4c35e53ff5f53a54cca0240dce91a3449ac4530a4f96832a5951f3ddd660ac6110e298ca22e66da164e31a0f2ac3e4c5d0ae830c3eb1f1416c61667ba6bcab50992a3b3fcc0a50d5237669b1aa645662c524b0ef2099ca4c2852a342eba479ca44b0413a4cc4682d286f1381e99ca2eb599cec689d0e88243e4c427f09e62f1fbb0be31015902841aeab66c9e4a369823ea7460354c375c51046b9d21d3bb17301ac963a6c2a4a,0x2ca24259062658626a8641bda6219a0c234a3285021f0bbbd4322434270fd7097fece8586cad5221fe94ddfd73ad48d4a27aac29343c27059706df39a2a655143d8c3eb4c5f14e10c8d9196457094ed7230b674e7d1c198823ec3212643ab26b63ade319e4223e8c02cd34fe68e5e8a3f3181ff3fcefe0070dfcc2832cdc1ff08850744c6564d8e5ac27853aa05d45f9a2cb29c02bf242df04a7bb53cb0134b97a143c25ec2be263132634be8e6f48ecfedfe44229634003fa541ff0a6a59c8805e8d3c5ac4cba6b059736a27059b05691619adcf7fee3b743c25ecfe225cb5b203a51ee8dca2c422e4121ca98b8e21e8ad100c1064e8d37bd2c1e5014d9a37e865cf864df7db6cfac51b093d7c3635ea2fd565cf1344b7f7c8fc022be99c226d3cf8b9b791dee64547c27f31df5e0626dc8f163bc4259853811adaced2a5fb46b8394017043df34952b3cf4ff2f4823ed83242fceab9cdbacaf7ce83631342becfe3719f2253ad68d6aed25a602a89,0x2c965a0c0ed5e690215b3706df99a664e931c99cad4ac64767578d11251c66ebb0873b4c43e4c5708c38be418e4996a46cad5abdf2286cfb93977b5aa235e9b5370f5ab1dd1e90dab1a22be838d468bf371e3ff8cf09200818b4c22f6a2a35ee8283e1580b342181222fe8601ba4098510c624835b0af3d099aa7a4835974cc2c547362c21950f9a3dd49ed1bc21f22c546967a912e45caeb60392f0130231e85e54739bdf1821348ce38eedd078e43dc6e71e54d851001ae22ceb8e8e21e86f3dbcedbf35cfd0cc421ed2a3d760e36e2f56200a2e27eb16e4f08915726c622a99623ee943e863b4bc321510161fee3e2810c667df23a823b398698ea2bc662f747f17ac7839432a395023f3d3cd8f5e541164021ecd085775e12ffe32a39307adc772fe96414dd6797e98cadd649f646d442f8c3f2312c0a9e38d841ff0306307c8c3a6488e428e7fa3491212da782a47,0x23b6faba2d9e7f3a274e01ff14f2c43081a09351078c423ec260e645d26968e64dcc9382f00fb8c5ac2a10d9a2e960bf641cc644b343ab0b1338274e01ff04b866329475073d63b010d1601e7d7a217fd638c41fec5dd5c9564792ad1442f2222f4c38e3fcf1905b4f77ce7f1a6edc167825eac9bc7b91882faef74a24ccc23f32c89ae521e608d445992b12a272f4910c5167b829a450cc164023ec5ed26b91702b16b8b041cb564025ec5f769104455ac9de18e907c54d8767825eb92d6c16eb44e879ab5d2dab9d736354c2fb86c58359456d90c711c9c113adf368f59c21ec466332c52eb516b847f5b42a644bc11c2c5dd61e27827ea5e546b5f62d2e3966bbbc7821ea2da1ed987eb229a2c9761d4386468d63b780697487825eaab2d3ebe398d0a79cb66cfb2b5f12ad2c369b5b424fe78c2f892b3c952213d9f075eba6317e3fbb423f0a965e9076b847f4944a9383263d93759dac440af3f264bad0fc8a312584d4884d2d6236a897a2fe835e2ceeead4562fa0697d9a22fe95de2816452cc798a3538ed5bb336356c87d68ef97f15a7ca21db331a0feef83717d4d34dba16f8233e8b6dead16e7d3cfcd64021ec7db9708a76e796a24e5a6c2aea,0x2b6db441443a98587e3e623ec2704b208d2f4875d0f425c387b886958d3afda2f8c18c28a46a7d883dbf75077e5e7f36a8c44f5f7fb395d04e3a776d031b98e84d5dbcb0dad74fa670a02a37ea38dd23886c38d37502ac1bb984e6796a3585dd167aab8abb23e23ea6526b97d27778a987af61da23382c8d164259676056c565a272f130b1568d451cd056d5ac26d66272662d94645d0788ab71463b60ecfacf28c4dd4f1688773d95b4594228ec3aaa3ed8749f321e1ff24e2b015c54ba83a84ca6646e8645374794a4b16641e482276090f999126f1d5fe50cdc80560153163e20423f06557a650a0025679caed40e64fdd0c5b31a2c975c21f4b13aa800013165233e827829ea3b41edcbcade092b3c5b2ab2dd2eca2adea274edd0316822ddfcb0968e63e00fa9198d12c4b8e67c402b916792b363f788b9630ccb345a682aeb,0x32c64f7e2a70b68c5e12c48a21edea4e6d0d9a26c47d587025ea7899c53f962f69f4649e86cd897630c41e1fe86256f479fb8024285bdb3e2be890fff10a9b6ee4b12791744e6722f2a3d37331adad396e85e3a25ea9fd4a9c41452471aa612e88a62c9676591a42a31372ec10b6b1e5cc578a7348500a216973f1e54c3aae5affbfe113a9ac4ed00db38712b66e5668566652982a49,0x28362b765827afb69c1feb947f7e690ead1aa69cab6998d949ceab429ad9fef3a436bcbb07a5af4ec85b1a0210c7db5a91ca73542b957156e91aa24b565f52a8d9138c629b6934800a3f49a573623ef116737dc52d7eee2da9025ea62d879af0cdcdad6f5b5286a2bed197a4c272654cc208c1abc56bf82fefb5def22ce520b443a4141ff19629c584878173229bd04de53935cd50a9ec20033f346d2f2c2b39efc2fe9176bfc29ee238f461ae8203e5bd7ff847ba8255216609d0a30e54d158c65b88d1aa89caa9678a235fb282550e8f09d0a205f8728cc8a576dad1c9cea258523273b81f7a83e45e9d6ac7567b7de1fed120227768e7b16403cc6a73fe27e69d4a2b70cf5f2cd2ca479b0542f7a82969fac6731bc2cc30f29dabc6aaaa90ca710bc0ee62674b5ffcc30b1a27b9d93a25fbcd2d245dd5c72829d2ab5134fc82c55b88e155e23ed1a80c806f891af27f7a424a009670e3a3deb58c0c76b8be755f8c4e94c853f444155fad7cdc94d91e452f00ac3a25eab08041e9baa5f0868a0753722bec30b1c57325819a6a3cc344289caba0a4e645bb39f7a883e7a14b55e57c306da3e27ea35dcf98b734c4d4901feac1e9b448ce39091aa7710e73e5d21117d067068573d606ee3e3fea87137649c0b2d36c5dd110a174bf2c258a636de6786b11cc06901fea3ccae94b3d0916b6ffb157b243b14cce4a23ea7a32c70f2cd22282d,0x334c44ce567973c98c52a74c03e347291aa8e5178f050283126d914f581668c65d149433c823ec60d38b282e686691ca2bd46452d52dcf10916ab2edf13efec6c56f57235c8508c360ec87a232cb023f023afe6f8b8ec8c34938ca043e76c2c46c588f25fc87041f2a21f0b9df0a40d08df42d20bd0850075a12740f88e59c237cb660b34736874225ee2a152539885d157c8403cde9ce3d243f61fe8403fadbb81ad7bc2061fec26bbf743648bdba82bca6258e6a98d1a4d448c38b37e1feca0302102998329cf842169df4000b702270fdd04512d9d2338817f3d9a26f8902fea246de8d18e10779c0639a8823f25f266f61d432c4702da0c21f034c960497b74e16c2c1a64e53c26dc8b0341646d959c0a04357cc1ff039eb53b960f4d4c3237aab42a9378c1cf1ac25ec3d75c61426df9102a92199fff2f1ad8c3dd996c7fcd491ddad1237181acfea84916aed25a602a75,0x2d125a2f17e9aec61b3e3a42a1ff1e87b8a7232884794a021ea2a802c3c1c7fe920b81b31db9d1c5271a2e2eefa8a029ea2668faa998ce4523dd4e1ff0a6ac1f8bf789b2e054386aa02dea6d046e8c5f3557639ccd86a3be93eec4f649b93350b900ac4c223ec790f01e136474ba12f44022c9c5842e126bbbd35cfed62710d70258fe91c585fc3432db0ac346905f14dca3ab99d0e703af45eae27069704c32144cac27687b5934f12d29d2e49e371f4e90fccfa506af6e88e0811d3f777477c826427db6fd4a16a3d44fb51730691d44c1fec31443880cb981cb1c2962629ea566ee2e25c851c1d52259269ba42a31396807213237ca3021061de328d6a4d9243f7e6729b3049c2b4371f191d9ef2c6c32ffa7b11c41377c82357d33af1ca16a37ee88f9e405d4b85cc652828144dbb43a837ee88f9e405d4b85cce295686efb5ed89fac6df879b4df5c388892443231188da702a21,0x2c9e4cf924fc083081a82e3cd036a7c31ea3b8944860ff2e274ddb02bde630b663016651b8863203fc2a9659041af69e7d14f697078ca63f636f02bc99d45c0fe8bc0c365c1222fe99964963da233b8c0ccd16425946541eb73e0e5bd6b2e1211e2c3bc2df0af0a69372630dc1f996dc4883d6d42bec25eac8dd6a45cea23d8d425ed90a595a448b86cfdbab16d4ec63706be32f228676d41fec24d0394048f394da632f415e7ccadde4e565a682ad7,0x2c9e4b5be398fe9d7f2974924b5823f324e404116e9b5ea55cd8e427ec3c726cdd38e34aef3de924b59d3942badf2c39401302cd2657a5a34e26df5104c9219cab8271d98cfe2a3e8c1828d0adb64dde4e564ece5a682a87,0x2c9643a147764a3ba41ece8d488284b19c459229c20445622de8328e757bb13d8d0ec328e7a634582e8d8d14cd6c1dead00587159bd924103b63fa94d0d0e445027a4ae583262a14a2cd279fe44f159e1336412c258e62f2272cb8b0b3b0fdfe271b9d04ed6df5e5addefb409664c023f24b1ee32994b03ae45d27140deae6978a1a2a16b62bed16ae4226377fe818221e8382330f59c8ce2654945a782a1f,0x2985fd968ac37ee6c22fb83577c8b2764693867ab011c814229e8ed0f105ca68f3d6ca873761643c1a81ab6a29fd8c1bd0eb8e82ea3f2f827f303f04b5376c2f052232cbc23f06f6995b9acf708d9f8c423ed496425e6b5a09d0b51d5f564825ec2692693feaa5ef3d0c4a4006cff2891a731e0d23aaf02bf0cb652e54a15558c5ac4af36360fd479a26fc1d042a7baaa93a52c79ad04c973512600b17d64429eda5284cb6612f55c48fe89d12b8c433ecaeb3320f3bb47d8a460774080ead144d627669804f48ec86ee6110c2d1cc3d5a27e85fb3f20c333e30322a21ebadd7579a4bac21360e1fec75bee11738f9d8821fe859114c9d6f6eb5bd5bd63427eced0f105fd94f3d6c286c45ddc5a26fc171a100e99ad3a52c4f56d6b966037e9ae3e20823f029e6881c2c11d1062e2ec1dc1e5869c763423eca3ec6b72810bb221e172ebe06d240192312e6337a8b663b7153da07158e423f226146217efd4a2bf12c3f9bdd05e1a661ca743f8f9da0e390ad50935d2205b53639438e301ff02bf19c896eab03aaf1b086ba67392d22ce79eaf2aa36a8421f2cc57133e26119377ecd61d58b66dbfe46462390adb02169e92f7bafe826fc1d02edd1d3a4cd5125a6c2ac2,0x2ca24d6a425b8630c662d2194f2bb36e9c25ea2524753487ee2da0d104a93230b04de8239145d0c84ee96d4536e2d969b1391ab3a1f0ca9543dcc24d07e4f10f4e16c357a6545963a4ce85af720f3f2ea9c2fea2275d836784464e6ab6d8f629c21fb20d972249b63ffb170fb5bbc507d73ecab14421ece83f6017689d4a4fc72f9322caa5315c021ec311782bbfcbd6a2ae149c27ea2d4465f446bbbd74fbc7a2d9697096fe65165ce797146a7cc390a021f0515006f2023765d512351a29854122be8190269cfcb6933994c24d07e4f10f43d6d7865746cd186a2bd7f28390a021f047fc0706ad25862be81d0eb6817fdd7d8040539821ec766ce41607ca9a3a5f39825ec3c5577820f28505e362befed07c885e658c22fe826715e4eadbe71e9ad210de617aecf68386cd36bf67a13873cc9b27c18541ba6fb14223e85494a93442c9e3765db0565cee5bb1123b39cb39825ec2a840f49cea30b662df6dfaee83bf0a1ad82e430b46882386b20d03efec970f2991442fec35771dc6d0609071e81fecaa37676feb6131adac8851f659026c4fa8727bd24b3b7ad53088f9e39a2fe8257bde9e828a68e5ebf37227ec469e5c1b8f2476a321a62f1442db1f13a4221fe913de8939a9d2ba602a39,0x27e7a67672f8bb52d31ef3622de82ee8f35b418c54cf4930e780dc5f28f5cd6145d7abe8f3eb55023392963a31ead734b5b093f0caf3574425d0e388392430863fc80906d2106bd886570be2b3fa29e8361eec6781286ec47ec98c2bda33e89d391d8cc3b0fb96b99faeb7a31e91c7bb67689bd0de1122c21ee2a35dab35f2eb0a1cb44760df4b0009ea1391a72a02deb34472723f88cf6daa6c9fe2a2dea23bc97b675c9cdb8a043a82a27f0f3dd010986c76f64121fec727c7eee214fe021709d9f83a2fea4a446475e86d3d7ab038debd057e26a64555fe5782c2c9827ed2cfb48bbb18a16a34b79d016c024137fcc2b9be9a37c06f026731d236c7dd1c13129a23ef2f44022c9f5fb5734ba0482a1ca4d159cf0464778822a262cb1e4c32ea21f5ee56894afeaf23a82e23f025be7588c302d7c2f5918c99e425be64fb1c2bf4cd2f44022c8e0444928642ab162852b38a003f9bc2bf094c15d29d61c92174d98a3021f49f3d5e6de74b4a36ab9b25eaa63b44291e650083aaf1b0c232620f1894c896a36a85725ed263af54cf4b6456390adb0216a32d76a996226fc1d03eca86573a50d5125a6c2a22,0x2cf24d6a4d9244b1a671985f84dfa3671aa2cbe6301663ee709d15850d08150c5cb582dce26d23f421f224ae6655e06dbf96e493a2ae8f87158d82df328b1933041a1bd080758dbc23f23815bde350714b2d37745c20fe0c3f9b1d0a91a6b94a6420ead00651816390a1d075aa2cb94514656432a3103aae42df10a254f8d0f5e718adea98f523c9bb8c9ac625bcd50a906ddce1fe8359b582b46bb99140dea9832ffe6fa3be8afa80d9c06a42f045ff84bfa8ca237e8e129e36adc3012577ecd541ff493591eb37138e34390a01ff05d761a0762714a45e8bc3ef4b1fcf623765c23f0a91a628a5a83ac1126863fc7fe696dc2fec5d7619d3ec714bf88f8b398cda602b15,0x36524d0652d44d064b0e4fc13fd83a5868e89ca2704ea4c7a8174c95238c66e564c387c939c18896a2628d86f53d52c206700144873a8f09e8825eb2df6e889275e14e512dd289ca2b14747757ae7ba82606673542b956edae89abcf12841d147263a6d6a2a27eb140b915f2cdd7c9e8ab993d54d444483d2de6226edab77fb4243b2a3dd51742ba12d36d5a0c14a179b2fd9a560623ec32f9fdfcec27956c6110d82c990e46df723f9df1aeff5b5c023ec26b66277112488eae8499364b2f49cce4ed99548beea36e441ff190e451edff11ab4d720192621ed01e85acafed35f38d0ac5e4034c5bdc8f8b4c625ec8ad8842e48392dc2b65f75f34f476c3edc524882fea3e6bd97afe64df4c2094225ec2e62dac170f32c6110d82c8862cc49c6a2f,0x22934629326292e62fd27e43e4c4f16765674566e52d44862d2a9dfe8ceab064ab65fe8b67d5b1352c25614e3c8d0a27546e44488bdd26389135cd44819e2ed4613d18d66643708f286daf495ab84cea4d5c5171c8c1fee4f5605305b112c96f2044bbeeb018776d7a0ff6dde17f912665b69627ec447588bbaae4507137621ec5ae025861281a810538223ed17ce67deef728ed1961fec99e5a71229ec9478c39e70a22e88e4986a42,0x2ca245dca685d6e25f1ce6fc73490e8078ed3147c3bea2b05e3c0426db1054762a3e4e27579502f1e69ee5551e278b01a2d6afd18d425ec4811e0a17084c6435efbfa73e0e90a21fe85dca6322274e87a20aaa3499725f8086b95ccccf242bce62c1e6313264a4a1557f23107daad09af91e978bef386a3a19f448c25f84446f2587e654e30f39d1a28515f27c7015852c25946bae5b9d7ebae8cce2832851d055d6a6bac1cbe7daaeaa5a602ad9,0x2ca2496fe6ac2c584d7bc320337032ea70f19a28f47e0434b79b7c915225f4258e64d25922427b288c82328d6a425926bae53b70d91669f7d0049835b4718d7ee4915685c459925f267cbbfe2c69342705821f1ab2434c960497b743d6ce324eaa4ed25a602a9d,0x32ca531a56ca591e59965a365aae5b4e42dd8688b91e599653ce5a365adf8e468cad8e56b850e2cc4906a73,0x2c9e4d164db64dde4e2e4e565a682a37,0x2dba425907c58426a87b22bbbd43129f8270fd714ea44434dc225c0fe2da0d503b7267e8da35cbbc276aac74108d4a9e6a3c8bee99a5ebe9eb7e21fe8220fe88dd6270595027aa72913286555162d96990d8f126143cec205b4e08ce750be95b529e97760d232e5c25f5c6b895a0ddc215c943c21ec3773bdd9bb4e25b57a257d526189df5a1dc7b6bde7496ff943c33ec464b8a6b4d6b9ee1c563c9023f22a358f3407943edcfa6e1d45e917bc373ec8241cea142c4543c33ed7ff90fc34f5d2c2f22766e4a7b92eaafa3578b61fe85e1b53af99ba1d0f2414dfd626118e4c50166fc93e1fec6529a53f6328950ea9f61fbdb474d921c85c4582bf2428a6565d24149b242a004943c25ec72223e982ea0eae325a602a25,0x3fa373fe6039894c611e62fba7acd4789376c70e8027ea6a8ca4bcc99894cc7bf689c5845c7f34dcfd3022bab9124268e74ce8040eabdd8efd760223ec268e6646d2020234cf4dea2f7c6bcccc1652e21fedc1140c2c82330202712f48205903bea8520ecc528025eac7e168891673416e86c44287756371f3c2a535d0802fea635e9d6cd9c1fbb0effa27e83abd397a58bb17658788e25ecb35137c434c29441f2ee798143583a39eab2f1b3bc0c7b788ef7ee23eccb8c3da445276038d07266284832829b2637bbae3203e3ce41702e0cf7ebc25f8790ba53f6fdb13470f3281ff2270471524790ba5a47f12a3a81c6b81ff22b7e3c39400d16ee53044bae4bb242299fcbc251354cb163b561a63b4d05b08227e834c321948119ef0684154792231e8e21194d3ae1e4142190b344568a6400462e804a27046b125cf6b5f3c4cd619732467027085517c3583b2270bdfb4681fec27846a4a7af3d4ceaa4fd5862232f1cd4d9144344bc36c3b71a0f7e7c23ea813b84c3b0871080eacc48c6a81,0x2ca24cca4cf24d924dba5a602ac5,0x2cc2529b7e29c0aa361215a23e8adc5db0041cb6e5996cb1e802dea35627207565ad423082f527832421981c7b6984c62c3b1d02bd47104633a3d724113dde32cc025f19924ba12659fe95d45a8def58681c88823f2b8a5d72782395d0d161fd8c88cd1242592627f1014ea58f682a1695fc80c61cdc1ba25e83c41c6fc8263f78f71c78c6e701a87b7efac423ab263e6510384221e8fb994194fa58776832ae421f1494475b389ab280c8516381fedd2242d4465b4e808b4ea5843a702ac1,0x2ca24cca4cf24d6a4d924e324ed25a602ab1,0x2a46b9934832fb8857c462ee1225cfd9e883e122a25eb91245bc5dfed3037f42d7e31a356e2ded41ea7861f351544d4ce21ed436a662c964e53044bae44c826ff428a9ae51e0fc08021eb76447db830311450d2d4594a4269e7372d26816b5092842c362bebd50b124549e799cb66b5424d081aa788475173d50d63e45dd6637f0ddf1b3c3777b4fcfa9cdcc0ee8388468ae49269fcf9136c3d145aef0c7f484fc37b14802dea7226db45055d487fbb1b5fac23ee4a884af63538c8b7315f225ed91258e2c2af554cde7160e1fec23804d9192ed850ff0675f04c04494221ec28f945c1b26fba8ed172022802fea8aa9ecab3b665f1f56e21ed3c4d4140914e4f4cfcc5dfe71e3d436b0530c487428963a529c2a31,0x297127f4e6bfb36235b746e8c23ea5df866c98ea0aa27326e68abfa6bb8347aa3b4f6ae86a2fed1e3d8f46a10a57e2632f1d4cfed2a16a229e648736882c04627046622452afc65fe44eef13425ec3ba46c6881e4e8c153b681bb441ff25902645a838b6e0035a59708db063888cb1da8cd572f3212c2691eda3888cf03ba465a9bcacb1d12db8d23d513a2de8758241a1d93c54c2691eda3888cf068a48c8a218a78832bc42a27cad18ebe16909d0760d32b1fcc29ee356262ac66816b0f2fa321ae64c8fdb53987f4c7a32f9922cc269269dbb58931a37acd80e4311342bec5e027593da19e6c3a2b8a6d49fe7d33ebcf321cc5a284a8ccafde43ba465f82fdf5d87197ac3621eafea43f92a5116e61186a0e3625eb7e6753ba656f0e59978834684208daa792d8720d4906c88c1fea9a449aa4451c4fe2494376a344296a2ac35e45e0262978626aeca3285efba210974e5823f3012444c3e877e66076c7798e21ee4423be435a984ec6ec92c87a23888d5028750043119e464d82612e192083a40bf5299e49a44d5f26ca46ea5e04650497dd5210713d9ac3014175f30f48d8ac776a08a4a369a550be02da6799adb4222c2d03ca6c12bc18af138223ec77ba28ae26c48ca83b7528a02dea930c5f024673f60c8c21ea3584c9049248778d7f1e4bc6b21fec203cb10fbbc8d6aae6f44d22281a,0x2c86535653545352534e43bee6d144436185bb98512c2815401a3ef8516cc1ccbc5ef0825866923939e5909f0c58721fed37575814d03e32c6d905e5264c0c9bb1ca222f8a401db4593fa9e9f0e5283a29ea9424581987027a52c94e5bfd65150c4bf48847910f34c64642eeab362e934653445a982a2b,0x33aa489247f24442e83a8c032530f09a445f09f8c941442896441fec478e05425c34856bedd551390c5392672ac1756c9a0917e221e84b1d42bcc4b086a4d5847a24261353412235a5d51e8b0091dccc536a69e9276ec2616da22beb1508cee6582d8f4f0539263f94bc17996642beb1b07f244436cbd3c88c5de262ae503749b8d716c22822ce2d20af04e7a63b946212b425ee2eaa18be0b00aae43749d73fa35e5193eec78e6778296a7402d5fface0444c0c9bb2257346d8ca045c62893984343a902a19,0x22f3e62f42654f277200faa3bc8088dfe41b29faa965cae756641c0a32cdc27f023b13cf8e4ed3d253ce44dc414f2263fc7150422425c4750e42d94796f875134cc25c4751242d946a469cf4ae5311358c4324509f6588cc9a4cc25512577586812f1352c86a43339e2363e70c5f47a666f083279c8742afe42fd6a84566016c8b22064c80cacfbe18038dbc84dd3098b59f2c83c0223e856bedd551d90c778c45233c50c5b0265b623fc7090422546e54724e6233dc6645225d8b3c5cc385a779bd43b94c35a595100e29581f8b82db85904324509f6588d3c25a8c2a6a,0x22f4e782e430b466b831190cf9aa234fcaa2c3ac29f0212174db643e0e2d82c3ac23f1106afb226fde1555b42ddf025f05f8acb6498f4885d608ef58e330c427b288c91e615a3be825ef9bfaa03d5355316324da27f0742e0ef18b0f421ac9821ec8480c647ca54f37ac223e892315f27c6f78c52c3eda645aa6705320a428f3cf78ab765d435a405608f74e8a2b5ddd2216a6afcdc9a2dc04f02654739450467e36d8ccaea4b36e4245461ccec8c1fea4ffe8249aa966bccee4642956d831ec3ef8fc403232511508924306b1188c483a6483e64b92684791fe082a4233163fc4c23f02c9462ff27832553ca7d0d1265916d922c11c25f19fe4b1257467eb3b2a96356c2c1e62cbe630166c58359455910c54ce624ae6ab4259d2811d1207706546812507158e437f24d7ea49bff1162a65a47158e427f256397585b8996d2c028758dc827f24b9270f66ac2694356b5c563f9bc25f0afd47800e0cb44ea012b5c3aaf023f0a91a6b94a67dd46646a0c4b263e57d83aaf021f020a1de471190cd57a59f5e07a6fa8b03092b285b5e57af94526fcf74bee30308126eba51e850f298016390feeda274917c79c0c23be84594655726587e7a2ada48b47c82c4390ac1ff0451e645be62177f0e623fa5437669d02a4078a2b3a52d5125a6c2b12,0x2352435847d4fa3a3edd0c1bd3471ed4dcf9bfcb442f9675eac9619d75477a7e885631ac1ff2543482e5035826a79981e92f76994a01febc20598652a2c19f3ac4faa6e9e475e8ca807e85b40252ef9f21fed611d1d3650dd0c1bd142105b17c61cd15523ae35245e000584485631ad5235b9e4dda54b6cdc646257710d32c1a4bdbea72a99b2a021ea660d14d381daabb2b9f223ec280dcf9bfc74202948e5bf5ed3009623fb857710c2ff2b58a6b5787b4faa08a550011e5075376a3e6bb0cf3965c57710cd23d02de18beaa16b87c11f9f9f30c5df865dd1e6334ca14a3446c82751a5835e4362436a4520a01,0x2ce24d8242bca62bf262c1a62fca6d8245902696089a8671633c98cd422b39e90ab44a5444544246cc494983f9d110504519bf6a644d3be7c23ebfdceb8536f0916a3e8e63f7e79664643767cd04b1468d8afba19509a7125cc5c759a78c7d2a5392622822722bea0f07f24353b84da802a6d,0x2c9a4cc24d1242bf4665826a2734a3d53502154f01fec3bd2657d664b886328868426b8e44c2c4462c9462fee68c4fcbb64df1356c23188c8ae0254ea42245a702a85,0x2c9a42f5262f4e69e8595644914f69af08c53cd1b24c63622ef997822be8b3606e40f42ae62e7c21ebda48d98c8ccd1242bca62c1a62fc677b44b0e43536d3ecd6f6dd6c259465790658586bc314f08cae445dd065e98624555a6986b4f16c4014cd5cc247d6b4ea42245a702ad5,0x2c9452b5efb18acd70907ac6ae42cf34ea91ee3931ab46ea289ca6f356b6680508eb4f8083a2be84b86625ee637af4b0b0dd65df0f70185f192631ecd4623a4329c248c2a1fea3d2f54fab963b6a22f614784fe8dea99bce32627111e6a8b076418e97f221edfc643c84657c9e296918d427ece047a16a10c3282bca62c1a6267e79d44cde4d06430b6426032832ae1706e136e88ca9642bce62c1e62cbe6da65595ac29d470408630a7aa7370c31f371a425e77c70d432851502b38288ab472546e42784634ed0a2b9e030c8827ead14488e4892486445ba722c31250da63a7c2a96,0x2c964cbe4d0e469e4bf3459f91ab0fac7820df56a03e7ac9ee13f183e70c8dbc25356aea57152cd11d598e48a1fecd9d670eb458e78fc8c1a1e368742ee316996a83abb1de37083b473fb62070dd4f42726d40db106d754a22eaed0e5c81d54fe81916f03b244096e2ff1d7aa7169bcb1acf5b83033b43a2ee31f08ab21fdae8a19b76802070d24a63b46d29fb88333b054420b0d7bbd2fc0ea5f68bb69715024dfe6c57cc5082e851721144dbd7e223ec36b611e44c3905f71fce3ee558dc3241ba539164016b62ded14de6e2c83884656e44b6a7c2cfa70d3215245644103b6373f8d0dd6549654945a782a83,0x2cbe4980d1c68be06ad2e62aa3f30427f2260662f3a626066b365996575aac2395d8d0863da48bd8d0ccd864dd64e26549654945a782a97,0x235c85609cb103a8702c3ac23f0586a678b3130bf66a11a901fea47f274e9a6822ddf190586a627d26f7513a46981d7139ac3112f60be080e4e594e9027ea23b13cf8c4ec25b4667133dfa12abd5063fc4c21f180cf501fdea390d1702cd2751245f267aa46ae55c862c11c21f02cca6bbf5a623a783e76c4e27fc7bb2276fa857aa73eca0e87436e39214da787749285560eac374822878f502070c43dc8329fd1b818f3c495fa2de8418938eb6b4f98d6117187e29eca6f9f9862b6a1f55e88175532c3a35eae613c940dbbaa1baea1279b37e2fed4e9b219ecd2c183cb84efc782b2de35ed59ac59a2e833056348d4444447090e9c1bf8c91ca24d6a8ba773466c1a41ec1021f437cc73d63d513fbf07158e423f2a624252e6de55e3f9bd50df7be55409bf1ea36a85d246447a633c51524390ad505e1a67dff1fcf72de2e6e2a481749827f3b9d364b9a9028e9c8d89027ea2d727aa642d6a6330f3a48ce544ea455124e63a6c2a72,0x2c9a42f52635c85609cb4f0bf442c3b023f0586667f28d084370f68b06e21cd6d8023899fc4317e704a239e860d3723cec27cc91cb9564a6a470ddfde0e395d13023b13cf8c8ecd12425907cf842d226384a6389a64f0a64efa64f046d42d7fa75090ebd679614f0cce2a54ea4e43a702a71,0x2cc4439ca4747a890d216075098c42bec272d9de43d4f683bea302d7b2896b83008a559728dbcbf116e8a86c1fe6decbb8ee072623ec980d1c2285a83b86df5a27e825de689a2b56b9c51efc5657e0599262fec204d89524c0f6c59782c1027ec4f99ae4b38eb76cb338404b28831ea26ae625de63d01f9b3e38b3afa16a623ecfa447adb77a59b2d8de48882bea57e114055285d8fe4d38625ec567f6dafe328a8e461526580664b566a664252e6e79723f9bd5057de74945aacd66688ea238e72e2445a813a4ccea455125363a6c2a9a,0x2c964cbe4d0e4dae4dd64e26549654945a782a33,0x3f624d0644a60b1dde7bc851b2651a668d00eb43ffb0f057c46699f6607e74a3e14b922a27ebc6244d2a622446cfb5438be714b91a5436a662c9652564e53044bae4bb24b8444f046f4550db3e80ba14f1cc4d2a623da4352189432f27021eb6c454a18b1144cd646591a458e26338269384562cb4f12da82427aa622448525c270cae83f4f739af48259a6472d4b1ccbd219cafa1fecc43ea3a5d86d071ab741cac767ae63693ac84e2232e9e9aae035f221ecec3cb0899eb5f134121fed91a432e2633827b63ff10db2763671ca6110d82c856329c2a35,0x2c924ce24c9243e826450a64504645027322462322faa08ace24d5a4d82420ca620c263e3433c5144a5444544242bc2694b8e10c348a16a48242594789c809b8145727dea1821eda63b762c8dac47ea4539273a4621a2bea0f07f253b80da802a1d,0x2c924cba4ce24d5a4d82544a54425a802aa9,0x2ca2425e6761a425e26661368825f2625e66342448185866e7d86c25cc25e2630889c8a3db50e74024276ac9a5ba171505d8f4827aa6b245640c48bf18f94c25da666129c8a25f269a4425ea767b6fbd9ddde5601cea15ff225f2d924ff1e9846ba239f36641fec25da646061f89cea25f2625ea6c964d864d925f768c5f05f6654c25da754149c8a69a452526524662ac49d5b87839601706a646aa46b24763f8f88c69a45252631a6d263ceb50d6a7ac5ef3c025f4790f01ecb239601506aa5c6446b24763f8f88c69a457f2625f57a825a9b6f82f3c81b1ac6a233ec52b6f5bf5e88ba14c9c23ea6aa42b28275268948705ace97b8f88c6a245df47f768c4fb58474a6a646b24598f84c6a2435a46a646b24ae4744d222816,0x2c9442bc2625d662f22792c45626e079788c9ee42bc662c1662f76632d46a424064267ba32ae19026126350d6dc46b6e94c2f6862b39298aa2f746b3445886626146c4cd9f48ae4c9645ac2f667c354193e8b8996b46e43a64db4488e49624467d9124cd46a48e3a7c2a46,0x2c944c9443e826450a64502625ac72ec42b2503d99790caea4525279fe4236bdcdb842390c170dac47ea4420602d69ac2bea17112a451c3e420dc47e23a8223e87f253b80c39243eac6fa168c62c3bcf0452a6c1ef2a5558d52c325e79fe4236bdcdbdf4390c170dac47ea42b55b7547802bea17076173b88c2bf46a8ec6b8ca6ac4a6915837a3fc5cf1a2c4a23eee7f13e88dc2bea01ff0b40e1f31c8b853b9ac2ff279fe4dac42fd7314696452cdac5472476cc6634879ab06390c01ff079d14e92a6c66e73b81fecd644892456bedd2f1250d46a5a7c2abe,0x32d052f8534853985742591a596a599259e25a0a432704b5228e4846aad,0x2c945c4c42c32751242ca462b25372e2c3bd102c2a7956427d8002e66a1dcb61982d7fb2350a47a241e9384ae8a3f9f0f02c227b8d42cd0c42f2463256651c4cf06bf17998d5ccae442f1462f127b900c1cea10adfc547242f146d644892456bedd2f1250d46a43e3a7c2a1e,0x2cc44d144d644db44e04425bc6260c65dec679f81d29b621e9daa57b4658046585465ed264bfe646446332c65eca65e398390ac5026ac626fc62d727aa642d6a6662273a44ce544ea4551246e3a6c2a36,0x2cc44cec4d144d644db44e044e544ea455125ae3a6c2ad6,0x2cc44d144d644db44e044e544ea4551250e3a6c2a86,0x2c9442f5262f4c795652f44260c6ae44e623d65db2e5de395dd702f42623b13cf8d4ecd0c4a6c4dac5472546e546c546a5a7c2a6e,0x32ec56524d04564a564652fc4b064d044b0c4268e6b124adc570c56bc46625b3d44d642563e563a45629c0a2e,0x2cbc4d0c4d5c4dac4dfc5472546e546c546a5063a7c2a82,0x2c944cbc4d0c4d5c4dac4dfc5472546e546c546a4663a7c2a32]
set_option maxHeartbeats 0 in
private theorem ok20_0 : ∀ i : Fin 32, checkEntry 20 es20 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok20_32 : ∀ i : Fin 32, checkEntry 20 es20 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok20_64 : ∀ i : Fin 18, checkEntry 20 es20 (64 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt20 : ProgramCuts.checkMasked (cfg 20) (20 * 20 + 1) (initialMask 20)
    (es20.map (fun e => RebaseStream.seed 20 (e % 512 / 20) (e % 512 % 20))).contains
    ⟨0x1104,[(105,0x902240820220a2080484890251)]⟩ = true := by
  decide +kernel
private theorem blk20 : ProgramCuts.Block 20 (initialMask 20) :=
  block_of_entries 20 (by omega) es20 ⟨0x1104,[(105,0x902240820220a2080484890251)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok20_0 ⟨k, h0⟩
    by_cases h1 : k < 64
    · have := ok20_32 ⟨k - 32, by omega⟩; rwa [show 32 + (k - 32) = k by omega] at this
    · have := ok20_64 ⟨k - 64, by simp [es20] at hk; omega⟩; rwa [show 64 + (k - 64) = k by omega] at this) rt20

private def es21 : List ℕ := [0x256c29b9040574b115a84d535fdc8f8d0717c032cba80aa785623ebe4b61c8fa18485e7c1feafd5d64186e574a23e984cacebff56fc2d0aa6ef29e006a8ff9987ace2689821f02a97b231f4ed093776a19ee7d6af4e2f1e7fc534a2b105afe8027cb636188225ed0f860c722f6bc36dc36a0ef0c95a667dca710b96f6f7d47d8a2784fca7aa3b34cbc564ae45a15c2cf523457cb988ae09c9787657ab093777fca3e7d6a2d6541f86382e57aa6ac32a1ad6e6578aa7a76d1c1c44578adf094b71f4edcf5b307cca620b1a176ca5988c4520b28aef4ac37eae5bb39ae750c59c8fcc7109c87dcad31f58c27e46e26898d1a4d9f6300c,0x2e73733c5ac77a6a4f3ce277924470773f82561feb13d4f367dfd8219eac21ebbd57aa2fdf0d0944cbc626583cee69021ebc83303b40a4f32e30b98e9ba364a98ac1fea6ae6661dd7cf7ec1d0aadca3ee6f49547f0c739dafb738b7a684d8db246065ad4b803ab4970814869b3cfda4aadcb56ab29e6ae574a69fbfa5dbef47f6d69da0900ffb7695be096885755e145205625ea6003ae5c4774c026d7dd04f00d93553214c57ca88218d18d17604d9f7b0b9776338de20578a40ecbbc4d9f6f076abb86855b8d22dae41e04f65ca4f3ae9d0782fdbd4fcc4e6e24a71e27f051c47a6cc0cbc026d7dd046b9d64fdfa2147fadae55d035ead2a459344cbb5bd68d29021ea8417912895d47f6db5f05da6477efd6561feae5d53da0b1072c4d9f7d039fb07bc6855b912cc4ec86c07,0x2586c43c08a2c96458a41c3c8e2dec3af8412d6812637aad09db2cbab1648dc8e1fedf66b67e56ea5a095caea10914c203023d6570a6894e470cad126e88ce076df71816d825eca07c8e26ec3a406c7361fef0c4394a8fab9df6ca15a6cc32065b923e5101ff0b74003b9e30bc6adca2f7773a73dd4578a2716fe9298fe718a3ede0921aec92c3b7e9f51280c26d7d9090ec23f0618ec96d9a1146171abd42f190b129b9119382409b2ca471ca7a76ec8eef9d218e45623eb5dc59e03e9b18657cd7438d3faa4d9f6f1e071ad2c8fc69b41891223ecf8678ef15ca4ce71ca6a731ab35bc8f4c4ec98f1f6572a33c67d4a3ca99caaced24a6527b7808e4230afa8a760f,0x235fa14e16b2699a561fea9e46d2a1b113c8f8d93357fed4dfd36c7fae818ccb48a235136c5621ea5c605d52ef1cf4c4d97e9eaf27b2da481120997d27b6c4235c4d237752d0c30568a31a510358ccfab462eac25ea2924f64620574a48deb7d0570b00e492cbde1826359906200cae4570ab8763143b806ad8a9f44d3c944c8ad038f6cabc8e8ca345c16668672d75559045ecde89aae56ca4555f8ff9c8f2ce0613668684b94d24913a52b773f0e6db28cbf50684b955269cbf36ad8c640762fcc238cc21f8302c4c58e71ed11c431ce25ec3221d8e3e49cf0dfa8ddd327a2dec40be2a3086a2d32ddd388acea27860ff1624372315314f436363532829dcadd7360a94b311cf8c5439628fc0727b6ccfff47738cccbe7dec5625eb7766950f0d0aa6f32889f5fd1d72d1a4d9f63004,0x38265c5c2fb3d97a012bf5377b368ac31ea29404561981d1fd90a6df8beac31eab6c5c8e8c480eca114cc1f218b900c81cac31eb170a552a5858fd9a8a1fedf4c249acffc701dc6aec825ed59da568b5f93c33db9fac5788230ade5223f625528d3b31aab86d16580fd269995f22bfbe4c434b7d12be85c8e1fed7276abb4f3be70d1a3ca90c23f2552b65d96194efeac1feb31b83cb5d012578a301da76ccec92c49df856aa451cc1caa1049e094ac23ea267001b4563e2cb508e0c0dcf0651860b207ba25ec9f2c8d056eb7488502351ead6a517b70fe396f2f469b3223ed76447656ca6353c8e8c3fde4684f1d562d3b5a8a25ed0758fa4adad57276981fecbd4bf456811eb36ceda2a1ff23ecde7de5e31f910b18f7513c0cc5f22e2ff2da86629ecd5e92c656ea6b6bac540f1fc57aa500197f13de99744e1ee89b492a2bf32f1abb5e2e39ab8ce2ec825ec48597f0ab1374844a821eaaf3232aa4c1aad8a505ea7bb056b63722f1568eac2feab020f0103e64b8c4ad061ff1c3e87fdd46055a1040f9b3d762bee2dc8e4da6c2a10,0x34b44301b13a80aa4c17f7033ad03f2a578b96c39db8a8d91153885cb53b7a22fe95e57e434890a3a045a377db1a0a9427c0222de8e3844f74890ae1cdc288c9cbbb9f27178f887256b37efaee41b93910cad29c88adec3ff5bb17e307e36e98b792022ac1c7babac97dba824890ab29c26f20eb502bab60b8c9705bbf2d58bcca7862ecc1ec7845a92683baa574bbb873bb51b6c446c5a310c98776c4a115888ca446c5a240d17cf6c5d75f99d62894a265727f013cb67f8c6113ae2c8b95a81fbfc4f3d5fcb6b9fbe0c235e85bd671a842894a9bddc7fc8e83afc7b232d7fced14239e8256186fc890a5758ad0e05dc1012e0bbc22be8c04242d08cc1c5e881fea6b29842580b1c48ab3315710c8025d948825f7e005aa25783022fe946e456a6c056c96c5bd4cbfb2b8b94c4014f619d340ef03c57a229e93606c392f4b037e7f358accab6ca088eb76c2adff80dd4cf421ae209c7d2a898ac483881200c543069db0337744ccc49c6a5d,0x252aef653d053f166a3623ea339e6dfa6698fe37cb8464f1e182398df5ad580096ad5184e6d1865e101ff46f8836685bfcd28ff7def1b52745c02600fc562deb9e4c15bf8adf34a841fea79ee86eae4ba904eb68223ec280e469af6ed21b6821fec3bc63e730c3368db7045776be2625b2d51aee44d9f6d033c664b13fb17ce7dd4c6fcce45b24eaf2efce57cb0690f11f5c622aa23b6e1ff048b00f10b5ef4b205621ebba2fb4376830c349fe3f278ea7b6561fea79e6cec47c4d9f750336875e01a62a19f9e7cea842dea488621d788a50db0cf837a21f3c4719168d0aa6f1236f26752d8f0ae173c8e23ec401707a6aee0b7dec5623ead8a48771e63753933090b10c607efba57ca516199db998fc648f14267f027f036d9a06b6f6834c26cd32daa852a4efdd6183d76836d56a4f404be854a25e4201d66854a50291711741c858a238d6d262a47c7a9a8423ea39a1aa9f0fb7689afc8e23ec238d6d262a47c7a9a8423ea39a1aa9f0fb772927c8e23ec78bb12edb5c9421d567a75aedac5c8e1feda581cc247eb225a22828427eac3faa879ddf713905f406855b829f221d567c14c51af5c8e1fec280e3fedc684f8532d8d3b9a0cd2cad8b862c73da1ec1b605f5f40a826d7c2ff028439d7a7c8f2da26748300a,0x233c2633b662eea888acea569f3669949e56adcab07ffd7f50a397820d8b2ac2bea3fe4fe3fcf10a684eddb2569f3669949e56adcb5dc59dff0f63419fff746ae265528ae41429964adca6ae265528ae41adf146adcb50826babe5972b5d7cc24d03a3ae15d74d7b2d2194ac592c358dc5627ea68d524013c875d78c5d8c8118657ccd568bd7eb4f6766adab0273d0d3b27c223af9179718a69073f77d0e2ac1feb00f0c0de7a6ad6a5c4389e68ec23a794e7ccfbbea29f222822a688ea9f03b86b5d70c422ea373f8e68266a1b02b121930b12ed02f775d625ec394d4a9e840ffa814d0d3a6b5d631ec6feb808629be8ec9ac8226b0c226d7d10874fab1b6e2684085621ea86105be6f3d19ecb8ec823ec485441458266a13081390671e037a3ed0aa6e1ff32c0d955da61226d7d908226c0d4230ba3db16f544babb2ea4f8839eb52f20026d7d507a7e25fee4286fdc68823eaa1e5261172e19e31ec8e6882beaeb9304fec5a576aae317aa8ab215d78d304a9eec8cd5b4e84c9995656e6855b81ff26d78d4de0d5533c4b65a1ff133beb7c834729138c57be141d0b2fe4656291225ec2768ee396230b5d4f368e4cf9fb27209,0x252e6f89fc2f48296074b45b42acbffdae7a2b0ffa1feed4628c591bd94297ca1fedda48bc2c8de84970fa153adb96a98c28e7fd8ef2052cde65996b4809c65b313c7781f81ff46f408b8b8d3d8218dfe059055bb69d6a83cef42301d8f169303dbc9a4f683e2264e9dd5ff97c7e3a84427ead2af8594b5ac518a83924cb028e7bf99b2b12cde04ab7b60a18f509e5f1210e19b8fbfe21b440ff590db866da2506823fd2c83c62a54dae263918242e887a7d0c380303dc1ff027b217e0f8320c1504cf68a4444e3e3426661ded08e41ff9e476b816a8126303dd90a6fd4002b7afc305c1b06d6fbb2823c16998c30534b48c388ca3b5d22f68608063a587c14edbfa9fcc223e827e2fab8adc780154b421ec7abf1e7e5dca54b5ad95fdde37818d195c2304889195f82c3216cd027b28901a230489516c975608cba3a8c2a5c,0x24f5064bde6b2b90acab7d3df37df28ad6befa796cc88ad4bd511db03a8fc8f6caa3b15370db091864d01b54eb11b1c1716fae1ac229c39c8b02ad6bedaa99e402ad4a78d4262b090c4cd9658a6178262b1b081a963bed71e6ad6c7e1feed9de7b47ad3fb8c6a021ea2c11d1864d00b4911889e130114adaac47432af16fe9fc7dae023ec3b4579c8d58ad6ad9ddbcb021441ed4ade257e21f44f4b5f12dda17b3eac21eb06df5c1fd892a71a7acd833d390c82df4252557f199859ccca569c5e321614e2bf98151d1d8438e68d24f506502b1e6a0ced507ccac23ea2d62b953fd9cc57aae44a444b9900525b646ac27eb1195ff2383efe5f62f190a65c21f8360abaefa467156684aec1ff351df3e4d9f6d0b7517316ad0a80322cda32969c56a1ca4ee15097f80901aac1feb6d72eb43bc32b2e3432be55029dc8f8d6453042816b245f8c253b264148cea53831452a82ac31eb00af22e46025b4d51b9ba56ca3d8f5f99782808e69725d74d6aa18684aed5256a6a8a1f8de2bc6d0aa6e21f279ad380dc0064adaad86a468a0ea4c170f4230cae96f64bd46d8f84ae8fa80578b6674262b090cc51ce6c03,0x22a441c4d1631699075a8827ea298b61437c73cee6fd60a9822bec39bbdfcd39b49ba242ae063684c8ab4124dd5e3a2bea51262203685cc95248823eace1005c55e0249fd1906f8222881699d50e9108a04e2deb362472cf70b01a4572621ec38e73fec032841b114090a90dec2713f7e5a7fd8881fea4e288890f0686fa828e58d3629cd239cb08825ea582d634fe0b4b02eea225e85d875f2c8cc601f38dd1ff28f803a21ea43f2b4f6870aa0e24e21eaadfc27e290bfc3a899935e11f46db8877d69d34ac739c25caa9757d72c35a3c28c4431e684776421f11b5f45ebc560f8823118105dba32ca2bd3090c214fa2bca2cb52df33e95086174225e8398f360a0f3594c7828b4965470326c590c79dd95608edaf9a56681d5811ab9cc32884bc4a485851ae004e356d1ac49fd47ee51af695b4e56887bc3a0821fe90f9af17c6892a2e00b3dd614cf5ac623e31a25f03194c37274e6a2fc8d3e4c43a9c685a41b93d02e7353c05e188b82a1feacd26eea0d70b2c22f982740e2176c79c621edaa48959e4fc0a057261fec61491e2c86774658278d176367cfa8b1bece0ab766baabdae582cab08ffd9cdb9b585a25edba248fa85fe99227ae028821ea961386a4aea4b92a68808b6538a2d7b5025de0a3892a42a33,0x2de842f53042ec2891e98c237b8643afc51e98c7a83c5c1424acab51d00b41696751e96dbb04203023d71e90dbb049d7e27f55a211662e3639b9427f0b4da71e8adda233bbf8ccde8455b805fb202d7f6dbb046df50ba357b838844f672ea68ec199ac787c3593feb12ceeae325c40515d052cf271e8ccde84330d44bbcb0890cc4743a21f04ec2a6e697164b26d90608668b3834da7ef997e2cd501ff09c36958fa3157f18dc1a096fad3bed9b8c5d648c2ff46844785f51d2b356736116f03e83190306b1e88cde843307e0b8b2b81cd24743a21f033450c324b1832dbd84b26c25f0796688f46026319e80ba4acc629f03f6d02044d48df262cca421f1bcc910804e9d1f745cc25cab4d2ef5bb78cfa3cb4c25f03dc71e88cde84fa335494ba299676981fedc01d138af7ae7f699cc3dcf1e88da6c2b4b,0x327178559808a3dab686a027ea3f729b85d48d4a39087cef2f294b2437346d284eec9c46581d058280c366e81bba7adc484d43e4b48fcb18ab7e933ba629ed2e177fc9b5aacb5151e8bba62becb8224aa1649166db8844f66cd075dcbd54c8d8a735beb071c8d4aa66c21e5bcf13a0ba8e098e29edc48444f672630389002339bab79ce296668c33d426caaefe1b7b208a33c0aa023eb406e61c958c5a8a47cc36fe48bcdd9c338bfe39751c35170f6df250713d3728085137a23a27ed2a99463ca9e5cfa928235a3b52b0e2ed70e21ec788462548d0b14da350faa22505c8c21eac5bcfc148c48d6a3b4116debfe1c3c2ba6422d0a7a22df27db6ba4329f9c36dc48460e8b5db43ec7ea8c1fea25ab47ea470b4ba4b822ef27ea0cae4c96155daeca4b06215d227ec9c3acd1a8472a20e6a023ea26b0b0d6e911fc53ca2fd27891d2772c61222847,0x238e76ff5c174839bd2396f221f4c4f4c626cd28f2ad0a73542b8c4846c8daa49f53ec5ee7948013c65ef52a2dec61110dac983e441c32bfe0b36756f854ef516629f0e342168ade6576b42a49a6a18d2bc152a1fec9755496a6b8892391486855b827f35d361b211731f35b86855b823f34c7cec88c33cc64e0c4727b3371b43986855b825f316af0dac1503fd2cec821ec4e0c5740ba6028034226d7c25f0640a64b23e3d71fdeaadab050de52206bd72f3b3369780aabd386bd61fefbe65063c52dbed89a20ac27eab06117131c05c102f190a9a41ff933beb96f0f0a8d8ae04f1a19f9f52b2c6c7214ca92ec8d8ad9de030f010fd662684e3421f30ec695ebb8148d8a3b0745d1865048f5655261c94ad2a2fce5f7b4c7908cfbbebd2c2613a1d1fa38c0303368da25f0531146df959c7795e230cae9623f7e7926ec165c8f4d11b86e11fe9b45084d9f621f021f9438d623cbc4b20421eda8c1b6f783fbb6ea45e21ec455d055688d2a32c27f84f8da93f24323f068c2fea564628a4d403afbeb025a25ed51af0056cb79d4f8a8bbbd73af8ac23eb3f6d291fafb030ce8c21ea6ae6662ff53c6e8d2b0442d3587a8d4aa02c7e23b2eddb5f0f75b1904a1902625a27ed2608524421fa01723b52a25ec25e340d16c6576aa6cb26133766082ac1feb966ff0ec8cc58f968bd1e718ec9adc4717bf6570b2230bc0123608,0x2b0e4dacf430e21886be372fc09c2bea4ff3fb8b3ec06d7fad6c4439c54f2867626f4ef457dfa225740ecc9c27ea4f6b5a38dcf206251623e8304462966646a5b8e4a8f342d7cd63b715702fec2290d3eaea467a929c21ea47d1f885f6de14c25b716d598b32929c1feac20d73f6530a806110d82c893d6280b32f63afc837e04fdbe2d70d6738331222de8b39a9b0c6ae3d0d32439c7ae526b571bc6464a823f18171d642cf32156d41c2262d14320d1514b54a88d414c54c52c4635e53ff5f55454cca0240dce91a35f1ac4530a4f968397bd51f3ddd820ac8226b0cc9d0a551bd7238b944b1ad7a0a0429ec269e6269e771e8398843eb8d30b82ced169c40870f0a8b8ac094ee71c43eb8c1ff0af4c5caebc609cf4981fec297c4529f67b1766ae9c25ea4c2852a342eba47dca44b041544cc29706c8ca898246be3eb49c21eb90dc80fb8ddcbddb6d54a464a82bf02160a264fd4303eae1b09e62f1fbb0be37ad990ecb2f79820ed56c5e44e313728c4029c25ea46b9d21d3bb17499ac2965a702a63,0x2c68c0b1f1060ceca9c9aa1ff3976700dfeafdf33255f122e27ee5cbf5496d2e2b4c6eeffbd18819d3533b5e3fe30a5e3717d70eb619d21767d1ce2bcc2724b218804f821d4d09c0a23f22724b218e5569ae3ae2a23ecec1eec48cdd04371c2f3a3f84e2b8c2312e0967965bab8db985768359baacc2af6aa5753b87babac7a32f8a8cb9d28a9fa7b56edca81fea22409c834c8f187030a825ea4c0848a736c094cd853a2e6e0fca98a5dd2343862b2a79af0baac4819863ac2a12646a519e38449d6a40616cafad9202c2a0421ecdd042eaa97999b8449e5d177ba27ec3ccb36a9d0e3936d3a3fbfcda6ed38c2a036cbcdba31603daf298230ca0321ff635bd2b78dea43b8ad5fc0a29ceb057567649d0a5bd6f361e77134d6360fcaf4df209dab369c4ec3afa3a37a3a21ea3576524a8eb3550eeed45885fddeb63e27eac1b0772ec8ad2c32f30f52100a96add05ee1fbd35aef6993523e23ea5a92a5c9a6a94a3443566aac2e869521f2ea25f2caa4d6c025f2337fb8e815df19404a823ea3e14464aca454fc2c6a8ec81222819,0x382648ac099554997b4618ec823ec39fc014562644949656df10802fea55507c1d5df6405e78e172e29ec61c3659afaf1626d7d719a4cece35298067ab62cfba0403c8039ea8f7b879b87ab5eda85623eb7b2acc65827fe648c9cac27ebe1b21c34fdf23ba502b5f01e23f50a2e8861382cf72fac7d3d4b3cbf1f94ce93ec06d0aa6ef2758c02c73e8b8b70abb50802bea6312874e5db4b99972e21ec2e13ed5f16626ec866dda23ee32364722df1f09b9e392972e2bec3b076f043efd2f337461a0bf7b074d147568b572e2fed9acccb7f9a025b6d7749769cc8ae824bb2e8027ea3669522cefd48c0561fea34a75dc3c5a47bb8c6df77e2200a9edb1e5623ea35dc236f97ead0f72e1fece0cdd52b23f1586f2e00abcb0cbec68502d93402765ca28172f2d0a323f163835a753dd4ec827ece8e497a4b50e8b9c48c006c2c8041ff0fdea83bcda0576a623c857ae267f13056bedd2f2a50da61e059a45c576ae62c7fa0fa2912d0aa6fd2395ec4b25c9873622d0aa6e23f23340db08cce8b8cf6743d2255092f7d97e046a3675d3d9fd1d72704f7902c09fde436448023ea2939f389e532541b45623ea93dda3d1e9d27a79e3e3b93368da2ff1d354c5a1273135638515f368da2bf03b82b8eb6c2feed4c5b0a23ee305268502c9233b4648ee69a671f1edf268502c21f233be5bf4290588f9c6ba4802beb4c446a42730a5f40152ecc9621efe87d1025acda4d9f6300b,0x229309c9c76d0b77ee4f9aa029ec53324e8e20944b035583780827f094376b9597c17bae7c21eab2af016788b86532e21e8558c09a32485845b77b0fe1041aaa3a4afa8356815c91e421b750424fbd1970c38f8b8159429706d7ce23bb09c4478a600a122ee3a3685e6758fe957534a4b1f87c29ea2bf198bb13726eed5ee3fe021f5a48b95853adbc26ce21e935c9669a411f8135e1c4334e79851023de9e0872aadea382aaaebce7f823f2336c601db4651198507c25ea83d833a56a32ce9328c52e54ea603091d7052c86cc0062c2df630885d272980021ecd3fc5172a70f1bb9c7cf6a829ec3d5b8df2adebf3c7c1febc08512d38999f56c327094a2c4149a35ee23e8b1b85ecbcfd8a062aa225e8312bc515841acc3c95c6709a020b67d8a9a289ba47f58f07e5eb7837a3c3b22452a407c2dea261220f375d6782cdfdd0cc4dcdc8386137f1acd225213c40bc9103767c5e268e8376fcd7f025ec278843155067d6ae8235f5c730b14c2b85733bd897ee2cb85b30aa9031ea3d58a169687d4a3ee709d189d0cc85173d7e0cf6823444a4144c2d9f1bb6565422fe89d7d27371da8db10b7a3780827f0c9ebc40bfe827d8a537700354d4488f93c55a08fa8255623de841e482276090f9fbafc75d475aa39fb7ab42e66199de8461c82df12096989b960100147c21ea3500dcaceb78dfbc31b82078044029f639973f7780633dcd7dac3987c2feaa8bebe2955bbbb0ae00641ff2a92f544d5158dd6bd4aed8e2de82b07f591c7c1fbeb9b850805c775fe23de84c9267c402b9167d2a45767c1ed68a9e4ae889aa3e2519947b5688dab4ec14c0177f12c3228063b1d69147dca29bf1cb9247d4a40c10daf50718c0dd1c0f0021f5389a5c94b634d3a6c2b0c,0x33dab804c83e80b6e1fe829606cce60e8f72d3009dcaa98eeb81218cc123cb161ff14b44600a122ee3a368608062bef950962f063a926549e836721f7503ba0229e8aa66a31af5596307c5b0ea418f3c6f4067514584f9622fe82169d2458792723418dd04cb9aac68a3ad361acb832b1217e90ea208389c8c6b00625ec884d7b553db4a63cea8473c25f9a3fd5557fccafc4b71dd1fbc4cec0676c132f02a94a67b97165c9c2deb3d65d07e6fa04f511552eef5adab136305c190276591b9b6992c306e65c16d625adf77adacdfb5155402fecc5d2a1ad3f8c31f896464a825f1e8ed86ab1c1628e91eabc22be89750502259ded541ad023657116f36d4c218473fa9b32de1d3541ad033993a4035414c338de67a6335716c2c4c613b70e2834ce21e8e281f977b0f089e6221fed4fbdf40e7558bb779623e827bc9aefdd8276a37bd16787b665649581fed35a34abc7db968dde60d2235402fed10fb60d0faa36838e788d929d2afe05a6c2a64,0x34de479996ac3f60fc86fee23e8ced6e7c92b8a4cc09cc247523677078fb41e2a23eb76a64130a0e10393ac47fa3745510e378a3bc7bba33e6d396d072791f443298e644c90ba10a588c754d36c23ec7a88b1fc3c9ad9d3f1ef82a2beba56186141884f5621fe82a31372ec10b6b36dcd5edb7bebe05946c6ec225e9566500a216973f36d4c3aae5affbfe11549ac4ed00db38752aae456a0e071ad7f4c56da364313dbd1b57f92c2a1e6a03a01f5f4ecc623acdaa474eb8d858d64cc49c6a62,0x237f9e66174998825df3a5aa227c33ea3a5443ae981385a12e23e8f5463c2abe7645c239026321cdaeff175051be90307c2fea380782b30daf3a3713c7c27eb621d8d8e4e15bd78dd6f440de0cd802a2c1508e328e8e452c862f2222f4c38e47f5d905b4f77ce7f1a6edc167c25ea418def675a9541929488c00f9429f32c89ae521e60a7cc1992b12a2ce00910c5167b829a450cc180023ec62906a589d210990948b478dbb839366d1fc3ca7c2beb92d6c16eb44e87dab5d2dab9d737f54d4be4202fdf8383780931cc5cf134f63932b7a7c23ea8a2023d204b0c58359458a10c711c9c113adf368f75421ed6df5c0f731d7161c4b66f01ff478b79bb8e93a5736bf0007c2bea682262062a06a8a173f7e71a7c27eaed40e64fdaba82082078044421f725320d11d7310a44fdee7c29ea5bd0b4b7683e846307c23ea74989de27f4e1479780add821f424fe78c2f8ae00695229e66c6e49efb80dc4b66f0f44a9383263d937755ac2e5cad0bc6dbe05cf5ce27e9df67601a7f0686c2c75a637d6233e95de2816452cc7d8bf2f73c2c45f317f5acc6e42185a702b0b,0x2ebc0c47abe464e91cb10accb6e873460c69c21ea56fa46aaad4bd4f11ef912082bec242b4138145115aa05dc8f027ef3acd9f12dc4d6d509021eaa2541cfb9d5617fbe9c23eb8fa7165ef094b242be5a16761311864a7521ff1b9646140743765e3ef8031909c1feaac29e0606fe9d6a701ea095be914a90fdc007704a5a9dca4d1bee5502223c59390227a62a763176e94b446ec5387bc9418b0fe145dfee0027ec68246b772959dbfe69d8a6d49e79557854c37c6dd046061f82aea296663c0c70a46e6916ad72b5ebabd742d5835cea3ec58a5a670df0a43104631027225bb8f961744ef0dbfa3629ea9d7ed03e850f9fd8bd4d8bfc2beca3e8c1b69d0b05e43d7c1a006684f463e1feb05e4dba3e2e012b52c4dff7207eaac8cd166a21edc895deaa4470c34a345a9c603f6b63a8fdd532aa54c2ac852dbbdd6024c75b05d89fc90ca930c5f0246f649309021eac5f81147bd7f375777f29c29ea67319f5041498a48219b338d29a8a0cc3104630f467db3206b7669d6a8122285b,0x2231a3c7c8f0ca58b5daceff3c3d9e417ad829f2d52b09659d0c41fec81a039f44c247330ccdc8a4c22ded5f5e2506d239f5341b7764c22becce4fb1b5ace79c91cb0b168b51d12790bfb5c555e64c231ec7acbd0f8f02a56a31cbe69cda956aa901fea23767f4826b7e3a4a74a1ff088bfc0eb5c1dba78a421eb949241cb4c0e2990236080a79e1da93033f4c6e47be9d3c0440701feb748cc58bbc8f12e8dd78f9d873e7cea41feb0a6eb4f147806a5aa2b5e1e053be243c58bb02a76316ee84c327447251aa4ea92d3c67d22cced69acb72655aad5287aa5cab155075cd5202552d6821eda7b49f43b0887c8976ca242236c6df098937e75b021c14ff8902deb3da9177fd8ff33aa41fea23218222ac3d73920d27f2a44a41fea7eee82f02230c22902ff1f88f13e2a421ea2eb1449ee83a4a3ed31c2234c45e2f996c7f48ce0a102d072e72638e4df804d00127ebe2a1fea8489ce3502e664c58e0023ec2e8b3f944ce7b72e001fec59e2c7bb6cd4f107ee5e66fe33aae06778323e565570bcc228efd07112ef35533d1178212e33ca2484dd911ea770b8c7db970c5eada676c2f82cfcb3b0d72df4ba223ecaffe4a6ab16de37aa4eebd1c8940376ab0c5a94a910a5dd3fd99b9bf2c5fe788222cc9fc85c344de6249e2a423eaed0ebe5556a6f1b6efa332390c4ecbdcce0a8378a56adf5eba9a1359b513ac37730fe157460ef669023eaaed7eb5ab56e3f8a2fd5a12a386f2cc1eab72e15a2491aa3a7b625f036c918b63a77cf5fe9b75c1da6a4ba8827f244c4f52598fbfe9c9021ea503a9a5d8ba656aa9a3b876e7e7a2931a1fed2d6b3540c266c7677cc30948a08c211bc7b4910a74a569b251615901653aa2ee26b1cacd222831,0x3880456ca7a899ca5925b0924878e1ba77237ec368e906c040dd05c38ae850e25f35541fcb7a45e4cf892e25e8a7116c1c408b135a1fe82da0b83d04356ce7ea423eb0cee0a36f56c4f34aa2e25ea305264c2e629c33924a2a70a5aa74e5600421981e840f021ff093f939073b6f331bac296c6a4789328c414cf2b96665a862beda889de62e532a3021029983286f8b30a825d34d0d9aa425ea5655d0af455b87dbc12a427eb5c8f395366938fa82c5a6abdfbc25190a421ea77e8bf6d398018bba21e83a79dd9f8275a83a521fec44f88c232ea9fc9f9f2022e3b8ac5bcc65b105bd76c21f20d6346348554e6e23d1ebf0c5ac4fa064775a99232223d23fded44aa02feb7c78d32828b718a5cabbbd351fba82cb5170297b170bd87fd9d95f021ec5366b578d431b3d170e25e8cd3e7ba93d47523c89f3d5e6de74b4c14a39b2afb80c38789c75123b44291e6500842555b0397b5cdfbd4e6fca5418e29e8509773dfefebcc2ac223e8cc17e5a3c1bc30787f91d23af54cf4b645640871b0216a32d76a99622caa5d03f2b313f5450c256387ae4c6d23f18ab823ec43b4af184d1a43a895d7c036f3eff964c3e2e29e8a16b480dffe379da1fe92779ede4acbe3d821fe87c16688c5a982ce5446eedfcfd3a0f3829f44ca8891bfbc787add72964b3db203914403bdb044f86658a7858fab2d8d5a962425ec34a8fc67aead64783cf0a429ea925f74b5da11952ea421ea21096509f8785df9523d99b1bc68d1617e3e6d821f044fa68168c1fac8c5cf9e2dc2a254a431eb92d782896ff1085aad80903218a3c9f550250904da702a39,0x2de04296a65d187bd6898d660630b31703e6a622a663dddf5dc08ec29be6293f96bb11343780990637023d0c4b09e650eb69fe69ee4cabbc0829ec204c888a29be62a12794435258cdd57b748e23e853a767ecab4623f3019064b4c62bf04bcf34502a4b4b209c5e20c1cf6ce02261e227e83a3c4370316807974b021ec994aeb25b4442ac170fa78865871b6f0c1115f2dab02dec23b23e288ebfbc437011ff59c80898a304a66b5c749672d29e0599250a65fa5b00647ebc35f054b4ab78b11cb514b01fecc4827d905c00a89aa30f2644fa7fe675a6d9062a95ab70c4db4fac5823be955fe2c9dd0fc3c816d74710b951896d6de3d0c5d0dda48bf6a623ee48f0c5b59d078010c6f658011e9c37f40d096ed891ae1fcc23fabbe6fa5420957e89cbd7278c4a0fc64bcd866c7620aa2bd4c0035478882beba2c4e074a32a4912304e64e45f3510090f74c416924ea8cb3b27478245e825a74994378091030a26abda2a53536d837809b0330e888b6c45a7c2ac9,0x22cd26267ee8a34aa0393186e5e81ff4df04129a3cd5d0b63b25b42b48a6ac7c7e243cad7322fc36bb502bf8268018cdbd52c45186e5e81ff4525d856c007c2230aa5e3b6445afec4212728f6e5a1c54bb06728f4e68d042d0651468e3d5924323be28c67ea659b52e01ccea1bb3279b7b0501b12c63be1034eac2dea8beafa50971187022174d6bf270f0a0a1fff8390ec829ec975b62d92f4e1b9418bc58ac2deaa7e99789909abc4ec81fec2765ca272fd26995d833a4ecd643e20ba09bfac26bbfa276d70b7a915af9ba9ed7336adca789c15e62c46c3f1be221ec4079d61a14e6855b972225113f693e1a12e2a2dee230b5d4e2df633be6fce141fd69ce351bd54230b5d4e27f638e5fb2d8ad2a9076c0835a75c8fce21e8264b1b901b75daa230b79861ff62eeb2ac60ead4a4069706d937071ccd39637c2a429f22e7e13cf3dc28cadca5eb0b58d6b66296fbe221ec2b38a4ec8cd483bcf3521248e92a69a95c23f23b8c486223a5e3a56ac23eb602169df4010bb465e67ce213446a20bffc2bd71b101d8637c19843d0f6cea1ba23f2a8b8ac067d2d18469a95c1ff235ad1e01bcb187ab71758d64edf9780e415be36de07146a13e632745869c59423f255822921cd5e67eec05869c59429f2276722a9ecea1bb3238a76b85144e702b745a1778ac31ea94238380a621fc31be221ecb25e7d5ec0e1fe9aba58ac29ea2169df42c94b82ac57ce24d092bb6a869e1cd72f3c79faf90c0ad8a4adbd43dd475f7a9a981c4ff601998245e1fed11c294f841a65445fccb0209e5f7efbfdf8dc58b01ff44f4e696917cbf9a87eadaa5b91c2966855b9126ae466ae262eea17e878ad4a6ae466ae2696921d1d81e1aadaa54fda2926cd648035422f94707ee7e29fa55f4b02857c09495aac23eaaa84d510e1453be3acaa84d511510a7be3ad50da04c1a6855b933a562a12,0x2de04de042ba03d9f0e6ae60ff40f8e5ea4984833f119c42951a03c9e211318115654ff9e76e9a5aac7862101ff238b2664de27fe509623eaf1b057351dcd4a90cc1bbf9c47f9891fb2866fb5c2bed88048bf980258e350a84f834147b7ec32b1d576588d878621023f237867d2258724232a63eaf130f5a48fa45307754a8cc2d307d224b34ff5b342463eaf190f5a48fa48fc43b234a88c304c6200bc36f1ab2a1ab4a821ec30ca63e00e0c562ccb5302209dc8d54d844df62ccb423f02c9b53654a90dd224f5a42fd3d14017552cf5a56c456c25a7c2af3,0x2e3a4296c76a29fd8c1bd0eb8e82ec1dfd827f303f04b5377795f95239a4023f13d43ab5dbd8b786bad1aa427ed6c4425e6e8a8d07245647580825ec540ef7acfea6c9515f32403d029f093feaa5f0a50d47c70e99c0f7cf713b2856eae31e92183f0c08a3a51b92e1d0f13a0235e84af36360fd479a2caa5d0c18ffc0295452db2ed02ef906f87e0da7306f8042fec88db086d83b491aecf83668a7dc5aa439ecaeb334461df4818a460774084eae8e4296c6647515ecb54f7e04a77223ec379ec0105b29a3b1b4e2d55ce31e84bd264c5ff89c12f9a2faa52b67b560baa4aba4eb3a388227e859114c9d6f6eb5bd5bd7f427eced0f105fd950a56c286c45ddc5a2caa570aeae81e6f2bb5458c3eba62284fb6227a324017119983260bd269d600ed7f427eca3ec6b72850bb221e172ebe082a7b99236446337a8b663b7153da087820423f22a1e635a7798279de7905647c0023f1c0a5913da982d20eacc34e2be8291d2cce445d677603faeefe231e85e7ac60866789c75526946778144fac40871b0935d2205b536394405d41ff02bf19c896eab042555b1282d4c7d903f53723ae3e08e2fe845762de913e1ab82c21b5e99ad55423be842668b90c1fecc919d3a13ec23f42795b72c2f974654c4087023f02169e92f7bafe82caa5d02edfc9544cc41ec8ec00a895158209980c262feb403e26063eeeb943a8e387e2519287883befa227e897a6674f4b867434fd72901fea3e1035cfbde1273e420a021f0270e09357cbafc71085d5bd9f0906da702ae1,0x23938645855169fec6d6aa9f21bd02c11a6daab481d7306d677f4265aaa029eaf8faead438fae11ec52877442bed2e216d7d38bc6d8a357601cee94b25c58437d87c5744278b6e67c81af90e46da31e94b257c3f6302f10b302749e8cc10b93fba61fec37e864933589efee0fb1257deba2be82fd35546ceb6cd7b792d99f027aa303a6be4948ef129e2e6c27eaa46cdf36ddb0a18a9962b6fa0628278a7b8b0d268c6d4a6cc10c042deddc6dcb3b7c7d2d701a3ebbfd93438feb9aecc26ba8e876bfd6fa8d067236557906e2fcb4b24b5452f026d0a23e2abbb2c486f4552f14585e8c3ac46393872cb8473b97696ca09cc44fa6d851a762b80e338bda8445d10586cea41bc3074904f68c8458ea8b172b3812cf929f7ca033eb7406dc9369b2170fac296e6341846cab4b254c0437e86393864cddfc93486d4af926b2f8718fea92f146c27ebc50ca4a90fe386d624766627ec4ce5c2d8706d4aa622e430bfd6c550b6944604029f02376b2801908b16dc58437d864abd4e7a93fe74ab0a023ebc702098eca077c47cbda84760a6c8a4adaf43af0405277ad389fb052ca6122284f,0x2de04abc4295e6abc5e53e4677f4561b02d0101ff03e3669ebfaa7e42583bb32aba0427eca0a03641558b0e2bad8049ad437235de58c22e225e83222c0ddab0ac44ee6dfa5069b80b6e829607b9847241d7016b0a40ef7919388708decedf1e60cf6145bbcbe9cc4c6844ef6de3682a0e7922699a66eb4b102cd61905dda5f465b2e228da6bdf022de8de683979c90b73f02792c8333221cc378277c66579eeef4b4a9cb0eaf5df977388775788c25eaaba2727ca822251258938008cf5a4fae56c45a7c2a21,0x34be5f5be635df4987d58d6d627ac829f12a562c89dbb89a3dc79e6c29ea6dff94678c837d7e1fe8c0fe679c4ae2ad86fd3c261feb5ba5129921c27c15ac296a64bd47923cef2c33a54356541c3a23ea342052b483a32c5b72b7d09c2972624621ea3a45210753ce044329566459731dc94ae10bea944e76222fe84bde6336347d3e586fa83d21c1ff0fe07b7962c58b96c22866fbef081c357e897fd86b2837427f23740637be72cc555a1a66cca55d1668298a3d0c571bb04297862a20693fe9efb2010dc2e5c584be843af7d66172b7b541ac2dd86c8b9b04cc4886acd,0x28b23a05a69d6301389b73da1e42def16a5318a080a96a2cd4b1db1a7b2e402497e25edef40db97b0a94ac5c5af529d27ab2c9d3efe99bec831ee3d5a882eb6a94a26291c9c115b78e741fea970dc80a8eb3c14276c88e080aae787e78e129ecd3d6c0884047cfa31d82dbca827eaf99a09235fec10c10ba25e8984ce3fcd9042cc01910cae40501add9ac9aff6db0aa831ea7dbf6a08d50e454ef9a35a5fc4a5a1fe95575c91e0c0092d99ca825ebdeba1a1af0beb792d539b4a403c02ff05125ba5e7da92aa863e6dc23f02a841f410950d4150748a4c60d529491c2238c437ff2c856159c1c7421ea887dc3b80bac156d7c786dbe63f0c96d35fbd8a7434c00f4a821eaec34e2ea9d429b6a81febb5d5bdbc7f282b106552d4f7d221ad0187dfa8372dcc57b2702629ea32da4a6e3a90956dcf202aa21da756a6425bb9d60502475cb0bc9fa36761655126ceb65368249399f35cf8a82bc545615304974964c47c5910a829ea6c40c28658da0328f6f42a29ea536a62cfc62e9d69cefe4f2ab652a389ac27f0356796a0ac790ef0b4970954dad633674ca9d3db40dfd2c9cb283623229eb7bb91b719f2be68b9cc2e966a025ca2d82dd6b8a427ec6d4fd332c87f0a9aaf1bd97a57f90cc232eb139218033aaa9e4089ccbc336a25d1369a5543215570cdccdf5548ec6db608268e298ef7d79caa82bead4102b094cc45cc83474ebc544267462a3116e4dfc82a37ca3b5a73f39b6a14ced0f811f11c376a685a0b5978374a5a07457a7b0954c2dc8748af5cf78bc2690359034f4479c629f030c203033050f043ff9dede650956c240c7cb52752a3e01788b37931f584b0a9b22d029f244d16a2be952ed1e38d7e21f043ff4bd2fd02c345707614de48c3b449cf74660a9dae313b2a21ec44e9237eecc656a4537242d38ed222823,0x2e8c46bf991d398a18a43b004e29e960bfc0eb02b617215a588d229ec6dcab74a2df4d2289623e95509647de69b6826bab088120dea5aa3e666fff14ac90f9a54e2a1fea6223a90ead2559e928a0c25ec2d8f6f0400157f907a3625eb1a58bdad035c6ca5ca44f55843eeaaeae8031193d1cb8c21f20d6346349f68566e42169dce3d18ed22cc01d0258fe91c585fc3b321b0ac346905f14dca42605d09eda1cea35f22cb55904c3215f4ac27687b5936a12c2229b4e3a2cb5530a04ab57c5e8d5f58d7fff24b810c52d6d96b355b95a2c8d59176fa17e461cf1c655f421ec797e036af0b3756cae4434106ee8dc90e8070c16c43f28003514b340d05c6475742dedf2e5f5846c8b7ca1cbb7a0637ca50b6eaf8fb136827897c5922c0ed454421e66cdbb941c035427f4ae6a8479a139e88c00f5d27564b772677f3672420a5908139afe3d836174c5489d3a0f3c29f44ca7f1153da787ae172eab82d21b4b7d4170c25b42b9af3c6310c47ae88709c423f275644076f71f6bcca403c1b044f86474df45b7fd57ae1fc646d4823f4729b3049c2b43e6dd91d9f0946c723a742a38,0x23e6a632e3887da080144496fc69e4804fc2ff28e1904a4c2ec5b60846b1687829f44198623f1469f85b94edb4498e64e3fd4e29f0c798e8820b84d1effd5ddbb729425ea3172a52eceb2958a6340d7797a980dcc2c1acd1acc82fef3c35f44d6784313939cfafe48dfee8554bfa84419490e8c9423eac1a218e96453586bac3cb69693c74bc5f0cce821fca29f08bad33ba522c87c795be71baac3e35ea2163b85f9ca4b6fb82229fc29ed7e0dcdb97c30d4390082c8ce4fb1b7fd698895caa1e7c5d858e93b8941feaa46f900694f96e9ce3e692c42bed7e33572ee8bbc0b584f084a886de7629ed9b27bba625ec3a737cf816f5c8968d2c425edb63f7de69b046c437cd180a706c6e164701caec9429ea30b1c5756d5ddb523cc58882885896a60588f6af149421ea88bfbc33893f280238c6e21f05824cfb6ad24efa94c456c450a21e579816e958a441914dadc95236c4d97e9bf432828bf6dc786f3e5a0d2c2dba62bec4475d1f7c8911ecc221e912586abef18ac10b5cca7f84b57ac2c81951fed90b25d2b92c217b78294ea7244f05d9a7798a15280d6bb007293d52321801ff04f5fe979bfe2c77e4e23e8e6dd8f63f2ed23a82d3df160bb0142cad5b02179b72f1cc50785dcfc0308e31e83d0ca5e84ed5f7ec2e21ebd93ce1ee9fe420636e225e841957ce8f32579e82e9025ea242ac621c22956a300179b77e575e83ebbc1ff1093777fca595756c52f6685b1b80024c47bdf62021ec59e3052a70ba8251e6e25e85556341861e27e923e21ea3dd58d8f86a3699dc107c583150934fc0176202bed86bb3b0b4cc51d9cf1e73e6742c8c5d0efca32ce78a9eae936421ec3a6cc12d463a21f6e21e829ee5883854a2919fc2116202bec58cb0e60bb786a600223e953b2948ab195b501724196fb40e439756c29f247fc7188e2ee887a4d0a9429ebe8cd76e816ddabec10fa14a27ee2ab638b0c54f688733e6cee84235f72be2cc3fd1ba621ed8eeda6dbdbf4695ab20448334bb5aff6c6ea477e93c619c83eb5366621ece0c0ae5534f30d5bfcc33333332358f68330d0a3b14531f6c39e98b82e8cc4a06a45,0x3bc25ce4179960423967fcf481e27ec29606298a65378647fcdc8da29d4a7730ea9b325f9f8f6d7f9912c2beedfa4dea0e894b24dd044c0cc8bd2c70cb58c2aca269d6d2463994db06612268a6ea4612e6ad1eaeb1a077a9daad5c9b46f83ee0130443a8e025eacf76dea2437e32ea298a74de4275a8abef09edd1a35b8d6aa449c1fea6ea54b2567261ef946505a29ac936a2370ecd4b24441a3d98dac4a9dd706245a54bca97b3d3279a48863c930affa296c74bb6ab1149594c3d5b4c168d997609aea601ff237ee89324a474bc79cc2754cc6ec461222843,0x2268468df8aa76e8e8edb85e854c70b5ac2f97094f6caab5f2a9423eb606971e37082ef241e8d16e958ad719dcf97729f2752e942e9e8278c80db7b5b1cc0a90e141fed844d07737084872a88a226d72c51b0b54d9946736d0334495aa87c8976ca2421f6c7cedf43e890b54d412a13b2056f2a95cb68836bcdc21f2dee9068c4e9130b58c52d2640b5dcff23509423ea2b15a159e8c4ca9aa64b164802b19606941feb3d84cab7a018a98afa2ea2221eec3ff694d4012b7a7ef2c698229ec80810c8a4952a423a5a877249278ca821ea3b5a77869821f4c295d42d712701344470a827ea262c622d97aa9b41c6e799e5bb36db41c6e799e5bb36c7a32f8a8ca6c414419870c94c3082667a27369b26be9f0bf5b42a21ea82d2fd4b8b55381242a23ea5dd0d8328a92a62c431d8dba2c92559ba23ecd853a2e6db2aa98a4a82a626cc334b1eee748b96a79bb8c34b9e2dbc952a4f48b4f265e4b2e3553a94aa30b1c573a86ee986bcc70880fbb986b2d80122f65d2e3a6f3aca9c44b8ab3c4fdc823f8d8505ea3a03c3aea78fe5a8a026e6f4f180a692020f9126d2a1c3e29eaa9c44992811180356efdaa3e25ea499a6f3ba6da2c9fdcc44d168f55e82663aa821eb4ee7d99577c32c30826648dbe56d536291c4621eaa803f289d870fea461feb2437d29672ec451bc4ddf596736c2dee3c1680892be461fea22eea88a67a26f75416da602c16b7bf235ca29ecd9585dd47eb8f4a4d6c1d23a442f18f71031428b2f8de9427ea3508d080b14bc1788ad46b2942fead2f9c42766448de4a1fea2b04b616650a5cdde932c7f92d22281b,0x2e385769da86e3ec78380e21e8a8be8db09cb35cc21fe8296648f8e2c114ca8421ea8ca8b5af1b5a39aa9cbbcb182b82bf2993cb28b9b79fe360122d00827f02bf2551fc807fc08779dd421f25faa293be056c9ea326b421f07a45fd2ab01dce38388227e9104633a3d724113dde39a4425f1c16432d50189a2ca5685ca59fe95d45a8def5869a7d0823f225d41767ec833f7a8e23e99597eb6b5ee4a168221e9d6d7e240dd4d161fdaa88ce8c4309e678c637adaa21f76e9420909e7025f7a54d2a189f4a28c5f05b230bcdf7699fe47eb590c9edc0127ac8858a30f2754d229e0d34549de828425eb92d6afb82918085aa6cfbe63b023979550c6c4cf728e37f8ec64886a2381d785f79abce1fe84d1bf43e77e5acaf750227e947d2f55bc0a02a47751d05a1e6de883ec4fe50a56d66e94a1fe0e1f3015968427eb275e080660edd32124420a425f04467d9094cdc23a742ae0,0x2e0a57ad7d5ead4d7f4c3226942b969bfa8f88533667195bbd31e8637a8533671a3573f157cd4a6f81baa25ec849333039877f886556bd00975cca123621eb59a72b297b9910c9c1fea6a05437c84f0d934fc86db52ded6c525d8271dc36f4b509fc2c948daf9ef60da1f3c7323cc81da10762c829607f88431026310065ead4ba7c319f8a1b51e58e2de860806304466fc424102b6df0f89944a1fea81b3d732da04636823b39869cea306e634746347263eba679f9e1cf19323979d915dddcf86e15b8018c2765cc7f89d2af5a56c456c25a7c2a60,0x382642d04ecb47f6ec56db5e3367034867200d7233bcdff0bdf920b08b02d2a588c33ea451a5fe4b6b078395f6282467200c2ff22e58b6c98ec52cd669280d40347e8dca2edd0f43e83bb83ca909d3a59d4e6538ec54cf8656faae6a6855b5738504c1a1c80dc91768dab362b2c263c584de04535a21f0262863226110e1ac8fffa2f793a511bfe1fe91e17a97592bb36bfe21e8287c94c6b13b8c15ac307264872a88add847013ad69d8ff5bbbad62288ac6d60a2f8bb3d18e77e61bbb6c306e67a7870a8ca79af0be2231c5b13ad07fd5b46330ab32144681b132c49aeb374c553328dca83f6e96f2e2989f522021ec307e7692444846f381735747357c21ec307265dd5c92aaa92ad7195d2a4a83f2e282d4354cb0bca9ab9d60980b40d0400461fea960898e0ca108d8a329a2c70e3487e69f41fecd981f8f50a0974a9ca46061f97caec28f3ec9162c6a98a3bdfe4128ca6ab20d72dde4679e6b7edfb8e56e4a98a6b1659fed4dc95d7ca823eae0045761584b4a7a80fbf344654a5cdde932c9492c3a3482c14b1a8ca9ca3e1464287c1901eabeebea821ea2e86dfd46fb8c4765e8c25ea679e621e6e3d8d203490a81feae97a89c8d0122281d,0x2dd84e0246f4471e4228a71099f9a0969a836313f461b8735be7f0ea7d4b774d41a799e38e41343e1c62691a850c944be5e908978583a796f8ba37a20d18fe35186c5586df52cd115a27f023fb2058ccc8731753f250ac23ec297c72d3e717810af85c6cd2bfc3592c9623be8912c996fe32b6c08a2ccc823f03aa7bb066e62ad86eacd115a27f025fa801c2d3514163dc2ccc81ff06ceb5c3aaf68cffb55421f938166a662c4e31cb821f17a7d7f0ab5c2a0f9e38e401ff46233794590ad2c33257688c6f4429f663d2378f5dbaffb4c1c51226c23f468d382b3ec732058de3a49013878388392a7582271ea24b5342bf9e25712304d83b042ccc9d0448579768cc29ca632e0db4a2782385e782743c323742ff04f326c08e984796d71742566e596f8752b0cd9742b7fe60104796d904a9fc60f2c5142c811b06541f2d185af5272b01fede87d35768ccde04e0254553e08c6b9045f4dcee27e85d034419ec36f98869a5c4f39181623be9e5a3b63768ec522fe1949b87db769ccd8991eb66f758fc3dbbedd48fa48fc5d2a433454b48c6f4471e431cce71244451857e58a52e2de867baec87d418ff73ec324fc2894237e8583a700e29736e2e637a219044fe641d233b17c17d73e6a7734b82bec819e006784071bb2d942a237425f4bce7e5870a559f29a21141ff233257688da8c2a9b,0x277077f064dfc2587be41625ec255d6c3cf942cb8571f644be6901547a048b62425ec8a22b1f3e7d0a52b095ade8e4707a41987b175e46436fb631012a5e1fefbd4a892430ef66023af3acf43eebbaa0028097623ed2b5c5bb11f3e10b5ac5dfc0e3998d5a683561423eca98ea52f06ba6d3a312204a222ded404a1ef7e75a958b2a4876ec8616c0fba2cd917e7e7e972867be679aa71870392d7a867ce679aa71933718b7a8c2e58158dc5821f5621e845cbac4e14ec616c0fba2cd917e7e7e97292775431084d50b58d8a23bed6eb55650c5029427ea4f4cb4daa50a323baa63edccc4db61bda9e942fea2bca157714159df1d5b62427ec4fe16b4fe0a54a3994df9cddf0b56c5c97fefbe062a9fafa1fedc041fba666f4a58a338f8c4f798956a23bcb1bce7d2212edbca427ea61110dac83f5454fca50a213c492965e41ba82723a4f8ffa5afb8c31e6a9ef02fc21ee74210f0942fea26358abb04209a6f22a65033969a31ef435105d75180870b5cc653b8b021f4732a941feb4479192222ec52f67be6134fda53ad701aab4546390fa8ca423eac48428dae952ae98c2c9ceccba538c6ef7fd4a83acc94e2077e882b6caf96f1b96e8f06c2e27ead85204f3fa89a638c5dd2330d2952b8a2dc8ac2ecd265d37e884ac4642fee36308e63fd85970b4c42a7c060b0b52c5ea7a7823eec2ac737eacfba43bab0ee676a6b4926b3969e68b23822f95b036534602c008f0703b85fe1f2749588aa9cc36382db052c35bb2c3443494ab9594ffe6b0f4bda551221ec42a7c060b0b52d66e42a827e07a58e83faa341200d3e030add6141fec3e22c9f5f2d8b513ac6778e20b998fb7c3ac5dd234386952bcb5072d5e4cf895aa7852a918f074d4c4babf82f3d40c4faa6c3fef566a954a6e2d27a09010fcbc4e21ea7a4835272cc359d43007f47b4c2b4b4b1cacd222830,0x2dec430426344c7ab4435c467752b20f00bd1a72326a421f0288dfcd5f5e54a179c652c2343882ff0cba4a391da78758abb90b62960ec5f4def5dae2be86762630526835e21d84f0a37267d0c6a87e85a36915f27dc57a992c30c66394a1cfed0952c2ae8753990a2f1c152455c855fdfa902cdf5b16317093232f0ce5a987425ea65ce26d49528c077b8a5d28088c5e656754a2ff4bd079c316c34185d0cd1373c32530e511e6d13eb5c2cd4833f06e789182a9af7e98c258de8f1b4d8c7895cc304a74631189cf2b7204061a4e29e86c87dce7f4eaa9bcbe68229e946311c1a0d4091c9bb54e29e85dfac38cd5deb32b21fdc5738af1423be83991f8caf94866f1687425ea4002f63db24b3731dd59588f43e02bc31f45324358d0e6d8cc632d9eae005c23f3892c4f6e1c1145955561abc862cd4833f03981e401105d6394628fd0779b142df353ca7d0c359f9b6e6a323f425f1cc64f9d8b037e8ec304c630ca63172687977007f44ae30665b03ae35b971a216307327425ea3ee709d173d0cdea98f523c9bbaa9ad6b790abb523966504303eb8027f0548109a7a75394cba96628a5a83ac1126863fc7fe698a42fed61e88f20b2622135381fed28b1933041a1bd0808c5c4423f25406f9ff27073a8ac04847bf429f0c26e08475aa2929553821eccbe465f9c66bc44c2673799a58a8781f823f239c4cbdd8eba37cbf8c7447bf42bf0ba967779de8584d6789c6972236e7f2f487384ed04086423f075aa2cb94514656432a310425482df02d9999b22c8af110508f05f274e35e8afa80d9c06b334175bde38c338a237e86220d10f4abdc25dadfd3a13e027f42fe185a9ef5cfea4904086425f12de74bf538ec7a42f274cba642b38,0x34e2550c5ba2430b88e2eeaa7fa7f4046e2e25f06b0865590492c7a4d3c15accec469525c7f7dec1b30248160edce74bec0e7a41627ec72279e9cb8e4176c9d8d402a5b6f0e4d3fa4c2ac71170ba70f9de2fc95fdbef9894930f62e212338b5178833402ee770833d45b7a21f0c438173b00f410b30a653ab226ae3574f1872f3efbcfa21e88d4ea62421f0d552b604d4adb6830ef8e262230cabb45945f085df4e9f45024715cbcc88a8c6674d11f47bad5c678ed416133fff29a227e8608678fe1be51b2635809ac32884b4ca4cec4373266956867db95226627906e5265a71788debdd1c8e221e976834688cba3444f16f6bff2b92cba19a59bf0fe1284de2227e850d86d5e81a05a77c156dc4a49e70a6ee5d121615ad85f39f0a8ccc16432884bba24296862c417b1596d02cc21902a3ee3c61e9d4c96c01fec39907edda56f0d56c01fec364f8362ab0a94c2af2727b982cc20b0cb6ae9c353cb636c1cd9d3355488eacc4946a87,0x34b24a6a7420bc8f404c3acc12cc87bb788c4fc8227a6201e197aab1f6838e76557c6babb4e60ea6b4327858f0b4b8043ae7bf65a0b495b1b6ccf2a72f73b36ed77bb9a73cc59bca73750b57ac9dcc612e88a62c98bc551e4cec454706ff428a9ae51e0fc08421eb9e047db825812c50c3ddc65387648c085ca3f84269e7372d26856b59fc570b2632181503f842612f1c9b8854a26fc4a12bcf9fde8ae23e912e15c839c58b2f110d96c498233e999cb66b5424d085aa78e5400f5750d8ac50dc98ea3c81a4e856b58b40e225c1433f023f5b6c19e74242bd408427ea4d242155c692105464e0f164a96142ff2fb08a101683285ae1fe8304267d2a25e64eb362b9b536d96ff41c6f821ef8dad0b65b223eabee2e23ea7d2a25e64ea3db5aff2fe1190868bbc1025ee3fd5f724f4bbb50905303a29ea223735346e0daab6143a25eb170ca4b53a55849b1a1fec602d7b5026137a3898a852a02a49,0x2de04e0a4ae84e885f6446623af7f06d3acb22cd61b1cc644f159e1338012c2992629e67e1b29677c0bd7afd62ccb423f04ed6df5e5addefb40b249a023f24b1ee396f0b151e4662330f7548cfae56c25a7c2a36,0x2de84639b93074605f0c578230c9e2e25f633f073624516bd34ed58c91aa33e8635b3bf88c296662c715473fafd8f47f64dac3697f3a1dac43fed5f773c97562de34ad8d801ff229490495a18a78830d922dfab8ba7ca636b768ad8d8025f3942badf2c40bed304c904e29c90f0b18d71c44c9219cab8273618d362a3e8c182910a2968629e66203869807a4615dd2952f5702cca427f02137365cac553c3ebadd1d2a43a13e1517450cf624fe0505e5a6c2aa3,0x2dda4dda45d1a642fde2d174b04c12629be7512460f1c148ce2e48764fae44d0baac9b82cc195030956b88ce2e4ed646f6472653a462310a8ec74a47f245044297c655ed7cc9ff8e2cc19904bd1885a902cc1950e92f6dd0a8ec33256b88d646563e5a882ab1,0x2dec4295e6629625eb356fd46cc57a3229eb110dcf1b5e8fe838221e8d43e859bd597cf53a7ac229e9562214e21fdc8847714c825ed6924ca798c33c1ee123c9562208d17bf57850fb57425ec22eea08a304268149076424b220743983021f0ccdcc8c7908b5d895cc2f02327454eb2280c896e29e86a88b618d6f3a4768c621a22de821a8d0c74cb38958d33fde8030c213fbccfe552336233e8446c788aa098956d2dcca946ff12a28c3049c21f1efb2292fc608a03c4c5375db157433ec2768ed382a12a29be6fd9773ca5996a1e4a8d8a029ea54726753487ee33f8110776424c1cc48ffb6916c3e0a63b1c7b68cc111ddc10f2e0448fed62a033ea2275d836784464e6e9f34f6fc821fbf9448e297d5df29f7e6e9745284091027f031fe631fc6a69665165ce797002990c4086421f0515006f2023eb81512351a298541232145906df50ba379bd5398c24c1cc48ffb5e56c30427a045746cd186a2bd7f284086421f047fc0706ad258632145d0eb6817fdd7c8f3e553821ec356e63f50430460b101cbf08284194f7af53823ec26715e4eadbe7371ac343c65494a93442c9e3eb81b0f5eea2c31b3cec7d3fdb53829ec2a840f4a0eb0385a642a51,0x2de84e66432300c3fd3177a7c1e26d781ff04ff133974b7e4a7a0223e9a630eb374d2214c30527b95693661d7a3c80c30de22be87fefff8d084eb2849dd0229e82a5a836fa8541b57dcc22267c86d2832910307c421f0386668a562cf89b90bac244eeb89c2bec33e8621f20d6346a94af0e4292ce1d4207ee8e214f7bc6855b42df2678e63ceb77fa47eba9ed4d69aa82beae025a4940d4600274a67a26678e6d159d591c84a2ca9cbba0459e54ddcac20238e5fb2d8328f624a688b1500d05c63ce72aab2202dec4c126374209c9eea94b70da8a7416278f46734227e8b1a49b27b18368efa2d72a823ea6b1463b3f2a1d9d55b995e1e4c8222fe9b6860e47fc59bb4a81fea610664de473cd831b415329103eb881ff0423d67961540cd05e5a6c2a25,0x2de84e124e6643072630c67388aeb9ee5f2056d943ef76c88d2a3454022af88dc76d0ac21ec98506231a77be74ea3418d90ec2526634028d6bcd6536235cb89c8cf0e4f62505e5a6c2ab8,0x2dec455c741ec5a489c1f8eee22e48f5a29f6296666913537ee987823bf01fec49820d9874d3a678c52ce72cb906b21ee48c47cbbb452f0f582c8296a6bc0b4340aa93cbace19ba1ff252c26b48cf47e8eebd03b25b1b822de82a6662aba6297c641bda6219a0c234a3959c21f0bbbd43224342cbf17052c4697a6697fa74ddfd73ad4914ace3cd1a3a942a2cb45b06df39a2a65515e58c3eb4c5f16910c296c629ea620f785acf757470d23f88d75d242d827fc2240a8e54af02894d6ba70d1d740a5b82dfa44f66454a64bd26c02cd34fe68e5e8c1dff81ff310fb69bff5ba8b956e39a6025f08850744c6564dac5ad3634b437d3766914a9869962cb94fda9491c2cb4427f031fe795db48795e50d0384304a659a2636a355b5885289aa8678830c25f3320575b4b004abce29fd28821ec384a761da040bed50306077475ac3dccaace423ad3021f039eab051690b14c4d45363ef3c39115c21c91aba642aa5,0x2e124e664e90461027a14b3edc96307c550271d3298bef90db89c1fed2caf13af821fc95a112e3cf9e326c033f042bc63cbc645f2ca6a86f31aa7ab42bedbc65c1a4504c6cfdbab189cec29fa6525e0a3ca0d130a1ade63968b810c810af624fe05a6c2af7,0x2dec458e4eb16dd4adb8a67b89064cae62ff044327f0bcb236787264cae625f042c7ee91be7666862e1b233f4633f0630527a0448b8192f2008e56ac4eb8b622de84d9204ee0abffa39b8dd029ca7da233bbf0cc3072630606cfee7f58927d631f4d11d9e58dcc8b5e718a2ad72fe052cea2f1c192461e64f1b79e2cdf4f1ab4429e4a8634930d2aed6307bc25f04a85cda4258f230e8a0ef7895ccf124304c63076631726306063bc8625ab19dd64a31f4d703ecb0129c30716a8466e8411d7e83d22cc9c21f1cf254eb65c66f73d2c2976629ca6608a6fad1ffda70160547a9aa425ec6186623073aca76c5c72d69021ecc3c42b1a635a662bad831f4d502b460670cba642b4d,0x2dec4e6a59184312af916bd329bfdec1a27f1f5283248a70248417cdad9bed2aec3dfb04161fedadd2707e4a313585b6e1feeaea8b35da60d3c4c3cc52ea67a448605d363f1b159e3a8a627f02e8f6eafbaf4887e8738bb53dc9493ae37ae644e268d7cc8d7884261c1e50a8437a9f7db0128b8b2e421fcc3993751338b74f94f410a21f0c5af33b548e0b2278f8309acf1fb29af5b91ea30055cc21e1feccc485761a5b4860e8eba495ca2238c8494d3be576bf884664d6feee97b4d1bb221ec29686c2e48c7c33979de3a6221ec6da121567686542ef67223ecdf7803eed1e6c776e2a0a29b563a25ca7655ca25ec35a74aa197866877952223edba0422ee288296a6201065f267cbd420924de2cbf021f04512d9d2338817f3d9a26f8942feb71c45f266f61d432c47033f8021f034c960497b76916d03850625a642a90,0x2de04e344d7233f671c5ab16c5030be03ae749f7ac4c223ec3a33db63e2f49f63b2e1fe8304263a237f1aea8981db4481530497e79053e663e45a0418906f3a8c1febb965003536d0ffdee3687725c900f5ddec1af1777d41ebd24174d392ae416ac576625b6eaec131aa9f039a984c3cdb2d7c73a37f2bcf698a08e2be83b4e8e1894930e5636a98be15d11f9a41627e88e794d617085f857ed621f0c96483138af410b30cc096d7da8880b227ae4a3bdc3392b81ba92c18ec9a21f0cc97c0f6818efdba97c6d698f2c2234c5380188031f4860886304c6c2f146a604ca807598225e82072675646084de0e0136aa24d0f5389a5ca82224d2f5a4fae56c456c25a7c2ab4,0x2e0e434506ae11b1c09b74a6af7e8e3c52c42feda3644a61cefd93cef7a55bc0e29e8848e0d9397420647ac51655c36a5ef6352221e83bd6cb80d878a56d1fc50aede067123f8a421ed9861fb426cab5825ac86234cd95d70aea16a2a6662a7870f2f5b46a30e8993b35b366e4bbbd28bafea2cc0171d5048ab8c36f3b47b6c1223ba613e0a035ea4e6580c4c46979c9815fbe50a031eb4fbdacb3ea0aa82e6e23e87f0dd31de5ef92f2ac61c30dbfba635ecfb3ca58faaa276a81145e54f9af2c551b77331a1c9fd4e21e86fdcd9c2d5ce439faee896662bed3104031dac2f685082b54996a61351731e23eca8c61a61115a83a95f2f6a08cf88434506344c6b1043c99b193373e32aa2fd60408742bf05030a1d070046628b82423ec24ad0feb7128d3549cc86228192cf5ca12b71c461ae668cc7f5b06f462d57496d3ea50e9656687299ac9a85e3cab9832998dc01d1380b3a481545cc2bf265d9c9670cba742a4d,0x2611a661126b7246b734620ce59119c69a982d66c4c229ec61026c61c38273a584a1aa378262630e9a0508dea1aac2e0d33565995d6e388a027ebe4c083ae2567868901fea53fa653f66610e8718273c8b5e4fc8f025ef3e20b40138721eaaa9f4f2646556435eccf4a62da695c7b8f999228ca025ea83c87ee168ddc4f15061e44969033ea61126610a66102686223968141548ea18a2a76316ee94b24d909b7da2af49bf2443a14a0aa204bd53393a522417ade27e83ea66b17622083ec2a3ebd4db28d73cf5afeecdd6479d625bee38e712901fea256248e6a10a401951acf7f85f6c79d625bf35a9594901fea6ea430d66dd642aa268e2590f295211a9a2a1b49025ea5206cff94f3705e6a9023ea32743d3f16e9fef621df57b62bec5366634723521a0c183d7b69025ea29ebbf5f5a4e1333fc8d56902dea9224c324b4b2462308e63ffb2f70f4cae9425630146659404b42eceb4f63e39ea41f67837cf285a3665a2e659076d63c7571ab299c7a23ee3fba9bfc24823d306ea43538f07eefd5bf6cb5f6fb15e45366a0403ae32425f3bf2446ef9427996e94d8c7a483746ecc2561f39ca10a33993dfc9f02ed109021eb8e906810a4f2a2fd59e26931f2df084394b1c3e143b81c6ab752627ec30de7c46430d66f683b6cc43b94f95261fec30ce630ca630c66862270a06a61222846,0x23a443ac4293f21094e10c96c32a48df2622230b7987763af8657b46829a1ff48670c73146909ca38168672c314a7c97b6e3bc8f0cf6c69cac50a7f6342aabbd4a9a9d89980e2342733a1fee75a97270534ed0aa6f92307663320a88a20ce1c2731b3f371b175fe70dbe1fa70223aeafb96293f20fba6d0c96d8f6d4e33b08d0c98d3b566f0230b95bef6307e6679e6f0c33ca62616111c8af13a8fd47bb6c30766306e6613668a8ca85209306ea92a3a45dbe809f685c26161704035f121c365310e64a0a358a0a98ab9f74375a1d64dac8843c26a825ea22a054a66bf95a3f2d7d02fb312f2eae6230b95bf977d28600303f2d7303ea881bee7c744d9f7b074b22ad64414dca9ca739c5038de376342aabbb48cee0da4d9f6f18a451c916dfdb05f1b64e70e23ed320482518fe2733b0fe87aa6d0aa6ed23b443bc476a4204c6730e15243c0ac4636f51d232abdc32f61e8c9e311ecaa21f47581817ced5f869fec5fd240c6e39e8868499d52e5803ccc9655d0b6e9e929e5445a68c328443967447b98d63ba0848a821eae63f5272222223bccbb778626ce230c777ed6894d41fcd5b800f1c43da41ff42ca056e81199e4647d1c43da425f4266ebdea48230c777f5761f11f1418b323434e219c625a0c560a01,0x2299a63906764b46fae23425f54f787c27eaac251dc4abdf5674fe9fd418aa023ea9da4337a25ce4c38c29706378c638b2654c8654c662394e3c1df147d8a299a637e063906654c867067d145ec7d4bbd2440442a76316ee94b254c45bfc5c505d225d7642b70640130c85e7d2a938cc5348edb68e837f68d1c4274c2a1868df5762a0ea37e066242baec41da8a1aa67f6668d5508a18baa18a519b309e070c1faffcc61110dec94ca5c5048633c4c36a0cbbd25bfc5d2242b7062b6e645d10587ceb4c45bfc5c505cf85d7642b7062b6e6760a7c8ade046bb3edfc41781f46fcc31225b3826532d5c730b3c5e367d8b37755d5aa9146f6c30b18113df4b987dca5a286446ca6ea4a311664ab81de7daa4c8e27e9828e3198a70a23ec56fd0bb0a22643afad389fb052ca6122284b,0x2dec47776b1eaf3f3f5a0e21e8369574126e2d711d8973c25ec89e62d7d7faeb7a973582fd6e86d788995396b3daf7a2a5cb830082d79b2831d1ed56cfa02d3f6493f223f11e17a952069f7b103221ea67ce62bc7b42129292b0b2563627ea22902ffa44a65b60a421ea21f0fe11e23483e287ed22724298ab75028c1d3cae842a30efbc22b27eefd670eefddbf6842aba798e5ce75d1faed63959c1ff02169df400fc10a2cbf1d171c47234dc225c0fe33f8150327ecd1ec7473649fd1d09eec63809cbf1b77fc74e2a423eb4039f0def77fa39b668ca429ea220fe88dc62cb455062386269cfcb6935e54dd676c1690cd56d6651059ab413111343fe3b8b025f0e6a8beda0457620ed849fd025f040b8bc4eaac84f85b046784d4ef1e8c8241e867283aa4ee90f9aa49fd021f0317d452a04f92ea2cb441ff06238627cc763c19c6566dab539ac6235e8dccb929d28ef5e425ec306075207e673539434f869dc920e07eb5e439ed7ff90fc350c52c341e629ea634106340e6a2223e982ea4eba04451a64a4c0422de93f8e63a649fd02ff0d28a622408f0238a25be00a49fd025f0227cfbbcdafa3f4153821ec306077ff90fc350c52c341a63f8434106340e6a23acf6a48ba642a3c,0x34e25536593e5bb05bda5c585d005d7e5e2642dd86c8bbda5c5855f25d00424017dd6e6d2af0e592c5462cc4946a8e,0x2de64e3a492058832a8aed6be456c67884c231ec733f6d7a4d2d186e81e21ecc4241c8de84d38fc830426b0abe8350c3e0ce36baa425ecc4cfc6bdcb4ca33aa53e675d35b59366aa335f68c23ebb965bb44327b1ac4d923b54de01fed0027b909898328bbe43b4f10abcff2071fce23e89376fe71b8d0451fdc3b6262bebe5840ab86b04338b01276232cd6be85bda7a225e8610676c244bf6d023be8d4a274e76822edfc9544cc304c630ca631726351e667f68a69b468d6b7465703a702ab7,0x2dec4296e7b924a228417da2d150d0376262678629d068eebbf08d8b04cbb66488af2bd65f1857c8238367bd4b987243638227e85431e15fe0cbc61c6aad6e0025f26564e8c6181bd5d102df4c22de84eb272e189463959d904010e7af8da816ae404e6a4296e660b26230a6b269cf6bd63a3f9efc8373c29ec351c7ba05bca5c1e42aba65bd8373cac322a634b9d8ff8812a296e661da6d553c4a3edac5f9adb0b17d119b131c23fe92de7617690eccec4e06d48db35d3883959dd055d6a6bac1cbe81ab0385a642af9,0x2e0a4e344e884f304f5a56c456c25a7c2a9f,0x34ba550e55384228262e14721c4caa37d0890ac014e3c9b0324429f8790ba53f6fdb1348711f01ff252c462b1a732c4790ba5a47f12a3a9a7b201ff22b7e3c40becd196454ca551e4cec4cf042299fcbc252b54d07934b5b3f35656d9645647d4926d30a54c2b1a62b1864322848bba4561973246702cb71517c3583b2270bdfb6101fec27846a4a7b0a54c2b186623863921187c0a2cb715056fcf49a0b789611ac3b0871084eacc4906a9d,0x2ddc4e5a4f024687c7b51b94ecfbbc2295ca687c7bf253a2aa5c1fdc950a451e645486457264cec66a78bcefeab143569cd7ef8b694950af025c9833bfd23c21ac29421eb359b3cccd3cd8cac25c227e8e40566123e782a50d224346307a3b33090e404f12428e7fa37f0a52d66e566c4dde55384504519bf6a644d3be8023ebfdceb8536f0956a44f8645226461e79664643eba0d053d78efc456bf7f52d15e22be88d8afba19509a72a5cc5c759a78c812a5c2e6228227232164f08d64355584da842a88,0x2e6a4f124303e6675e652c06281beb81071e10c9ac202eeb2b3da834833f4675e23fc504b97856d41fedb0e717a2b44d672ca5d5573c2bec33e4678223e9582a8ea303e6463af5262cbf11084d131b666742fef69021ec86d58490c8ec33f4629be633e4678223e9582a8ea303e637b26d806bb06eb0c94c33f0667d4637b27dfdf5c47bffd448384998423f033e46783acdaa88afba50625a642a27,0x2e0e4e624e8c43072630c6634ca6b944c4443536d3ecd6f8a56c9ef5aad511a5c3b610617c802dea20f063a44b6dc415f0a02b3a0221e830f66314a6c18445df6a08d71c44fdc6c424d158c01930c7d265aa423ec4c566cf0476cff8fb2558c7e801fea22f4de54b24d578a1cc2bf265d9c9670cba742af5,0x34ae42727af2ca90a67a663ee7878a8ea28d1010fd53481cf9a29c882bea3eb852eb8a2a96aec1f688308a6308279f8d16f0f635b8bb3e28827ea3076746c7d7ea8eaaa04261c6528f2b761f2dc149f8de823eeec1e268adda4451cf518be0a96a308278544c3c9b13970b8338a68d05aec2914726b8fcf24296a66d204aec66a2039355ce374eb7ab0ac6fc65fa1cd1c27ee6d204aec673bc8206e5d03a3bbe0c7adc67c4e0a94a2b16482f0413271c3af17d3e2000a0e3f6a81fea37453a4959036eb3ac894d906047f1e8821ea2771b7bb16ec2dae05742a5a5c5c6d14a4cf9c631ec6d7dce064ce08bd25326f627ecaa05854434b9e2bfa3f2bbf65c9e433fc62a38cd62a9d0c88bdbf688ea37454b443b843b44296a6de043a843a4453166be4f1e7ff2bd60cfd1947cdf7c2a837eba062bfd9bd38f82215161ff1a2bd1f450bc694c8b68825ea4e2589f04c2e7424640272a78fe446bce6dd34fcf244a08f58944ecdda4c8227a40cd3c256c5f96406a825ea34b56944ac3a234443726ac2122281e,0x2ddc441ee641e67ae419cdccc6d7c93230b4630ac7c224309c63e06636a5486944ca0e03a1febed7bdbb54146719fbb87a25ec21ef6eaea8a281eae21fe83b09c75b64ece5a4f024ddc444ea64c1a64c1263b0a6e404eedaea8aa265e6ed8446fd2c2a2782a513224347023b33050dec4aa44e404675e621e9a4d0d8056aea81feb110a44d66c5ba643c054fa4ab64fb24fba53b5584c67f6667e6715c5ebcb16f930e3ab421ec61ae7edaa73397b7594c2b4a62b4264322808ba842a1f,0x2dec4e164e404e6a4f124296c6299662a9267d16ad4782a50f277af0d69d0d1b0983b33021f11c13f6ea5c90a56df2223b012684eba642ae4,0x2611a661126a7fa7e8a67606c0d67ec0f702a00e67c92f427041ea610a661026dbe047890a12a611a6b934659067782e13e233a76afe9cb4ca2fee61126610a64513329da1a2a18a388e6cf5264763a808a51882a1ca554a69e26552f641f07a9271ca3792638e2648ec648fc73b6737d0dd1b643986a09898a2231ec554a62bfd43d003bac92701fea3fe43575098ee94b245f0cbfcfbfb8eae0e9b056ed9e33e982d90552cf2829ca6554a62d9a1eebdb473ad1a46e7ae702fea388e7fbf463cb191bd30243a7027ebc024bd8625d89aff2c9e281dbe20b69fe76807d985eaa07033ea87d94bdacd0c23ebbfdb2fdeec334aa79af6cd7fae2353cf48554a629b92a55f01598449e69f34702fea72360d15597b2d85f6d4ca5c025c56448606d7cb4159dd04a18bcfe5d525da642d56640683fc14cd4ac4e1fe8599a6351677ff1426616dd7b623ec2bf269e23418470aa9a19bfc727b54c6701fea73f251919e388d5640a1fef4b24c76fc55a47b646d370e21edc025d5245daeb25a84ae18fc97a5b77b88783b38acf5be25ec2bf26524220ee8712ade6517a4d34e19a4fb6dcfce5907f0c74c566d35ac8c4fd6e279e8812751d54702bebf2f73a0fea1ed31fad369b01b2ccd203507021ea6ea430c66b0d7028232fad6c303bec32762dec554a715bdf030dc46f5027021ea59987b947ed4c71aa2f1ca11a59b36f550e23e82cca3add3663919a0c146832127633ecde642bf26a2232524a6122284e,0x2298a6549a6c02c8a57ea4c4ab1fff31628029eaf50af09965af314b447b97a27ee28b64f31e81f2c613e7e467acd609057fdca8023ea22ed3c5b3c94a8a648dc221f05894c9ad63ae11152e6621ee549a7660cf2d7ecc3232a1dc4ec829de6613e661386612e75daed7ccb25b49daa3e8a66132661306384a567b2a9d4a3e0c67b82840a7340b2a9c1fea3319ebd1c193669dca549e7c2c46e8d6a3b9c014d6801fea8632a48776c94b44227c6d810fe643672574e29de6549e6549a6991ec823ab69bd49a8023ea3e0c67aafd9728720d1be1fe861406613866eb418454c97b1fc8207bbaa8c6138647708fc60e6a9d8a681c770ae42e916edeba9c1feb413544dda43fe1c060c8027eba89d24adc2002130404c9248577f5737989c25ea2076268a6140647705fe13a449d8a3eba67a8785ba85d0d499b21fec2a2064d0c3b9e022fb3150549a736a1b0a88e01a1c08021ea204ac088c61406612e7942bb7e909d2ab1640003a65f579d51eeb225ef4840b536245acb1075529c29ea2b9be9e38eeceb2c724cae9bbb64a4621edd9f19fad1de6818a2447c3c3262002d50204a328ad776fd2c671b3ed7121fec55f431e13b8fd9560bd93cae29ee29827300144aec363a21ea47845bb5877134c24abaa4ff38a1b2ac3a1feec588fde7cd4df16c3a13e183bc70c31026b0284905e8ad6f003e21ea5402c3cece558dffbe64e9c2bea5d9c97b1ecd56c468166f5de401144ba4089c1fea2b466de64c0338a25e80ca298a63104630fc6a63a9f445eb8665db4fb57029ec30f6646077349cea8122285f,0x2e0e4e384e8c4309e630c8630f26a6ff6905dec1b10261cfe416cc43c6fc416cc3885b6e6e734547982be4c36dfcd29a5fdaf4820ac461094930e27f019057227f3561fe8a5a0b6606b5768a6c8385765421f6c4fa3049f0f410b30b66be5120e4b2276e6c691aa82477af5edd4221f8cbd9d9aa82e42226ced39640f7abbf89b1f4bfc3a4c03882b5e71ba9d0756a1ac34f468c0211dbd2f2b56c2f054c90caf88571c5bae4454a74412d2e158039235714a4339f9c6b52998c6e7bd0d36d3c918bcfe42bf264322708ba742aa1,0x2dd64e5455f655f2477044ac44b4429ca7746432526a469cf4ae5312b58c4bc4509f8188d5ee4dde4dd642f646393359b1678194c8ce477044ac44b444bc486ef7818ac8d248d651c233455648d5e65a902a85,0x25346684b470c612c12c7771480d4d27dbd9709fd13837f36379e824a10a60e8752450404d464622828cb98dc77229ec53526533a76c701ff320aa16ae524e6a55d660b74e0251ad9ac3e7c67024a6910424c51d0e16b74f425ee243c69eb3f7b9fe1db247e6c735ada8d402df4e5e4dd713ad8acdea0e88dce54b2429f4629ee676e477647864566d2cf83bad94c29e47c7a719ac830ac644399f65a0d6f1d43406ca02bea5d501b31782025c37b221ec982272fb343d012f380a1ca83842328cd90c8dda7260b99f8e7cdf711bb7996ab5ad2ebeb90ab314a18bab424b082c472c290b686e102f4b4b2429fa629ea629e27c6aaaaa0caa5c476e47764786538d2cdad8cca5c57bfedd045e374aac748f8442ed385e2f8ed4423b8b0e3d4fefc2a42a1aa2da2641ddfdb8b5bbcccf546672b14021133f5cddb1658a02deb6645e42be10d0702330357a43068b16ca5c47704611a6610a661026a20af9dbf4dca18a77a47804565544c6ea522282d,0x2de64e64430c6634ce630d67a8e42e5f7970903419151c9a4c1e542315f2814b78a12c304a630c863146634f87ab843c79b9e1a39806b43fe62324002bf1cc64f3657467eb3b2a97f56cf364305264bd265da465da265da06537470f66ac2694356b5c5647c0025f04c5665e2666182653f2652b3aebae2d83a42555d04bda64c5864cd665e50661ae7a2ada48b47c82c4408701ff04bdc64c5a64d0262177f0e623fa543eb8dd02a4078a2b5452d7465a702b35,0x2dec4e164e404ee84f904fba503850625a642aba,0x2dec4e164e404e6a4ee84f124fba50625a642acf,0x2ddc4e064e5a4e064c4da6f708cf3c7b459c49fd1d04c4464c3e64c3c750645a322faa48ae5a4ed84f024243c62434759ec3b33091674566e566c4dde4c1e43ea4948664fa23e9b751e33fe8a423ea3ff663fee67ade0cd7e4814aae2552446161b72b76bbe081ca8ce45c2e73a4621a32164f08d655580da842a34,0x2de64e64429ba629e463186774645f267aa46ae55c863240021f0317e78e59704499ddec1b71286456c74e4174c4c16e0478184176c5c5824245b6f0e69785658443a9dfcc5fa004c22dec5642b15acfe8200d95eb1d98dcc3a8a637f1d19b71f8c27f80a2092f43638c6e2ff1fa4089cf26f4826dee53c7bda94938e6ecc6e644a5541ab1d93769b7d5d27cc5749bc7a0ac0e421f4c31898fc3cfa33cf410bd05935ecf4b2270eafcfb25ae8745e30cd84c21f6c2287905db0822878f502230cf139350e92d7b8690b7e27e8372e6e4ba9284cad5500e5f1d9d2966dbd637ec5c9779efa7971973bd68ad35ca2fec616e37c3c5d2417f480856e1a2bb2e37ed959bd84dda710a4b52221ec70247f251f5ee3284467dd7f4cd66e4447090e9c1bf8c95ca67b666b6a6b90469e136f2f5d647c0190610464d8e64b2496c39502040871b067e667dff1fcf72de2e6e2a49a20f827f3b9d364b9a9028e9c8d89427ea322e7d76432266330f5448cfde5032574651c3a702a8d,0x2e0e4e624e8c4299462010631da63e3a63e8e65742657326573c70a2d7fa75094ebd679616a0ccfb2571c51a3a742a8c,0x3524551c551843d243d8556a43e243ea43bb884d5145512550c5aa42a17,0x2dde4303e633f4633e0633e46bf05f788b9c0ccc3a2388bbf7aa71fc0c61ae25e83042653687b100627f2ee5ef9b21f19a2be999f7f64e3590c4f5982d9b9ab42fedb96432753cbe799e17ff783c64639a2bf03f462a655cfab56d8f455a86ba70f87fad0027b77740c3283072630c662a8e7c9a4e564e80430b642603283984d706e138b08cbc64304c63076630ca631726da65595ac29d470408630a7ac5b17c31f3992425e77c70d43959d502b3828cab69e569a4e644e8e497a497e494e456bedd2f2a50d683a802ab3,0x2ddc4e064e304e5a4ed84f025674566c5a842ac7,0x2de64e3a4e644e8e4ee24f364f8a4fde503257465ee3a702af6,0x34e85512556655ba59bc5bd65c2a5c545ca85cd2432744b8e28e4886acb,0x2dde4dde444ea64c1a64c0e6298674da45ba7c0c8cbf445ade6375a6e47888840884f08ce48d643df95588c306a634266341e7bea4340e634106c1e492309b604c414444ee6454264c6864c666c1ef2a555ab52c37ae7cc64236bdcdbe084088570f2e48ce48d049e37a7558cc304a6309e630c8634f87cc64f2e42fd7314698052cf2e569e569856965a802add,0x2dde4abe44c4464676218f0ec0ca71d78c5ed4c41277239ec912c664426e02b9e978e5fed8507fc256b433f0478ee0f8fe091f2943f72e2be83e5e661146212d3dcedc518bbc867cc6ac66eb4232edc70209919442242fcb4c25b96558f0e002c350f0702d7263d02790362df1cc73e47805d55cdf82be2a956c302102c6e328e86551e462bdd7841386063c698bae2be99b49eeea3303e23733a25e8295d42ce390dd742f724b58227f0295d42d36ca75e27de047bc227f1b9e461c2717e255387c8b87ea183dbc629ec21f20d6610348f82569e5698569646c3a802a35,0x2dde4e324295e629b2630de630da630d67c16430c6630ca630ce632220fab46ce86433f87bf04bec433e462d7a0716736aa98af2e4f82569e569a56964423a802a20,0x2de64e3a4e8e4ee24f364f8a4fde503257465463a702aa2,0x2e08434506344a7c164343a6344062fd27ae9fab52ce864b9a4f2e569e569a569856965a802a89,0x2dde4e324e864eda4f2e4f82569e569a5698569653e3a802a9e,0x2dde4e084e324e864eda4f2e4f82569e569a569856964963a802a4a]
set_option maxHeartbeats 0 in
private theorem ok21_0 : ∀ i : Fin 32, checkEntry 21 es21 i.1 = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok21_32 : ∀ i : Fin 32, checkEntry 21 es21 (32 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok21_64 : ∀ i : Fin 30, checkEntry 21 es21 (64 + i.1) = true := by
  intro i; fin_cases i <;> decide +kernel
private theorem rt21 : ProgramCuts.checkMasked (cfg 21) (21 * 21 + 1) (initialMask 21)
    (es21.map (fun e => RebaseStream.seed 21 (e % 512 / 21) (e % 512 % 21))).contains
    ⟨0x1104,[(120,0x4810902240820220a2080484890251)]⟩ = true := by
  decide +kernel
private theorem blk21 : ProgramCuts.Block 21 (initialMask 21) :=
  block_of_entries 21 (by omega) es21 ⟨0x1104,[(120,0x4810902240820220a2080484890251)]⟩ (fun k hk => by
    by_cases h0 : k < 32
    · exact ok21_0 ⟨k, h0⟩
    by_cases h1 : k < 64
    · have := ok21_32 ⟨k - 32, by omega⟩; rwa [show 32 + (k - 32) = k by omega] at this
    · have := ok21_64 ⟨k - 64, by simp [es21] at hk; omega⟩; rwa [show 64 + (k - 64) = k by omega] at this) rt21

theorem finite : FiniteClaim 21 :=
  ProgramCuts.finiteClaim_of_blocks 21 ChordPaths.initialMask_base (fun n hpos hcap => by
    interval_cases n
    · exact block_of_entries 1 (by omega) [] (rtSmall 1) (fun _ h => by simp at h) (okSmall ⟨0, by omega⟩)
    · exact block_of_entries 2 (by omega) [] (rtSmall 2) (fun _ h => by simp at h) (okSmall ⟨1, by omega⟩)
    · exact block_of_entries 3 (by omega) [] (rtSmall 3) (fun _ h => by simp at h) (okSmall ⟨2, by omega⟩)
    · exact block_of_entries 4 (by omega) [] (rtSmall 4) (fun _ h => by simp at h) (okSmall ⟨3, by omega⟩)
    · exact block_of_entries 5 (by omega) [] (rtSmall 5) (fun _ h => by simp at h) (okSmall ⟨4, by omega⟩)
    · exact blk6
    · exact blk7
    · exact blk8
    · exact blk9
    · exact blk10
    · exact blk11
    · exact blk12
    · exact blk13
    · exact blk14
    · exact blk15
    · exact blk16
    · exact blk17
    · exact blk18
    · exact blk19
    · exact blk20
    · exact blk21)

theorem markedDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (size : Fintype.card V ≤ 21)
    (root_degree : 2 ≤ G.degree r) (other_degree : ∀ v, v ≠ r → 3 ≤ G.degree v) :
    HasForbidden G :=
  of_finiteClaim G finite r size root_degree other_degree

end Erdos64SmallFiniteCertificate


namespace Erdos64MarkedBounds
open SimpleGraph

/-- The unconditional two-mark theorem permits arbitrary colors for the marked vertices. -/
theorem marked65 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (c : G.Coloring Bool) (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (size : Fintype.card V ≤ 65) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G ∨ cycleGraph 32 ⊑ G := by
  exact marked_of_near G s t c ds dt ordinary 21 (by omega)
    (fun W _ H _ z hW low away => Erdos64SmallFiniteCertificate.markedDegree H z hW low away)

end Erdos64MarkedBounds

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H2 := by
  intro W _ J _ s t size _ ds dt regular _ coloring no4 no8 no16 _
  obtain ⟨c, _⟩ := coloring
  rcases Erdos64MarkedBounds.marked65 J s t c ds.ge dt regular (by omega) with h | h | h | h
  · exact (no4 h).elim
  · exact (no8 h).elim
  · exact (no16 h).elim
  · exact Or.inl h
