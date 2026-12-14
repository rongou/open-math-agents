import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1
import Mathlib

/-
# Selecting pairs by polynomial parity

Each right vertex carrying a triple has two binary variables. The three
incidences use the values x, y, and x + y. A quadratic polynomial at a left
vertex rules out selected degree one or two. Chevalley–Warning gives a
nonzero assignment when the number of constrained left vertices is
less than the number of right triples.
-/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

def forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x else if i = 1 then y else x + y

def edgeValue {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
  forms (w (e.1, 0)) (w (e.1, 1)) e.2

noncomputable def edgePoly {R : Type*} (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)

theorem edge_degree {R : Type*} (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
  unfold edgePoly
  split_ifs
  · simp
  · simp
  · exact (totalDegree_add _ _).trans (by simp)

theorem eval_edge {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
    eval w (edgePoly e) = edgeValue w e := by
  unfold edgePoly edgeValue forms
  split_ifs <;> simp

noncomputable def badTest {R : Type*} (U : Finset (R × Fin 3)) :
    MvPolynomial (R × Fin 2) (ZMod 2) :=
  (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e

theorem test_degree {R : Type*} (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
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

theorem eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

theorem eval_test {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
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

theorem right_support (x y : ZMod 2) :
    ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
      if x = 0 ∧ y = 0 then 0 else 2 := by
  decide +revert

theorem exists_assignment {L R : Type*} [Fintype L] [Fintype R]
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

theorem degree_zero_or_at_least_three (d : ℕ)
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

namespace Erdos64MarkedProjection

open Finset SimpleGraph
open scoped Classical
universe u v w

theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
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

/-- Contract at most 32 pairs, retaining a single mark and removing a possible leaf. -/
theorem project_to_21 {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (cap : Fintype.card R ≤ 32)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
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
  have lower : 3 * (Fintype.card S - 1) + Q.degree z ≤ (∑ l : S, Q.degree l) := by
    have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
      sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
    have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
      sum_erase_add _ _ (mem_univ z)
    have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
      simp [Nat.mul_comm]
    have hz := positive z
    omega
  by_cases enough : 2 ≤ Q.degree z
  · exact ⟨S, inferInstance, Q, z, by omega, enough, normal, lift⟩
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
  have size : Fintype.card U = Fintype.card S - 1 := by
    change Fintype.card {x : S // x ≠ z} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact ⟨U, inferInstance, H, b, by omega, atMark, away,
    fun m hm h => lift m hm (h.trans (SimpleGraph.Embedding.induce U).isContained)⟩

end Erdos64MarkedProjection

/-
# Pair selection with arbitrary marked suppliers

Use two copies of the incidence relation. Each deficient supplier has one
shared artificial neighbor across its two copies. That neighbor is subject
to the polynomial constraint, so its selected degree, at most two, vanishes.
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

/- The two opposite-color terminals of a bounded bipartite bank allow 65 vertices. -/

namespace Erdos64BankProjection
open Finset SimpleGraph
open scoped Classical
universe u

/-- Two degree-two vertices in opposite color classes also admit the order-21 projection. -/
theorem opposite_marks_projection_65 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (C : G.Coloring Bool) (small : Fintype.card V ≤ 65)
    (ds : 2 ≤ G.degree s) (dt : 2 ≤ G.degree t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (different : C s ≠ C t) (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
      Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let V₀ (b : Bool) := {v : V // C v ≠ b}
  let V₁ (b : Bool) := {v : V // C v = b}
  have go (b : Bool) (balance : Fintype.card (V₀ b) ≤ Fintype.card (V₁ b))
      :
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (z : W),
        Fintype.card W ≤ 21 ∧ 2 ≤ H.degree z ∧ (∀ w ≠ z, 3 ≤ H.degree w) ∧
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
    have one : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr q hq
      rcases (mem_filter.mp hr).2 with hs | ht <;> rcases (mem_filter.mp hq).2 with hs' | ht'
      · exact Subtype.ext (hs.trans hs'.symm)
      · exact (different ((congrArg C hs).symm.trans (r.prop.trans (q.prop.symm.trans (congrArg C ht'))))).elim
      · exact (different ((congrArg C hs').symm.trans (q.prop.trans (r.prop.symm.trans (congrArg C ht))))).elim
      · exact Subtype.ext (ht.trans ht'.symm)
    have sides : Fintype.card (V₁ b) + Fintype.card (V₀ b) = Fintype.card V :=
      (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl (fun v => C v = b)))
    obtain ⟨a⟩ : Nonempty (V₀ b) := by
      by_cases hs : C s = b
      · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (G.neighborFinset s).card by
          rw [card_neighborFinset_eq_degree]; omega)
        have edge := (G.mem_neighborFinset ..).mp hv
        exact ⟨⟨v, fun e => C.valid edge (hs.trans e.symm)⟩⟩
      · exact ⟨⟨s, hs⟩⟩
    obtain ⟨U, _, amount⟩ := exists_subset_card_eq (s := (univ : Finset (V₁ b)))
      (n := Fintype.card (V₀ b)) (by simpa using balance)
    have hU := (Fintype.card_coe U).trans amount
    let D' : Finset U := univ.filter (fun r => r.val ∈ D)
    have count : D'.card ≤ D.card := by
      apply card_le_card_of_injOn (fun r : U => r.val)
      · exact fun r h => (mem_filter.mp h).2
      · exact fun _ _ _ _ eq => Subtype.ext eq
    obtain ⟨P, ne, sub, shape, degrees⟩ := Erdos64MixedMarks.select_weighted_pairs (fun r : U => N r.val) D' a
      (fun r => all2 r.val) (fun r h => regular r.val (fun hd => h (mem_filter.mpr ⟨mem_univ _,hd⟩)))
      (by omega)
    let front : V₀ b ↪ V := Function.Embedding.subtype _
    let back : U ↪ V := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have apart (l : V₀ b) (r : U) : front l ≠ back r :=
      fun h => l.prop ((congrArg C h).trans r.val.prop)
    exact Erdos64MarkedProjection.project_to_21 G front back apart (by omega) a P ne
      (fun r l h => (mem_filter.mp (sub r h)).2) shape degrees no4
  let b := C s
  by_cases lt : Fintype.card (V₀ b) < Fintype.card (V₁ b)
  · exact go b lt.le
  · have h0 : Fintype.card (V₀ (!b)) = Fintype.card (V₁ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    have h1 : Fintype.card (V₁ (!b)) = Fintype.card (V₀ b) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun v => by cases hv : C v <;> cases b <;> decide)
    exact go (!b) (by omega)

end Erdos64BankProjection

/- The bounded bipartite bank on at most 65 vertices reduces to the one-defect census. -/

namespace Erdos64BankOfficial
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (trimTerminalPath)

theorem bounded_bank_H2_of_near21
    (near21 : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
      Fintype.card W ≤ 21 → 2 ≤ H.degree z → (∀ w ≠ z, 3 ≤ H.degree w) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  classical
  intro V G finite dec a b C D
  dsimp only
  intro floor _ _ _ _ _ _ closed _ bip ux uy _ _ _ _ _ cap _ _ path
  obtain ⟨x, _, first⟩ := ux
  obtain ⟨y, _, last⟩ := uy
  obtain ⟨p, hp, len, inside, _⟩ := path
  obtain ⟨r, _, lr⟩ := trimTerminalPath C first last p hp (by omega) inside
  let c := (G.induce C).recolorOfEquiv finTwoEquiv bip.some
  have opposite : c x ≠ c y := by
    intro eq
    have even := (c.even_length_iff_congr r).mpr (Bool.eq_iff_iff.mp eq)
    exact (by decide : ¬ Even (19 : ℕ)) (len ▸ lr ▸ even.add even_two)
  have xy : x ≠ y := fun e => opposite (congrArg c e)
  have loss (v : C) (T : Finset V) (cover : ∀ w, G.Adj v.val w → w ∉ C → w ∈ T) :
      G.degree v.val ≤ (G.induce C).degree v + T.card := by
    have keep := congrArg Finset.card (G.map_neighborFinset_induce v)
    rw [card_map,card_neighborFinset_eq_degree] at keep
    have sub : G.neighborFinset v.val ⊆ (G.neighborFinset v.val ∩ C.toFinset) ∪ T := by
      intro w hw
      by_cases hc : w ∈ C
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, Set.mem_toFinset.mpr hc⟩)
      · exact mem_union_right _ (cover w ((G.mem_neighborFinset ..).mp hw) hc)
    have bound := (card_le_card sub).trans (card_union_le ..)
    simpa only [card_neighborFinset_eq_degree, ←keep] using bound
  have exterior {v : C} {w : V} (edge : G.Adj v.val w) (out : w ∉ C) :
      (v = x ∧ w = a) ∨ (v = y ∧ w = b) := by
    rcases closed v.val v.prop w edge with h | h | h
    · exact (out h).elim
    · exact Or.inl ⟨first v (h ▸ edge.symm),h⟩
    · exact Or.inr ⟨last v (h ▸ edge.symm),h⟩
  have dx : 2 ≤ (G.induce C).degree x := by
    have l := loss x {a} (fun _ e h => mem_singleton.mpr (((exterior e h).resolve_right (fun p => xy p.1)).2))
    have := floor.trans (G.minDegree_le_degree x.val)
    simp only [card_singleton] at l
    omega
  have dy : 2 ≤ (G.induce C).degree y := by
    have l := loss y {b} (fun _ e h => mem_singleton.mpr (((exterior e h).resolve_left (fun p => xy p.1.symm)).2))
    have := floor.trans (G.minDegree_le_degree y.val)
    simp only [card_singleton] at l
    omega
  have ordinary (v : C) (nx : v ≠ x) (ny : v ≠ y) : 3 ≤ (G.induce C).degree v := by
    have l := loss v ∅ (fun _ e h => ((exterior e h).elim (fun p => nx p.1) (fun p => ny p.1)).elim)
    simpa only [card_empty, Nat.add_zero] using (floor.trans (G.minDegree_le_degree v.val)).trans l
  have size : Fintype.card C ≤ 65 := by
    rw [Set.fintypeCard_eq_ncard]
    omega
  have solved : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G.induce C := by
    by_cases four : cycleGraph 4 ⊑ G.induce C
    · exact ⟨2, le_rfl, four⟩
    obtain ⟨W, fi, H, z, hW, low, reg, lift⟩ :=
      Erdos64BankProjection.opposite_marks_projection_65 (G.induce C) x y c size dx dy ordinary opposite four
    obtain ⟨k,hk,h⟩ := near21 W H z hW low reg
    refine ⟨k+1,by omega,?_⟩
    rw [pow_succ, Nat.mul_comm]
    exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) h
  obtain ⟨k, hk, h⟩ := solved
  have ambient := h.trans (Embedding.induce (G := G) C).isContained
  obtain ⟨v, q, hq, len⟩ := (cycleGraph_isContained_iff
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk))).mp ambient
  exact ⟨k,v,q,hk,hq,len⟩

end Erdos64BankOfficial

/- Soundness lemmas for a finite search on the labels of a longest path. -/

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

def position (u v : Fin n) : ℕ := n * u.val + v.val

theorem position_injective {a b u v : Fin n} (h : position a b = position u v) :
    a = u ∧ b = v := by
  have hmod := congrArg (fun x => x % n) h
  simp only [position, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt v.isLt] at hmod
  have hdiv := congrArg (fun x => x / n) h
  have hpos := Nat.zero_lt_of_lt a.isLt
  simp only [position, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at hdiv
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

theorem position_transpose {a b u v : Fin n} :
    position a b = position u v ↔ position b a = position v u := by
  constructor <;> intro h <;> obtain ⟨rfl, rfl⟩ := position_injective h <;> rfl

theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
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

theorem degreeBits_eq (mask : ℕ) (v : Fin n) :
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

theorem chainBits_sound (mask : ℕ) (p : List (Fin n))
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

theorem endpointBits_sound {mask : ℕ} {i : Fin n} {tail : List (Fin n)}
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

theorem rejects_sound (guide : Guidance n) {mask : ℕ} {u v : Fin n}
    (h : rejects guide mask u v = true) : HasForbidden (graph n (addEdge mask u v)) :=
  guide.pruner.sound h

def addBatch (guide : Guidance n) (u : Fin n) (mask : ℕ) : List (Fin n) → Option ℕ
  | [] => some mask
  | v :: tail =>
    if rejects guide mask u v then none else addBatch guide u (addEdge mask u v) tail

theorem addBatch_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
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

theorem addNeighborhood_safe (guide : Guidance n) {Q : SimpleGraph (Fin n)}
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

def setBits (n bits : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits.testBit i.val

/-- Subtract one unit per set bit, stopping as soon as the deficit is zero. -/
def missingBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | need + 1, bits =>
    if bits = 0 then need + 1 else missingBits need (bits % (1 <<< bits.log2))

theorem missingBits_eq (n need bits : ℕ) (bound : bits < 2^n) :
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

theorem rowDeficit_eq (mask : ℕ) (sym : SymmetricMask n mask) (u : Fin n) :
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

theorem realized_group {mask : ℕ} {Q : SimpleGraph (Fin n)}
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

def rowLabels (n : ℕ) : ℕ → ℕ → List (Fin n)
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
def findClosingPath (rows : Array (List (Fin n))) (finish : Fin n) :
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

def candidateRows (n mask : ℕ) : Array (List (Fin n)) :=
  Array.ofFn (rowNeighbors (n := n) mask)

def closingPath (mask : ℕ) (u v : Fin n) : Option (List (Fin n)) :=
  let low := min u.val v.val
  let high := max u.val v.val
  let dist := high - low
  if dist == 3 || dist == 7 || dist == 15 then
    some ((List.finRange n).filter (fun j => low ≤ j.val && j.val ≤ high))
  else
    findClosingPath (candidateRows n mask) v 15 u (1 <<< u.val) [u]

/-- A packed stream of endpoint choices. Each block stores its length followed
by its bits, with the lowest five bits containing the first choice. -/
abbrev Trace := List (ℕ × ℕ)

def readToken (base : ℕ) : Trace → Option (ℕ × Trace)
  | [] => none
  | (0, _) :: tail => readToken base tail
  | (1, bits) :: tail => some (bits % base, tail)
  | (k + 2, bits) :: tail => some (bits % base, (k + 1, bits / base) :: tail)

/-- Node tokens contain a five-bit endpoint choice followed by the blocked
mask. Each candidate group of two or more vertices has a one-bit child token. -/
structure ProgramTrace (α : Type) where
  nodes : α
  children : Trace

def offered (mask : ℕ) (u : Fin n) (blocked : ℕ) : List (Fin n) :=
  let known := rowMask mask u
  (List.finRange n).filter (fun v => (u != v) && ! known.testBit v.val && ! blocked.testBit v.val)

def addAll (u : Fin n) (mask : ℕ) : List (Fin n) → ℕ
  | [] => mask
  | v :: rest => addAll u (addEdge mask u v) rest

theorem addAll_le (group : List (Fin n)) {Q : SimpleGraph (Fin n)}
    {u : Fin n} {mask : ℕ} (sub : graph n mask ≤ Q)
    (edges : ∀ v ∈ group, Q.Adj u v) : graph n (addAll u mask group) ≤ Q := by
  induction group generalizing mask with
  | nil => exact sub
  | cons v rest ih =>
    exact ih (addEdge_le sub (edges v (by simp))) (fun w h ↦ edges w (by simp [h]))

theorem addAll_symmetric (group : List (Fin n)) (u : Fin n)
    {mask : ℕ} (sym : SymmetricMask n mask) : SymmetricMask n (addAll u mask group) := by
  induction group generalizing mask with
  | nil => exact sym
  | cons v rest ih => exact ih (addEdge_symmetric sym u v)

def childStep (guide : Guidance n) (u : Fin n) (mask : ℕ)
    (group : List (Fin n)) (trace : ProgramTrace α) : Option (Option ℕ × ProgramTrace α) :=
  if group.length ≤ 1 then some (some (addAll u mask group), trace) else
    match readToken 2 trace.children with
    | none => none
    | some (flag, tail) =>
      let trace := {trace with children := tail}
      if flag = 0 then some (some (addAll u mask group), trace)
      else if (addNeighborhood guide u mask group).isNone then some (none, trace)
      else none

theorem childStep_realizes (guide : Guidance n) (u : Fin n) (mask : ℕ)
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

def runGuidedChildren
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

theorem runGuidedChildren_success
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

theorem addAll_contains (u : Fin n) (group : List (Fin n)) (mask : ℕ) :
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

def ascending (a b : Fin n) (h : a.val ≤ b.val) : List (Fin n) :=
  List.ofFn (fun i : Fin (b.val - a.val + 1) =>
    ⟨a.val + i.val, by have h' := b.isLt; have hi := i.isLt; omega⟩)

theorem ascending_head (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).head? = some a := by
  rw [List.head?_eq_getElem?]
  simp [ascending]

theorem ascending_last (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).getLast? = some b := by
  rw [List.getLast?_eq_getElem?]
  simp only [ascending, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn]
  split
  · congr 1
    apply Fin.ext
    simp [Nat.add_sub_of_le h]
  · omega

theorem ascending_nodup (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j eq
  apply Fin.ext
  have same := congrArg Fin.val eq
  simp only at same
  omega

theorem ascending_between {a b x : Fin n} {h : a.val ≤ b.val}
    (mem : x ∈ ascending a b h) : a.val ≤ x.val ∧ x.val ≤ b.val := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp mem
  have bound := i.isLt
  rw [← hi]
  simp only
  omega

theorem base_edge {Q : SimpleGraph (Fin n)}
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

theorem ascending_chain {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).IsChain Q.Adj := by
  unfold ascending
  apply List.isChain_ofFn.mpr
  intro i hi
  apply base_edge base
  simp only
  omega

def straight (a b : Fin n) : List (Fin n) :=
  if h : a.val ≤ b.val then ascending a b h
  else (ascending b a (by omega)).reverse

theorem straight_head (a b : Fin n) : (straight a b).head? = some a := by
  unfold straight
  split
  · exact ascending_head _ _ _
  · rw [List.head?_reverse, ascending_last]

theorem straight_last (a b : Fin n) : (straight a b).getLast? = some b := by
  unfold straight
  split
  · exact ascending_last _ _ _
  · rw [List.getLast?_reverse, ascending_head]

theorem straight_nodup (a b : Fin n) : (straight a b).Nodup := by
  unfold straight
  split
  · exact ascending_nodup _ _ _
  · exact List.nodup_reverse.mpr (ascending_nodup _ _ _)

theorem straight_length (a b : Fin n) : (straight a b).length = intervalSize a b := by
  unfold straight intervalSize
  split
  · next h => simp [ascending, max_eq_right h, min_eq_left h]
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simp [ascending, max_eq_left h', min_eq_right h']

theorem straight_mem_bit {a b v : Fin n} (mem : v ∈ straight a b) :
    (intervalBits a b).testBit v.val = true := by
  apply (intervalBits_testBit _ _ _).mpr
  unfold straight at mem
  split at mem
  · next h => simpa [min_eq_left h, max_eq_right h] using ascending_between mem
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simpa [min_eq_right h', max_eq_left h'] using ascending_between (List.mem_reverse.mp mem)

theorem straight_chain {Q : SimpleGraph (Fin n)}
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

structure Realized (Q : SimpleGraph (Fin n)) (start finish : Fin n)
    (used accumulated : ℕ) where
  path : List (Fin n)
  head : path.head? = some start
  last : path.getLast? = some finish
  nodup : path.Nodup
  chain : path.IsChain Q.Adj
  size : validSize (accumulated + path.length) = true
  fresh : ∀ v ∈ path, used.testBit v.val = false

theorem clear_bit {used bits : ℕ} (none : (used &&& bits) = 0) {v : Fin n}
    (mem : bits.testBit v.val = true) : used.testBit v.val = false := by
  have h := congrArg (fun m : ℕ => m.testBit v.val) none
  simpa [mem] using h

theorem checkFrom_sound (mask : ℕ) (finish : Fin n)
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

theorem closed_cycle_bits (mask : ℕ) {path : List (Fin n)} {start finish : Fin n}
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

def singleHit (root : Fin n) (used bits index : ℕ) : ℕ :=
  if index < n && root.val != index && (used &&& bits) == 0 then 1 <<< index else 0

def atTarget (root last : Fin n) (used acc top : ℕ) : ℕ :=
  if top < acc then 0 else
    let d := top - acc
    let ones := (1 <<< (d+1)) - 1
    let high := singleHit root used (ones <<< last.val) (last.val+d)
    if last.val < d || d == 0 then high else
      let low := last.val - d
      high ||| singleHit root used (ones <<< low) low

def scoreFrom (mask : ℕ) (root : Fin n) :
    Fin n → ℕ → ℕ → List (Fin n × Fin n) → ℕ
  | last, used, acc, [] =>
    atTarget root last used acc 3 ||| atTarget root last used acc 7 |||
      atTarget root last used acc 15
  | last, used, acc, (a,b) :: rest =>
    let bits := intervalBits last a
    if (used &&& bits) == 0 && edgeBit mask a b then
      scoreFrom mask root b (used ||| bits) (acc + intervalSize last a) rest else 0

theorem single_sound {root w : Fin n} {used bits index : ℕ}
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

theorem target_sound {root last w : Fin n} {used acc top : ℕ}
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

theorem score_sound (mask : ℕ) (root w : Fin n) (codes : List (Fin n × Fin n))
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

def highestMatrixBit (bits : ℕ) : ℕ :=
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

def explore (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n)) :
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

theorem fold_property {α : Type} {P : ℕ → Prop} (f : ℕ → α → ℕ) (xs : List α)
    (preserve : ∀ a x, P a → P (f a x)) (init : ℕ) (h : P init) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h
  | cons x rest ih => exact ih _ (preserve _ x h)

theorem explore_sound (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n))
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

def cheapHits (n cheap mask : ℕ) (u : Fin n) (chords : List (Fin n × Fin n)) : ℕ :=
  explore mask u chords cheap u 0 0

theorem cheapHits_safe {cheap mask : ℕ} {u : Fin n} (chords : List (Fin n × Fin n))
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

end Erdos64SmallEnumeration.ChordScorer

/-! Specialize the one-chord search to disjoint numeric intervals. -/
namespace Erdos64SmallEnumeration.ChordWindows

open SimpleGraph ChordScorer ChordPaths
variable {n : ℕ}

def inWindow (lo hi k : ℕ) : ℕ :=
  if lo ≤ k && k < hi then 1 <<< k else 0

theorem inWindow_sound {lo hi k i : ℕ}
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

def atLength (lo hi last used length : ℕ) : ℕ :=
  if length < used then 0 else
    let d := length-used
    let right := inWindow lo hi (last+d)
    if last < d then right else right ||| inWindow lo hi (last-d)

theorem atLength_sound {lo hi used length : ℕ} {last w : Fin n}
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

def window (lo hi last used : ℕ) : ℕ :=
  atLength lo hi last used 3 ||| atLength lo hi last used 7 ||| atLength lo hi last used 15

theorem window_sound {lo hi used : ℕ} {last w : Fin n}
    (ok : (window lo hi last.val used).testBit w.val = true) :
    lo ≤ w.val ∧ w.val < hi ∧ validSize (used + intervalSize last w) = true := by
  simp only [window, Nat.testBit_or, Bool.or_eq_true] at ok
  rcases ok with (h | h) | h <;>
    obtain ⟨l,r,size⟩ := atLength_sound h <;> exact ⟨l,r,by rw [size]; decide⟩

theorem bit_in_interval (a b : Fin n) (i : ℕ) :
    (intervalBits a b).testBit i = true ↔ min a.val b.val ≤ i ∧ i ≤ max a.val b.val := by
  simp only [intervalBits, intervalSize, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  have h : min a.val b.val ≤ max a.val b.val := (min_le_left _ _).trans (le_max_left _ _)
  omega

theorem separate {a b c d : Fin n}
    (left : max a.val b.val < min c.val d.val) : intervalBits a b &&& intervalBits c d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  by_contra h
  simp only [not_or, Bool.not_eq_false] at h
  have ab := (bit_in_interval a b i).mp h.1
  have cd := (bit_in_interval c d i).mp h.2
  omega

def single (mask : ℕ) (root a b : Fin n) : ℕ :=
  if !edgeBit mask a b then 0 else
    let low := min root.val a.val
    let high := max root.val a.val
    let used := high-low+1
    if b.val < low then window 0 low b.val used else
      if high < b.val then window (high+1) n b.val used else 0

theorem single_safe (mask : ℕ) (u a b : Fin n)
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

def scan (mask : ℕ) (u : Fin n) (hits : ℕ) (chords : List (Fin n × Fin n)) : ℕ :=
  chords.foldl (fun found (a,b) => found ||| single mask u a b) hits

theorem scan_safe {mask hits : ℕ} {u : Fin n}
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

theorem checkedLeaf (config : Config n α) (fuel seed : ℕ) (trace : ProgramTrace α)
    (yes : checkMasked config fuel seed (fun _ => false) trace = true) : Block n seed :=
  checkedBlock config fuel seed (fun _ => false) trace (fun _ h => by cases h) yes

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

theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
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

def Spanning (mask : ℕ) (p : List (Fin n)) :=
  p.Perm (List.finRange n) ∧ p.IsChain (graph n mask).Adj

theorem reverse_chain {mask : ℕ} {p : List (Fin n)}
    (h : p.IsChain (graph n mask).Adj) : p.reverse.IsChain (graph n mask).Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

theorem reverse_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask p.reverse :=
  ⟨(List.reverse_perm _).trans h.1, reverse_chain h.2⟩

theorem orient_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask (orient p) := by
  unfold orient
  split
  · split <;> first | exact h | exact reverse_spanning h
  · exact h

theorem turn_spanning {mask i : ℕ} {p q : List (Fin n)} (h : Spanning mask p)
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

theorem run_spanning {mask : ℕ} (fuel code : ℕ) {p q : List (Fin n)}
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

theorem head_endpoint {p : List (Fin n)} {u : Fin n} {mask : ℕ}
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

def checkPath (n mask i j : ℕ) (path : List (Fin n)) : Bool :=
  if h : 0 < n ∧ i < n ∧ j < n ∧ path.length = n then
    let label (k : Fin n) := path[k.val]'(h.2.2.2.symm ▸ k.isLt)
    let last : Fin n := ⟨n-1, by omega⟩
    decide path.Nodup && decide ((label ⟨0,h.1⟩).val = 0) &&
      decide (path.IsChain (graph n mask).Adj) &&
      edgeBit mask (label last) (label ⟨i,h.2.1⟩) &&
      edgeBit mask (label last) (label ⟨j,h.2.2.1⟩)
  else false

theorem checkPath_sound {n mask i j : ℕ} {path : List (Fin n)}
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

def lowest (bits : ℕ) : ℕ := (bits ^^^ (bits-1)).log2

def labels : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits =>
    if bits == 0 then [] else lowest bits :: labels fuel (bits &&& (bits-1))

/-- Forced continuations leave the code untouched. A two-way choice consumes a bit. -/
def choose (n bits code : ℕ) : Option (ℕ × ℕ) :=
  if bits == 0 then none else
    let second := bits &&& (bits-1)
    if second == 0 then some (lowest bits, code) else
      let more := second &&& (second-1)
      if more == 0 then
        some (lowest (if code % 2 == 0 then bits else second), code / 2)
      else
        let options := labels n bits
        options[code % options.length]?.map (fun k => (k, code / options.length))

def available {n : ℕ} (mask used : ℕ) (v : Fin n) : ℕ :=
  rowMask mask v &&& (((1 <<< n)-1) ^^^ used)

def decode {n : ℕ} (mask : ℕ) :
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

theorem available_sound {n mask used : ℕ} {v w : Fin n}
    (cur : used.testBit v.val = true)
    (ok : (available mask used v).testBit w.val = true) :
    (graph n mask).Adj v w ∧ used.testBit w.val = false := by
  simp only [available, Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, decide_eq_true w.isLt, Bool.true_xor,
    Bool.and_eq_true, Bool.not_eq_true'] at ok
  have diff : v ≠ w := fun e => by subst w; simp [cur] at ok
  exact ⟨edgeBit_of_row mask diff ok.1, ok.2⟩

theorem decode_sound {n mask fuel : ℕ} {v : Fin n} {used code : ℕ}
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

def finalEdges (n mask i j : ℕ) (path : List (Fin n)) : Bool :=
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

def before (a b : Fin n × Fin n) : Bool :=
  if a.1.val == b.1.val then b.2.val ≤ a.2.val else b.1.val < a.1.val

def insert (edge : Fin n × Fin n) : List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => [edge]
  | a :: rest => if before edge a then edge :: a :: rest else a :: insert edge rest

def update (old fresh : ℕ) (chords : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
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


def readByte : Trace → Option (Nat × Trace)
  | [] => none
  | (0, _) :: rest => readByte rest
  | (1, bits) :: rest => some (bits % 256, rest)
  | (k + 2, bits) :: rest => some (bits % 256, (k + 1, bits / 256) :: rest)

def readVar : Nat → Nat → Nat → Trace → Option (Nat × Trace)
  | 0, _, _, _ => none
  | fuel + 1, acc, scale, input =>
    match readByte input with
    | none => none
    | some (byte, rest) =>
      let value := acc + byte % 128 * scale
      if byte < 128 then some (value, rest)
      else readVar fuel value (128 * scale) rest

def readVarNode (input : Trace) : Option (Nat × Nat × Trace) := do
  let (route, rest) ← readVar 64 0 1 input
  let (program, rest) ← readVar 64 0 1 rest
  pure (route, program, rest)

theorem compose {n m : Nat} (cfg : ProgramCuts.Config n Trace)
    (f : Nat) (t : ProgramTrace Trace) (cs : List {i // ProgramCuts.Block n i})
    (h : ProgramCuts.checkMasked cfg f m (cs.map Subtype.val).contains t = true) :
    ProgramCuts.Block n m :=
  ProgramCuts.checkedBlock_of_list cfg f m (cs.map Subtype.val) t
    (fun _ hmem => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
      exact c.property) h


abbrev CertifiedPair (n : Nat) :=
  {p : Nat × Nat // ProgramCuts.Block n (RebaseStream.seed n p.1 p.2)}

abbrev PairBank (n : Nat) := List (CertifiedPair n)

def pairLookup {n : Nat} (bank : PairBank n) (i j : Nat) : Bool :=
  bank.any (fun p => (i == p.val.1) && (j == p.val.2))

theorem pairLookup_sound {n : Nat} (bank : PairBank n) (i j : Nat)
    (yes : pairLookup bank i j = true) : ProgramCuts.Block n (RebaseStream.seed n i j) := by
  obtain ⟨p, _, eq⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  rw [eq.1, eq.2]
  exact p.property

namespace Order1

def c : ProgramCuts.Config 1 Trace :=
  ⟨ChordWindows.pruner 1, readVarNode, Rotations.oracle 1, List.isEmpty⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 1 (initialMask 1) :=
  ProgramCuts.checkedLeaf c 2 _ ⟨[(2,0)],[]⟩ (by decide +kernel)

end Order1

namespace Order2

def c : ProgramCuts.Config 2 Trace :=
  ⟨ChordWindows.pruner 2, readVarNode, Rotations.oracle 2, List.isEmpty⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 2 (initialMask 2) :=
  ProgramCuts.checkedLeaf c 5 _ ⟨[(2,0)],[]⟩ (by decide +kernel)

end Order2

namespace Order3

def c : ProgramCuts.Config 3 Trace :=
  ⟨ChordWindows.pruner 3, readVarNode, Rotations.oracle 3, List.isEmpty⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 3 (initialMask 3) :=
  ProgramCuts.checkedLeaf c 10 _ ⟨[(2,1)],[]⟩ (by decide +kernel)

end Order3

namespace Order4

def c : ProgramCuts.Config 4 Trace :=
  ⟨ChordWindows.pruner 4, readVarNode, Rotations.oracle 4, List.isEmpty⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 4 (initialMask 4) :=
  ProgramCuts.checkedLeaf c 17 _ ⟨[(2,1)],[]⟩ (by decide +kernel)

end Order4

namespace Order5

def c : ProgramCuts.Config 5 Trace :=
  ⟨ChordWindows.pruner 5, readVarNode, Rotations.oracle 5, List.isEmpty⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 5 (initialMask 5) :=
  ProgramCuts.checkedLeaf c 26 _ ⟨[(2,1)],[(1,1)]⟩ (by decide +kernel)

end Order5

namespace Order6

def c : ProgramCuts.Config 6 Trace :=
  ⟨ChordWindows.pruner 6, readVarNode, Rotations.oracle 6, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 6 (RebaseStream.seed 6 i j)

theorem r (i j : Nat) (b : PairBank 6) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 37 (RebaseStream.seed 6 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 37 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 6 :=
  ⟨(0,3), r 0 3 ([]) ⟨[(2,3341)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 6 :=
  ⟨(0,1), r 0 1 ([]) ⟨[(2,13)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 6 (initialMask 6) :=
  compose c 37 ⟨[(2,1)],[(3,1)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩]) (by decide +kernel)

end Order6

namespace Order7

def c : ProgramCuts.Config 7 Trace :=
  ⟨ChordWindows.pruner 7, readVarNode, Rotations.oracle 7, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 7 (RebaseStream.seed 7 i j)

theorem r (i j : Nat) (b : PairBank 7) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 50 (RebaseStream.seed 7 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 50 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 7 :=
  ⟨(1,4), r 1 4 ([]) ⟨[(2,3350)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 7 :=
  ⟨(1,2), r 1 2 ([]) ⟨[(2,3354)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 7 :=
  ⟨(0,4), r 0 4 ([]) ⟨[(2,3343)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 7 :=
  ⟨(0,1), r 0 1 ([b0]) ⟨[(4,1006632975)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 7 (initialMask 7) :=
  compose c 50 ⟨[(2,1)],[(6,17)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩]) (by decide +kernel)

end Order7

namespace Order8

def c : ProgramCuts.Config 8 Trace :=
  ⟨ChordWindows.pruner 8, readVarNode, Rotations.oracle 8, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 8 (RebaseStream.seed 8 i j)

theorem r (i j : Nat) (b : PairBank 8) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 65 (RebaseStream.seed 8 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 65 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 8 :=
  ⟨(2,5), r 2 5 ([]) ⟨[(2,3352)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 8 :=
  ⟨(2,3), r 2 3 ([]) ⟨[(2,3356)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 8 :=
  ⟨(1,5), r 1 5 ([]) ⟨[(2,3352)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 8 :=
  ⟨(1,2), r 1 2 ([b0]) ⟨[(5,15384710430)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 8 (initialMask 8) :=
  compose c 65 ⟨[(2,1)],[(6,17)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩]) (by decide +kernel)

end Order8

namespace Order9

def c : ProgramCuts.Config 9 Trace :=
  ⟨ChordWindows.pruner 9, readVarNode, Rotations.oracle 9, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 9 (RebaseStream.seed 9 i j)

theorem r (i j : Nat) (b : PairBank 9) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 82 (RebaseStream.seed 9 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 82 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 9 :=
  ⟨(3,6), r 3 6 ([]) ⟨[(2,3354)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 9 :=
  ⟨(3,4), r 3 4 ([]) ⟨[(2,3358)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 9 :=
  ⟨(2,6), r 2 6 ([]) ⟨[(2,3354)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 9 :=
  ⟨(0,4), r 0 4 ([]) ⟨[(2,3347)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 9 :=
  ⟨(0,3), r 0 3 ([]) ⟨[(3,591015)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 9 :=
  ⟨(2,3), r 2 3 ([]) ⟨[(6,2056484489473)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 9 (initialMask 9) :=
  compose c 82 ⟨[(2,1)],[(10,593)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩]) (by decide +kernel)

end Order9

namespace Order10

def c : ProgramCuts.Config 10 Trace :=
  ⟨ChordWindows.pruner 10, readVarNode, Rotations.oracle 10, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 10 (RebaseStream.seed 10 i j)

theorem r (i j : Nat) (b : PairBank 10) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 101 (RebaseStream.seed 10 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 101 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 10 :=
  ⟨(4,7), r 4 7 ([]) ⟨[(2,3356)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 10 :=
  ⟨(4,5), r 4 5 ([]) ⟨[(2,3360)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 10 :=
  ⟨(3,7), r 3 7 ([]) ⟨[(5,86014954780)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 10 :=
  ⟨(1,5), r 1 5 ([]) ⟨[(5,94551346464)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 10 :=
  ⟨(0,7), r 0 7 ([b2]) ⟨[(5,15921581333)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 10 :=
  ⟨(0,5), r 0 5 ([]) ⟨[(5,221310356757)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 10 :=
  ⟨(0,3), r 0 3 ([]) ⟨[(6,38470115068202)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 10 :=
  ⟨(3,4), r 3 4 ([b0]) ⟨[(9,0x35d806ea0587000d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 10 :=
  ⟨(1,4), r 1 4 ([b3]) ⟨[(7,768558879477026)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 10 :=
  ⟨(0,1), r 0 1 ([b3,b8]) ⟨[(6,0x720073000015)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 10 :=
  ⟨(0,4), r 0 4 ([]) ⟨[(16,0x22f703ce1b2a3387220188e7ec220015)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 10 (initialMask 10) :=
  compose c 101 ⟨[(2,1)],[(15,593)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩]) (by decide +kernel)

end Order10

namespace Order11

def c : ProgramCuts.Config 11 Trace :=
  ⟨ChordWindows.pruner 11, readVarNode, Rotations.oracle 11, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 11 (RebaseStream.seed 11 i j)

theorem r (i j : Nat) (b : PairBank 11) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 122 (RebaseStream.seed 11 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 122 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 11 :=
  ⟨(5,8), r 5 8 ([]) ⟨[(2,3358)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 11 :=
  ⟨(5,6), r 5 6 ([]) ⟨[(2,3362)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 11 :=
  ⟨(0,8), r 0 8 ([]) ⟨[(2,3351)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 11 :=
  ⟨(4,8), r 4 8 ([]) ⟨[(7,0x58f9b9b010d1e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 11 :=
  ⟨(2,6), r 2 6 ([]) ⟨[(7,0x7b490bb010d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 11 :=
  ⟨(1,8), r 1 8 ([b3]) ⟨[(5,19730009374)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 11 :=
  ⟨(1,6), r 1 6 ([b4]) ⟨[(5,19327356194)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 11 :=
  ⟨(4,5), r 4 5 ([b0]) ⟨[(11,0x8f693e707ea0695000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 11 :=
  ⟨(2,5), r 2 5 ([b4]) ⟨[(7,992859469647140)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 11 :=
  ⟨(1,2), r 1 2 ([]) ⟨[(7,8738192614099201)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 11 :=
  ⟨(0,5), r 0 5 ([]) ⟨[(8,0xd02d91201a10017)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 11 :=
  ⟨(0,4), r 0 4 ([b2]) ⟨[(9,0x6d70030c3170006a5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 11 :=
  ⟨(1,4), r 1 4 ([]) ⟨[(17,0x6c9daea6262704a6028fc89b9bc501092c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 11 :=
  ⟨(0,1), r 0 1 ([b10]) ⟨[(15,0x6d4002d0188d1f11220f10d2294ab)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 11 :=
  ⟨(1,5), r 1 5 ([b6,b0,b7,b8,b10]) ⟨[(16,0x3e90003ff0004950006950011000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 11 (initialMask 11) :=
  compose c 122 ⟨[(2,1)],[(21,590417)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩]) (by decide +kernel)

end Order11

namespace Order12

def c : ProgramCuts.Config 12 Trace :=
  ⟨ChordWindows.pruner 12, readVarNode, Rotations.oracle 12, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 12 (RebaseStream.seed 12 i j)

theorem r (i j : Nat) (b : PairBank 12) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 145 (RebaseStream.seed 12 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 145 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 12 :=
  ⟨(1,9), r 1 9 ([]) ⟨[(2,3360)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 12 :=
  ⟨(6,9), r 6 9 ([]) ⟨[(5,77473451296)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 12 :=
  ⟨(6,7), r 6 7 ([]) ⟨[(5,82513188)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 12 :=
  ⟨(5,9), r 5 9 ([]) ⟨[(7,0x3aa9d08ec0d20)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 12 :=
  ⟨(3,7), r 3 7 ([]) ⟨[(8,0x1e9a729bfce0d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 12 :=
  ⟨(5,6), r 5 6 ([b1]) ⟨[(11,0x8f693e708f207b1000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 12 :=
  ⟨(3,6), r 3 6 ([b4]) ⟨[(7,0x3db002b000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 12 :=
  ⟨(2,9), r 2 9 ([b3]) ⟨[(9,0x439109c70585000d20)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 12 :=
  ⟨(0,9), r 0 9 ([b1,b7]) ⟨[(8,0x4e1000591000d19)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 12 :=
  ⟨(0,7), r 0 7 ([]) ⟨[(8,0x7bb308b300240932)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 12 :=
  ⟨(0,3), r 0 3 ([]) ⟨[(7,25288810627097)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 12 :=
  ⟨(0,1), r 0 1 ([]) ⟨[(14,0x4d482ce0007d0af0009a88bd9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 12 :=
  ⟨(2,7), r 2 7 ([b4,b9]) ⟨[(8,0x4c70004eb000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 12 :=
  ⟨(2,3), r 2 3 ([b6,b4,b10]) ⟨[(11,0x4c300078b00078a000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 12 :=
  ⟨(1,5), r 1 5 ([b5,b3]) ⟨[(7,0x7a50042000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 12 :=
  ⟨(0,5), r 0 5 ([]) ⟨[(12,0x1ad3d607cf00280001af0019)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 12 :=
  ⟨(2,5), r 2 5 ([b1]) ⟨[(19,0xdb98cd3012701e09804810002d9f607b2092e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 12 :=
  ⟨(1,6), r 1 6 ([b1,b7]) ⟨[(12,0x10810022fe08f207b1000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 12 :=
  ⟨(2,6), r 2 6 ([b12,b1,b5,b6,b17]) ⟨[(16,0x4d20004ea0005820007b1001f000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 12 :=
  ⟨(1,2), r 1 2 ([b16,b18,b7]) ⟨[(11,0x7810006fe0006fd000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 12 (initialMask 12) :=
  compose c 145 ⟨[(2,1)],[(28,76087889)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩]) (by decide +kernel)

end Order12

namespace Order13

def c : ProgramCuts.Config 13 Trace :=
  ⟨ChordWindows.pruner 13, readVarNode, Rotations.oracle 13, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 13 (RebaseStream.seed 13 i j)

theorem r (i j : Nat) (b : PairBank 13) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 170 (RebaseStream.seed 13 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 170 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 13 :=
  ⟨(4,8), r 4 8 ([]) ⟨[(8,0x1e9a736d0ba0d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 13 :=
  ⟨(4,7), r 4 7 ([b0]) ⟨[(7,0x4b7003c000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 13 :=
  ⟨(3,8), r 3 8 ([b0]) ⟨[(10,0xb84000c3005e0000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 13 :=
  ⟨(2,10), r 2 10 ([]) ⟨[(13,0x39140efc5002dab190b950d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 13 :=
  ⟨(1,6), r 1 6 ([]) ⟨[(10,0x61a601123412078a0d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 13 :=
  ⟨(0,7), r 0 7 ([]) ⟨[(23,0x6fad7d501d2f807c39ead9a1b02cad5fa0b970ce205f4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 13 :=
  ⟨(0,4), r 0 4 ([b0]) ⟨[(11,0x411b1b3608b2000d02b3ab)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 13 :=
  ⟨(7,8), r 7 8 ([]) ⟨[(19,0xad3e7920adb1205d3048307f435d90aec0d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 13 :=
  ⟨(6,10), r 6 10 ([]) ⟨[(19,0x65f2fdb02a22ff0b9e0bbdf609fc5ba72a0d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 13 :=
  ⟨(3,6), r 3 6 ([]) ⟨[(22,0x6c9daea62a04bb8a0290be172a079ed8ce08b20ce230)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 13 :=
  ⟨(2,7), r 2 7 ([b9]) ⟨[(19,0x1bcc601c0a25ddfe40a8206fa001207880d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 13 :=
  ⟨(2,6), r 2 6 ([b10,b8]) ⟨[(7,0x8ce0021000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 13 :=
  ⟨(0,8), r 0 8 ([b7]) ⟨[(12,0x2619190bab003387260d1b)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 13 :=
  ⟨(0,3), r 0 3 ([b2]) ⟨[(24,0x59af2dc94960a9002823608a50005c0f40196c808f207e7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 13 :=
  ⟨(7,10), r 7 10 ([b10]) ⟨[(24,0x2d0a22803aa9b0b950bb7ef02ada3108d0035d90ae80d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 13 :=
  ⟨(1,4), r 1 4 ([b0,b6]) ⟨[(15,0x5a80016efe105c5003408b2000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 13 :=
  ⟨(1,2), r 1 2 ([b11,b3]) ⟨[(8,0x89a000896000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 13 :=
  ⟨(6,7), r 6 7 ([b14,b13,b5]) ⟨[(17,0x5ab0012c10008f693e70a8208db000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 13 :=
  ⟨(3,10), r 3 10 ([b2,b13]) ⟨[(24,0x7f90004e9c8c5daca017a94f3852209ce007aecd1220930)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 13 :=
  ⟨(1,10), r 1 10 ([b14,b18]) ⟨[(8,0x5d5000689000d22)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 13 :=
  ⟨(1,8), r 1 8 ([b7,b2,b12]) ⟨[(11,0x5ac0005d3000687000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 13 :=
  ⟨(3,4), r 3 4 ([b1,b0,b15,b6]) ⟨[(14,0x5a80005b50008b20008b1000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 13 :=
  ⟨(0,10), r 0 10 ([b8,b3,b6]) ⟨[(25,0x9a30077f21b01dbfe93958205f40aec000ba000111b0d0ae1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 13 :=
  ⟨(0,1), r 0 1 ([b19,b20,b15]) ⟨[(11,0x1ba0001be0001c000001b)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 13 :=
  ⟨(2,3), r 2 3 ([b9,b14,b18,b13]) ⟨[(18,0x5a70008a70003b70033a208b208a3000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 13 :=
  ⟨(3,7), r 3 7 ([b21,b9,b1,b18,b24,b13]) ⟨[(19,0x7f90008930009d00005df0009cc002b000030)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 13 (initialMask 13) :=
  compose c 170 ⟨[(2,1)],[(36,19403440721)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩]) (by decide +kernel)

end Order13

namespace Order14

def c : ProgramCuts.Config 14 Trace :=
  ⟨ChordWindows.pruner 14, readVarNode, Rotations.oracle 14, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 14 (RebaseStream.seed 14 i j)

theorem r (i j : Nat) (b : PairBank 14) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 197 (RebaseStream.seed 14 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 197 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 14 :=
  ⟨(5,9), r 5 9 ([]) ⟨[(25,0x1dea606c308f5feb502fce702a8b40cb701e9a746cee60d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 14 :=
  ⟨(4,9), r 4 9 ([b0]) ⟨[(12,0xcef0003aa953206df000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 14 :=
  ⟨(5,8), r 5 8 ([b0]) ⟨[(23,0x74998cbdc3faa8f3ba0bbf3b8c02f6b9059b004f000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 14 :=
  ⟨(4,7), r 4 7 ([]) ⟨[(36,0x33c7b3b895bf2c0bf9dfca06de6c9daea62c0bfaa7f702c78c172c079ed8ce09ba0ce232)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 14 :=
  ⟨(3,7), r 3 7 ([]) ⟨[(35,0x55f6a2ed3408f5feb502fce3338708860297e0d1a685eb0b9a0de5e6088445e82a0d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 14 :=
  ⟨(2,7), r 2 7 ([b3,b4]) ⟨[(18,0xdb8d9a00ac931000c3606cf001208860d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 14 :=
  ⟨(0,9), r 0 9 ([]) ⟨[(29,0x1fc881d04a891b33a30b41d35fee8dd5be1439128079eeba2280d0cf5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 14 :=
  ⟨(0,7), r 0 7 ([b4]) ⟨[(28,0x6fafaa30ad306c1003ce59b9f8cee2c01c290ec3a31000ce201bee2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 14 :=
  ⟨(0,5), r 0 5 ([b6]) ⟨[(35,0x2a284b0efe8b83006ba830cf510ef831d079ed8ce01bbc2079efbac3009000d56ab85)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 14 :=
  ⟨(8,9), r 8 9 ([b6]) ⟨[(27,0x6990006990003b8a1c1fc99011208f816f5a808f835d90c8c0d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 14 :=
  ⟨(3,8), r 3 8 ([b3]) ⟨[(48,0xcf4c3a68ae7c2ffad3405ddd5fe8202f6b90383a28caaf2b2f502f4c901bcc601eacc5ddfe40b9a0893001208840d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 14 :=
  ⟨(2,9), r 2 9 ([b6,b1]) ⟨[(27,0x681fa0d05878ff5010db7f2de010ce1002dec280ca90019280936)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 14 :=
  ⟨(2,5), r 2 5 ([b0,b8,b11]) ⟨[(24,0x1cbc8c902b9be2702e2a80b81000ca50012ff0019300936)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 14 :=
  ⟨(2,3), r 2 3 ([b4]) ⟨[(31,0x382ded03a5d606b702a78fd30ca901c8ead09fafad010188088e09c9000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 14 :=
  ⟨(1,9), r 1 9 ([b9,b11,b6]) ⟨[(11,0x6990006b5000789000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 14 :=
  ⟨(0,3), r 0 3 ([b7]) ⟨[(49,0x38eadff9f6931d0f91c9ef8dc901bad207d0fda32b91de0181be9502d9aceb18cfb6f0bf08eb30a902f907000d09e3efba)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 14 :=
  ⟨(4,5), r 4 5 ([b2,b0,b12]) ⟨[(20,0x6b10003d7002c0ae806b10009e70009e6000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 14 :=
  ⟨(1,2), r 1 2 ([b12,b11]) ⟨[(23,0x1e50005c3da01ebce2208901d0c9c09bd0009b9000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 14 :=
  ⟨(4,11), r 4 11 ([b9,b17]) ⟨[(62,0x2a8a201ebf401a89cfc320cb00033eea8f10cc205c50003b3f2debaa702c78c08f681863201d0e9ebfbb10a80ecf20180fef7d309e613da9dd3c1320d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 14 :=
  ⟨(3,11), r 3 11 ([b15,b10]) ⟨[(52,0x15ea00489dbfe90bf4890cd7ad01c91202fceb1da5d1e1088e6cbfa6e0e73412b30005a49c3436bfe3f309a313ed8ab2e7010d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 14 :=
  ⟨(8,11), r 8 11 ([b10,b17]) ⟨[(49,0x6ab8f0f12a08f6a3f70cf34ecdd0fb2a0bb7ef02f5f13ceb8c9201ebf40cb00001f4f10cc215c80012e20035d90c880d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 14 :=
  ⟨(7,11), r 7 11 ([b18,b20]) ⟨[(47,0x4bcb90cedadfcdc501c4f805dda9f698f402fceb36bfe3f30cc202f8980cfc07a7bcd708867b0045ef2c06d3000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 14 :=
  ⟨(2,11), r 2 11 ([b20,b18]) ⟨[(26,0x5ba602d9ace90188ee34a90d9b001256ab8306d300078b000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 14 :=
  ⟨(1,5), r 1 5 ([b2,b0,b16,b12,b8]) ⟨[(17,0x6950006b10006cd0009e70009e6000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 14 :=
  ⟨(0,11), r 0 11 ([b20,b21,b19,b22]) ⟨[(14,0x6b70006c50006fd00078b000d1d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 14 :=
  ⟨(7,8), r 7 8 ([b20,b14]) ⟨[(95,0x6f8ed190f3e389ce9202f6b908c5dd92d8b08c02d89be301ebb7b3c3a1da0cb303aa955599fd0fb88909b407d0ba8db9a802e7b11793006e830cc8038ba4a193faa254eae52b919fda51b7a503d5caf3ee02ee8008f693e70b9a0a93000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 14 :=
  ⟨(3,4), r 3 4 ([b3,b20,b18,b19]) ⟨[(50,0x349d8cbf0d8a7db30bedcf350002bcb7d302f6b108890001c7a4ad90ec02c880290cd009db0004830033a209ba09d7000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 14 :=
  ⟨(4,8), r 4 8 ([b1,b20,b25,b2,b10,b23,b8]) ⟨[(25,0x10f1000cb3005ba83206c20006de0006fa000a930041000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 14 :=
  ⟨(0,8), r 0 8 ([b25,b23]) ⟨[(93,0x24d6c0c00701e488d7fbed01bee26f98cab0db02f7ed20a106e63bfdaba3a381059b67a5d7cc02fced099db62a1902fced078a8003b351c9e98a84ffbedf2b95ee26e598eafb06e60d8a00079edb982a0aef00139a000181be822a001d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 14 :=
  ⟨(1,11), r 1 11 ([b20,b21,b18,b19]) ⟨[(14,0x6c50006d30006fd00078b000d24)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 14 :=
  ⟨(1,8), r 1 8 ([b14,b20,b25,b27,b28]) ⟨[(16,0x6980006d00006fa000a930017000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 14 :=
  ⟨(0,4), r 0 4 ([b6,b25,b28,b1,b8]) ⟨[(79,0xae10017840003fcbd3a0383ebdd86f886e306e61797cc3a09acc402fced2fd6b2b58e325aff86ac3a03c7b29bcebf3a001d09d90008000181be9502d9aceb7ef9f11d03f2000b34ab09000d56ab85)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 14 :=
  ⟨(1,4), r 1 4 ([b23,b27,b18,b26,b30,b14]) ⟨[(36,0xcce001487000c06e40af3000af2000aef000cce0012f30012f00013000ee18788320938)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 14 :=
  ⟨(0,1), r 0 1 ([b29,b14,b30,b23,b32]) ⟨[(17,0x1d60001d70001da0001db0001dd00001d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 14 (initialMask 14) :=
  compose c 197 ⟨[(2,1)],[(45,8815496462929)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩]) (by decide +kernel)

end Order14

namespace Order15

def c : ProgramCuts.Config 15 Trace :=
  ⟨ChordWindows.pruner 15, readVarNode, Rotations.oracle 15, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 15 (RebaseStream.seed 15 i j)

theorem r (i j : Nat) (b : PairBank 15) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 226 (RebaseStream.seed 15 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 226 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 15 :=
  ⟨(3,6), r 3 6 ([]) ⟨[(40,0x1cbc8c902f4f004bb8a03a3b615e9f1d6989f010181321381edd3b48beb0eb8000a8a193208f238)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 15 :=
  ⟨(5,10), r 5 10 ([b0]) ⟨[(54,0x22c0ef83e6950ca72bde9481a19cdd0ca701a7adcad2a201f08c210ed30ebb0003aa953402a7f8cb8dc789eb6cae8063a502f2fa0d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 15 :=
  ⟨(5,6), r 5 6 ([b0]) ⟨[(35,0x7b70014f4d09285e50dfa2c0c8407b7000b95908003b0bc50cf0c8402ecd50c840d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 15 :=
  ⟨(3,10), r 3 10 ([b1,b0]) ⟨[(26,0x19810045e23805d60007d90005a9b7bed33802d9e902b6e80d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 15 :=
  ⟨(6,10), r 6 10 ([b1]) ⟨[(46,0x1bc993230b407bb273201aba9cff201e78d03a09f320183a407bb03b3f792acf7980eb007ef9bbd0107d9000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 15 :=
  ⟨(0,10), r 0 10 ([b1]) ⟨[(68,0x15e2f3af9e93810384db019080fb96d3ec03d101fc881f14b8d594e593d9963e30b41f0cc584e3a7dfbb9b0da930b72a14b8ccf8d4a1a0c03e0edd00079eeba22a0d0ee3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 15 :=
  ⟨(9,10), r 9 10 ([b3,b5]) ⟨[(37,0x78e00078e0001b6eb199997f830b50a8402f897068d8ce5f607bb0030b50a8407bb000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 15 :=
  ⟨(4,9), r 4 9 ([]) ⟨[(92,0x49f938dda89e81d01ddc8c2b2c20ab507f088b40104e1d8bee5e9c1d6830e9533daf7e8079a04f4ead5dfe9ff03b6f302dadeb58603bff401bcc6029ade5ddfe40cba03fe82e083e8f63a91e65de3a38601ab84a3f3c21209880d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 15 :=
  ⟨(4,8), r 4 8 ([b7]) ⟨[(49,0x63abe8830ed104cebecbe70ed11ad9b8360daee3de0111b6fce9a4acd0f59d9003cbc6569799b20ca53387098a45000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 15 :=
  ⟨(4,12), r 4 12 ([b6]) ⟨[(85,0x6b40003d3cc96990b08bff58d8701c701bba1e9eababf0eac08aaeecaccbe87b50ca505909af3011da5d1e109922bb998e1b7e780360044ced04cc4cdd80393f41496f69af4be070d9defdec3c09d01140dee0d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 15 :=
  ⟨(6,9), r 6 9 ([b4,b1]) ⟨[(52,0x2f2c707b920a60edb03d5cc99d5f3b53203c78c9f03c7ed06fba5aeceb5ecf8cf890105f80013eea1abad0eb206870064000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 15 :=
  ⟨(5,12), r 5 12 ([b6,b0]) ⟨[(97,0x4192c293029c9243adebfabe3402940033eea8f10dee06b40003b3f2debaa70384b217f49d8cd83402a5cebbe48b87d50dfaaaa809bfacefd703c5f51a9bf7adfd970eba33d4c6c9deaf0afa368c9cc90d9f0180fef7d30afa13da9dd3c1340d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 15 :=
  ⟨(2,10), r 2 10 ([b6,b3,b5]) ⟨[(41,0x78e0003a5df0696ebdbac37001aa4f2d5f5d23a02f5f498cdbc3a01e9a768efaa07bb000895000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 15 :=
  ⟨(2,6), r 2 6 ([b10,b4,b2,b0]) ⟨[(43,0x38e9a68ddc3a2fc9e6d385dfa3b8960d26c487ec9ffaff3a07b4c8de0107b70007d5000baa000ba9000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 15 :=
  ⟨(2,3), r 2 3 ([b0,b3,b11]) ⟨[(50,0x19ce234b310bfd0ae07ad02a78fd30e9108f7e7a382d4d7da01461391fbbc0002c4be0b9d00018809940afd000af9000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 15 :=
  ⟨(1,6), r 1 6 ([b10,b4,b0,b13]) ⟨[(14,0x7a80007b7000baa000ba9000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 15 :=
  ⟨(5,8), r 5 8 ([b15]) ⟨[(112,0x31e3f1b1be9ddecbc8bc0ef834bca78c85d82e04baef07d630f1d486bfc594ae01efd802a9f4d590e8b0adc9d803d18f05b8004afff4eaf0ec8bc201e8fe5ee1c585c00105bacfd2a307b76c9daea62e0bfaa7f70384b205d4cacd90fe0ce331f2ebb007b7172e079ed8ce0aca0ce234)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 15 :=
  ⟨(0,3), r 0 3 ([b3,b5]) ⟨[(57,0x13b50015a8e4c19eb71f5b9a3e0cb10012810030bd38430ce2ceca02eccb38aaae25a38f831d33dac9f7381d1f2a381fb78f88a53e0001e48c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 15 :=
  ⟨(3,8), r 3 8 ([b16,b8]) ⟨[(64,0x2b4fae59b990ef2088effe20ed92adc0008d0dbb3387dd407d069f7bcd634bd1601e8ee1eb50007b38601e6910db8d9a00eb444000c3807d7003387098a0d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 15 :=
  ⟨(3,4), r 3 4 ([b8,b9]) ⟨[(65,0x2a9b9dccc830efa05d8a107af0d0ebea548003de703c9eb0295fefb38b49415c5c58abd01edf221fb0001c79bbdf2d20394f002a78fd30ebc0b8e000b8a000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 15 :=
  ⟨(0,9), r 0 9 ([b7,b6]) ⟨[(85,0x1f0bfdea49fb0c30dd489b41a9ae40ceb05aab8e801e8fe27f1b8a49fafaaf0f10ceb189bc9f5deeea88f3e12d2e0f4f40dd3b1be0383c30ceb0180f5eb97aed18a5fe10895007ddf01d963b01f45000ce238afa0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 15 :=
  ⟨(1,8), r 1 8 ([b20,b11,b8,b18]) ⟨[(40,0x7b90007c80021bc004cc7f58df20107db0012098a1c990001839f2c37e1c2b70298e81a0ac40d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 15 :=
  ⟨(0,8), r 0 8 ([b20,b16,b18]) ⟨[(78,0x1df3af3e530020ad0dd3faf01fd4f8e0f2c307019f03a1e306998eb9a0ed3e01b5b0a180b8980ee31cc5001aa0b52e22f707e00edb0057f68f098a33872e249eac8f96a92e0acf00338701d90d1f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 15 :=
  ⟨(0,4), r 0 4 ([b20,b19,b22]) ⟨[(65,0x1cc10003b70ab50ace001838aaea369efec20ab51f4fc0800fa7b0f7d1b103cbb510bf9d9f1f260dd3ad8820830007c9f7a5ddb53630a90ec5d909000d1ba6e29f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 15 :=
  ⟨(3,12), r 3 12 ([b7,b2,b11,b9,b17,b19,b20,b18]) ⟨[(66,0x1983001c99000cd7ab0ec5d7489dbfbb01d7439103d19d029200158f001fd50021fb0055f6ae9f3813ed8ab2e70107db0005f40015d10009eaed4f83fe120abc0d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 15 :=
  ⟨(1,10), r 1 10 ([b6,b4,b3,b12,b5]) ⟨[(17,0x78e0007ac0007bb0007e8000895000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 15 :=
  ⟨(0,5), r 0 5 ([b20,b23,b11,b22]) ⟨[(113,0x44999af9d6de34080031eb90a170d8f10cab0001f9a98492fac086a499d88d3e27ad002492e49da13402d9fb1f03c2b0f898b90704a9abc237f928bb0056b798bc3e0bddab9b07e009000181be951ba6e29f0286a51f02eecea2da0ec5d90dd799a2d1aed91ba6c69330a901d90003d19f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 15 :=
  ⟨(0,12), r 0 12 ([b20,b22,b24,b23]) ⟨[(84,0x16f10002a6c3b6c1d138f8d2149780b0a0ce38f8d20188f73bab43910ea507bd001ae80051addaaa07e01ab70003fbdd82cd099815f3b8cdb19d9e3c0590e6863e078d0003d1b4a18859af13d9e4bda90ea50d1f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 15 :=
  ⟨(4,5), r 4 5 ([b16,b20,b11,b9,b19]) ⟨[(89,0x2920021dc83ac029cde04fb93caddc3dfb30102dbe00dfc15e9fcaf9dbd01018be6a603b0fc08f6cc8a0eba09ad0006cce19b8c0112e39a8c0cc4290dfc0b9d00078d0003a09f0298ee6087f5980cc433a20aca0b99000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 15 :=
  ⟨(2,9), r 2 9 ([b12,b24,b14,b6,b8,b10,b13]) ⟨[(64,0x5c7002cf299f7869dfd0cba06860001a8b6c0a6df3a2adc0067fe8903b2f81ad7000ebd98dc3a02820006b4000ae70008f0e5d53a07bd0030a9098828000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 15 :=
  ⟨(9,12), r 9 12 ([b24,b29,b28,b12,b9,b27]) ⟨[(60,0x7900003d5cb848e90f22c4986c7f703c9a71af7000ad78a029cd015b30002890002f8980eac05e4001090004cc5a8dd02c6aa56c6832c07bd000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 15 :=
  ⟨(2,5), r 2 5 ([b26,b13,b29,b12,b28]) ⟨[(40,0xec9001791000c03b2f80ccf000cce000ccb0004de9990cdff070e8d000acb0026e5fd9ed001093a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 15 :=
  ⟨(8,12), r 8 12 ([b11,b12,b8,b29,b30,b27]) ⟨[(85,0x7900002c099aeeb0e81d901930003d5c7a1e19fe02e6cbfa0d9e8038d9f4bcb90cedadfcdc5029cd004cfaeb0880b01ba8fabfdf8e4b3c20102880002f8980eac440052ae9c69aaf01ad70022ff0dee07db000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 15 :=
  ⟨(1,4), r 1 4 ([b23,b25,b21,b9,b7,b28,b19]) ⟨[(87,0xeb90007c5000ef6d4c0dd9b02c38815d10015d4000ef6d4c385a402ff9020bb07de07880002c5810295be0390fedcabd2c33c10800001e9a3079a32f9f9bf90e80ca501b6da01d166891718e70011c0f4c33c04000901)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 15 :=
  ⟨(2,12), r 2 12 ([b30,b32,b11,b9,b27]) ⟨[(17,0x7900007cc0007db000888000897000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 15 :=
  ⟨(8,9), r 8 9 ([b30,b31,b26,b29,b19,b28,b20]) ⟨[(110,0x78d0007e7aefe8938b5f202a20014efc693e1d901efd002920003d7ae819e029cd60dba0021929285f302c9dc0eaf0007ab0007b4dbc70eb207ab0018d30029b794bbb198e81aedf3ad428baefc9dd916b591cc31a1004ba6f3f9a3e4bd880118f10008f693e70cba0bd9000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 15 :=
  ⟨(1,12), r 1 12 ([b30,b32,b9,b24]) ⟨[(14,0x7bd0007cc000888000897000d26)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 15 :=
  ⟨(5,9), r 5 9 ([b1,b30,b35,b10,b7,b29,b20]) ⟨[(22,0x78d0007ab0007c90007e7000885000bd90055000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 15 :=
  ⟨(1,2), r 1 2 ([b31,b13,b29,b12,b34]) ⟨[(17,0xaf0000aee000aed000aea000ae9000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 15 :=
  ⟨(1,9), r 1 9 ([b25,b30,b35,b10,b7,b29,b20]) ⟨[(22,0x78d0007ab0007c90007e7000885000bd90019000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 15 :=
  ⟨(0,1), r 0 1 ([b36,b25,b39,b21,b28,b7,b27,b33]) ⟨[(49,0x1f4001abb006cadd9d1bb0ee303dcc18ca50ee32e9f0008f0e5de3c02a2001b02d98f01f80001f90001fa0001fc00001f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 15 :=
  ⟨(1,5), r 1 5 ([b15,b16,b37,b1,b11,b28,b31,b26]) ⟨[(25,0x7890007a70007c5000b9d000b9b000b9a000b990015000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 15 (initialMask 15) :=
  compose c 226 ⟨[(2,1)],[(55,9578964704625233)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩]) (by decide +kernel)

end Order15

namespace Order16

def c : ProgramCuts.Config 16 Trace :=
  ⟨ChordWindows.pruner 16, readVarNode, Rotations.oracle 16, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 16 (RebaseStream.seed 16 i j)

theorem r (i j : Nat) (b : PairBank 16) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 257 (RebaseStream.seed 16 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 257 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 16 :=
  ⟨(6,7), r 6 7 ([]) ⟨[(54,0x58b9eb9503e9e0778c9cb6e2fcd00fae768a0da805e7b3e3fbc40da8190eec02f5f1f589db03fae2018988920da807d0fd9a0da80d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 16 :=
  ⟨(4,7), r 4 7 ([b0]) ⟨[(45,0x10e7000bfaa88403ebec50a6cef603ebec05d4d3dcf7fa0ff00181341381edd3b48beb0ff00e0b9e193408f23a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 16 :=
  ⟨(6,11), r 6 11 ([b1]) ⟨[(68,0x4190ea9436638dbee7b5d6d7eca0c53607bdaf1f4cc2ecd89710aa07f088b50101ecb9a8aadeb00110c70003aa953602a7f8cb8dc789eb018782d0079f8bb603b5940d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 16 :=
  ⟨(4,11), r 4 11 ([b2,b1]) ⟨[(26,0x1cc70045e23a06c70008eb0005a9b7bed33a02d9e902f1820d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 16 :=
  ⟨(10,11), r 10 11 ([b3]) ⟨[(72,0x2ce4b19857b6ba03f7e8e08ae50489d401a5cf930b9805939cefc1a102d38e03b6edaaade00fe80891a7d821bda2be30b50b980890f4b708d0e5f1ea08cb003de30b9808cb000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 16 :=
  ⟨(7,11), r 7 11 ([b2,b1]) ⟨[(59,0xef9e910aa63cca5ce0b3ca8f7cf1f07f088b501048dbfe1c73414e7cab6f9a10187ece201bc9934470003eabbf0893c07ef88dc0fe808eb000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 16 :=
  ⟨(1,4), r 1 4 ([b3]) ⟨[(68,0x1df3c00f18c8cacda2108d65f6407f9bf0d94018cb00078eadfc3a06aad887c4ad9cb805ce5bd24023e8ad93a00dcd05dedbe6e1f30d8d05dedca7a9b10d8d20ba400901)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 16 :=
  ⟨(4,9), r 4 9 ([b6]) ⟨[(63,0x1afe0d9860b3e9994aece3a209591ab01e527e7bde41f0daee3de0110f3bc010db8d9a00fec0f90d4380c3a1c940003b6f575e0ce123a0188e7ec0a960d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 16 :=
  ⟨(5,13), r 5 13 ([b0]) ⟨[(82,0x50a9baf2381091e78780a202d38a0585b80a9e0ad8c89fcf3836f8c1ee3802b6b19ffa9b0fa233eea8f90fe41da5d1e10a9e2bb998e1b7e780380057878c4cc4cdd803daa60ae7000bbdd43835e50fa20d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 16 :=
  ⟨(5,9), r 5 9 ([]) ⟨[(105,0x6ab9a9d238468c9b9890a58aa30106e7efcd8adf03caa005aba4fd97f385fa0102ae8d3833eea8f10fec0498df88f281c61305e1b28af0f09ed4ff010188e7ec0a9602cbb4f9f5e7ee010297e0d1a685eb0de20297f9d2e4ddf6cef6c5014ec8e2840a9445ef2e0d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 16 :=
  ⟨(3,4), r 3 4 ([b1,b3,b6]) ⟨[(33,0x8940004940002c70039bf81b102d29a0a9e980aa033920ef40ccb000cc7000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 16 :=
  ⟨(5,10), r 5 10 ([b7,b9,b8]) ⟨[(80,0x1cdd00018789b4c2f2910fea1cd90001f4d8aa382ad9000fb6e3dec8c50104f4ead5dfe9ff238387d802dadeb586048c9e489df39302d1885ddfe40de205c3ede2de899392bc011ac90030a90a940d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 16 :=
  ⟨(3,11), r 3 11 ([b4,b3,b10]) ⟨[(69,0x20fbabaeda07d820fbabaeda133bb7aaf197dd3c0acc801f07b48de50112e1faa308dda6cbcc34001aa4f2d5f5d23c02f5f498cdbc3c01e9a70182e69608cb0009ab000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 16 :=
  ⟨(6,13), r 6 13 ([b4,b10]) ⟨[(124,0x2f382bbc4eb02d2c843adebfabe3610b400018afccfc7800fa207ab0003b3f2debaa703c8e017f49d8cd83606a9a9e7b010b446e6ff0b18ebc7c98fc8df0133d4c6c9deb80c961e8cfb84f60187ecec1a9bf7adfd970ff202a69cc5fde0ddf60c9613c0b3f2eecaaad0049bd40180fef7d30c9613da9dd3c1360d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 16 :=
  ⟨(4,5), r 4 5 ([b9,b8]) ⟨[(93,0x55dbd8f4b39702d3dc02a3bec9bf03caea04a8a183f1c6e110b604d395e1e79d05e7ddbfea0697f422cdb08404d90004dd00000eb007cd8ae5b3fcd20eb00394e40126dd0008eecbc3c1f59f03dbaa02a78fd30ff40cdd000cd9000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 16 :=
  ⟨(2,9), r 2 9 ([b13,b9,b7]) ⟨[(61,0x8c90008d9002bcda4c9cc8ebae8048ef854fae2fcc5eb0bea08f0e5d53e08ed00120a9626c6c9a5d5f7840101839f2e37e1c88f02cf8245e80bdc0d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 16 :=
  ⟨(2,7), r 2 7 ([b4,b5,b1,b12]) ⟨[(86,0x3cf8e6ceeb82073df8b1beb1b2b0c50dc9058a91d29d930bc908f1cc980102ced9bd98e7ca8d0183a9e422cdcbda8ada0fae02bb0063a903f9a408c7000cfb0003b99e9980dfe0bc810104fb0005ab0033800be00d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 16 :=
  ⟨(6,9), r 6 9 ([b13,b16]) ⟨[(121,0x19bbcdfcd10b47a8aafd2c5ce0b20bdb5879fd21505e2a9dbd3301ff0f8ecde1f23aebcec0106a7000ced0002bfb10a96209494940a940180df95992e04baf4301ed8f894e2f28510ae6c9daea6300bfaa7f703c8e003c0848f81c4d1efd5ba049ba03ec4b3dec19ea4f7c001173013b3a6adc70be20ce236)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 16 :=
  ⟨(3,7), r 3 7 ([b4,b5,b0,b1,b16]) ⟨[(46,0x8a70008c70008e7000cfb0002f0929e8fec0701dab8b794bbe78da32cdae766c2f28af40105ab0001880be00d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 16 :=
  ⟨(1,11), r 1 11 ([b2,b12,b17,b6,b4]) ⟨[(112,0x1d795bcab8f400faa97950b5fc0f4b601b1ae01b5d7a5e0cdf7048cf211ab0006dcfcca2c12940006e9000f9ce3b882dd0f04f8dcc506d810bb0006dae39b2c02cfafdacc01f3ae10eb0011b9c89a2c20eb004ec8e29f1d02b08496f5a1b6ee40209ced99cacd109b01e9a3088a0901)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 16 :=
  ⟨(5,6), r 5 6 ([b17,b13,b8]) ⟨[(114,0x6fba8bdc2aaf58902d39860fbe5a5ba0ff23b95dcaf7682da069c88c8df03fba6778c9cc093f6c40ff204ed002c0dec0add001b9da7eaa09bd9c203c9e412e39a8c0dec290fb00ced0051fcacf70ff218bbe1eda78a9ca3049ba003a09f02cf886087f5980dec0188d5ad0be20ce9000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 16 :=
  ⟨(2,11), r 2 11 ([b12,b4,b5,b15,b3]) ⟨[(60,0x3d0f2c6a6bf8257bbde1aa9000faa9795048ef81491a3d79b0aa40cbb0010cb000eda908a2c0ea90008bb000cbb0010fb0011ab0043912c3b00093e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 16 :=
  ⟨(1,9), r 1 9 ([b13,b17,b7]) ⟨[(58,0x8c90008e90004b2baadee844002e28c9de68d901301bc890108ed00120a9603f0dda0871b02b4f1f6aad20102bdcab3a08f02cf821a0bdc0d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 16 :=
  ⟨(1,5), r 1 5 ([b8,b14,b11]) ⟨[(128,0xfde8ca34001d790b3cde94001d789c7e8fe4001c291860b0ad8ca82ca039f38da000483acaf83ee0fcf7ac4c3bf133a01df261938da000cf4b686ad99d9a83816e8dfea0ef99702d2ea89ae01e4d15d002eafcfecca05cc0684e49981a3c19176a1fa02a096dfdbb7c30d8f30c50038dd007497ecf98de3a3ac3857058a0901)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 16 :=
  ⟨(7,10), r 7 10 ([b5,b2,b18,b15,b19]) ⟨[(61,0x18e4ad0b0d97e8ea10ac0e9b00421d029b0001f4f10103d5cc99d5f3b5343aa90033fbb5b50187ece418b70006eb0013eea1abad0fea06fb007b000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 16 :=
  ⟨(4,13), r 4 13 ([b11,b0,b13,b7,b6]) ⟨[(100,0x12940001ed87cad6d5c40aa01cc90008f6b9a93a02a6c3d6eead0749c5a2fe0b63ce88ff3a46f8ae019eb965d0d80f8d41b28dea1308c48503da8401d6da938b839ebc3a0383ba06d2018ff1cb0108ed0006e70018da003881c6fb63d4ae43910bd40d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 16 :=
  ⟨(3,13), r 3 13 ([b10,b4,b20,b12,b9,b13,b8]) ⟨[(69,0x49c1d8ee0ecb14ee8fb6cb881313ed8ab0910108dd0008ed0020d90001968a81cedbe1d903fdb21ebb0023863c06d6000fab0034000bc39b3c3881c6fb63d4ae120bd40d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 16 :=
  ⟨(3,10), r 3 10 ([b12,b25,b26,b10,b9,b24,b18]) ⟨[(58,0x6b7002cf299f7869dfd0de206fa0001a8b6c0a6df3c30d90004d09d81d903fdb21ebb000ebd98dc3c02b40006bd0008cd0030a90a943b000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 16 :=
  ⟨(2,5), r 2 5 ([b23,b4,b21,b20,b14]) ⟨[(128,0xfeefe3b9f4383c97dda1b2154cca9984e90120bb048ef80eab0007ab002095000183b0380294e7f9bc920bea0fdd83b907019a8cc19abc8f99fb01b89601e6cef2a7ae8e9e01b1ee04a88bcf0ecf0283c5e687f8f5b40bc905b3bb0104dea58595e70701b5a0c2be90a4ccaae8d2c00dc901d5d58efc961526e598d89a01093e),(20,0x10c50008d6000ef6d4c0dd9b64d0a463f699f5f6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 16 :=
  ⟨(1,13), r 1 13 ([b24,b22,b25,b26]) ⟨[(107,0x8bd0008cd0062f3c4c401d341f38980011e9900299fc8a286f50aa415f3b8cdb19d9e3e0590e686400bffb7cd85acad4006fa004f8a96a60b0bcef1b7e6401be7d3f3ea69e74fb696ff02cac00ac6d8ad97b8b6da079a23c6eef201d50698f9f6a5e70f04dec481010d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 16 :=
  ⟨(9,13), r 9 13 ([b13,b26,b7,b29]) ⟨[(76,0x89d003aa68fdbaba38891bd16c6b38449000d9ac8cce9e4a60187ecde1ea2b7edfdc8f1b9cc8302d38a03ac9c91d1f0c0993002aaa3afc0c403869010bd0002f8980fe408bd0008ed000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 16 :=
  ⟨(3,6), r 3 6 ([b18,b13,b20,b27,b12]) ⟨[(65,0x10d6001ab70020b203fdb20ebb000eba000eb70005c5d4a4fd0df04b84b1e610b410d60018ed0001abbfa2d702cf88049c96a2a9f6fb0be237000ee1878836093c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 16 :=
  ⟨(2,3), r 2 3 ([b31,b18,b27,b12,b26]) ⟨[(17,0xcbd000cbb000cba000cb7000cb6000d3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 16 :=
  ⟨(10,13), r 10 13 ([b25,b26,b32,b27,b8,b0,b29]) ⟨[(63,0x89d0005cdcfa7ebe3cae116c6b3840ae70007adabf4b092a12e0aa3e80187ecde1edd00058caeb9b802d38a18ba0010a30002f8980fe408bd0008cd000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 16 :=
  ⟨(1,10), r 1 10 ([b29,b19,b22,b11,b15,b33,b30,b6,b5,b23]) ⟨[(128,0xda9bfcae0de202c498c0ce8be7c0f1c7eacb87a10d0780e88e9a823604dd838d079a1aabc3cb8ced130b9d0019ad001b0011b9e8932e04a90001d4a784c0bb02fbbe0cda0023ee98c9bad8be401b002ee2bebadd2e0299000685ae9694e5d391038fb91d005dfca4d3f989f1088c029b000e9d004ec9f6a01d06ba8307ca0901),(57,0x3c950025e48aa74013cb9bb5f6e9944006fb0001e1e40b5c9d005c940023fed3c440078bf78af7048dc443fa898ec68387d5bbc50d0383a4a4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 16 :=
  ⟨(2,13), r 2 13 ([b33,b30,b8,b25]) ⟨[(14,0x8cd0008dd00099d0009ad000d28)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 16 :=
  ⟨(9,10), r 9 10 ([b33,b31,b32,b35,b29,b27,b20,b34]) ⟨[(116,0x89a003aad0002d60014efc693e1d90187ece41ead000fad0021929285f303869610a30008ba0007b4dbc70fea08ba00769d0001acd5a4c80187eadc06dda1f8d3b2049da00182c3dea30bdc6aad0015a39cb993238387d836ad0038a30002b1d7d2d0048c9e1cb60008f693e70de20dad000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 16 :=
  ⟨(1,6), r 1 6 ([b17,b35,b23,b34,b29,b2,b13,b31]) ⟨[(39,0xe9a0008b6000ced000ceb001e9d001e9a001695003cad001b8d9f9fc0a2883e1b400ce9000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 16 :=
  ⟨(6,10), r 6 10 ([b2,b33,b36,b24,b11,b27,b34]) ⟨[(22,0x89a0008ba0008da0008fa00099a000dad006b000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 16 :=
  ⟨(1,2), r 1 2 ([b23,b15,b35,b34,b21,b28,b6]) ⟨[(128,0x18a90066890b18ad0018a90003e7b3a7fb9be8f3a50ffc11c0e1fc3e1c9a0018ab0036abbdf28fbd9e019eb938a50032f8df9bb33e0e940066891302940004a50024cc9ee99f939dc7048bc42b96bff8b58dff0ffc04ab001a0001e9b705d201f5b6cc8cdeb49ce83e04a90004ad00769f0ffc04a90002950006ba8303ca0901),(3,955648)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 16 :=
  ⟨(2,10), r 2 10 ([b21,b33,b36,b24,b11,b27,b34]) ⟨[(22,0x89a0008ba0008da0008fa00099a000dad002b000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 16 :=
  ⟨(2,6), r 2 6 ([b16,b17,b38,b2,b13,b20,b31,b37]) ⟨[(25,0x8960008b60008d6000ced000ceb000cea000ce90027000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 16 (initialMask 16) :=
  compose c 257 ⟨[(2,1)],[(55,9578964704625233)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩]) (by decide +kernel)

end Order16

namespace Order17

def c : ProgramCuts.Config 17 Trace :=
  ⟨ChordWindows.pruner 17, readVarNode, Rotations.oracle 17, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 17 (RebaseStream.seed 17 i j)

theorem r (i j : Nat) (b : PairBank 17) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 290 (RebaseStream.seed 17 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 290 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 17 :=
  ⟨(7,8), r 7 8 ([]) ⟨[(57,0x58b9eb9504b9de05a6a4ce8dfbbef8ec10ea768a0ed405e7b3e3fbc40ed445ef10a402f5f1f589db04ccf0018988920ed407d0fd9a0ed40d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 17 :=
  ⟨(0,12), r 0 12 ([]) ⟨[(46,0x1b6c512ef05a3b1c52e0cffa412ef02d9f02e05ecca9d12ef05a3b1c52e06d3c6cc94b15bcbf4079edb982e0d23)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 17 :=
  ⟨(5,8), r 5 8 ([b0]) ⟨[(65,0xebc979a360bfaa88409e21387000bfaa88404bbfa50a6cef604bbfa02a294e5eaf29ae511b002d9f03657f2f693fe91ee98c511b0018ebf0cba02d9f03608f23c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 17 :=
  ⟨(0,10), r 0 10 ([]) ⟨[(61,0x6ad8c1f6460ee0e6f41091248e9ca9cf04e1bf29059901fc882322d7c3c0ea3230b702ccac05d687b1929b019d81b10e9a8cbc2313b3d1b8ad320d12ef)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 17 :=
  ⟨(0,8), r 0 8 ([b1,b2]) ⟨[(41,0x2b3b999a28511b05d0001edbedd328a918909e10006ef000194b1ec992330a90cba07d0fd9a230d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 17 :=
  ⟨(0,5), r 0 5 ([b3]) ⟨[(46,0xff100458e8ece95b20db305c0ee02cf9e01e2da8bdece12ef0195e4deac0db302d3d93c01a990b212ef193c0946)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 17 :=
  ⟨(11,12), r 11 12 ([]) ⟨[(95,0x3d1d7eca4e56db49a03f7e8e08ae504dde201a5cf930cb435c6f59bc3cac403909013c3b4d69fa38a11a80891a7d82be4b9d430b50cb40890f4b70bfcbbe1e608fcf485f3efbd85c404b7be3de30cb413c399a0a092ae109c3de70cb40d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 17 :=
  ⟨(0,11), r 0 11 ([b1]) ⟨[(70,0x2a6c9e3dee308c9b6cb04e18fd78ff409ec34e4d99ffddb1985d7b602f2c7059dd301edaeb810d762caedf52313b4a7cdf012ef33daf7d610d705a197c3aae60ecc0c000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 17 :=
  ⟨(0,7), r 0 7 ([b3,b1,b7]) ⟨[(64,0xff20008ac8994f3feecbc059dd303bda7a5d298bdb5460efcd3ba3823996e990dd2000ee0f6fe01f49715b593e9f9d2029abb0a0067a6b5ab5bc7b608f20ebf)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 17 :=
  ⟨(0,4), r 0 4 ([b5,b6,b4]) ⟨[(54,0x80007d0facc0cc206890009f38fc5230181be950d880a98b612ef05ead5b61987929801838d03810189889223018988922305000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 17 :=
  ⟨(0,3), r 0 3 ([b4]) ⟨[(77,0x338a86beaeda2306adc5ad02c8d0018283e912ef7f96d282dfc4ec41afd803ccc5fbebc40fa278ea40099dc0e0c71c87cd0dce000e91eaa8bf01f1ff0a83e602abb508afbd8b4060e123090ca7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 17 :=
  ⟨(6,14), r 6 14 ([b0]) ⟨[(83,0x50a9baf23a5bf5b3f6f1a2c903908c0585b80bb20ad8c89fcf3a36f8c1ee3a02b6b19ffa9b10de33eea8f911a41da5d1e10bb22bb998e1b7e7803a4f6cfed84cc4cdd804a8a00ca4000bbdd43a35e510de0d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 17 :=
  ⟨(5,12), r 5 12 ([b6,b5,b2,b1]) ⟨[(42,0x990001b910020ab0045e23c07c0001fd30057efcac4d1b9cf11fc14dac9a098e20f90133c0acb000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 17 :=
  ⟨(7,12), r 7 12 ([b12,b8,b1]) ⟨[(80,0x990003dc98fc8faddfaabe38a3836e4a993075afbd1dcaffbe9e3c40d01e2cc9a84f6cefa08d205a6a386f7afd1abd911ee070002e1e90109e50002a7f8cb8dc789eb01a69ea0079f8bb603fed60d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 17 :=
  ⟨(4,5), r 4 5 ([b2,b12]) ⟨[(62,0x19ce2038f9421a9b7ebbd10ac0696eaf7ce11fc1aa4bfe78bb804f4ec37e1c8ba0bb402fe0039bf81b1038f940a9e980bb4339210ac0ea7000ea3000d3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 17 :=
  ⟨(7,14), r 7 14 ([b6,b14]) ⟨[(128,0x8fc602ffd08bdadea43812d100018afccfc78010de08aa0003b3f2debaa70494c64088b9fd8ffe380bd5d20390e001a3a490b2f0ac11b21df48eb5dbbea611f833d4c6c9deb80dba1e8cfb84f601a795bc358df5e5edf8ecad11b202a69cc5fde0ddf60dba13c0b3f2eecaaad004f1fa0180fef7d30dba34e6e5baf0d7380d2a),(7,830692774963971)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 17 :=
  ⟨(4,12), r 4 12 ([b6,b12,b14,b9]) ⟨[(78,0x59cb8cc6d8071580bee2d6e404b7a10bbdf63e2d98000b94a9bc1085040007b48de50112e1faa30c8ca4d5f449000195dc918bab80ab3e10d1c2e0919b853e01e9a701a197e209e5000acb000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 17 :=
  ⟨(6,10), r 6 10 ([b11,b10,b3]) ⟨[(106,0x98e001fd1006ab9a9d23a07b9e08ca13a06e7efcd8adf049692529f927787efc8859a02ae8d3a33eea8f111ac0188b0003bb79ff690a53a33eea2b595a0ddfeb904efea0188e7ec0baa05f2b596c10cfc0297e0d1a685eb0f9204d1930cfc4ec8e2840ba845ef300d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 17 :=
  ⟨(5,6), r 5 6 ([b17,b11]) ⟨[(105,0x6fba8bdc2aaf5890390e217d783d69abb0496e004a8a183f1c6e111fa30aceba88081cb0896fe8fe60697f42d9af1ee05b20005b600000fe416cad799bb029dc0d1bd9c15c5c58abd0bcac0a5b42be70008eecbc3c1f59f04a9ac02a78fd311b40eba000eb6000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 17 :=
  ⟨(8,12), r 8 12 ([b13,b16,b4,b10,b1]) ⟨[(92,0x9900001d5f48987efe40390d60f8cf4dcc4075482fb1932c8afc296013990950705d9a8dcfad8a6f90101b6c1365deff011ee1fd1002ad8ae83b5ff3676c1f6f2f9adf001a795b236a00001bc9936500007ef88dc11a80a87000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 17 :=
  ⟨(4,8), r 4 8 ([b6,b19,b7,b0,b2,b9,b8]) ⟨[(67,0x5a28fd588b1070dca000dcd0002d7d083d0f61d040013eea198cc0109e1000a83000eda00098f0002f1bee8eba426c18eac03b5005abdb0903e06890001880d800d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 17 :=
  ⟨(6,11), r 6 11 ([b15,b17,b11,b7]) ⟨[(112,0x98f0020c20040a10001d0c9f5c6d60f9220be0001f4d8aa3a0fa5ef6dca8a01a5aec5f2dda604f3d205c70002bfa60491ea04f4ead5dfe9ff2ddaef9e0fb6e3dddcaa04e0c020d3005ddfe40f9204a9d3bafa944005b9b6b0fe87a4fe04efe85de3a38602fd8882efc630a90ba80d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 17 :=
  ⟨(6,7), r 6 7 ([b15,b11]) ⟨[(128,0xe5a5ba11b23b95dcaf0191f5aa069c88c8df04cdb805a6a4cea9b686dde811b205c7002c0f9c0c99001b9da7eaa09bd9c20495d212e39a8c0f9c6e8910ec0ecb0006d4c596f09311b218bbe1eda78a9ca304f1c221e6c8a5038bea6087f5980f9c02eecea2e10d822d8bcee8fc9104f28813f4b3cbddc7fa0dc801880f9c0d38),(13,0x6fba8bdc2aaf58903909a60fb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 17 :=
  ⟨(5,14), r 5 14 ([b21,b0,b15,b18,b14,b6]) ⟨[(87,0x1f6f7ffc2eda7d603dd9a0acb0006adf8cc11ea01ed87cad6d5c40bb402d2a39be59611ea0db0abe33c08aa001bd50025950029cfe8cbcf0bb45b0030aa3c0a890007e2001bfd0002bf80ed92f37c88be43910cf40d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 17 :=
  ⟨(3,8), r 3 8 ([b6,b19,b2,b20,b4]) ⟨[(42,0x98c0009d00009e1000eda0002eac3ccb70701b0de8aabd7b4c3ae93f00105d60006890033800d800d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 17 :=
  ⟨(2,5), r 2 5 ([b14,b5,b0,b6,b18,b13,b23]) ⟨[(96,0x1bef0010ea005b00193c08aa0005ed83a33c07e200018fb5e1c4be8403fee00ee0f7990d8c0db8cdec071280c1b811cd128d0006cceedb0fbd26e5fd9ee5010fdcc4e60724d90014d7e2d6f2bba2803c04faed3c0394d10ef90592ecc5010942)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 17 :=
  ⟨(5,10), r 5 10 ([b22,b25,b5,b10,b23,b3]) ⟨[(128,0x8e002af4a7909603ab01efa80736f5cbf801df50a8c8c13c3fc8a4bec60d0388bbf390e3adaf08d63fff003986d6a5e0dbc08aa8c2152ad0a283f1a83c7ca6d4e6deef8d7bb705000daee3de011fd1000294a28ae00703b492c484ccd60111ebf83c6abae5bf03c9ca5b9a11ac1fd3001ff5001bf900123c0188e7ec0baa0d32),(1,9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 17 :=
  ⟨(4,11), r 4 11 ([b16,b23,b14,b6,b17,b20,b8]) ⟨[(63,0x7af001b930019b7004c000188dac00f9237880004d09d81d904cfd422bf0026e5fd9ed73e02ea0008aa000e8f0032cab381a43e09e70030a90ba850000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 17 :=
  ⟨(3,10), r 3 10 ([b15,b17,b26,b3]) ⟨[(65,0x98e0009e30009f4002bcda4c9cc8ebae804e3ae54fae2fcc5eb0d8a32cab3a98c400a8900120baa0498ba8af20491e201839f3037e1c88f038be445e80cfc0d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 17 :=
  ⟨(8,11), r 8 11 ([b19,b6,b0,b20,b7]) ⟨[(84,0x98f000dc3dcaddbc5b003ab019acb8e072f85b801df76bf9891d287c40d5183ec9ec4d1ac3678f6d5ea04de870383ba1907b4c8df011bd8001c8b0020e2000f8d0036c9ecd5d90d8045e83607f7000194000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 17 :=
  ⟨(3,12), r 3 12 ([b6,b19,b12,b16,b28]) ⟨[(44,0x3be8f3c3930759c480afd60101d78bebdfc90bb8208b00500001f4d5cd4009d40009e5000a98000acb000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 17 :=
  ⟨(7,10), r 7 10 ([b22,b15,b24,b8]) ⟨[(128,0x8931b6d8df0762f2d1ba01df0db9babe0d03b8dec4c9fbd1c2ec04e09f369bb4c8af93c7e13212faa91723ba93e1f2aafe08cc070001f1bf01079e000ecb0002bfb10baa209494940ba80180df95993004baf4320eb30003c0848f81c4d1efd5ba04f1c201b2a7d1ecf1eda699b7d49c11f2018ec83213b3a6adc70d820ce238),(20,0xdcd00018a96e398b7c403ab02e0c7e2c79bca06)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 17 :=
  ⟨(2,12), r 2 12 ([b1,b16,b25,b6,b13]) ⟨[(128,0x4d4c8bb0703cdf4c8aaf04225d7001b98a19882eeecc72e75adcdfde4efddfaca2e04f894930d25e489f901e101e2c988e8b7d4b50896270004f8cc9b0f23bfdfde02af8f0ec5ebd5aced43dbca02a6ea91108124e000308989d52e25c2969401e904f8dcaa17019984f79103aac404a2f697f3f51901f1aa0eb50990000901),(39,0x29680f39ee8dee742019ee6aad0d50bba1ff5000dd2b5c7e2ae03f12593002bffb49493afce2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 17 :=
  ⟨(2,11), r 2 11 ([b32,b18,b29]) ⟨[(128,0x20bcecc9cac94215d8a5aaf8e3b6afbdc404a9c60d9ee991ee0d24d9dac801e125a3001680f6ac0ba83ec2dccfcad3300d9f949cd40f0ea1007db30ba82990c48ef43001d78981f0daa698ab171695f7d0bad28fa787172e0003ddcacb85fad8300586eab30ef94ccba0acadc71901c7a4cd90860181a212e7c8b5bc0eb50901),(69,0x8d198b0dba5b203ab48aefbcdc9c2c8c83805bbaaece8ecff87029dc41680f5f80ba801affac3e98d9bfab93004ccfbbc9a9e84cb422e0002e89084f5ccb5ab3001ded007)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 17 :=
  ⟨(4,14), r 4 14 ([b27,b22,b16,b17,b15,b11]) ⟨[(89,0x1aa0d2e511ea0db7e7aa0733fa9b9c04b69502c2cb10c902a7f5a8f9c504a38502a7f5a8ff9d048ff522f70109f8000a890025800001968a81cedbe1d904cfd422bf005ddd963e07d00014f8003881c6fb7c88be120cf40d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 17 :=
  ⟨(10,14), r 10 14 ([b15,b34,b26,b23]) ⟨[(120,0x22d20018addf8e96800390d202c09dea926cb3d219ca0002eadc98a003dd9a1df494cb82f0c9070ddfa9e9c9d7c4010de0efaecc11ea1281d1e0bdd4b9e70714e78dabe2f60101acb29091b0948e9181fdaa03908c03ac9c91d1f0c099320da2e3b9c8dcae03c9c212da0002f89811a409d6000a89000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 17 :=
  ⟨(4,7), r 4 7 ([b20,b15,b22,b27,b16,b9]) ⟨[(70,0xdca0012f5001df90020b204cfd410b70010b60010b30005c5d4a4fd0fa04b84b1e611f812f5001c91000df7a3d9f9cf038bea1884bae9c184d2ec0d824c000ee1878838093e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 17 :=
  ⟨(2,10), r 2 10 ([b33,b35,b31,b26,b3]) ⟨[(16,0x98e0009e3000a85000efe002d000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 17 :=
  ⟨(3,6), r 3 6 ([b22,b17,b11,b18,b15,b21,b31,b36,b6,b30]) ⟨[(93,0x12e30028bba0ead2e9d4076ad9d0dd011bfd001c80005581e7b1e9909401928ba020bb04e3ae10a60008aa0007ae000183b03a0294e7f9bc920d8a07e4001bfd0007e800079eebaf0fa212e3001c80001bfc006d000ee187883a0ce240)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 17 :=
  ⟨(3,4), r 3 4 ([b36,b20,b27,b16,b34]) ⟨[(17,0xe98000e96000e95000e92000e91000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 17 :=
  ⟨(11,14), r 11 14 ([b23,b34,b39,b27,b11,b30,b32,b36]) ⟨[(101,0x36e30067db88b103c5de05d9979bf3ed3022d2004f0013e3b7cf0390d2229d0002d80002e000158b83c4dc11ea01e9ff81c5f8070280a994c8b2a801a795ae14e79ff0f9960122e3001d83b4c5accf03908c1bdb0012bf0002f89811a409d60009e7000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 17 :=
  ⟨(2,7), r 2 7 ([b15,b37,b8,b31,b25]) ⟨[(128,0xb004d4dbac0710928d11cd02d0bd420d9ee991ee0d25e2c38101e137990033c7acaca6ab3806a8af9a8689048cfc01ed9bec0f098b0003e7a2cecef598c8f904dfe42c000ef7f2cd191104ebc03b9c83deef1d0185000d8bae89f107801d9c9fc89fa2f69ae20fc70384b8e6f3c8c5d74201b398cae8a5e4a11f769f06ba0901),(79,0xd99eb8cdfee03ab23c5e7c30bba33ca93eaa7e2d4e7380bb6b0d1c4cba1a2eb90018fc5b6019dc2e2cf4204e9000185001ac8bc8bafa501f4c216dff7b7dae4c883aeeafdb2383f9dc78ee5d101e1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b42 : CertifiedPair 17 :=
  ⟨(3,14), r 3 14 ([b40,b35,b11,b23]) ⟨[(14,0x9e70009f8000abc000acd000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b43 : CertifiedPair 17 :=
  ⟨(2,14), r 2 14 ([b40,b35,b23,b34]) ⟨[(14,0x9d60009e7000abc000acd000d2a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b44 : CertifiedPair 17 :=
  ⟨(2,6), r 2 6 ([b43,b41,b33,b17,b18]) ⟨[(128,0xab42018eac86e0e9c1c9e2a901e1fc01c291860d38f7e3d2affb0183f6300002e2a7bdc081e5db3ebedc3fc5005bcb4248b9118912e3001bfc002ef4c6c3c33a29003be3e481d1843a03ddcc8687e7860181a26e830eb53fc90001c8e1d3a7890299a93fc5000df60006988d1d22f70dad0df60037d5f51f07b4a39c0ce90901),(46,0x3fc50020faf8b0423fc5000df60015c5c3eb8907db0df6007ad9a394d88708a104d4db9c0708d1bcbf420b81c2f5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b45 : CertifiedPair 17 :=
  ⟨(10,11), r 10 11 ([b40,b36,b39,b42,b41,b27,b33]) ⟨[(93,0x9b10001a59db8bbb30701dbbdb0f4940122b00011b0000da2e5efd78be203c9c812bf0009d30013eea1abbb11aa09d3001ff7001df3d5ddf4070f9bccff013dbc003fd3007ab4ddc3d8d704e0c020990017f4cfaecf0f920f8f000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b46 : CertifiedPair 17 :=
  ⟨(2,3), r 2 3 ([b42,b40,b29,b38,b33,b39,b25]) ⟨[(128,0x811bcd000acd001c9f000fd1b0f7f6db80e49e1554a392b9ade001e7198196cbbad5f7b8c0e60fa211a0e0cd9cbce5f68a151bc50002d48a4004fb00048af88cb2fbf8ff87f98d0496a204ace78fe497ebbbdd1703bfc384b1b906c229e5003ca3000efaabc006c20583002b11bc1dedf84022ff92cd11bc02a6ea910eb50901),(51,0x3fc90002d8001ff50002b2b1fc8005c304e90002d8002d006591c4e201e3c801ded0070edbc0dc4001c7a8b4eab011bc6e8310)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b47 : CertifiedPair 17 :=
  ⟨(7,11), r 7 11 ([b13,b40,b45,b29,b21,b27,b33,b7]) ⟨[(26,0x98f0009b10009d30009f5000a97000ab9000f8f000183000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b48 : CertifiedPair 17 :=
  ⟨(3,11), r 3 11 ([b10,b7,b30,b40,b45,b29,b21,b27,b33,b38,b42]) ⟨[(128,0xf5aac305cb36babc808ef9bff411cf04f8bc910f059ac3edbe01b1f12091c7f2300c8ce696f807ce0581001a84eb43c8fe0696b8eb8210c712f9001cd5007da9f4cb8bd2300dd10012b50012d70012f900139b0013bd001cd5003f001130098f000f82d89eaccb1f0592e6c61f01c3fe8fa68de18111df01e9a708ca03000901),(76,0xbe6001de6000298879aafdc8981fef203f125810037e1000487f9cbfacac7ecebd9b5d63025a3003f0046ecc9a19c3004d49de2070dc90002babcb7c8b9a48a08da05d9efcca74009c1a5e7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b49 : CertifiedPair 17 :=
  ⟨(3,7), r 3 7 ([b10,b39,b46,b30,b36,b1,b8,b4,b31,b47,b15,b13,b22,b28,b24,b42]) ⟨[(128,0x98b001c8e001c8d007ddbc2999dd4384eb3a99ad5d6888e192bdeafc0afdbf60efb0dc9000dce001b930009900036e3000997aff8fec590baae3801b5b0a384a4b30386f43f0001e9a3088c1bb10029890001f5c001f48f0dc900069686d9950eb70ddef0d3d291edd1029ae626829a8b0704c5000695cd90840daf03000001),(92,0x3fdd003fd9003fd70015c7f188b8403fd90002d80001baa8c18d8406cf24fd00379d00379b0039e48be6acb8acadd7f9fd3801c28eaa070dc90003c2aed5888207119dd98afca2c2c5c538379d0007c78cb4e7b4380488d4c88e11cf)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 17 (initialMask 17) :=
  compose c 290 ⟨[(2,1)],[(66,0x220a2080484890251)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩,⟨_,b42.property⟩,⟨_,b43.property⟩,⟨_,b44.property⟩,⟨_,b45.property⟩,⟨_,b46.property⟩,⟨_,b47.property⟩,⟨_,b48.property⟩,⟨_,b49.property⟩]) (by decide +kernel)

end Order17

namespace Order18

def c : ProgramCuts.Config 18 Trace :=
  ⟨ChordWindows.pruner 18, readVarNode, Rotations.oracle 18, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 18 (RebaseStream.seed 18 i j)

theorem r (i j : Nat) (b : PairBank 18) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 325 (RebaseStream.seed 18 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 325 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 18 :=
  ⟨(12,13), r 12 13 ([]) ⟨[(97,0x3d1d7eca4e50187a6da16b5b3cb9db9bd05ba9801a5cf930dd835c6f59bc3cac403d48a13c3b4d69fa38a12f00891a7d838bb80ba30b50dd80890f4b710a98790ca08fcf485f3efbd85c4058fb43de30dd813c399a0a092ae11dc3de70dd80d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 18 :=
  ⟨(1,6), r 1 6 ([]) ⟨[(90,0x7c8c3cfb1ee12d9018c8cbcd796d711c920d891f0b2a2fb118148ba011aa0b53e06c9b6db980d3fc9a5bda4010e9295b39810e02ed1a011f416d38613c826e0b604e5f0019d0ef802d3d93e01f3f5d4d9aae3d801193e0ce248)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 18 :=
  ⟨(5,6), r 5 6 ([]) ⟨[(112,0x19ce203d38621a9b7ebbd11ec0696eaf7ce13c80291a9c3bcfbf7d005d3de37e1c8ba0cd001ae8dd68504e3c839bf81b103d3860a9e980cd0339211ec02f5eb88f1be05d3de059bb091f812d73aab91da03fdea08cff4e70de4339211ec0184d6abb3ee96d601abe0a2018811ec0d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 18 :=
  ⟨(6,9), r 6 9 ([b2,b1]) ⟨[(81,0xfb0000ff8004cc196cb068cd301efb114ff06a9badae29d0387bf47d00002a294e5eaf29ae512f802d9f038250acb1ee6d5b484839ea1108c57f2f693fe91ee98c512f806acb1900dde02d9f03808f23e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 18 :=
  ⟨(8,9), r 8 9 ([b3]) ⟨[(128,0xde01aa9305c3f5e4958be3b38f15a037a4cf0acb08f6a3f114b54b8ed6a3f211850b850040d0e1e0f4c48203fc8605a6a4ce8dfbbef8ec12ae768a10880b850004bdfb8cdda5c08d99db05ba9e05ead5a50dde05e6e9a6e9dca00dde02f5f1f589db05a79601898892108823c4a7ef8692bca28941b2dc8707d0fd9a10880d38),(19,0x2fd7a385bcccfe988101aa9312eaa28999ddec)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 18 :=
  ⟨(3,6), r 3 6 ([b2]) ⟨[(128,0xa39de63e0588b9a7fdc9e6898d11f003898b4407aca5e0bef9059ed70291be441ddf0723bdcda0a3bf0d02abb6ae8db6d3833e01b6d901f5018484fcdb44439e170dba9af0070389d0a8e893d0a112d902a6ea9110fb20d8b8ecc1d2c1129120d8bbdbfbbee2129156c6904415800001e2d3e0c7b01d05a090eab4ee11c90901),(5,119396671693)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 18 :=
  ⟨(0,13), r 0 13 ([]) ⟨[(128,0xc6b04a249e8587feb8a1c6a94a03be8489d3a690f94a068bf3cf303b8c2502c5b4cee1b8b9a603e1088effb73030b4252ce2838cc6b29fc48bbb8cf6caf108b10ab3a9d0303b8c2526a2b8c0f8c487ee05aabd0e9a8cd62543913004f0ab8c8be7b42502d9b3a0eeaff913af058286c1a4252490c1879a0195b94391300d158d),(9,0x4e8cbec2addc304ae1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 18 :=
  ⟨(7,15), r 7 15 ([b0]) ⟨[(128,0xb2d2a1c7b9159443910697932fd3d9f1cca5deac94068ea750a9baf23c5bf5b3f6f1a2c903d486069d8e9480fbcaad83c214fb34b7c5c20cce0ad8c89fcf3c04bba794eb903c02b6b19ffa9b12a233eea8f912ec09b1004f0186ead403b3f2debaae04fe9229cfe8cbd50cce0599e38f12a203eae2c3a29c3a08f681933c0d2c),(54,0x4e3f8f6ddd7c1158b0397cab9a78d02c0c7139ddaf89adbfb3c06d29ac4e4df158b1a9ec295ef88158b02b0ceddf5ce0eac01ba8fb3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 18 :=
  ⟨(6,13), r 6 13 ([b0,b3,b1,b6]) ⟨[(68,0xa9d0016fc001ebd005ef78f89fbb3f48b0de401a7b9fbabf23e1ec80024ad0045e23e08c1002fb5eacfa6e3a2c58d05fd9e478800183e750007acf9b010c80bf5000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 18 :=
  ⟨(1,9), r 1 9 ([b0,b3]) ⟨[(128,0xef8bdb05b7ab02adfc2188c09c11c18cec72bcb84cc7d5b79d018b9741bdccf4de86bb969b049f5bb04807c29aa2baa208c40cfe8cc4010b850017dcd6be0abb3bc0a08fbed40132cab3e2b9481be9d3e1a50abb3adef80eb824aed7ed4801be98bf91c4d88acf05ba9e30b10dde03a5df0389c806ed0014b9ffa3a40ea80d38),(20,0x25e381d50195ab26c4abfd819d8974c1c00f8b96)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 18 :=
  ⟨(5,13), r 5 13 ([b0,b8,b2,b5,b3,b6]) ⟨[(114,0xa9d004dcf9bbf0cd23dd50002f6cea2f3f20de614dc00000389e538cdb9be83f2c9a3ad013681dab2f804aa9c2712b825cbe2c4cc13ba08f6a3fe4012e1faa310bce7b8c455abd28e0ac360000195dc918bab80ab404d81f70ac310d1c2e0919b854001e9a701c4c0ee0b89000bf5000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 18 :=
  ⟨(0,3), r 0 3 ([b7,b9]) ⟨[(128,0xcbabf2ed839f5c97ea0de10006dadfb79dff9aa89110e20ac1e4f4ea4456c5f70dcb0495a985c9cbcbf42504e191fb8ccd0dcb08d90008d90008c5e8d6a68f860dcb0e9295b3a511ac22dac6c2d50dcb07f88494f3f9f1f0f90dcb20e7969db495138a0bf695dd2505a8ca90a7dafbfbcbaec606d305cafebf253b9e158d094a),(59,0x30a70005dee292eb850eba3bd4978fd0d4b6cdb22502abe4f1babf4401edabdc0dcb1c8700398bf3e2e6b5e18c01f6a405908ce40dcb36dccdeef6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 18 :=
  ⟨(6,7), r 6 7 ([b7,b11]) ⟨[(128,0xa88081cb0ba780c7ea0697f43a9ef9f837db000d9e89d9a1c1ba13c60695001611a00295bcbdc8e7a18401e1d2d316cad799bb03a19fa4c89e15c5c58abd0fe78986a431990008eecbc3c1f59f04ffa602a78fd312fc10a5000182fbbcf2ceee81fc11c922fa8783e4d7a1c0c69ad001cfd68a239de0c203d09030a90ef60d3c),(68,0x15ae9df8f8e3dc04a902caf523069c99cef914b12baaedeac7d901a0a5768a0ac732d30006fba8bdc2aaf58903d4e017d783d69abb04eabe04a8a183f1c6e113c630aceb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 18 :=
  ⟨(0,9), r 0 9 ([b4,b3,b9,b11]) ⟨[(128,0x4a15950015b9002fd6b2e8db0387ea0ee0f4ae383ca6f796dcdcc9cecd118733daf7bc118705ec9cd00387ea05a196e690cf01eb8116ae82c7b1db72adfe7ecdae9fd9ebaa2503bec4ca8a992503e796940ea80188e7ec0195b905ead5ac06979504dbbd06979503c8d3a801808705eccaa101808702c3c1a601e4e3bd0d158d),(35,0x11df0003f8eff88286ffd9c1feac118724c9a9b2e8d983d89202b6ba1bef001b0020a1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 18 :=
  ⟨(0,7), r 0 7 ([b7,b6]) ⟨[(128,0xaeda2501edbec20ff301e9d80ff306ad8ca93c0485f2c1ce96a3fbf8250dc0a4fc8ce1a08ac1158d30bd0386da09d1c8a9dd9ea64a35a18397b2affec23c4eb2a4c4f4f583fa250895ebcf873c0494aee7c8fb88e84a03e6c8e491255e85a672b29604bbe8a899ec4a25fcd4d3fbc1c725018d0001828184158d0ce201e3c8c5),(42,0x1bf9005690a790a9f6930afe0181db8487aacfdbfca10ff348b94a11e90004b2f8f3cd803c01bdbfb9cd)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 18 :=
  ⟨(1,11), r 1 11 ([b6,b1,b9]) ⟨[(128,0x8711ba90ac068cc30fa50023c50001ddb4889584010aa80006f9c5a0f93405aab8e80dee3de8a1e5c4a787c2d0820149d7a0b8e68ad888efff0127b481db9c3411f70011f40031bdd0ccf0cc7fb5209cf5e8debe14bb37e50004ae82feb9acfab7f688fc83a10108d881f795ad9204d48402b3bd9efb990493ee439112be0948),(32,0x1e83d1b2d980ef038c8002d6f0e5ac0abb25f9e8de8eb63404e8a8a7fede43f7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 18 :=
  ⟨(8,13), r 8 13 ([b8,b5,b11,b6]) ⟨[(128,0x15b3e1dfd0bcc8ec059feb01aba8b0b60389e104f9dfe586a0f7d8f3e18dcbf4fe3a089aba3aa8c614b3a7fcdca1cfb214ce02f386e2faec1314ad000d0002e1e90123bb0002f382bbc4eb03ffb826b80009979f1180e3b5864987f6d401caeea409ebb28713ba0b89000d95bde3e099e782d301cabeb0079f8bb604cff00d30),(3,695552)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 18 :=
  ⟨(6,15), r 6 15 ([b4,b0,b12,b2,b5,b11]) ⟨[(128,0xaf89de3e35feb5bc158b439101e4e3bb17a0000ac69098a7cd90ba0cd04bfb0002d2a39be59613b60db0abe33e1eec001f90002c8dc0c3e8f2bd9def12ec01ed87cad6d58d0cd0730030aa3e09b10002bf80efcc9201b28dc607acf9b110c40188ee07b608e50022d9c4ffdd33bdf7ba02bf80ed92f30198d7ee43910e9c0d2c),(18,0x4e8b5c1aeae158b02a7fcb5d4f303969808)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 18 :=
  ⟨(1,5), r 1 5 ([b1,b9,b10,b6,b0,b13,b16]) ⟨[(128,0x89ee96038bf84de0bbd40696ff668c14f70fff003ddac3cde58275b0e806ed0016feeba8d7ed1f06a5000a98d404e5a80181be950eb00a990006ed0002bdc8afe0fc0491be32dd0001c8d49a9af403fc8c670030a9108e05ebde820abb09d2d1e90ac301898602b488068cc99d02c8f002df00068cc99d2504b0940118000d40),(11,0xfb09b9af0f20ac333d3fb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 18 :=
  ⟨(0,15), r 0 15 ([b7,b17,b16,b13]) ⟨[(128,0x26850012f9005784ca92facfe1c4de958ccf8910e201c290ec4a0b8b000b9d0016a4e2f2e9d7c1b48205bf22a7a0aac9929af1e6ef0afe0ab7e9d7f314c315ad00018dbfba848a8ca405969f01c5fae1feb0b9fdc303e108a88899b7d8ad8314c303f187a5918ea7ff8a8485ff72b29614e194acd59814c35defee74d6b60d25),(19,0x6ca9f8b8796fe0afe339bccc69ea18bae08b1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 18 :=
  ⟨(0,11), r 0 11 ([b19]) ⟨[(128,0xeaf1d79af1d5bfc6ef158d34e6e6d1c6b701c2dfff0ea5adc4878ff7aa158d0199d09cea9ef1a6ee0adae88f04f5a5b8c1fe129b0da8b7ccd5e301e2f5a501afe98f9fdce6d8b9bdc89e01e2f5a513b3a6d0a53435a189ae3403f6c3be832535a189983416ae86adbeec2504a0e6d6b4dd3403f6c3be832530a955a30d0388fa),(128,0xc08be0d785c64a2ec19aece1fffbf4e0ad74839602b59de72518eed7e9ecb2ec4a0cc582de87f6f0f03401a5a3bdf7cfe7c1129b03f8e7e8a6250f00028a88a9158d0496bc8aacf4ab3406e0cea4e6e2ad028305ccbfeb252fc39bffadd094f4bf158d02a6c194f2e17d9504fbd5a98411efe5af5bf4e5f6a0abfd03f6fc0688),(12,0x8f7a5dff0f0dd158d0197c4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 18 :=
  ⟨(0,5), r 0 5 ([b14,b13,b10,b7,b18]) ⟨[(128,0xdd96fac5b5fd4a01ff98d9bfed039703a98280158d3392250584db8eadddb9f99fb64a1b84dc92bb94a508b11b8482feb7a0d385c4ab8dd8038c8216ed002903977dd6028350cf252e9490eb9786fda9988bbcccbd10e24ec30010d9c4facf83974a538dcbafbca8f4bcd64a01bfbe80cce88bf0a4f8a2d372abde3392250d40),(69,0xaa70073ead2acefb404a3b40bed8bcae5fbb3eb910edf10a5000181be9c0cd20fff0061d6e28bcfb7b8dfb04a03e9aae3e2aae8a2a784158d0ee3a8c68cfafc06979504ea)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 18 :=
  ⟨(8,15), r 8 15 ([b11,b17,b20,b2,b13,b21,b19]) ⟨[(128,0x1698d4b1dcd7e094f012b004c2dfc8beb5d28fc9b78f3a01b2b8ebb3d1cc818984a551bbe72add8c91aece3a3bf58aabd1f80aee37db0015d39c91e603d4de05e39ef5eee0b5b89212fa1df48eb5dbbea613c401faf3fd9b0391aa34bccdf9b2feaa01cbc3ac358df5e5edf8ecad12fa02a6bef0fbe83a01b3e5a60ee60d2c),(45,0xa9f0023bd0002f382bbc4eb03d3bc19b10002ffd08bdadea43a158000018afccfc78012a20b8b001ebb0051fb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 18 :=
  ⟨(12,15), r 12 15 ([b17,b2,b0,b10,b7,b4,b19]) ⟨[(128,0x8e850f00158b82d0c70105cdcfa7ebe3cae1278ff2a80ded0006c99e9ca6b6d1e883323ac7b1e101cbc39e2789001d83b4c5accf03d48603a40003ab003ebb8b8112ec2beffc82e9ab0ae61a8a9780a5fc10b5c7faca61b990fdc1f9bea7e712a213c1001f900003d3d0fdb612a203b3f6e6889c04909c56d8dd320b8b000d2c),(60,0x25e2e5dd86c5a03fdbd513f79bc3ffbdb1ee55fefe0ec1efc7dcf20729adcdebd905b8e50f8cfbc4ba075ea98c9efdfaf8b005a3b51d90f7eca2d905)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 18 :=
  ⟨(1,13), r 1 13 ([b3,b14,b9,b16,b8,b6]) ⟨[(107,0xa9d0002d4e6d1c6ded5cb03ffb801bbdebec4ecd204aa9c06ba9fda81c2177cdebd9894a580db0120c113ba0b89000bad00038bbf068cc332f9eca60abb2de30034bcd0919be40ffe0188df0002bdb081bda682fcd7d2dc80d3013dd50008b1e5950ffe0590e686480d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 18 :=
  ⟨(7,8), r 7 8 ([b22,b23,b7,b21,b12,b20]) ⟨[(128,0xe012b009b30017f5e694b412fa23bd000de10036fb0038b7bfdeab10d46e8912b010b70003bfbcb6dc930eaa02b4ffb99ed8a4c10eaa3fc781939a05bd9424efc0acfca6d8afb7bb05d09c01b397e1b3f9c2d60eaa03e3001d10d47fd58f87e684de0692dc28a5c0c38b8edef805d0e671b1f9eaacb7878b0ef4018810d40d3a),(105,0x21e6c8b014b31af6950ac915e5a1f68ebaff0ac91ebb0007b4f6af8ffdba0ac903eac7f8d9fe989cfb048c9e05ddd680dd068cd114e9fa88a2ccb6d6cdd0f695d20692ad0caca5bad3daf5e0e101e1d39d03b70001c0858f85ee03d49403f78e9186aef9b510d402db)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 18 :=
  ⟨(1,12), r 1 12 ([b24,b13,b18,b25,b9]) ⟨[(128,0x39482a0b79d91d11194018796f2cfd8b0b9f9c80148b94803839fc69ca4eca0068cc30dc3c1d8c9828497048ace0ed584c4809a099e1c83000ceb0079fb82f3ecd3f60a9c0dc6de9393d1ef158d058f9bb7011eb90001f6d9a5f405b6fb25e6c6dc8b8df9fdd78ce3a9010196a5c1dba381f74805a197c3aae610801f000d32),(80,0x7e3001c870048fea6a0c08de3adb905cbf13c89c9b28adb96a3d71525e2c8a705a5950ceb0019b9fed5b2e885e3e5068301d49baef9eb0a9c0592a5ac0114b49594cc8d068cc3269b0026970029c600)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 18 :=
  ⟨(4,5), r 4 5 ([b25,b16,b13,b10,b0,b7,b23]) ⟨[(128,0xab0057ef0038b4c784a6abbf03d3d2259f001ab50008cfc2860cd2339212b80fff0010feb8eebde499bb851710fd0012d2aebdc894cef40198d88206adf8ba0eb003ab00339212b81eb9002291004ecadd84108e02a3b1e19089b1108e5c9ee103d3d250cf12b82dd1002ee500208e94d6a39cc304d3fe068e00339212b80d40),(10,0x10a5001f96a3fa0cd203)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 18 :=
  ⟨(7,12), r 7 12 ([b23,b22,b11,b7,b14,b26]) ⟨[(128,0xa6f69bc1c298e101108ee90494a20fb7bfd9ecfb81b812f201f4d8aa3c18f2bab1abe0b4ef01e1d5cd4bfb0048d880b20187befe149fe4dee3a505bd8a0593d0d6ded2e505baec26c4a98e05d2bc22ed98a08b83ab8fd5ebefebfe05f2c7338af199f8cc91c93aeabbc40fb6e3dddcaa05bd8a24d7005ddfe410ca10ff000d32),(85,0x2caccec8cdc2306a5d5f78bc0948f129315d0f18ed186e69be4bab998129302fdeb0ae602c49f9de1eac4f8068cd937c1dab04ae7570ad10aae001eb70024c500488f0001d0a0f4a9c610ca15c9d1adf7d2abf4f7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 18 :=
  ⟨(7,11), r 7 11 ([b28,b7,b11,b19,b14,b15,b20]) ⟨[(100,0xa9b000aad001eb70006d7aedcbf01b58e94ddbd9e03d6e789d5ca81c8a812f406e0f1cfd40689d745c2f388bb8e04e9ec41b2ccf212f424c200223c0a9f0041eb000198fd003bb79ff690a53c33eea2b595a0ddfeb905ceb80188e7ec0cc6018a000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 18 :=
  ⟨(5,9), r 5 9 ([b0,b10,b21,b26,b13,b16,b24,b6,b4,b3,b22,b27]) ⟨[(128,0x99001eb50017b10024d70075fb89c0f3a29f0cd20bbbe0d7c987f8b908dd058aa588fff0070788e70b019886c6e88eadbb1f6ca5c9c088bfdffe0101f4d5e7400b85000ba9000a9d000aaf000bad0033800dde0a990016ffb0e7cfcaae12df0aae0046f50002f1bee8eba431ebd9be03ab005abdb0904006ed0001880ea80d38),(1,10)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 18 :=
  ⟨(4,15), r 4 15 ([b23,b27,b17,b7]) ⟨[(83,0xb8b000b9d0022dedc88deb7e7edbd21dcfd9205a0c8ebcbe98e88d40187acce29bb0001ed9597f6c6dc05c08c0acbf48ad8ed9cb60cd413c300049efca68f94f68dc8a70eb24d001cbbecfeb6420bf7000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 18 :=
  ⟨(4,13), r 4 13 ([b0,b28,b30,b8,b10,b31,b22,b27]) ⟨[(128,0xddeae94201dbbfb2b2a9828233d0d7dc04f18cfb01caeea40af7000b8900018dc289f7bda6de01e0b543ffe2b494a20ac10681ec8ce2b1ccd20384c702a0b6b9b69dc114e00d88bad9feecda80990ffe06f29a9ac2fae2fa0382f101d7c3d1b7abfdf3c60ffe1aa4c2e48ef605c08c15830008d6001cc1defbaf420bf5000d30),(36,0x138484fa1180e3b5864d0025f8b384c281be95c58542188300758f00039c94b8e1b6b8da)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 18 :=
  ⟨(9,13), r 9 13 ([b16,b32,b19,b11,b24,b6]) ⟨[(40,0xa9d000aaf0023bb0023c70001d5f48987efe403d4d414f50055005deff013ba0ae5000bad000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 18 :=
  ⟨(9,12), r 9 12 ([b33,b0,b32,b4,b30,b13,b26,b9]) ⟨[(90,0x1ecb004bb8c29d15851f93002ef5b98082380aae0045a3ef9997bec8ae12df47c5002f3acab3b61fc90024e70010fd0009cacca90ea8019f381eb9001f93001fc9000fed0010fd0036c9ecf9a90ea845e83808fb0001af000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 18 :=
  ⟨(5,15), r 5 15 ([b2,b30,b10,b23,b22,b7,b27,b21]) ⟨[(43,0xf9d000fe500259f0029cd001aabbcbefbd50cd215ad0015bf001687002dec2c12c30012bf0060000ce240)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 18 :=
  ⟨(4,7), r 4 7 ([b7,b22,b28,b34,b23,b0,b32,b25,b12,b14,b11]) ⟨[(128,0x93000b96000ef6d4c0dd9b0199f2fc1fba001fbd0003e497a5d29fe2aa9d01b2d0e456fe9e05c08c12b10009b10009b3000294e7f9bc920eb208fa0033dd0033da00173c1fba0008eb00079eebaf10da7acd004d9afcfeaafec0823c4da78efc0704aae5dfaed1f7bdd8e9900b3ded000183b0190f9e83c38af8ffbf010ce242),(36,0x15930046f30032f9ba91fe8714f530930003b99797f5c1de97bb15aa5cd98ae5a20af615)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 18 :=
  ⟨(5,12), r 5 12 ([b10,b23,b27,b21,b30,b34]) ⟨[(120,0x47d70007c78cb4fea140339da2bbc7dca687404ad0a4d3fdb6e98b06978d02f7e587b5f99c86859fb006978d30aa21cdf88e08af0002c4eadec29edab1f0e9fcce4002e3ba8fa1fa91ab099646f50010c6006ad9d6b3401ccf0063000188dac010ca23bd0024850026e30026e5fd9ed74010ff0067000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 18 :=
  ⟨(4,9), r 4 9 ([b34,b33,b3,b30,b9]) ⟨[(17,0xaab000af3000b850010c70010c6000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 18 :=
  ⟨(3,13), r 3 13 ([b32,b5,b10,b24,b0,b16,b23,b19,b11]) ⟨[(54,0xf9b000fa70013c30005ab90fe0cd614bf0015870015bd001685002dec3014bf000fed0015870006dbf8f2300ae50012980055000944)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 18 :=
  ⟨(1,4), r 1 4 ([b32,b15,b26,b24,b9]) ⟨[(128,0x11f90001aa85d4f9128d06c494480488eded4806c49411c511a0f5dee39ccccc954807c8bea896f34202e10006c49410b55582bfa9e9aaf605dc03cae5c6cdf28305dc0cf1001f85000198b2ea1f0c0fed03bbcc96bed5b9c0b3e501e4892e9db596f6158d05d4ccf0a6f5481f85003692d0969b8192d502a49f0c0e950901),(75,0x219200219100218f0068cd0afc07eb0019c70006ef89c2a8970f02dbc9d2bed8f40f65f614ad07ea003de78cd0d7dc4805c4f6fbc9a2deac90b808ce65f612d50499facec2d9e1128d23d6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 18 :=
  ⟨(0,1), r 0 1 ([b40,b24,b6,b18]) ⟨[(128,0xa9be02ea92bcc1ccb73dea9f0d000b01e4e3bd23ce0002e1f6add2c6f201eb8150cf158d02da000183e4fdff0383aa02e30001bbd3a7d6864290eb8516000b95909272a9be04e5fb01e4e3bd3b99e2c3b4258cb7018286a72ba3f101bbd3a6fb8601e4e3bd60ecafaad54290eb8502da000bf6c8e4254ff7ac258cb70d069795),(63,0x11f2000faf0004e685158d208e87d7b3efbe2a80a08c219cc1daec4481d902db0016001a72a9be03c894d58f86158d02d9b3a0edfcf13dea9f07d5cfc9e172)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b42 : CertifiedPair 18 :=
  ⟨(6,11), r 6 11 ([b19,b25,b5,b1,b32,b20,b11,b40,b17,b15]) ⟨[(128,0x9b000aad0017a00024b300018bd5fcb0b3b4e0afc2072dcb004bfb0013edb6b2c098df05fb9d28c30004c899f5aea3f3010daee3f93e5b0388d305e7a8f0eb8201e1d4fb23ce0003c8f1e4a6a30737db0046f30041f30028cb00470126d1006abae5bf0494a45b9a12f423d00023f4001fb600123e0a9f000188e7ec0cc60d34),(1,10)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b43 : CertifiedPair 18 :=
  ⟨(4,11), r 4 11 ([b23,b20,b22,b31,b19,b29,b42,b15]) ⟨[(58,0xaad000b87000b99000a9f0008a3000baf00120cc60a9b002fd69391b923018ce6ec04e59c1da381e190bef74201839f3206ef0045e80ea40d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b44 : CertifiedPair 18 :=
  ⟨(3,7), r 3 7 ([b11,b14,b36,b19,b28]) ⟨[(128,0xe3b5baae4403f7f8f5d7d884f8afe61b02da9c9e99f6fd8e440f9b00028ad9c192bf94a8899586d21b0eb6f8b4e29992f9a06ee1806dfb10b35bc7d601fb01fead808dc4a4cfe21d0f9b0037e7000184aec3a7f2b19a1d019094b60feb16e70014ef006dc7efc5e1eed4c910bb058f0017d793d18810bb11c18cd34403000901),(88,0x19d95e3f6b2e6c9fbad3c0194d8d0a7a793933c4d8bc2ffe4fcec9801cacd8208d09ad9d7d6be02bca61ddf070f9b000a970005ca97eb03caac018a000d8b89e0cf099211bee0880737fbdba49c93ae8a9cf41b4f002acf)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b45 : CertifiedPair 18 :=
  ⟨(11,15), r 11 15 ([b22,b35,b31,b20,b11,b19]) ⟨[(62,0xa9f004af7f0908facf1d60723bb0041eb0002a880fdf69005b8e537db0001a5f5bac7d1cd8a05a3b514a3000b0007b490c3010ae7000af9000baf000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b46 : CertifiedPair 18 :=
  ⟨(3,15), r 3 15 ([b23,b45,b17,b35,b19]) ⟨[(17,0xa9f000af9000b8b000be5000bf7000d2c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b47 : CertifiedPair 18 :=
  ⟨(0,12), r 0 12 ([b19,b23,b37,b6,b26,b34,b28,b11]) ⟨[(128,0x4a15860015aa0015ce0003cceb9b89af2502b7dfc4b2c6a60697952097000d0043913214be00019de2d5b389a79a95d8debb804a0d0043913227ccdca4efc83202bf942505b6b0eafa992515a3fc97cbf682883202d9c09b9897ed12e51dd1a4fafaf632338e06979509f3c2cb251f960001b4bb8702feb710ff000f000d158d),(84,0x11df000196a7c983b4bbf34a15ce00068abea6fc06979527c799d7ff322b8896e1bdc5c6d782e305b4fd09ceae85f1e29184e9e30280b32097000d0043913214be0005d5dcd3dfbe8e82d1a712e502f7acd6f186)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b48 : CertifiedPair 18 :=
  ⟨(8,11), r 8 11 ([b23,b25,b47,b45,b42,b20,b11,b38,b15]) ⟨[(109,0xa9b000aad001d00099890bbbaf79d0723bb000fe9000cb685cc878bbb82ec81a70d03e59bd7f6e3d0019cdec014a30004b1d5abb4818f3a08dbfdbdc4819993d014bb0b0007b490bb010b870010ed0014ac003ce6e4beaaa20aee33d60055f5f5af3a20970001bb9ccb320d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b49 : CertifiedPair 18 :=
  ⟨(5,8), r 5 8 ([b30,b23,b27,b18,b21,b16,b22,b25,b10,b11,b14]) ⟨[(94,0x1e96a0ba82c9e7c9f8c00195a914a7002ef4ffc78614fd23bb001efd000fff000a95000aa70008c6e498a504eabc2913c408b3000b960010b70010b50023bd0023cf002485001ccf000bf7000188f1b382f3b5ddb8bd0eaa1b4063000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b50 : CertifiedPair 18 :=
  ⟨(3,11), r 3 11 ([b23,b37,b47,b45,b48,b42,b15,b20]) ⟨[(29,0xa9b000aad000b87000bab0010ed000a9c000af60006ef001a0ea40d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b51 : CertifiedPair 18 :=
  ⟨(0,4), r 0 4 ([b11,b41,b40,b19,b21,b14,b38]) ⟨[(128,0xf9cd9b97b7e182c94204aceca98d83cac49baae002a49f01c5f8b9bde48c158d63b72525fcd4d3fbbc8a2504dfd2b6d29dd2f28e838c4206d5b9aadbc12524bbe8b7ee9caef0c40195b907a6f4d1dfd0158d09aaece2854a04f6facb9489dcafdb894202b7ceabb5c2b3c5b18fabb2cd01e4e3bd13d9b2a0db0afe0300000e95),(127,0x11eb003bbdebd1f5f6a7f4a50697952ed3a0a4a69389dbadfbe701e0f226830026810048ce4a249dd8c28801ced71f810002b891edee83cdaf9d9fc684962503e288cfd742268b0014b6001ec6000aa60026830026810025ff000100214a268b000aa60025ff00010002824a05d5fee397f30afe6cf7cee2a193b9acdc4221)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b52 : CertifiedPair 18 :=
  ⟨(11,12), r 11 12 ([b23,b49,b27,b31,b51,b46,b11,b47,b37,b25,b7,b45]) ⟨[(128,0x14ed000af60013eea1abbb12f20af60005f2b596960ea426a3fb84dbffa20ea403d588f6fefdbc01e1d5cd14ac000188db000195f1001793f1d88df501cbc0fc06dda1f8d3b205d2bc0182c3dea30ea437dc000186eb001381b3afd2acfc3aeabbc445830047bd007ab4ddc3d8d705bd8a249a0017f4cfaecf10ca10ff000d32),(108,0xa9c0001a5aa8ff59bce0732d3007ecb0052e7fed405bac32f9d000387e4e2faadc28105a59359c1fda3f00108d90008a583f0f841889be558baa4a004e59c06ef0030b50ea423bc004a8b0003ca0005a4fff2c7f19efcb801cbc3a426d30013c3000da2e5efd78be20494a2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b53 : CertifiedPair 18 :=
  ⟨(1,8), r 1 8 ([b9,b48,b24,b0,b37,b47,b16,b18,b34,b26,b1,b11,b41]) ⟨[(95,0x7e70023b900269b001eb3001dd6b2e9d6b3de10e026940005b3c948269a0008fa000cef0039dedc8aaa97b1eefb129567da8cd7efe4f1e2820126930001a8b6c0a6df4810b5000a9c000af60006ed001f000188e7ec0eaa10b3001b000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b54 : CertifiedPair 18 :=
  ⟨(0,8), r 0 8 ([b13,b48,b4,b52,b47,b51,b37,b16,b22,b25,b49,b41,b14,b19,b53]) ⟨[(128,0xaaa00268b00268800268300268000010048ce4a0af2000b960010b70010b5000ffe0005aec8a9f00eaa04001b84dc99a6fee2739b8e4ec8001b84dc96e2caba73c4de0be2000e90d195fdde90158d05f1f29fa5beb4f7fb158d01b6f0dca0fe8b8dc604ab2494e7d6c703971ac10002cbffde81d202831d2510b30009000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b55 : CertifiedPair 18 :=
  ⟨(3,4), r 3 4 ([b36,b31,b43,b51,b11,b32]) ⟨[(100,0xa94000fef000fed0001888ea70723bb001eb40019ab0004c8a6f8c5e88a10b30f9b00019dd4f4ffee9486c20feb058c00030004b0a2010feb00058c0003930003f382ffadf807118dc6c1a8eaa989a8c491b3ec01039700039b0050cf13840fe7000d42)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b56 : CertifiedPair 18 :=
  ⟨(3,12), r 3 12 ([b39,b23,b52,b34,b28,b25,b51,b11,b47,b54,b43,b31]) ⟨[(128,0xb400248f0010ff0001bbdfc692b6c30494a2248b002bf896ae0746f400189883cbc2dab084e4f6bc12d32bd5dbffedb1f8e8a0b69b90fa85128b23c00028c40005940001c7bc01338212f223bb0046f40038e20004d186d7e105bd8a3de60002c8b8baef9484e397ec10ca08d6000592a5ac440bbe000be20010ff0043000d32),(4,177995806)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b57 : CertifiedPair 18 :=
  ⟨(3,8), r 3 8 ([b11,b46,b49,b51,b54,b47,b14,b56,b50,b22,b6,b44,b55,b19,b53]) ⟨[(128,0x1c290f0130a9800058b004cba0029a20014ad0020d89ef3c89a8e3a0a98001fcf00410066891b0f9b00420017fd85bb908cd7871d0f9f000a9c0052ef9d9edcd0b193b512dd02d9beefcfedf202b4af01e9b708c60590000a940029a200018af1b8a3d2ae8fccae3a4500189490b5bb8f23058b00018feef50e9303000901),(92,0x14ba00410028bfca9e9a9e07c91ddf070f9b000f9b000fa7004cb50022f8d78aca94bae287aab20d23c7003a000189f1f5cdf3bad8b90d09f3d493f9be92b58cd6cd9cb6880d20bb0aae19ab001fcf001ef10002a29ce39ed1089f3d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b58 : CertifiedPair 18 :=
  ⟨(4,12), r 4 12 ([b32,b23,b52,b34,b28,b37,b56,b26]) ⟨[(25,0xaae000ad2000af6000b9a000bbe000be20010ff0055000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b59 : CertifiedPair 18 :=
  ⟨(8,12), r 8 12 ([b16,b23,b52,b34,b28,b37,b56,b26,b47]) ⟨[(29,0xa9c000aae000ad2000af6000b9a000bbe000be20010ff00019d000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b60 : CertifiedPair 18 :=
  ⟨(4,8), r 4 8 ([b38,b48,b59,b16,b22,b25,b49,b57,b53]) ⟨[(28,0xaaa000ace000af2000b960010b70010b50010b40010b30051000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 18 (initialMask 18) :=
  compose c 325 ⟨[(2,1)],[(78,0x20220a2080484890251)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩,⟨_,b42.property⟩,⟨_,b43.property⟩,⟨_,b44.property⟩,⟨_,b45.property⟩,⟨_,b46.property⟩,⟨_,b47.property⟩,⟨_,b48.property⟩,⟨_,b49.property⟩,⟨_,b50.property⟩,⟨_,b51.property⟩,⟨_,b52.property⟩,⟨_,b53.property⟩,⟨_,b54.property⟩,⟨_,b55.property⟩,⟨_,b56.property⟩,⟨_,b57.property⟩,⟨_,b58.property⟩,⟨_,b59.property⟩,⟨_,b60.property⟩]) (by decide +kernel)

end Order18

namespace Order19

def c : ProgramCuts.Config 19 Trace :=
  ⟨ChordWindows.pruner 19, readVarNode, Rotations.oracle 19, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 19 (RebaseStream.seed 19 i j)

theorem r (i j : Nat) (b : PairBank 19) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 362 (RebaseStream.seed 19 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 362 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 19 :=
  ⟨(13,14), r 13 14 ([]) ⟨[(99,0x3d1d7eca4e501a5c69a7fd692e7badcb2ae069fa601a5cf930f8435c6f59bc3cac4049fac13c3b4d69fa38a14c00891a7d847f1f4f030b50f840890f4b715f3dacdf6338fb0f5d0f5f2d5a6f505efe23de30f8413c399a0a092ae13a43de70f840d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 19 :=
  ⟨(0,10), r 0 10 ([]) ⟨[(122,0x2d0e4fd9a4e01e19da5bae603cba8028ab8c72703ed85e2a2978de5a5ded84e049bbc99f489f402e4970294e5fdca8c3a3ce58293f0b302b4d31787a5f8a9b9814e1903cba81fa7f9c5a1ba13994cddb9baf0f897eeef8303cfde01b3f2f403cba807e2c0cfeddc0298c1a55de3a3862702eccb01a6870d17bb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 19 :=
  ⟨(0,7), r 0 7 ([b1]) ⟨[(97,0x278aa188efcc018d9a883883f58203c9c401bb87af0fec13e90023fbf6a6d087a717bb07f7d882eebdea9fdc13c0078ea3cc029986e101b0d6daa0f480274a80f4cf14dc24e0f5ebdf9911af018ff39ee3f1c701edad05ccbfee2763b717bb094e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 19 :=
  ⟨(2,7), r 2 7 ([b2]) ⟨[(128,0xdeca071fbee9a3f3898bfee5e016db10ffb1df0bbc71e5f8b411a505d681878eec0fc103f1d0c381404a8190fa2501c290ec010195c386fe40218dd785a305c0aa0aad94f7bb400e9295b39812a003e4f4adf913bc0180fefdae159c26e0b605c1c606febf10ac32d6ecd04016cf00089f8eb5ea0f900d9d9d148a19400ce24a),(2,4059)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 19 :=
  ⟨(7,10), r 7 10 ([b2,b3]) ⟨[(127,0x10fd0011a3001ca10002a5e69fa998d6c405abc80bfaa88405f4de44c3cde699db9baff30118ca8ef7a5e48f928adbb6870106c2e7aee68d05f4de0cf4c8b7fde4bbe39014c802d9f03a13c5f1838cbb83e089f89f011892b48e8480c186c5daff9ed5af0103f4cdc2f7e9b3e3b5cbd014c806acb1900f8a02d9f03a08f240)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 19 :=
  ⟨(7,14), r 7 14 ([b4,b3]) ⟨[(123,0x11a300248bd7f7f4cda505f5fa01fe83edf2e2e2159c4ed1fde4d9a0f3fbf001fc8dfa04a9c28aaeb2fb8efceb010f9c0005aba1d33220839fcabe05f4de34d1dffdb6c9e1dbaadd0f901cf6d22533d29ac5a284015fbda0b401d8fdb05ef78f89fbb3f48b0f9009ca0014dac9a098e212882dec3214ee000ce240)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 19 :=
  ⟨(6,7), r 6 7 ([b4,b5,b2]) ⟨[(112,0xbab0055afeeffa1bb13b4029391ffdfc7adea079a8b42b3c2c683b5fa01a59cee08eecbc3a184b305f5fa0696eaf7ce159c05d900038ecdb68a80e9f8b9e8168d01f4a08aea86938cdd9406bbb837e1c8ba0df403f80039bf81b1049ea03aa5f6ee0df4339213b41289001285000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 19 :=
  ⟨(0,13), r 0 13 ([b3,b1,b2]) ⟨[(128,0x40bc81cfeead0c9857be0008a883ede2afa8ce15830a00018db9e986caa0f42b84d5ac0eba0005d988c4f50de80c96839e3413d9b9a2b904c95abdd7ee3404b8d4c7c1dfb3bfe099f2f9829203cfde0483a9cacab03405a1969d80dbec9ddee8ae16fa5abdddc7341f9ee5c8d78da38abbb016fa0483a9c9e9d8341202910d27),(94,0x582a1fbdd94c7f44e0183a3a1ee340f80f29fbaa59b158306abfdf83408afb7a834018ff38ee991cf029101fc8b079ec701bffea4e89a0c9805fcac83d2eb07189bcefce3dcef820c98028fc89ae68805ddff2f9e8ada8fb296d1a11583)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 19 :=
  ⟨(0,12), r 0 12 ([b7,b1]) ⟨[(128,0xd0bb4e03f8e7e88e0dea0183a7f5e9eedef413a869f8c5960291079ee39d079ec72092c4985ee14a80f4a917bb69f7bcd6029162fcc5d4b42713b193b7f3aab0f014b51fcde1f3e1bcc4c5e0fee703cfde3cb695c8bbf917bb0596a9b483029136ed928f271deda1b4bbebfa17bb0ea9d9c193c2da0686aa1dcf0dea0d000d36),(43,0x2e6929ece079ec705a3af81272ab10069fdfecbfefd5683b8c90feb8ccff5c627029fe6afff9aae86e0b1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 19 :=
  ⟨(2,6), r 2 6 ([b3,b0,b5,b4]) ⟨[(128,0x6b0eb998dca89098603b9a4fefbf0f2c5b10107d70002bdc8afe0fc04e3dc02b3ed8aa2919cbe9a02a6bda8c886c208f6dc85d2a0c304cbfa17db0030a911ca57f6b99a08b80ce895d0a9f7a3b10101f5bf8fccacc48711ca17cdf49e94e111ca0188e605abd007d70006abf89604e4aa088ecc9504ccc8018812982d000d42),(82,0x3ba9bceb9b13dd5583c898aaca4a01c7a68fa6aa2313eea198cc0117d70014b9ffa3bf0f9203ca83ded6dea7c9f6e20107d70013db89c9fdd8939cfe010d8df7f484a111ca0a98d405c0fa14b9f7f9cd0fe0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 19 :=
  ⟨(4,7), r 4 7 ([b5,b6,b3,b0]) ⟨[(128,0xdf94b6a69a14cc19400ac00005ed83a34002e99538d58aa40dd7c4aea6b8eceeac04e086018eda4027c5deebff0fe416f50002bcf0d3bbcbd19012ea0188ef0df41a9b8fcd049b9802bc8fd18bb410ac194017c1001692af81dcf7fb13b803b2be86e2d50df422ff0040e896899aa1fa89c33e02ece512e467a6b5aa400ce246),(81,0x27b7cbbbedbda90792e318fc91b6c9bbc7ec0c905ee699ab8517a10ac0001ca38ab29c9cbd8f07378dd893efe7fb099d01c6870b2ba080db9888e8a3b416db53a2f7f4b208b621b2e49c8288ad01069fe1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 19 :=
  ⟨(0,4), r 0 4 ([b6]) ⟨[(128,0x3c7e021a280dec4d59c17f1c504a0e6d98cbb0dfa05f8d29db2bd460ee187a30294fb5ae2838d99c4d62727c5d89d8d018d928a4690e49103fb0ac2b288e02716db8b92f7c14624b582c68ef9b1b1a52725f1cfef8ee2079ec70cc1c7f596fcf7c30c9802ccd9b8d4c5a486d3cfe24e06d585d4c5ad04c905a3af8127090fc5),(128,0xba91daa497ebca018d928a028ed4ccf2bba2e7fbdabf05bdb215ac8c88dd9801a4fc8809b40008ac8994eb9081bc05d59405aa85da82e4cf8796cd079ec70d889698ede2b5eee7b017bb02f2d0272e0c98049ba29cd5ebed4613a4c2d801fd9906b3e9d9ff974603b1b701fd99518bd6d9be07cf018ba9d6804e0294e7f8f6bc),(54,0x72e0bbf387aed1c7979ed6e7c8b317bb01e387d5acbbd5d6eb952702bedafcc8e6cabe05a5d016e8dff501a4e4a602d284b1899fcf90)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 19 :=
  ⟨(6,14), r 6 14 ([b0,b5,b6,b9,b10,b4]) ⟨[(128,0xf9012c0007b4a39c16f803ba8899afae0df644e70002f6cea2f3f20f92179b0017af90c5ee9bb081017cb8003681dab2f804ff8227148425cbe2c4cc158e08f6a3fe4212e1faa3168c8ae8dc0387e481f2d68cd90179000195dc918bab80ab420387e9a6aca88da50110d1c2e0919b854201e9a701eda19a0cb7000da9000d32),(94,0x199dc84cddbaa2540c5b3adcaba980103b5eeebbee7ee9fca04d1a804aff7869c9ca0dc89c2010be7a4fa9ca9f1b89b9d95c39e92a5881511849ee398f1fbded90177b19385f9bb8005c892038ef391f7aff4f5fccd1501f98eec83c6d2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 19 :=
  ⟨(2,14), r 2 14 ([b5]) ⟨[(128,0x41d1e5a80b019a92ebfcdac89e0d0dccecf49dde4a05fcd0a6e5e403ef01b3e4f2dea5a4821b0cb1a6b1cc94e39d964a22ce82b9a3950fc11888a0a9cc010191dbe889acc2aab30d0696dfc6b4dab1b30101939ba1e1a4df0f9a34bcd0919be411ba108ad3c90729e1e3bbe585d8b114a102e9eeb6f6dede010590e6864a0d32),(103,0x386e0d598a1e88264fd8001abaab6b401e2a69a07b490bb0102d4e6d1c6ded5cb04cfbe01bbdebec4ecd204ff8216cacca490820736f7c4f31706acefef0120c1158e0cb70001b0a69ae1d2b6e6070e8debc88391e4a716d112e4fef3d498eac291e9c9e41288)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 19 :=
  ⟨(2,5), r 2 5 ([b9]) ⟨[(128,0x87a1d8df9994870f9403d7e8a4cb99ff4a2c000986e7b7814448d40d01c6afb2a6b2a8e5cf87da13893dd9e3c8d6f61748a79799c5171df3b014f301bbbfc3443ea38fb79de90b0db3c5e214a701f5dfdf0b448cb38d92a04a01ffb6a29ac11b3cf3d489944a65f613db04b0bc8e9efce70b08fba5d4f64a11c0d4af138f0901),(124,0x69da4a3d5b8e1f36fc7c602d4b9c7e6f296b44402e782959eac8f0697d12c000780d3d3e8cf441ddf0704eda4a8b5ac16d116e39bbb8988f1d907b34398d19bf5feb8c5e402c99432f8f1d9f6f116d120bb0b3aead1e881e491ea07b305dbcac8c416d13a0b49a9a9aad84a05c688b2b3e8d3c106e702f8994405ab)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 19 :=
  ⟨(9,10), r 9 10 ([b0,b1,b4,b6]) ⟨[(128,0x99a5132fd79eb484db84b5fb011711c404f3bf868ddbf58e959f8d0116d20001b2b6d3b211c417c1000cb30017f4fa948013fa0cb3002eb2bf9ad8e4f71314bcc08dd882d6c2e6c9cc0117b5ebbff2dfa8c10102f5f1f589db068a8414b9ffc3ca11c405dc0044dfd885efc8f3f7010da900088effad0fd807d0fd9a11c40d3a),(63,0xbae000bae0017c10003f7dfd184e2068a840cb30001f9cd87c1ca91ce88e5c3a403dac602ec90d19891e2df898f4a0181bdb3c8f8ace2178003bcccdab5d7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 19 :=
  ⟨(1,14), r 1 14 ([b5,b12,b13]) ⟨[(128,0x83ea90ad1501d0b1b6a4e693ec1501d8cffbcfa3128801e7939a858695dce8aa9f1b0af58091d3eff38dfabf12880392ada1879ea4808e04c522dc89b4bc16e908fdbdda0102f187f3bfd44c01a28190b9e9c4e74c02a8e5fad6fba1f54c04cee0ada10b7df3a1a5c4b6e5e70e8003edf8d4a68790e2cd4c1cc1defbaf010d32),(57,0xbd8000ca4000cb7000ce1fba990844c05b99be5d8c691a10b4be6a6a6e6a6ccf409de17c3b7a995d4ee9109de19babe99aea3b74c06c2dbb2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 19 :=
  ⟨(0,5), r 0 5 ([b11,b2]) ⟨[(128,0xccf297c6d6988c94029ab39b2e57b905bfde9cc4018d92d6040005c1821093618ad28f57b9040004e0d88210933b57b902a2e1cd9cdcf1cc03cfde0400578ea4109302b7fe8af4fdacf2e2d78590ea54b2a89f03bcd3c9dec627018fd9b7ea8ecc2703eab58286f884c0a1cf4e01c9b8e2eec5814432dae5e2029ab39b090c98),(117,0x19791b3e886deb3b3277cc98cef98ec8fc3cf839506e17ab791f19d84d9c0a5fb9af907af06c3a796edacf885972719d0adef95f191441f8a0020bb072ab0a1be984e39f4b08cf7be9f832702a5bdc5bec1e8f7e28b440acea4cb84ddd7ae4e0a95beace1c4ac2711d7b6c8e896cd8c8144028ed4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 19 :=
  ⟨(5,14), r 5 14 ([b0,b5,b12,b17]) ⟨[(128,0x7ac92f94d0ee9f9e82d0c5d1e2864404a7f3d3b3d8cd8dc2fea5f89c4402a9c0dacec1f2c12a83d35fc7ad860b0c869cf8ee99ff0b018cb5aef791dd01f7218e8389b4b4eabdee0d35c694cad9d09a4402d8ada0ed81c41319be84f9a5d3991738c4ee96d7c2cfd992ba06fe950380e89cc1d2c701b18a8c58c4010da9000d32),(112,0x1b9ff9e49da2f0bcbc01f3bbbf16dec5d6d9c10708a9e18daee5e69c0b01989ae8f8a1f8dfb4443fcdcba0f21705d70013ed8ab2e7010ca4000cb7000bb3e6a8ae93fef5bd03db31f1f9fbacafd0e2de888806e11ebaf8c7b8bdcefce6ebacf14423f082f0c59f9c07018cb5aef3d2cc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 19 :=
  ⟨(2,10), r 2 10 ([b0,b9,b18,b13,b4,b14,b17,b1]) ⟨[(128,0x1304b7a9c0c99eb1a48d018996da2fda96d8fb8005a1f816d20033960009d68b86dbd486ca2507b490bb01069ad8b1d1b68692a603caf50db8fbb5070bcf0002a58690b1ba0d18ccf8e8e7f2971316cd00338d0001848be1e3b5f014c8028fc89ae5f9010cb30008ef000c910030b10f8a03950007d70014b9ffa3a40fd80d3a),(34,0xbae001e87f3e3f7f84a05bae6baa183958403caf54cdcfda6cdbf4a14ee8db586c1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 19 :=
  ⟨(1,6), r 1 6 ([b9,b12,b19,b13]) ⟨[(128,0xd0000bd00035bea6c3420ceab5dbbb90cbc801338e0038e8000ac489d2a642138a9b86fa12a23bcd000986d2bdc10b49cbb7e2c4dce69edca61574a1c1b9a8edaad28d07ea20a1011194ee8f9c97e298148c22ec0009ee91924203b7f0f4848115449a90a78dff168d01b39bffd0d2f4c2098605d7dabfe7cfce012c000ce24c),(46,0x6adc195c592acb014f501a9e6b1a50e8044d800018bb195ded3e2ffc3424fa6b7e4cd944201efe70e8045e3010b)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 19 :=
  ⟨(13,16), r 13 16 ([b15,b10,b7,b6,b12,b18,b0]) ⟨[(128,0xb2b004e2b238e5cda7c4a4c5909ca73439d7bbd8b4dbfe89af3434bbdafcc4b301edffd00294a6fa9d3ba8f3aa0298e9ec9804e2b23ee5c0a59c98340bcfebe89182a3c1049eda17c10001a7adcbc6b713ee21f9004fcf0011c1e7acd3db8bc79613a009f00004e8aaed8eb11483949ddc03b3f6e5ad8c04e2b256c683340d2e),(128,0xb7cf049ff615e40068cfd98794eff5f204cfba04879291f396d4baf3d0e4cc14c204ccc8dffb168c8ae9a603d60009b1f298ba948efb158a05cdcfa7ebe3cae132baa49a0fc20044abc5a0b4f5d3faaced343ac7b1e101f5b6ee1a8acfc7c7d101ddbd8c1d83b4c5accf049fa803e20003e90001a7b0abc6d914bc01b68cd58c),(44,0x286c1ceb148c1f5b867d29ba204e2b23b9eacb7998baf3402c183cfbb01e4dcc818d1cca5a4e6068d9013e3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 19 :=
  ⟨(5,6), r 5 6 ([b12,b0,b7,b21]) ⟨[(128,0xe900339214847dd48d9397e084e98f0134808d91e4cb90978004cbfa03bfb7f19cc211ca0cfbc6b294c4dda211ca1d96a2c59abd929805e15c9ee1049ef050cf148420bbcccdd6b8a994e1011582c09db6e3b61298208e94d6a39cc305adbc11f2d7abad8bb9a8efd1a201d7da8a73ae948c8da3efea01ddbcd4339214840d42),(117,0x585b8d2bd01a4fde62c8fd184c1bcf605d6f204c3839ab4eca5168b1f96a3fa0df603e90061f90038b4c784a6abbf049ef029c500079dec05d6f2318cef94ac0df63392148411f60021f9002ce297e8e3bb95d99d07af07cef0b5fb06ff8a12fb0012d2aebdc894cef401b9fd9206adf8ba0fe003)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 19 :=
  ⟨(2,13), r 2 13 ([b13,b14,b19,b15,b9]) ⟨[(128,0xf40d55820008cfbc954a119f88e11913fccfe7e482971d08fd95c1011faf003d81b7c4dbd006eed801aec1c387eb8f0fe857e30026eeafaa4a76bfe682ca8da9068aca17fd0030000189b0a0128a1fae002bc5a8f4eca3f8c78906eed8019bba001efca8f3dda98e804a03d1c0b5a60689fc018db9e987a7bb8b11bc34000d34),(92,0x8e70004d898c3a2958fb314c2249f8d94070d858eaf9dedce0d2f9c8cadc2968ad9881304f9f286baf397ccc5d407a402a6c5fbd6ec069fd91888a0a9cc014dbbfbcca4d5c30754fe0026828ed90b0db7accc860b0195dbea8d95e9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 19 :=
  ⟨(0,16), r 0 16 ([b11,b9,b8,b2,b6]) ⟨[(128,0xfb96ad4ac0b52cf79f9ac4d39acdab0297b6ad75f8a0cbccddfd05f7cb57c30005dfc6e705f7cb0eb9000699cdd4bba9f4b4ead9b84e3c97d8eda794df9afb4e02df91568489cf3c97b4ba97c3feaf820c9857bb0002f886e0faa216ed01ec8ae3c78205e518dcf380f4a0aa5684a0e3039bb2a2b9c416ed4391018fb0ee0d27),(128,0xb086fa9ac2ae4e03aa8cb0e3dad7bfb1cf16ed2aae0001b1820781039bb080bda02b84d5ac159cb585edeabac50297b6ad75f68eadb2a4ea01bd9b03e9aca9dc8d16ed0c018f82c62fc1df93f0a4e99abbb04e489bc7e28384caea9b0f0196d3e6a4c78cf82b82ecee0584dde7dff7e0e2c5bf4e02a8ad05f7cb119185f0e3b5),(98,0x2aab0057a39ca3b790c4d3d1d603cfde14f6a489d680df90018d9a882e89002ae9f0efc5c307cf439116ed01a7c99ecde6fbbe9db8d8b7152dc896ffe9e1fa8b89e4018da0aa0cba91dc889b9fb70781168ef4a094d0fd91dd8d878acd4e3dcbd7f7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 19 :=
  ⟨(2,12), r 2 12 ([b9,b3,b19,b8,b13,b20,b23,b11]) ⟨[(90,0x3d4f0ead8dcbbdbcc0d05a5fbcb9efbd1e0363bd6c5ba9e9b191c9e00330046c4dfe3feb53616d40003820001f1a20114930016d40011a300108588ad979f10b614cdd5e599c2128c27b481db9c36148f00148c00148b00094a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 19 :=
  ⟨(9,14), r 9 14 ([b17,b1,b5,b18,b10,b13,b16]) ⟨[(77,0xbc5000bd80005f5fbe98af1e2e7f30157eefccceeeee90784b802f382bbc4eb04cfbe2afa006d0009ebb287158e0cb70005dc0032e7000d95bde3e099e782d301f4a3c0079f8bb605a9920d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 19 :=
  ⟨(1,16), r 1 16 ([b16,b20,b24,b8,b21,b2,b1]) ⟨[(128,0x3db88c1b7f3f994caa0c5f3e40131fdc1bffb8ec8e3f0e9010dbffd85b1a410b82ac0003bf1c9e6e0ddd4e8ba010f94fcf8dab7f7cd9412840ad0c0fa4c04ace0dac4ffc8a4ff4c1583bdbb9780eccebd864c0fa98ed7f7edc5bd0f119dbf8dc1def2c2ab109a01f5f08bd14c08dc004dbad7a4c2c4c5191cc1defbaf010d2e),(128,0x4fcc60ddf9ce8d4eb8112d205a196e690cf13a00be7f8d9ebd8a6e3ffdd8603cfdc35d7003bf4ccd2d6d053a3961aacf4dc80ec0c9601bad4d0a003e74dbeb89faed4a04c54e7000b9bbe8589b3ffa2a9029aa6f10ac691b5cfeec2d11f100003aced0147e2c5e7d8a9b7a7be01e7b7cd06f3f387aef1b99cbd9d9201eed6bb),(91,0x5583c5d9938404b727c8000d8dc4bdb1c7c34c1ba0c4fdcdc889e1158a06e693edfb05d71d90aa85ace24c22e1d4f6920121f30001f4f59dadd6bdceb4ab0102870003d4e987f704fd941efc9dd3c198dccf010390cef4dba8d3b7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 19 :=
  ⟨(1,10), r 1 10 ([b1,b16,b15,b4,b19,b11]) ⟨[(128,0xbfb8eefc30fd811b9c89a0792dd02d5ace5de0b22a1c99f0b300001ebf44c0f83e4e9b38203e716f80005d39481a002a5da300001ebf44c16f80030a900188799a1adcfe6cae0bb8e1517fd0043ffe7bcfddc0f8a11ba82f93a0bae0011800016f80017d70017fd00439e1b038a00278e84faf9f29b4c02d2a908fe0a000901),(28,0x27c2002ec500469c8eb9e4b5f983dcee3a01d1eafea7dfb3f5c70bd1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 19 :=
  ⟨(1,8), r 1 8 ([b7,b24,b28,b27,b8,b17,b20,b16]) ⟨[(128,0x6c4944c27df0027d70011c0f4c34c10fb0001c3fd80b7c6b58ddaa7a405ba9b0bb00019d40002d2a909820bc100118fd197e9a0dea707e638c40006cbbe08b27ac4c3ab3e1f900017d9abc83e02abb38081dbd7e503ca9004bdebf9a59fc1ef90e8ddb003ca901ebcb9d383d60df221ac9bc9c43e01fbcdf6ff0298efcd0901),(128,0xa293018bcaaa2ae8e386d8e7bfcdb99380c805dcac05f89cfca7bdbf0df20383a4a8d7e2ee923e5f8ef1bc9591d055ca809b1f9c0038b90007c78cb4ecdf3e0af580c182839bf582994c21f10004f8a1ab0f08d8003e8d8b82d9cfcebfb5cc8b029aa7b101f587dbbabae583970fea0f8b8fa1feeb06b3bd07c8f49ccbc115a8),(17,0x13e4004584f7e0bcfb3e6efbd6b8b7bcfd)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 19 :=
  ⟨(1,4), r 1 4 ([b11,b29,b28]) ⟨[(128,0x98dfd8d8de1b3cf2f388b4b74607c8c38ec1e911f5028fc89ae3b70113fc0002d3cbb6fe86d8adec84d6a793b8c28112a235e80050a30c9607c8bc83ecb816d520a286fa92f2c54604000592a68e0113fa0013fed9c3ae94e1150187fbc4b3e9f3fbaeaced150bfcd9dbb64616cc0001d09ed8c48814a501a8bc93c0b101094c),(128,0x7e6d6f6a992b9cbc1d5018aedda018ff78d91a1e69fa7e7f404f68a13a69683df83ee0792dd0eced3c1ae829052f71ee1c390f4809c0bd124f200018292cbf2b6fdb9e1c0aec00bd102b99592bb81bbef8c95029aa7b104c2b6a9d3cfc8d3dca3ca01b1ff0189a6f2bfd58c0bd1270c962b8c869dd7c4ed14f1409a8db1dbc5),(14,0x3d90efff95b2e2c6acc1cf709ece)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 19 :=
  ⟨(0,9), r 0 9 ([b15,b21,b17,b24,b30,b11]) ⟨[(128,0xabe4df93ecdee917bb21ec999fb6ab833c289deccfd8cef58701a6870199f587c2c9f9d9b6bbe49f97bd4e1580f5a6f5b6f63c0486d0d8ab85dbbfb903cadc18afcbafeed984e6dceb139735d998d2e2d2fc04c907b0d9dc9d270484f2c8a784fca2f027121cfb9103d9a3e4fefdb1eebfda8a0c980787001dcf02910d079ec7),(128,0xc89af6920c9801a5cf81971795c31ab2ccc4cbd101b8f907b7f9feb2d99307cf05b9908ff7e5cfda9556f28117fed9c7c086b6ab2713d9b9b2c312cb03ae9bfbadda270782c986d1f9c9bf91cce7c7a8dd0c984ea4bf97b9f983db3c079ed8ce17bb2aac001facebecceb2bda8f48e0298d8b907d90002dafddd970fda11f8bb),(73,0x13e30054e50041f2a2bc4e10000e93c1d317bb028cf7a0a2f1f9dbc8a88512cb33a1818599f59b93abd79405ecf60b9db8f3dc9fe5e4c0a43c359dfab0aad0b5914e62ccdd8e27028f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 19 :=
  ⟨(10,14), r 10 14 ([b26,b18,b15,b4,b28,b13,b16]) ⟨[(50,0xbc5000bd80022890022fb0023a10021ea8f87e5e2b6e4049ffa2dfd006d0003e9a5fee787158e45e83a0c91000cdd000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 19 :=
  ⟨(0,8), r 0 8 ([b17,b31,b29,b21,b11]) ⟨[(128,0xd425049be885d1d9da07cf0c8ab59c97afd9c006bfbf288783d2029105a3af80273bebb796dd8211fd05d88e3e16d3a503ca9013dac981b20298efcd16e300090078dd3e05f5b099c786c5c5fc250deaa4bdefa9fed20794e5049be885d1d9da07cf13f3c981e6ed98cf4bef3bfda69aedb604c905a3af802705000956849599),(128,0x183d3f1dbbf8dbbe39d11fd0394b2aef3eaa782ea91c7cc8ed98ce3d517bb518ed8cf01f90ac20004e5dc3e04e8b5c0cdd603ca9047ada0ffdaac9ccaa6d2079ec715ac81f3cfdb0df21382bdc03e059498d80298efcd10d9aaf6c196c14e0691bbd6a2dcfcc9b3beac4e01bb8cdd59a313a0d2028f0ddca4d0baecb6c1b4b5),(38,0x40f40040f3003bc4ba4e22c892bcdfe9de998d3e06aae29096998cff9ca7de17bb01c291860d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 19 :=
  ⟨(9,16), r 9 16 ([b0,b30,b26,b6,b20,b28,b27,b24]) ⟨[(128,0x86d5b9fa14ca04b2a1c7f6b6a992a0ef159833d4c6c9deb8109a0289f6fc8e999fc6cbab012fbfd1fbfb9785d9c4f984abb0b592ff9c0134bccdf9b2feaa01f5b6fc0493c1f5ea8dc1fcdc83ae14ca02a69cc5fde0ddf6109a03c5daba938ece13fc12fb001698d4b1dcd7e094f013fc0180fef7d3109a4c9e86ffc9993c0d2e),(128,0xfebdfcc113ee0687b0e4ed82aad815fa8bb4ba16e10022e5000bbdc113ee28f7001aaebb8ffc3c0ac0006ebafeddba99ce9405c3fa01abd6d3aed89cdf3c019de4d28fee81dab4f5e68cfd0141f3f2b3ab86899384bedc9b8f17820eac8598acd8b0baaca7bafe0105dd9dffb9b1109a3e9d0015d39c91e604a08405e39ef5ee),(17,0xbb4000bc7001cb70002e4e9e7dafae3d1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 19 :=
  ⟨(8,16), r 8 16 ([b34,b0,b22,b29,b21,b17,b27,b24]) ⟨[(120,0xbb4000bc70027c3001281f3e0dff783e5f1950297a3e94cae00528ec28f8dd7a901d982dc02a7fcb688950783e62cae005bf5b3f6f1a2c9049fa843f3003cd8003cf2b3bb97b63e17ad0033eea8f914bc0ac000028efd01a583a013b2c8bbfae3b505dcac01ed87cad7aac40df201bb0008f681933e0d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 19 :=
  ⟨(5,16), r 5 16 ([b21,b22,b35,b34,b6,b10]) ⟨[(128,0x1bb0020fbafafa4049e8c17f00001fae9c5f813a00ccc0004a89fcae1c494a38b8b14f336f7e1b6e9a2f8a387e1ebc68baa0105a0c8ebcbe98e88d401a5ccb61ad90044b681baa3a3109a01ed9597f6c6dc06a5c20acbf48ad8ed9cb60df815e6000bf9eadcf3b7acd7df9d83b10fe2650002f1cfc8cabaeb440dab000d2e),(5,149233345253)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 19 :=
  ⟨(4,14), r 4 14 ([b18,b10,b12,b13,b0,b26,b21,b27,b30]) ⟨[(55,0x118d0011990015e60005ab90fe0dfa16fc0017c80018810018cd002dec3216fc0011e30017c80006dbf8f2320c910014b2006d000ce246)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 19 :=
  ⟨(7,16), r 7 16 ([b21,b34,b36,b10,b27,b24]) ⟨[(70,0xbb4000bc7001a8400049cd4b4ecbedde6c59f0df4269ed1c6bfd2ee98f4988fba97b80101f8aff6ad049b9801ed87c48e83c810ac23edbba2b6400c93000cdf000dab000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 19 :=
  ⟨(5,10), r 5 10 ([b17,b32,b4,b19,b1,b22,b24,b28]) ⟨[(128,0x44f4c1e4e69d3a650036ef95b1a3edf8b8445b990d10fb0021fc00179d84d1ad13650004cad0d9bddc96440bae0011800016f80017d70001b3f2e61b019bba82dae696a6c8fc169523b80001bb9ccb3a0b88bcf9b9dccaac84c64402a69aa89edd968d3a07cec9aab482dbf2fc11ab02ad92cbe0ddb1ef14b10008fe05000901),(128,0xced38303db04e691a3c79e82f3cd9d1a9bdabca35ba5dba0c0e5d997a5d50296dcc307efa2d43a1d000cbf80e2ff0708f199887ac90cbb85b1c9c8858edca0d3442e9f002bce81a8b9bed93a1ce5e8bbced4ecb0b5bafcc0fdc34444f587f1cbc30ab91ddf0b4f88e6820b08d2a8ad01f765007ae5a5a4c1f4442dc0002e9f00),(10,0x6a3c6eed884a9de3a63)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 19 :=
  ⟨(10,13), r 10 13 ([b32,b0,b18,b15,b39,b12,b20,b28,b1,b37,b23,b19]) ⟨[(128,0x44880001a6e60004a4b8a8e582f8c48e0b01d7b8abd190c8b5e93a32ec00019ccb808b8bfbae9a9c3a21f60073dc9fa1afc0010bd70021f60022d50023a10011d00012fb0009cacca90fd8019f3a21f60022890022850009bb004cfc001a9892c3f98a13fa23a10011e30012fb0036c9ecf9a90fd845e83a0a870001cc000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 19 :=
  ⟨(6,16), r 6 16 ([b21,b12,b22,b20,b34,b35,b11,b24]) ⟨[(124,0xbb40018c8b28801ebeddb39e5b6bfacfdbe8ba0da8e87158a03d3a691810744f3b1faa7aadad14202a6bcaa99b10b27c20001c8a4b3fc4205f7f31916d893d6a2b69f9d14f54499f28aead8e9c6eaaf14a914f499b2f2f205eead16cc0013ecd18cc1010ccc000cdf0027d70028a3002ba7005ddd96420dab000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b42 : CertifiedPair 19 :=
  ⟨(4,16), r 4 16 ([b21,b36,b38,b30,b41,b27]) ⟨[(73,0xbc7000ca6000cb90027d5002bbc0003cfada7b9b00dfa04ea93d7bbe4aea6e4109a01f5ebc68a049b9e05a990e6bfff97109a02a591a3f3de10b26f000189f291b8d9460dab000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b43 : CertifiedPair 19 :=
  ⟨(12,16), r 12 16 ([b34,b41,b36,b42,b27]) ⟨[(17,0xbc7000c80000c93000ca6000cdf000d2e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b44 : CertifiedPair 19 :=
  ⟨(8,13), r 8 13 ([b21,b34,b42,b30,b33,b14,b35,b29,b23,b7]) ⟨[(128,0xe9e314c2058fd8ebb93e1684fc8da0f782efb09c9fbb0f080002a7a6f59be4cfe7c1e8fe0128ecf6cf8ce9bad8d0e7017ca3000182ba000db7c380e88092b806ba8e078d0002bfa605c0f619a19190e8aa9a8698a9cef5f8e0b9c301338af199f8cc91c94ae3dfca0696e6edffc8e4b106a2ac28f9005ddd8e128a12fd000d34),(115,0xbb1002da2cff6989be8baf1e89703dac050a4005ba7e9c9b295b890db853e06dda1f7d7a516fa76efb4f7ad99fe0b35fe0008ad9ea2bbbaaabe1916d5007bde88a199edda16fa080007ef9bbd010bd70022870028e60050b70001d0c09d99d6128a338d00108ee904e6d406978bd89de0f9b0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b45 : CertifiedPair 19 :=
  ⟨(2,9), r 2 9 ([b19,b26,b31,b14,b23,b9,b13,b3]) ⟨[(128,0x45910013c4c785190d8bc5b8ffedf9a3da0bb82ef4ffb6e816df11a60002bc9e9da18efff297f1e9d1fb3c0682005bdb9908b207b490bb0fc10ec2a0b5e0b814a11b93b7989f8fe5afa33c30baf9f9aed3800ef513c4d2c0018a811ba2d4ff8fc9a88f02f7d52ef083bfe4972576c28a9bc7e9f3e1f00ef556d8dd13970901),(128,0x54fe0054fa000586d2ea98ea4a0d9ee991ee0d3eba0001c8d781e8a54a27f20002e3bae0f384f5f43c54fa000ac3d9c298db82914a48d413038baffde01301aeeee1a814a127f10005c5d0ddd99aef3c1ccfa6c5c1ee13d501899b039b05fd0005dda7b297c8088b3b8d9fcad88bb8e1b6999e13d56297d6f4bc3c68d2150bad),(59,0x11a60002e8a9d6e7bdb1ed06f6d91ddf0727ee0019dcadb3b8c0b3c592dd08813000019b8ae5c5d6a0a9aad03c27eb0020bb0b3bca004ee9a5d30b)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b46 : CertifiedPair 19 :=
  ⟨(6,10), r 6 10 ([b40,b32,b15,b4,b39,b28,b1]) ⟨[(23,0xbae000bc1000c8d000cb3000cd90012c20012c1000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b47 : CertifiedPair 19 :=
  ⟨(1,2), r 1 2 ([b25,b19,b45,b23,b13,b30,b20,b9,b14,b1]) ⟨[(118,0x229e00229c00229b001f0b27f10022a00013f60001879e9fb1fcec16c413f8001f13229f00229e0022980022970002d48a4a229e000bae0022980022970002d48a4a05fd0005fe000684000685002b16c40382000cf4b6e1a6b1c7ff4a03800006860033005706d606810006820006840057049e0901)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b48 : CertifiedPair 19 :=
  ⟨(5,12), r 5 12 ([b21,b17,b43,b44,b40,b29,b2,b14,b3,b25,b8]) ⟨[(128,0x2d97003385f4fff287015defee13a82287004f810012c1000ac3afc090dcdca14438b90001fab7e4999899f5cdb6ce978a03c7ef70ed0004dcaec9eb0106ecf5c3ee129a03d1a899c94428e30022fd12da12ea0038b90007ec86ed99a78a86fb0112f0e19c9705c0ee19aaf29f92d0afa3f64401839f3407d90045e80fd40d36),(74,0xbb0000bd60021f30022990043f300369e97f612da14e391ea90e1ebe490b2eba04403a986c7c9dfb3a8d5cd9ff907029d7ac901b981b28b0b65ef003d9880e7eca6838cbcf2444f8300)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b49 : CertifiedPair 19 :=
  ⟨(8,12), r 8 12 ([b44,b43,b48,b25,b47,b21,b27,b30,b8]) ⟨[(98,0xbb00051fc0007cf90f1a4f1dbc58e99ebd6b3cb029aa4ab19a98fc4e8da93c903d3ba2aca0015e60008b381e3edd384e304e98e0290a38cf4bdb990a2bdef05c89616dd0007ceb2f7ecb18aaab00102e1fe16fc0bd6000c8f0012ea0001a5000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b50 : CertifiedPair 19 :=
  ⟨(6,13), r 6 13 ([b12,b21,b22,b20,b46,b45,b40,b9,b7]) ⟨[(122,0xbb10063cde4e0f4efd3aba1cb5685cac57c0014ee8fb6cada1905e19ba8fbade7c981ff38d585b61ba3e804db9816d5001fc0a4a9d798af80eb9611f907ef9bbd0109b7004fa80012c100218e9cc3c6c5af9e8242229b001fff007c000188dac0128a27d70028a3002ba70026e5fd9ed74212fd000180000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b51 : CertifiedPair 19 :=
  ⟨(7,8), r 7 8 ([b49,b35,b38,b28,b17,b21,b42,b30,b11,b33,b29]) ⟨[(109,0xbac000bbf000bac0038b80038cb003ee20017d783d69abb05c6b404a8a183f1c6e1159a0ac20006f60006fa001612e427c30014f0a884d703b08d01a6d000409d97ce0783f604b9888bfdc2b512e40fa20033f70008eecbc3c1f59f05ddc802a78fd314cc129e00129a000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b52 : CertifiedPair 19 :=
  ⟨(6,9), r 6 9 ([b46,b22,b20,b21,b0,b23,b26,b34,b41,b31,b12,b9,b30,b16,b47]) ⟨[(128,0x83f6bbecdee7e4139118cf95faae14fb038a0007ef88dc0127d50022d10011f6000bbd000bd00008c6e498a505c6b26e89159809bb0027d70028a30016d10014e10002af9df8f0ea05c3fa05b3c14212b10012af006f829082b2aa83cc8f420bd70007d70007d90054e70055b3002ee2d7c895814202eecea2e10fda7c000d3c),(34,0x22850004fb81f89893f0c9f6b017824190ea840f02fe0007c8c6f6f7b81b4185ffd0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b53 : CertifiedPair 19 :=
  ⟨(5,8), r 5 8 ([b21,b34,b52,b31,b49,b44,b35,b51,b18]) ⟨[(62,0x9a8000cb100129e00129b00129a0016d10017c30023a7000df19efacef49212940dab0003bfba94dff00fda23b1c6efeac2b6ee10a822129443913c0d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b54 : CertifiedPair 19 :=
  ⟨(4,8), r 4 8 ([b11,b31,b7,b24,b51,b10,b48,b53,b42,b30,b29]) ⟨[(128,0x28910058de0f17d5000bb4000291c2a11722cb9fc2868db2b1b54621c7d9f3c698e60aec01c7a288adfa0281ae069686b3e013d910fa000bb10005cbdef30494bc06cff9c7ee09d01cc7c4ab92d9bc3e53e4af8dac098210fa000290f196f3ac8311f53da2d0e3ab83d8fcce943e21f500088eccb8028901bb89fe1f04000901),(128,0x9f80eedda184bce23e15b58accacf54ff10295b9fa98f8eac408cb6da5fb8aede68396f7f4dda14603a09450bf0295b6f4cdffdbd4099917000acef2cd070def90beaab107b319aaf4b787d8bdd94633be000194b984fa02df8c5b990b10fa0017af0004d0d29cc3c8deaed53e51cdded9d816d517b30004f18389d1f002df90),(7,9714185615376391)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b55 : CertifiedPair 19 :=
  ⟨(1,12), r 1 12 ([b21,b22,b43,b47,b45,b16,b27,b49,b8,b48,b28]) ⟨[(128,0x6b0006b5a60f1ba0c58acc98f49913a83bc0000ee9d80bb20c0008fd95c1010cc8002aca002ac800229b004489b496afa6d1940103a3bdb7cb94d8128c150007beb1c24c12ea0002908282a1a981e19abbe9128a45df003cd7a796c23403ce0044ffeb8aa28d91f99ceb07a6018083e796a5bebba40107d90030b80fd40d36),(87,0x2aca0001d9abc3d98cb0d89193f0ed0fea2ac40043e583bed8ecc3a5c0bb14da018796a992ffd6cb90d301150013da9dd3c14c5288002586f9d4ddf7ed0bd11191ae939aa6ff9e0c9646d6001191ae93a1b0ee8d0b08de)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b56 : CertifiedPair 19 :=
  ⟨(9,12), r 9 12 ([b21,b50,b22,b36,b43,b44,b10,b3,b26,b39,b37,b30,b25,b55]) ⟨[(70,0xbc3000bd60027d5002b810009a40009f400359bb4fdcdb7159227eb0028910009e00045ef13a812ea0052d40017ad0016b59894fecbea069ff60ca30007d90030b80fd40d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b57 : CertifiedPair 19 :=
  ⟨(7,12), r 7 12 ([b43,b56,b48,b54,b42,b30,b38,b10,b25,b55,b8]) ⟨[(53,0xbb0000bc3000bd6001a840028d30032f900479d004795002dfb00588b0055f5e9f4159223e8ae95ae400c8f000cdb0012ea000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b58 : CertifiedPair 19 :=
  ⟨(4,12), r 4 12 ([b21,b50,b43,b56,b57,b25,b55]) ⟨[(44,0xbc3000bd6000cb5000cdb0012ea001496dde381def2a8cb0f0de7c5f7f7b482010ca30007d9001a0fd40d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b59 : CertifiedPair 19 :=
  ⟨(12,13), r 12 13 ([b21,b52,b22,b36,b48,b42,b30,b55,b50,b53,b35,b58,b8,b43,b20]) ⟨[(128,0x91c20781b43b87a9d6c0b7c08740e2e8c401d78fb5cfc5a981c1c190f9013e9d004cef000199950005e4f3e4d106a2ac44c30003d0d699a0e0b006ba8e1aa6f598cf9caadbd88db99b80a986dbdff7010196ac001381b3afd2acfc4ae3dfca4d82004fe1000d8adba4c5d1f982e206a2ac28b90015908f8a95128a12fd000d34),(128,0x8fa3e1bb8d0f11ced8e5b9b1b2c6e585e80158baa4a005c0ee07d90030b50fd46a84b38adef9e5cba697a81704eafca3b9ff8af9e595aee0fb860152d40052cc0005a4fff2c7f19efcb801f5b6f42b960015e6003bd4d6a0f980b0edf204e6d417ad000ca30002f4b3fae7b2d414c20ca3000198c50001d8bcd3f3add093ece7),(88,0x54ed004499d6bffbc8ceedb1910f01bbebd69e8cd316fa46da000783eee4b7dcb190128a029281a0d097aac002cbf41081000c000ddbe1f5c10138cb003ee2003ede0006c1000ccc000488e7f1159009e3000e82dfb3afa7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b60 : CertifiedPair 19 :=
  ⟨(4,5), r 4 5 ([b53,b36,b48,b37,b34,b26,b29,b40,b21,b7,b18,b11,b20]) ⟨[(128,0xc0002ac2004ea78ae8eef7138d040002b6acf8c4890108f693e7178a11e50011e30004ee90a9f2930783fe03d00003d40021f90012fd0029890014c6cebd95e5980fe203d80050cf14d411e10003de98c591129a5280005bb10783fe03d00012af0012b1005a000cfbc6b294c4ddc5129a03d40003d80050cf14d411dd000d44),(1,42)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b61 : CertifiedPair 19 :=
  ⟨(8,9), r 8 9 ([b56,b21,b30,b34,b52,b22,b36,b17,b20,b55,b1,b31]) ⟨[(128,0xfcb5aca5d7bbeabfeb028dffc523eae4d0c992d687bee6d10298ca974f810004f3bf8683f2a4f4eba292012b960017ad000c9f0017f5e694b414ca0c9f0012b10003db98e69aa1f3ab8306a2b609c190ae8b94f8129449c100038ad7b69ff8aac2d9129409e68fb2e283b4e9b39706b7de07d90002dafddd970fda12ad000d3c),(63,0xbad000bad004c9d003ec2e8e304e9943ea50060fbe5a5aa17822da90017ad0023b5f79bbdfa06a2b60c9f000789002baaedeac7c004e4a62c129427c30044)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b62 : CertifiedPair 19 :=
  ⟨(4,13), r 4 13 ([b37,b21,b59,b40,b44,b61,b30,b11,b17,b42]) ⟨[(128,0xf0cae006a2be01a180dec2ebb4d597c8ef98910705c5abf1e0edd5c907b3249f8d940b27c20021f100019b8ab6e0a0d3a1e7c406a2be040001c290ec0127c20027d50037efbeaad093bf8f029298923fab001ab1cf8a959206a2ac44f9000ecec9c7a38990cd8a8795128a09e0000592a5ac460cef000d950012fd005a000d34),(33,0x4fd8001bbfe4ede0b5f6ec4602f4b4ce92cc16fa0400158b82d0c7010caab2a4f0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b63 : CertifiedPair 19 :=
  ⟨(5,13), r 5 13 ([b18,b21,b59,b40,b44,b50,b62,b23,b7]) ⟨[(28,0xbb1000bd7000bfd000ca3000cc9000cef000d950012fd006d000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b64 : CertifiedPair 19 :=
  ⟨(1,5), r 1 5 ([b17,b20,b28,b27,b30,b31,b63,b16,b47,b14,b18,b53,b7,b29,b36,b55]) ⟨[(128,0x49c2e5e1bcd44433c90018a79faaf9b2eb4427db000ba90022d90008de0002fe0013f60013f8001d00001976e6b3f9a7c3c1bd8c9206a703940055c78aec8cacd71b02fe0019d2006c000efcb0cc08ba0bad001482000494fcafd4fd1f03800019d40006a7a2079e27db000ea60005d8d9ecfee3068211c18cd34c05000001),(116,0x24f80024f40024f20044c70044bf0011e5dd84c591dc998385cecfc14424f00024ec0020bb0c9619c6001f9e0044c500190006f3a0bcb5f1afdd9dd0e8441fa00048b90b0ba9004abab38e91f1e044448c8aeff1ad1327d70011c0d4c54c0bb100230027b7b0ead9b2cdd8bfa1c2ae02ee9422d3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b65 : CertifiedPair 19 :=
  ⟨(1,13), r 1 13 ([b7,b28,b16,b50,b21,b59,b40,b44,b62,b23,b31,b64,b29,b30,b27,b47,b34]) ⟨[(128,0xf691cf1318b90023f30021002eb280dca93417a10021f50023f30002a7d5ab9fa7b6d63411830016fb0017a10017c70017ed0018930018b90023f300210006c1c23417c7003399b3b5dfc0e8c88beecbe9a591d1128a2b848ce4e5fad904d89c21006eab84f8b2da340bb10028b2b2c8849a0ae208d8007ac6afd8230d000901),(121,0x17c70017ed0050a1f783a087c3029aa7b145930023001b9ee7dafaf2e8830792dd23f3006e9cad9cef893427df002ac40025e1e2900b27db0005bfb1c3f2e394addea985347caecf86e88e98d6dcddb202bff41500584c08de0013f60013f70013fa00180004f8bc910f16fb0008dc0001d8ccceadfcefffeb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b66 : CertifiedPair 19 :=
  ⟨(0,1), r 0 1 ([b27,b65,b55,b28,b15,b7,b21,b62,b61,b8,b17,b29,b64,b30]) ⟨[(113,0x380000381000384002aac0057c300319a0002b3bde0d1b405e0b754f10054ee000db38c93ffd9e4f7924c1a8a00109400068bc0e30194ff57c4002681a2fe8ff8ef93948806b301a0ca9ad6e7d2a1ed568489cf0fc20003e7fcd65ee13387029ab39b038600038800038900038c000027)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b67 : CertifiedPair 19 :=
  ⟨(4,9), r 4 9 ([b56,b60,b54,b63,b42,b30,b11,b26,b34,b52,b45,b55,b65]) ⟨[(90,0x2283003bbd0050930b03db97afb1f7ba9a825ca102fbccf7cbe2ecdea111f55eb0e2a8af83bbf014fb0388000400108ed19f010bd30009a7000c9f0012b10012af0027c20027d5002b830022d8001fd70051001b4612ad000d3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b68 : CertifiedPair 19 :=
  ⟨(5,9), r 5 9 ([b17,b63,b52,b64,b56,b7,b26,b34,b60,b53,b45,b31,b61,b36,b22,b62,b67,b65]) ⟨[(128,0x688bf94ceafcddaddc0fc1928ad0017e90021f5002dbf0018b895c4c3f6921918b895c4c3f68a1967000016df4fe80003c996fee3eb3c01e193b2b9ecfce91b0798c3aca3f9d088bad40181b0cc510001abe1f69bd7c78813db23a70023a5000bb10023a3000d8bc39eec3c22840017c30028aa007ddcdbbb91f24405000001),(128,0x4fe80065007ae5a5a4c29744179d004fe8000ffcabc3e1c9a2f64417a10011bb93d3d3c091e4c23c4fe80001e39387bd8684874451000b0d10fb0020bceca8b7c84455ba000586d2a8bced44650075f599c5b3abdf4401f2e0ba96a29e894401c29186130bad00138ff2a0e8d1e89cffa399194591001ca1bb92ce9ec4cf19),(128,0x1b383fbb3e803db22840032fa00650025e9d0fdf9a5a94445930045910016e800458f000cb9e1e4b8d4ceefbac3f73c180001c28eaa074fcad2f07ac902b1afd2d72af7b72e8b0045910063d6ffaa823c08ca86f3e6d0988acebbbfb2c4edc0843c21fcbbb929be9701c28eaa0b03c2aed490b50b03cfad848fde01f722bd),(17,0x44a9002de900069c9eed95bbf2a1f83c51)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b69 : CertifiedPair 19 :=
  ⟨(1,9), r 1 9 ([b66,b47,b64,b29,b16,b27,b7,b20,b55,b17,b28,b34,b45,b31,b61,b26,b65,b58,b56,b52,b30,b12,b68]) ⟨[(128,0x188e9002f8fafa8eee299bb1918003cd585a09b018dc901f586c7e5c2d3a4d95e8517e90021f50030dbcdd5f9f20180d4c8449097f8f1d302fb9e1b000016df16f70023a7004cf2dab79ea5f0ba89a70fda1d0002c8add0cb903c10fb000388000382000bb10019d4005709ce038a0003840003810002fe005708b201000901),(94,0x10f70019c6001feb0013f8001fa30009bb0004f8bc910b08de0013f6002e8b00459300458f0016e39f9884c0e8fa3c099300180004f8bc910f27de0008dc0019c6001f9b0003980004f8bc91130bad003bbe0004b0bc8bf9fd9f4c27dd00)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b70 : CertifiedPair 19 :=
  ⟨(9,13), r 9 13 ([b26,b21,b59,b40,b44,b50,b62,b23,b65,b7]) ⟨[(32,0xbb1000bc4000bd7000bfd000ca3000cc9000cef000d950012fd0001b9000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 19 (initialMask 19) :=
  compose c 362 ⟨[(2,1)],[(91,0x240820220a2080484890251)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩,⟨_,b42.property⟩,⟨_,b43.property⟩,⟨_,b44.property⟩,⟨_,b45.property⟩,⟨_,b46.property⟩,⟨_,b47.property⟩,⟨_,b48.property⟩,⟨_,b49.property⟩,⟨_,b50.property⟩,⟨_,b51.property⟩,⟨_,b52.property⟩,⟨_,b53.property⟩,⟨_,b54.property⟩,⟨_,b55.property⟩,⟨_,b56.property⟩,⟨_,b57.property⟩,⟨_,b58.property⟩,⟨_,b59.property⟩,⟨_,b60.property⟩,⟨_,b61.property⟩,⟨_,b62.property⟩,⟨_,b63.property⟩,⟨_,b64.property⟩,⟨_,b65.property⟩,⟨_,b66.property⟩,⟨_,b67.property⟩,⟨_,b68.property⟩,⟨_,b69.property⟩,⟨_,b70.property⟩]) (by decide +kernel)

end Order19

namespace Order20

def c : ProgramCuts.Config 20 Trace :=
  ⟨ChordWindows.pruner 20, readVarNode, Rotations.oracle 20, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 20 (RebaseStream.seed 20 i j)

theorem r (i j : Nat) (b : PairBank 20) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 401 (RebaseStream.seed 20 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 401 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 20 :=
  ⟨(14,15), r 14 15 ([]) ⟨[(128,0x70889ea78f9aeba6188135c6f59bc3cac404f2a613c3b4d69fa38a169817acc8e1bfe8e8a201c8b3d816b5b3cdc296f806f39a30b510b86ffdedabba9287f518810386afc48293f5e404f1d46f999184819d9d8f15c6338fb0f5d0f5f2d5a6f506d8f83de310b813c3a4e895ad8418816f99dae8d7889adf14f43de710b80d34),(64,0x19786d9c30d8b0180e0a3eb0d8b16cdd30d8b08f6a3fe19a108dbfee29dcadc8b90188125eab4bb8399d601c8cdfa7fd692e7badcb2ae078dbc01a5cf9310b8)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 20 :=
  ⟨(0,11), r 0 11 ([]) ⟨[(128,0xb516a023c49ab9a3a7f5f389ccc65201c3e18a9689982901edbec215bb1ea080a9d9df19f901d8848082dcf184bd75e4930dedf3b1fdc6a4a614fc02d9ed08b4c9068ac0c98c04968e11c3f2d3f9d19783f2f6f79a52079f8bba19f913bee8a4b9fa92c49cb90dba099de1a6bed3fbb8d55202bea9938f9a04968e0b10be0d3c),(128,0xd308b4c9079efbb001acb7f60a8ad8bbdae9a808a9d505d7ccb69d19f9059b96a68b84bcecc05204a9c3d794eab7a28fb518e8019d19f91882b3c7f7c0d28006dd01fc97290cf7fdf0c1cecad09c58f788d903ccbb88dae603ee9f2885c7f110be01fc8808b4c908a6efef979be8a902d8f899359f82e104968e05f89afdd7fa),(32,0x2d6e188e1c8afb4a6abe319ba0f99cdc5b886cea78a379fa6f2018fb4d1def6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 20 :=
  ⟨(0,7), r 0 7 ([b1]) ⟨[(128,0xec86e718f001a6f495f9bffcff6995ba0ddbe1e7a50dba60fb0006caf6fde1f35201d7f4c5a48ef898b619f950b0a0fdf0af8303ebd706cbbda69aafd219f902d1c8eababedd925201fb9bc58401acbcca5f8ce5d6f6d99f870dba0188d0c7c0f5acb7eab9292096e3a6efc695eaf00485f905d7d691e4f9c901acbcca0d12f3),(128,0xb0dea0fabd9e19f932f9869fe2f30886d326e5fd9ee55203add68396fab002ce8b12e0c4f0f7e9ed06f09c4596e398f1bdefff9e5226e59990b40dba01b4e697de89f3ac82caeb912906cc81c89f88884c7fbcaea318f006cafba5c5c40886d30f82c9c49ed7c0c193049ae20ee0f4b44401e5caa4a2bf01969d01b880bd9d94),(38,0x4a8e6b2dde1059e8c24d2ebe796d2e9f1c019f90190cee989a4822901feda01969d2bd4a494)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 20 :=
  ⟨(0,15), r 0 15 ([b0]) ⟨[(128,0xf799bd2938819f9801cff102c79fddc1ae9efbeabcbba82906b897959ebda5866ebbc0f505b299cedf19f908a883ede2afa8a36ebbc0f517809bd899ec8aa9c3b4993e07efd09c3406fad7b81281e0fb82489db4946ebbc0f50681f09ae992bcebdab0c50dba0bcaceade2ec93ae019bad20e2aee9cb292dec340ee7000d1883),(120,0x26b3d6e9d8adef3426b3e3dd95ca94341c8089b8a4b18d340286290499fafce997d0293be38b86b7aa3405bea719f910fef3b0c2290986d3819119f9379da0a1fae9cbf487fe9501acbcca2ecfcdedca84d389fbdbcc11f9d6e0a21ba7000ed9daca3401bae9d6c3b4aa23b283cec51ba7002de43434f58d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 20 :=
  ⟨(3,8), r 3 8 ([b3,b1]) ⟨[(128,0xdf44ef000195c386fe421eb0aca1f6fae8e1d511cb068184c2e8a3989caf420db2cc07ab8e0e9295b39813e820d8aab4f4bb9008b4b502c6f295d4ec82158c05ded397fb9516f82de08d9cedf9e89513bb26e0b606a5e406febf11e832d6ecd0425dd8aaef65bdc688049af182b8fd954207d5baf3c7b705a6b01915de0ce24c),(128,0x1e1e61a9c07adf0c0f0d8420497a7bb96a8d5ddd6c9421ffd839c075fc6b5df1a9c07cecfe0d89ab0adb91a9205dcb6d89815ab05dedca8f0dc04d720a1aab3cbfba59813bb20d891f0b1ea8116d52ce7abf7bcc5d3e8ef8414e534c98888a4c94206d58a8180dbe54205d68185efb05248ba0102a69aa89a94c28402d4e4),(10,0x2baae8dc84b10cf322bb)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 20 :=
  ⟨(0,3), r 0 3 ([b4,b2]) ⟨[(128,0xacb2f61e80a294cbed290a938611f24400266ce9b6f936d8d68ba4520ac489d2c8379f9d9e02e68410ab3eaec7cb8452208bc2c0c887d38390ac6cd0e78906b0e9a586b7b284698be647f7000af3beb5520bdda8ca10ab13a4001e96bbc6a7d3ee52018ff3faa380fa379f9d9e04f784f9fb5227e7b2cf2901c2b6b310ab0d4c),(93,0xaf9cd81523eaec7cafa520689e9b3fe5253b604918e49f4b1b3eb520598c4f08ebcedacb5fe05d599ba8cfa2ee4d39b9aa6297edda3c110ce0004918e0592faaea5520ac489d2c801acb2f62c8e87f5a8dcbe8085a35202ada5a9a001)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 20 :=
  ⟨(0,5), r 0 5 ([b2]) ⟨[(128,0xa1c0bfa897c08ad8d38f294fefc8c25209cdd4caf396a8d9c0ce19f92d8c87919db0d0f88a9a0dba62fcc5c4bc08b4c902b3c288bffb049ae201b7a1dbc8b1a6cea7f3e803d09118d7a6b480fad80dba05e2eb483ba2c3aebbf95206c6ccc39db64836a081c2480aad98a5eb01afbdf601b1f998fba8b7b6049ae225290d11cf),(128,0x359581b5b6de523289e6b2c881f1f8e25243dfa4b8b110ca0c8adc96feb6cfb7830dba05c1804801f3dad5c8bafdd1075fa6bcb560b549dbfab08c88d2a289f919f904eeccfcdffdaceffbeb5205b3cf0dba138f8be6f0ff969b01acb49607ecd4909c8e4803d8a2a1f35203bb868efa98fb520294acc04805b3cf049ae205),(68,0x2bedbd2b19fbff6379f9ebe39d7eb859496849e92480ecffb8bd7ab8be9029f0a95beace1c4ab294edc86e3aec221d39f1e89b39af4b2cfeacbfd22d2c1e45f60b560f7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 20 :=
  ⟨(0,13), r 0 13 ([]) ⟨[(128,0x5223bf9cf68d0f9607b9b496e3029f02d9ed08b4c92ec3f8b5dcbfdceeca08b4c90eb4cffc81a38498d8b88ac52946f8abd5c1bd019a8917c6cac3f2ac89955208daf3cbb982fc802907ad99c416df0596a9c992029f05bec986cb2905cef4f09ea619f93fd8f3029f10bbc7290182caf784a6d0ee8423b28481e50b0f960d38),(128,0x8b4c902c595a1bdf9b2ffe88308b4c909e68bafe28f98da9f965249b7ffa3e5cfc4520feaf88cc7852902f1c0f0ddfaf50dba05a9b8d695a882c2a32901d683a09a8cc5c9b82937e1bcd316df02c1f6f1d19016df01a09af180c4cd8e9f6ebbf49502d9ed0497ae05c4f5c9c8fa9ef3d0d919f901f9a8dabec38dee86aab5be),(97,0x2c997d9b9d1b216df06f8fe0497ae20e1ccc5a192af5201e19b83bec919f974d6ede597aedbea19f945ecf4ec8adba2b2068b018af8bcd1a2d884945201fc972905ed8591beb7caacecf0feb9881892018fb5cf9784c30497ae02899bdeaabcfa)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 20 :=
  ⟨(8,11), r 8 11 ([b1,b4]) ⟨[(128,0x102ee8a94ec0284af8818ca8e9bbcd5aa94d2c89c9c07fcac10ffaff4928f048fb506c2e7aee68d06de940cf4c8b7fde4bbe39016a002d9f03c1d8f82c4938a8e8d8b138c0199a5bae4dba207b08e13c5f18383cfb6b680e1a318e81ee6d5b484839ea1138c03f4cdc2f7e9b3e3b5cbd016a006acb19010be02d9f03c08f242),(128,0x13a40004f6ef99bfc093a83c0fe997b4dafcc5cc02d4d3851bbedef88a93dddece9302d8cb8b62e6d1f3a289fbc5b802ceecf202a5e69fa998d6c4068db20bfaa88406de94198b001a90adfff685ebd1071edd89deabe9fca40d04cd83d796e3e191d2ced0a58fa718e802f7cbfb84a8ada68cf49816d544c1ee919982eeb9f1),(119,0x3d6cc9ad801ab8a8269f6e1c8c5f788a8a6ddbbbec604a7ba50fb9da5caa0ee3c0d99d29ea084a00daa43b483b2b00cab02a69cc5fec2adb80daa04bb800cfd198b00029ecaa684caaccaa6f08c810105e7fed1d5aae3f518e815cbbad7e3bcd2830292c2e014d4979cf4a08b89068db22084e1808f3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 20 :=
  ⟨(1,8), r 1 8 ([b1,b8,b4,b6]) ⟨[(128,0xc20d27bfb583f1d089422efb0009a196caa0e3e415b50783f4c49edeb18a089a09a196b5eae9bb14e548ba0160fb003de0fd95a58f91f609f341f297a70121a284f9c2fbf906dfc601f1e7f7a0c38ccc9fa0e29b0107dcde9bfd9e02928fd402addc029ac4c61de8fe9eed89d2e4cfcde602928fd401b6b704f3941917860950),(128,0x9cf9e4a49681960101bb87af11a412eb0001a087c2c0fdc2fca306a39c08f3c2b3bb8a87d868ae88cc40add3d29ce4fbfe05fb48bcedd0dfe1a1fff315b504bbb1a985fd0103ccbcec8a8711e80f82c5d2acd4b805c3e031f3ddca14b0018ca9adf69dd918ec004219c4002ef1f68ebcaa159026eb00078fb0f24202e8e2f4a9),(82,0x15f50003c291b4a3b4f89bfdfcec0db8179da5b1c106a0eb0189a7c2babca30cef3e9fe0f3e5fee74222c6caa2eeafc1b0a8d6d29fb04208cfe9b8049ae00298b3ea6df991fb01a0f9d5b3af90d290010b94)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 20 :=
  ⟨(3,7), r 3 7 ([b4,b0,b8]) ⟨[(128,0xdb9e8408c70002bdc8afe0fc05be8202b3ed8aa2919cbe9a03ad85fac9aeda08f6dc85d2a0c305a3e0148b0030a9138e369cb5d597aae9f5ca50da8f8a02cda3c7a1948cf513e80fdccad94c01f5bf8fccacc487138e17cdf49e94e1138e06abfdef068dba08c70006abf89605bed402bdca9281d105a4b2018813e044000d44),(128,0x14b9ffd8f710c6019dbf85d6ddf0a95bbd888a0df484ae978d9e16b059c6c5ecf94c08c700039196cafcde9bcae10705b5baf08bac9e87e50150b8e68aab88831d86e0ae860d8df7f484a1138e0a98d406a59414b9f7f9cd119815b7db82c38fa80795ae82fb9618fdffc49ba283fed98602b0b2dcafa09c09b287c69520ca),(116,0x26d2a0d380ceceedc494e401fbe2cc17f3a0eac9cca1b88cfadf028497be05fee1ba88cf07e4e201cdb0d590899dfef58306c0902be4d4e3e3cffc8101d9b99801e5e8a88fdcea9a078ef60199cadad311f244bceaaf10c637dea6888fa9c49cb102bce8de01c8df8e869b13e82ca400224c1aab)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 20 :=
  ⟨(0,17), r 0 17 ([b6,b9]) ⟨[(128,0x8cf2d2c7b3d7a5e102cf8ae74ad18ccfe28de1b301aef18601f6f8f1ee84ebfa01d1951cf6b3b0c6d001becb01bbded0e2d1bd688d439119a71ab8bbafdf8b01af8ad608a883ede2afa8a301af8ad607ad99c419a703a8bc9584c78680d5874a8df2c0049abaa7d1c6af19a73bf0d9e2b0ca19a707d5c0d78cb301acbcca0d29),(128,0xf501bf9d1288b0b9d6cca2be19a720fbafaef60ae0a2cb16b8bb8889a99196fb82fff2b85201fa87a19cda93befea7f102d7a5b7489de7aa19a707ad99c402d5b98544b587a8968ae6de1cc1fb03f7f99ec9c3f8d0e05225eefbe7e4d0c003a3a503fbd0a9c98999ba8f8eab86ce9a88ab6ebb8dd53ed6c8a4c5a8b2a15206ef),(128,0x1acbcca7ed9fddcfebed7ffc78bf6cef0bace9a02d4bf0196a6d3dbd7efdd52188689f5bbbf98db9d0dba03ac001ab1e3edc2ca523ed6d2dae1ddcdaa521cf6b3b0c6d06ebb8dd52cffb9c9e4ebd301aebde6489de7aa688d07ad99c419a72ef5000188bce0f1ffd2cbf19f01aed7b602d8ffcaf0fcf61addf301bbdeca97af),(90,0x5efefbedb06ada304e18b8fdb8158f3c9c525c59ba89ac64012a6ea9cdba8a10285d94b979394b1b1e9f002d5b985439119a7079cedf1c4845215d3f09f988dceda0dba56aecdb4bdd9abae8a9801aea49601ace6ba9dc8a697)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 20 :=
  ⟨(8,15), r 8 15 ([b8,b3,b6,b4,b1]) ⟨[(128,0x6dfb801fe83edf2e2e216f81fbef8a0b8b5bfa2affdc302ad99aa32a99cdaf1fec1f0b818e010fb0005aba1d33455e8d9d0a9c506de94198f001099cab3a0e706acdc39cb0034b7bb8fddb806a4c004cffcc9c610c425cf005fbda0b40284a9ac5ef78f89fbb3f48b10c40adb0075f7eb98aeabbd13d02dec34179b000ce242),(61,0x1e8dddced4d4f9d1f9a60daa09ccdde4b2f3edd0efb51a9207e2c494b50cab5deb0032faa5c108a7cd04bb800cfd13a40012e50001cdc6c7e9f9b0efd4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 20 :=
  ⟨(7,8), r 7 8 ([b8,b12,b11,b9,b1,b6]) ⟨[(128,0x6ffaf6d7c9b9e293aee602d790d557c5004cc7f49c9a0142b3c2c683b5fa01c89ff608eecbc3a184b306dfb80696eaf7ce16f806ab004ec8edc80fa006bc0019ba86c38492a5d9f70113ebe9d0ccddf8cdacd7a307acaa02bdcad3d8aa0fa004bb0025d10004dec690dac804f1923aa5f6ee0fa033921584148f00148b000d42),(50,0x8cefd07059be5adc9f302d5b8f107d6f1f0aa8c04a7ba0cdc0007cb0057cb0004e8aed5c9dc5be330ca0cfd0cdc002be500)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 20 :=
  ⟨(14,17), r 14 17 ([b13,b8,b2,b0,b6,b11]) ⟨[(128,0x94ccf48b029ce3f80294a6fa9d4b8ce2dc0298e9ec9805bcd03ee5c0a59c98364299dd8488f5fd83e904f1d01a940001a7adcbc6b715c205ebd5d0aee408a6fb10a0e4f2978bdec3b29d07ac965f8b001690f6d2f49ff014a402d6e99ed1b505bcd0149ff3f0cb362cf4001bb69c87b6f5b81ac89daefc0381c9d5d814f00d30),(128,0xa387cc50ffdc05bcd044abc5a0b4f5d3faaced363ac7b1e102a5b3de1a8acfc7c7d10289d9f001a5a8b69f9be2bf04f2a204a4000ac3f49fc802ffdcad94b69c03a584fc8aa79cbe04f1d03e92a9b08715c201a7b0abc6d916942be70001b68cd58cb2b005bcd038e5cda7c4a4c5909ca73639d7bbd8b4dbfe89af3602aae9f2),(128,0xceb15b9c85da67d29ba205bcd03b9eacb7998baf3602c183cfbb02928fb418d1cca5a4e606f98a13e3b7cf04f2f418970068cfd98794eff5f205a7b81fa70004879291f396d4baf3d0e4cc169a04ccc8dffb1d9bfdefaa028fd4e39681e28cd2c804f2a218caeed597169409b1f298ba948efb16e60581a3aceca1d2e1f7a240),(9,0xcd1002be5000286c1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 20 :=
  ⟨(10,11), r 10 11 ([b0,b8,b13,b1,b2,b9]) ⟨[(128,0x1a97fec8d1e4a7d704f1dc01b2b6d3b213881a94000deb0017f4fa948015ce0deb0004bdfb8cdda5adc48d85078dc205ead5a510be05e6e9a6e9dca010be10d1b5e3e4a7c306f5ea14b9ffc3ca1388018fb9a8fcc3edf9119014e28fffe2e1e9b290abab010682e4ff9cb6dc07a8b60ee700088effad119007bfa5da13880d3c),(128,0x15accc9ef5dc05bdfc14e1de9e9cb4cd908de6eb0173b3138828ec001a940003f7dfd184e206f5ea0deb0004faef9a8cf1a805bdfc1dcab0fc9e80e5e2cbe7a34c0181bdb3c8f8ace218e838d2d8bb98a8d89dad9da2a802a3a9fe37c0cbff05a3da1713882be7001aab0040d0e1e0f4c48205a3da05e7b3e3f5e31388198b00),(40,0xccb000ccb002f8c0002d2b9fc8c8cffe0c601c8b6a8329c001a940001c3c984b2d306f5ea0deb00)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 20 :=
  ⟨(5,8), r 5 8 ([b12,b14,b13,b4,b0,b7,b3,b6]) ⟨[(128,0xdbffd59f94d09501069fe1df94b6a69a16a419420bd7000bd90027e90003f783de8b4227c5deebff119c2b93eeb8ce9ac219e519c40002bcf0d3bbcbd19014b60188ef0fa01a9b8fcd04edf60184afb899c2e2a111e819421a940027e90003b2be86e2d50fa026ef0040e896899aa1fa89c34002ece514b067a6b5aa420ce248),(128,0x89f9525c5000794d9c9eaca94b9add3cf17f532cd9afba8ecb914df01ff87f7fa888f42078294860112ef000bd70002e095b29203f303c9859feeaf071183d8d1a90187a1029299c9eaab0bcf03cda3d6a5919ffac60b1bbdbaead6930b01eaed8ef702830584ed0d4b8d0003f7c2ce86b4b7b1c303b315fabaff8da6250c8a),(22,0x12e5002aeaa8c1f4f5a2f08ed04205b7a7b19c8dafcc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 20 :=
  ⟨(0,9), r 0 9 ([b11,b5,b7]) ⟨[(128,0xf2d5b0df83b5e9a7d88029458eefb8de880494ee169dc3bdd9b801afbdf609ed96bc06d5fa2f81002efd000cc582d5ffd1ddb8400f99d2dfd1a3afd68c14972ef30005b3bb522d9ac8a6bce1a0caa79d01acbcca110001fc8819f901efe58af3d3f5d301d1e7059b97dc82b2cdb4b95201aca9f99740110001fc8b19f9090dba),(128,0xae82b8d9879c01acbcca56aebbcbb5fdd2df93ca379fa6f276d6adace0c299295f01cc852f81004eb28cfed692c2e00494ee058fa0f3b1eba452119ce680c4029f1997cbb48c293bf0d7dd8ddb03a3f705c0ee18ec01e19b82a4e719f9078dd19efeddc6aeedadb1402ab5fa96c0db19f905a3df902955f6e29bc4e6f25232b8),(128,0x888a01acc89607a3b892dfc7149709c99cb5f68ac002d8e5ad06f781f8fd0ce82087f7e2e68bb8f2cf08b4c926f08ec4bfc501acc89622b30004f8dca50705ebd3abfb0f9e3cd8aecebc8f4049ddc3a995cefb4007c8feba8a68df110001dcd7da19f95fc7c780e5522385049ae242f993e7c32901e3c8f8f3da1aeadb01ffd7),(5,302988444288)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 20 :=
  ⟨(7,15), r 7 15 ([b0,b12,b13,b2,b10,b6,b5,b3]) ⟨[(128,0xccb48144258fd8baaac9c50fa24b90fa9abf440cc70001b6eb15d835e516ea06a7000cc70012e1faa31d9bfdeedc1f8ab4e8c7d7f487070198e8e6b5f491aa960d7590b1f0c4d7e8a6fbecc8d0d1010194000195dc918bab80ab4423beeffba2cad3be9e9250afa2c010d1c2e0919b854401e9a7029bfbc60def000ee7000d34),(128,0x9e83d7aae2b54477b19385f9bb8006acdc03c597878dcb94cd077d83001ec1dff1cbd5f5fa89928116d302cfbe85e3818fbdd2dad4a94427d49693f283b49fc182ee01430007b4a39c18e02be50004c899fe9ce18f07fcf61e87a0f1a810c601ca8fdef6e44402c280b0f3f8a6880fa2018a83003681dab2f805dc8001ec92c9),(79,0xccf0006c6eafdade9bfd24401e5ac838be1eab1eba5c20281dc8e01afac86abaac9858190ab05a9b225ef9bb9ca81a001aaf5e007c0a2d1a0f6d001c7ed9a07f9f7cb90a1a1bcf10fa203d7eaf4ea)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 20 :=
  ⟨(3,15), r 3 15 ([b8,b1,b7,b5,b12,b10,b3,b6,b4]) ⟨[(128,0xcbba7849ba5cceaf9a3151d9ff1d3c2f6abf1a71f2be3b4e2dc94bffca3a1010acf899a4c028185dac9ddf78fea0702a48981a684ccd6f4a81706d4ed8485e799c4f0014b8b0001939ba1e1a4df10ce34bcd0919be412fe249e948cc3e0fb0704a68193b3b6d2d6dcc1ccb3c1014cab002492e6c5b612fe0ddec2ae8d4c0d34),(128,0xc4ecd205dc800199b9d5b1d1a3d611ec43004ae2cf874620c116ea0def002be30003f9afde919bf7fed7c98513d003edf2eed9a7f5a48e07e4e22bed0002aed0a888cb9df613d01091d9ae91b711f202b1ce91fdadcab8b9071cea9b848580a7838dcd8ab9f3b4e3011099c281a5af13d033c6f9cfa69913e827a496a49aeb07),(77,0x28d9e010ce28f3e28290cdbadedc9e13e802f5f498cdbc4c1fe30004dc9095a44c44001aa5aa9998c553aada9a11a5be9b02bebade25c50025cf0002d4e6d1c6ded5cb05a7bc25cd0001bbdebe)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 20 :=
  ⟨(6,7), r 6 7 ([b15,b14,b2,b18,b0,b9,b11,b17]) ⟨[(128,0xeb8101d8d3f604e3007edc8f8306a9d40cfbc6b294c4dda2138e2af90001b1c78cbf88dcb4a4d9f105a3e033da96ca138e50cf15d806a7001eb90014b30001e1fef08e92f88f8005a4b24ec995ae13e010baa39dc5f897ebcfcda7b913900fdfffd8e2a8fae9fcfcbf0289d9b405f3cfe5c3c2cad9f90282f4da339215d80d44),(128,0xd1006cc9000480b8ad9ac582e3ee04f1e62e89000191cc9588a6fee452f7b0de318cef94ac0fa2339215d813fb0001a5ec0047f4db9aa6fe99f5cf05c0cc19b89bb4d19e84b8af9e84f49e05c0cc07cef0b5fb07f7a415870012d2aebdc894cef401e0b5c206adf8ba119804ab0007d0fd9a15d806a7001899001590c6aefcdf),(50,0xcc70006a7000cc9000585b8d2bd01c7fdfe2c8fd184c1bcf606bdc025d10047a79dcddee3068fb21f96a3fa0fa204ab0025)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 20 :=
  ⟨(0,10), r 0 10 ([b1,b9,b17,b2,b5]) ⟨[(128,0xdf9da39dfdc2863e099d94cca586b4e1dec1f3b4292c9fe9cbd6a5aa6ebcc18504aebf8b01acb7a62efb0017fdb390c985b8fe02d8f89901a9dbdbc6c802d8f8991bb5c5d0f214e90484f2d0b7c0a088e53e47c08a9ae98b87d4b0d39c9a8414e901e68dff90e1f49192dfb2cf985202c992e982c404e701cfb319f9000495be),(128,0x19f9019fd9d9d9c1a5e7a49f3e030033be9dd2049ae22ef90002c8b7a9e2b5de86bdfb0dba2ef70005d7d09cabf08e5203d3e3e6d163cf0188c7948beba2e9a8883e070033be9ddf6ebcc18531b1eb8194dff3b6e5ddba5209000189fbe1d9db14e9168c0024ac81f0de929db0b02905b6dcc6e1ad94e19a19f9079ed8ce3e01),(128,0xcc0024cabb84bca6f2bdfa14e907fbd1a59fbb14e904a095b3c9de8e91b99681c88608b4c93bebb797909a01acbcca47fb00019df0e4c0feb5da97290cc58296b48385f814e90598c2d28bbb8bfcb98a3e07f7d5affcfcdebae33e3d968f97f0d9d1a4d7d408b4c901db8cb5c596f0a1e914e9000dba4ab4de8295c8b2dd82b8),(116,0x3b485c9fcbbf90dba0595bdbda5f18995daf11b07fccbfedbf4dcfeaa19990d8c99e7c619f947fb000599eb93d293df82e8c1c29db719f90de8ddf1ea97f8a7eb9e8614e904bda78ca9e0fce1bbdda9d33e06b694c5cb95e2e9049ae24591938ff3e6e1fcc5fa3e68a2f4edd4f4fbb5049ae23b)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 20 :=
  ⟨(0,8), r 0 8 ([b2,b17,b21,b8,b12,b13,b16,b4,b9,b3,b1,b11]) ⟨[(128,0x8fc193a3c8e6d28d08b4c901e2dbeee5c9290e92c080bf19f906b4948dd1f4cbdb13c540b9ace3aba5bdd68daa520f0005a3c1dc02d8f899199c0019c40019ec001a940060fa0001d8a8a091818defd70fa026ef0020cd958cbb84291b8fc3e4a796b508b4c926eb00090000422efa002ef9002ef7000acef6b9520002d79fd5),(128,0x4969a96d5eec2b3f7e494cb01acb68602dfd2b39bc5a7049ae230daee870ae2899b02dbfcb9a6f5da935231b1ef96a2b2d892f0d7cf01acbcca0cf7f38be6f7b585a75202ccbe13c5209dae98c6ffada9f39619f9090027c689f6d74203e9b0ebb1d9d0bfee18c5048aadc6990fa00b000ee1879501acb68627c5adcf291fb2),(46,0x22c10022ba0022b70001ec835226ef007bdaf5d084cc9e049ae226eb0002c999baeb427fe2eff2f69fce01acb686)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 20 :=
  ⟨(3,14), r 3 14 ([b19,b15,b10,b0]) ⟨[(128,0xc1f2d607e4e201aec1c387eb8f11a061b30001dd9af9aba84c76bfe682ca8da906f6b41ad30015ccaca992e1ef904c138585958d85ebd23c0189b0a013d211d0ad949be2b88f4c05ebace79dc6c4f49d889207e4e213e697c7f7b0df06908a02c286ddabb3b2bcca9b4c03d1c0b5a606f5e2018db9e987a7bb8b13804b000d36),(128,0xbc9cf805c18e2cf28eb880968a169a2fb30003c3aa86a7e8db4c12ecbcecc0810791a806fae4c4f7b4b314a459e6d3b0e302a5eb865efca69ee0bac49507e4e22fbb0001f7c5cbbd05be8a14dad2d18da0139603af94fff5fa13d2039482a0b79d91d114a404a9c2c9f9b406aaac3ebdee16b001c290f14c22f30036c2e4f1c6),(55,0x9f3000fc6ffbac0be11a001a8bca2fc9ccfe205a6ec4ed300049ac6c8df8d8c169a02f0acda8d90fd8ac8e605a6ec27e70001a8b6b8bc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 20 :=
  ⟨(6,17), r 6 17 ([b14,b20,b11,b17,b13,b16,b22]) ⟨[(128,0x848ccec6cdf7d2e0f9a094ec0d0cdcfc999bf7eddb9faca8ec92bdbe1b0bfad6aebca6c4dbfdf98fe00133c293b4f9f8dcedf29df701c8d4be47bede8304ede405c7bca196b0d3c011d601ed9597f6c6dc079480049efce99595cf9ecff90fa41899000bf9eadcf3b7acd7df9d83b1119a7f0002f1cfc8cabaeb460ee9000d30),(128,0x83c3bfcc9406acee0290d0ba938cd6a618f2019e8abad097a8dfcd8b96a9e005bf924abdeda7cb80cd9797d0149e2bf1003199000d97e8f30fa407fbbfe4a18aacb48007faaa02cda5cea280dec613e20199bab5c1b2f3b504f0ac56c8d8b3ade7dffde3db149e7f0009b9b5d980f4d1f7461690c5e489879598dc0702da9086),(125,0xcd10025c80026ac0026d40020efb4e28ce898a3a506a8a801bbded0e4a49a04f0fe04dffdcec2e1d9ada90114eeffaebaea4627d5b0d2b49e04f0ac0ddf9ce8d4e5a8149e01fae9c5f814f004b6a396a20b14f6dcc68bb3d3cfd1e019c4328900049daccdb69db7c699f2010680d9d3a7f9d1e5f402c7f38c0ff3dfe0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 20 :=
  ⟨(3,11), r 3 11 ([b0,b10,b23,b19,b8,b4,b5,b1]) ⟨[(128,0xb793e1898adccdc69101a9cb04d0fd869dd2f8b28a02908b7ca888b1ccfdf90108f6b9c34c2be3002fba001f8beb8f83ca06aa9c11fcfabcecbdbcd48816a00d840001bbd7c2afff06aa9c07d6f1eeaff416a007acf9bf4c0deb0009fb0006ea0001be98bf91c4d88acf078dc230b110be03d30008c70014b9ffa3a411900d3c),(128,0x158dbde8948fc2d885cd849889010380b7a48418a801c4c89aec95f3e84c01f4c89a19ba2caa00019b8b8499a8beb4bdea02bdd1de2caa0009b3eaa2aea2f2ddb681e4de8198015eaa004eb7df8c88a6c8e7078ef607c790fbc6f311f201c2c4809af18b9db8f40737cfb7ceedfcebcfe80ce225a3ebd89cb6f1bdaca0851711),(99,0xccb0003a0e0bbabe6c80495d91bbf99d3999d938e4c06d2d8e4bb01eaf8e851e30001ebd8a1e7b4e207e4e2018c9cafc898f24c08ecd6d6d7df91a1d9fbc9e5efb5d5016da6f0faeae3dd8fa49bab8d0138ea0022feb78f07ffc6019280a0b1b4e117)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 20 :=
  ⟨(11,14), r 11 14 ([b0,b18,b23,b16,b24,b10,b25]) ⟨[(128,0xbf07fbda0acb0003e9835af0c7fa019593c1c9c7d99b15ce1181af9fc9c9bae80751c4cb84eaa289d2eb88eda8cb0d1af8d9eef5b58ae2fd81d2fdcd012bde9485c8d2e63c359cbbabbb99169a028fd6c7beaff1ad01f9a28e02b1d0bfddf89bc5facd9ab6f496fc015bb7d5d1b79fa7cfe616a07ddcdc91a7b73c02a7000d36),(128,0xe9b6d79db9169a2fdc00069686d9a216ec38c793c189ebbeb6c715ce018ce399b1a5eba85af0c7fa05a6a2af829c9697bae1f13c5eaa005afdc5d2f1e5cdbbde3c0bb49eece1fdb29468d997b038b29a9ae3dbe08d97a43c2ae5d3f5f8f38d853c05cdcfd9adbe92d64b86e9da02a7f9f1c2fc02a5b3e40289f6be87afaeccb1),(128,0x880b80bcfdbd88affdb118e22ef5b995b23c0d8a0005f2918be9c3c707fcf85ba7ddf9e7f8e9dddc8b3c0ccdf1f791c48bf5efba02c4cce625c8cdb9a49eb0029ac4ac01b19504f2fa10e2c5cfb894e98a8ce016a05ee90001b98bc0d696dcac889cda16a02f5dd290a203accef8b1e983f1a9d8bb3c06a5d6e0dbd6c4f43c15),(78,0x1eddfabd1b6bcff9d04f4f014f9b186888d82a6d18318e226870045e9000196c700019bccc9e0de80fd18e20ac28dcd8bd2e0df16a0039196b49dac96939c04f4f04bc30032ca0005a0f3eb07b0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 20 :=
  ⟨(11,15), r 11 15 ([b26,b18,b25,b1,b15,b8,b19]) ⟨[(128,0xd3ba3c4b8b0010bcc8919dc190fc66a2a6f81ff2c39bc882d882d38b07e28219aafab2c2c082ab3c76d09ce4fef498db9868d997ae02e2bad48080938b94c6bec13c76c1f6f2f9adf002a5b3e22ae5dd97b2c5adf504f4f60696c105ddfe0196c7001f809fa98c18e84bc7003e9085b98b3c019b0007ef88dc16980b9a000d34),(128,0x88b6078d9b2ae0eef384f33c03ac97ba96bdaaf1abd91f01caa6dcdfa4f7bc01a9c30b0007b4a39c010d8b0025cb0001b095d8d6ad04f2f802e2d6c6d1a3cd8216ea26eb002793002dca0045e83c01b78a001dd89dcfd60718cdeabcad88bb4fb2dba2018a9dc3d5a8fdd8ba02beb28f019cab80d78acbd4014cd30004b7a1c8),(84,0xbb6ed8894a1eab0d8bf03f302b892e488e9070edd87d0cbc3c30d0d95c6cedfda9718e002c591d4fdc407dbfb01efe5f3fceda8e2019edfbf06abd0a707a7bb63b9c7a19adddeac9badbabeccf0d01503c6f4c7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 20 :=
  ⟨(3,13), r 3 13 ([b10,b4,b25,b6,b7,b19,b5,b17]) ⟨[(128,0xb1071fa30004fa8dcdc4ddc68ca00f18caefa3e7f780928a8bbdd90f249fff8801a9db4b890001c8dd89e6b9173d9bcce3add6ceade8af1d02bfd4d4f182c59238030004dd88d30116bb00198d000ac693b9bb828bb511f257c50013a400108588ad979f11f275aeadbff7fe8813d427b481db9c3816b70016b40016b300094c),(31,0x12e3007bf8d4f0dba38be19604c503eaa79ba1d9d19b88fdac3878ccf1a7f9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 20 :=
  ⟨(2,5), r 2 5 ([b6,b17,b9]) ⟨[(128,0xc969cabcccb81cd06d106c4944e06c1a4f391b7b3cf0b10bebd8596d5f2df8686ed1f01d7b9f9c5dce9c4ea480383e9da9299e3c84807b8c3cebeaec8a297e899e0e8abcfac86f71f018789ddc99c8512e92ef4a28a8b14df25c50001dbbce7c3aca3cc83483ce5baa9b3e84816ffecaafb928ee2cce72501f4b2e310f90901),(128,0xf3b0aa8befa89416cf01ceb1de8b98b0f94e078daad5481ca1bc87b9c4e7a515ff0c969a93eebb93d105fd12e9002ef5b8f2c14e0ba8cd9fc89695b788f015af018da09980b7e2a3af93fdf4c2a58092e7871d2b8c869dd78bf315af019d94e494fec4a015af02fceea59b91f294de80d61d2c90848fa6f5a5f8a1d1a0ba13b9),(128,0xdec19be59ccdb9d58502bdc280058dd2f9b0d6b9f7f0dfe98b02ebfe08f1f4b00d40beadf5fff8a30d0195a496b04e068eaab4ab8cb20d1a9ad44e4b9e94a3af0d0195a1e8f84e20af18b90cc5005ddbad8e4e4b8591c9e7b88f0b01f98be9ebab8ed6bd17ef44c0a2bbda9cfb8b048106d3cffca7f34e56f0e715f912e50001),(128,0xd34e5ab38dca4e02e8a9d6e7fdf3d206ebe501f4dafa0716e3a090c38fdbad4801e6d495e5ae95b74804cbab97eaaac619890694edd2b4c082c7f4cd579b0291b3cdfbc596dfdde2ed4818db87cdbc99dcedb5dedba908b5018cdec9c2b999a9cc90a383abe202ebfc0dd7bdf296b9a48ba207a48a0c0b1cac000187c0dce4a9),(17,0x48dc5b7b2e0cfafdb4e658ff7f3481a9a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 20 :=
  ⟨(5,17), r 5 17 ([b14,b24,b29,b16,b6,b2,b21]) ⟨[(128,0x9d91ce9097f9f6b4a6fc4802a3b7d1d1c7848ef9e001c79ac42fc9cdf68ed0e5c4b805da8634e4d88997db14f02c8d0009e59e04ede401d0acc6ecd6b88a8206d7e603cfada7b9b00fa6329bead6c2d4cdf1c1e711d601f5ebc68a04edfc05a990e6bfff9711d67bd9cbb1ffcda411ee01890002f1c0eb9feac2480ee9000d30),(128,0x8203f31691d8d8c7c9bfc8b8089f952ebbf0d283a18dfa05d28510d083d6c2a7a00701e5ce88efcbb382e6c79b0187a10ac2d2a9e690dd8a0b0280f9deceb8faa49f0b0280ffaddde0b5d7de02834dbbfbd0ecc8de0d2be50025c70005a69a9aa6d191c3c513bf05001888a0a9cc011cfc0008ad9dfa8081b78104f0fe22c4db),(95,0x26cca2b3cae7cb13e401a5a7a680fcb4b94811e58be3e0d0940692b614fae0ace8e397a2c9a113e4189ab8d9a0dce8b3482bea004596d4dbcf884801b2f6fca7eff601d8d6fa03aea1a18c9b83d987d106acd808f5feb718dc018c9aa4f1ca)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 20 :=
  ⟨(1,13), r 1 13 ([b14,b20,b24,b30,b29,b17,b9,b7,b28]) ⟨[(128,0xcb1305b3bbc5e2ae028a9c8e25c90009dd000ac693cba08ea1991b1888a0e1ef010db5000dc9003fbf000ea9d9c193c2da06f1f81dcf0f960cdffabdc4b8c19b0b23abf4e7af8e500dfde8c7e7c885ea0bc201caa8948589dbda010dfde8c7e7c885ea0bc203c595b49bdfb5f618cf0ddfc3e6e9dfae0108c9004391118c0d38),(128,0xd604e107c8bc83e19b230d0004dec481011cac002e890001bbdecdb9feeb04f1864b8ff4c78b85fe06c3962b86c6c897e2cde507abcc01e781ebe8ded704f0b409c39014a613da8fb5c914f84abaaea4f8ee9fa709873eca86d70b23c1818ecfeef7a30b26a19fb6efea5001f589fba8dce0e98e14a662c49ca099b9c0f2e3c2),(101,0xd89000d8be2fecdbb8c9b9f07a49501f49ef1a791ca90c7ca505580968f83c7ff02a48bc004bbb9e8f1a4f1d1b8ddefd4500199d1fad4e699e4a907dda7059ad89fc5fdf19b9781a8b8b5501ba0c6f4b1beb5ab169c368da3df099f04fb92b7939ac2f280)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 20 :=
  ⟨(10,15), r 10 15 ([b27,b12,b15,b16,b29,b6,b21,b19,b18,b3]) ⟨[(128,0x9b15f2b3d4ae83fd8be0b0ecdc890119cb004b0007b4a39d18e00d8b0025ca0002d0bdb79f83cbbdb5cbc2a18f05c3de01af850024eea698b783f9cbb789889e16ea25f5b29bd6d2979da29e18ea19850019ad0048dc0033fbbad816ea038de0ebf1cbe4a8b316ea02a6c0f2c0a40f9c01d30004dec1af3e0def000eab000d34),(60,0xccf000cfcc99fc0c1c283a8978f9a83b53e7789a2a1c1ff9704f4ee2bef0030db00308b000a9bc498e483fe05a9b241d7dabcfd8a075c8f8cd307f6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 20 :=
  ⟨(6,15), r 6 15 ([b0,b27,b12,b18,b20,b24,b3]) ⟨[(96,0xccf000badf8f38ff4f5fea9ba02a4cbac24cea090a2eecdd7d4d5e618f23cb90033bab8f1d2ddf3ef02a4cbac01ca8af5df960794802ce90002decba3a704edfa09c990e795b89311ec7f00058fd1c1c1460ddb000def000eab000ee7000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 20 :=
  ⟨(1,11), r 1 11 ([b26,b15,b9,b25,b31,b2,b20,b24,b1]) ⟨[(128,0xb0aec618e81aec8efada80ac01e2d9de018283db07faca0d87004581001aa5b9b0b2b1502ce90019ff0027c5b3e19916a025c7002f91004b978b85cee1fdff04f1dc04f6dbbedeadb7bdfba002ace4e009b1f706a9ca03d70017a4f1a0b7d5e6cbe2c3a2d016db018babc8a2b1ddffe88c011c00338715ce0e930014ca000d3c),(43,0xccb003a8a0005ecca9d6983ecf404a0d0cb8cf18b9294f0c0c4ab0132c70055f7b19e18e832c7001ab1d1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 20 :=
  ⟨(9,14), r 9 14 ([b14,b29,b30,b23,b0,b24,b27]) ⟨[(128,0x9700039bea96e69ddcaabdd001e2d8f2268a0008afefeaa8d7f19607f9de5e8d0061e500149fe3f3da870790d604cdbaa282eda6e3ca078e9857f1cea2adead807aaf80186dd0039e4daa2e79ebdaf9502c6eac2338af199f8cc91c95dfdcdb00696e6edffc8e4b10790d608ad9ec9bdf7aff404efe05ddd8e13d21589000d36),(128,0x90e1b4b9c3ea0d2fecfea0e1ccfcb099150db7aed7cd92f5c289168703d6fde18bce9f9dc4010b918ab2baefb7adb7d5de169a01ed87c48bfdca0f9e28b691bbdcad04efe001d0c09d99d613d204fadbadb9b380efe9d707e28401a7cd888e05c18e06978bd89de0f9b0e9e3169a058fd8ebb94036a28f85e5ebf001daa48031),(128,0xe214cb0025f3adb489e8ada3d5fa16a426c90004cffdaaaf0f9e12c880b6bfe5898d9ce3e0e907aaf80396e597959495aa18e212deb69b83fac7cd04efe021a9f7aad413d201f3ad82b2aeb5899881b1be16a203a5949396e689bdabc4c7fa93d19518e215eb99c89ebbda3e11c0f7a0400d8a000db19dcd9882071dc8b7b9c2),(84,0x1385fe19b40dfde6e18bf783ab0b02e4f6a3a4f0e7d5c0a3c88a0101ed87c48bcab40f9e02d0f3bb85c8bc8d402da2cff6989be8baf1e89702c7f2fc109fc196d3bbb0de859106acde06fba6abb9d6bde18dcf18)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 20 :=
  ⟨(2,17), r 2 17 ([b7,b26,b0,b27,b15,b20,b35,b29,b14,b9,b30,b11]) ⟨[(128,0xb9e513cc0ad0c0fa4e30db005bf6efebdd83df10d018970030da004488f0eb90b487eff6a5e1f2cc11a201d5ee9de3b48c898311f402d4b7b3dbfdb68911d60290d1fb96a0a6e207399efaa4d9edf5d598a29f9e9c0d04d7defabd82c59a9cdedf13b946cf9783b8f923328d0001bca8c2edc7e2baa1010189f7d193cd4e0d30),(128,0x9e17c30001ba9b9a98b58afaff940790d011ffc0b89adaa5c305bec075da82ffeedfb0848213cc76b6b982e0beaab4baaf13cc1e95aef890072897c6e2dfbfda87e4a1bce5c6014cf1af93d5dbf311f402a186f9c2faf6070e8dcd9bafecfa8918b909d99f8385a0eecdfb8a0101a994d4cd88accf06f6ae56aebbcbbb88c8f6),(128,0xb3e188e4f30adbb69ee2ce02a0ecdcc4c9db07ffd87dd6f7c583f5e7ecd511a20ec1fdc097b44e27f1e5f9998b95a59815e00691bc8af7fcdedac5ae8a4e2da2005fa20001bbdedd9fbcbd05d9b40196ff0028d9b9e7cbc58da7e60790d0058ac08df28106f6ae24b58d8ab0d48905bec002b4f3f9b6c913cc24e89fc9f18714),(92,0xcd1000db50025dc0030e398daa1cabcd7b3b74e02a90003d4e987f705da8612d2b298ac89dec10791a20390cef4dba8d3b705d9b44ea3ab9d87e1caca149e24e89fc9f18714f035bd002a96acbaa6ba8bafb983e7f2f54e119dbb83)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 20 :=
  ⟨(1,14), r 1 14 ([b14,b24,b36,b30,b35,b34,b31]) ⟨[(128,0xdafc9715c809cf0025df00019fb1e10bfa04dec481010e820012a586a1aae2e2c2cae78a8007f9de4ab0abd2ced8b9928b53b38a9802bebdaf9bbcf4da02c6eadc5ed50076c494c7ccd08407aaf801c2990020f8e2a9c8cb02c6eac25ee90075f5a6bd96e4ab0790d608ada396ddd599b104efe001fb9586ab13d21589000d36),(128,0x9f8feef1859fe090dc93d9fc1d04d200198edec3b4fafad8078df50afe93a9c8d5aff9af82e10ccc02acfdd297bb8c500d96f9e885d882a013bf0af3becd06fc8302b3ccbaa3b69fba9c890292cd04dec481017dbfb5b9d2f484c15009d1acf3e0c6a30b22d1000b969ea619028fd7dcd6c4d2dfeaf907a89725df002b88e1c0),(128,0x103c90030c307fcc001daa183afb186abc2fcab9f0d368fbb8cf889a1ddc4bfb2b1c2de0d09e9e4bb8ce1ec9fb9b5e6bfaedb0d018e9ef6e7b4a6fa8df00292960ac6ddd5cdbeaed8500a91ec8dfaac8089f584f29ab95009d18ea791fe91cfb6eacdc9ff1504bbe4deecf5e4f3b78a8207a89507cfba8184e1d8f6fb048939),(61,0x3f9f4e7b3cbf1bba9b4e3ef9b0102f7a3e6dba018e23d92b0f3e09bc5f908fa168a97afabf4bcfdb5a888e792cb1d06dce9b5d8099f15f3abd184dd87)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 20 :=
  ⟨(13,17), r 13 17 ([b29,b30,b0,b18,b20,b7,b24,b36]) ⟨[(128,0xc9dd18e40389b7cda8aaa0edee0701d6b6d895d1d7b9c8d09beacc8cdffeb70d02dfa886e780eaa1bc88dffc92ffa8e5010784d3e3b5b78681925dfdcdaa04cdb29ed9dca78e9a0790d005ebd8b487b13804afa2f8befaacbfcfb106f6ae01a98d0014a9b583d684a4e8b1ff8ffeb416ee05ebd8b3d3f63807f18fc513cc0d30),(128,0x2cdf00308b0001fbce89e815c2018485a1c5e5d685dcf101daa3fa24d7000395bc86edfeade4c9e8d5e8fc01e2d8ec12c5c6a6b0a0e8b7d0c001eb8dde03c0d6fbe3a8384ba6f7a2f0c1fe8607f9d801a98d0001b9a50010c1eae881ca988b0790d003d6d4acdcd1a2c6ab90e5a38807aaf221a2aabe9a8faf3803bda9c7d4c7),(21,0xcf9000db5000dc9004b8d0001e398afe19bfa9b38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 20 :=
  ⟨(2,7), r 2 7 ([b10,b2,b18,b35,b27,b32,b21,b36]) ⟨[(128,0x870006efdcc7f9efc6ddffad15e026db0009ee9192440ec2a6a6e4d9070eb3c9edccd591bef506eea219870028fbbff18dad9af2801993209ec2eb95fee915f9028ae2f980b4e2efb98fc514e345b690c2f2089c01e1adcbf7afcd9ec7b68fdbc592443eb5f6afaff393becc9009a11798dbac8b10f901c290ec0143000ce24e),(128,0x44138a9b86fa13ea20b3c082c4c3ced1f0cf4402adfb0724cede8ab9a2ade9445694ba9deafaf30d26830001e6d495e5adedd74439f19490ba94b998f4edb51504a88bc815f91dbea7d1abcc13ea14a20020faadf3029301d5ddffb4921d3deac5e8abd012e915d0b0a9a1bcecdfd9d2168332fcffbfcee107ca01c290ec0119),(47,0x16a9000d830012ea000d83000b87003f82bfec8ecb86c74402b893d4ccbd0282f4e438e3000eab0001c3c3f2a79c8c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 20 :=
  ⟨(3,6), r 3 6 ([b10,b26,b8,b15,b21,b25,b23,b19,b28]) ⟨[(128,0x9e4627aa003988c8c5f7a4e3c4119a28c88cf8ddd4b013e816b30003b8a3e586ed070aeaf0ccf593abc58b029cc64fab81a685d80292e402a0a2aefdeb8018bb2fa0ffdbbbe1bfe4a4e6ad16cb229db18bddabc8d0b813bb05d780cb8689a0b5818213c108df9ce7efbbeea8f611cb139ead9ca4a9f609a30ebcf0d10108f24c),(53,0x299a002999002997000bfaa7f207e4e216bb0016ba0016b70012ea00430034d59dff460b83000adb0001ffa2ecfdad119a0195c2ce)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 20 :=
  ⟨(10,17), r 10 17 ([b38,b0,b21,b13,b14,b39,b2,b36,b11,b6,b15,b25,b34]) ⟨[(128,0xe0d00b04e30001d7dfbfd3cfc1e985015de50032910014f49ec48ad50119b90007f088b519ae0cf9002be7002c8f003199000194ca8ad5fea3883e01d0cdbea3e9bcafdeb8b51d86bec4c61188ef92e1fce5a7068f9c1a9400018afccfc78015c225ca000bd7006ebafeddba99ce9406a8a801abd6d3aed89cdf3e0ed5000d30),(63,0xcd1005de5000497ade2afc79cefe3cd928ec09e9dd38a3e01ac8be3e008a6ed05a3d8d4bea704f5bc2f8f0009f70002d58f89f1b08d8badafe818ea02a0a3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b42 : CertifiedPair 20 :=
  ⟨(7,17), r 7 17 ([b14,b38,b41,b0,b17,b30,b11,b2,b20]) ⟨[(116,0xcd1000196ff0001ac969689d7de06a09932f500028f8ce8d1f4bf8186cbbc6df991a925c70004e90019910013ecd18cc1010db50025c9000bd70004f6f0ecc5cd9fbe4089989a0e98ebfbc991ab028bc4ac2fc9cfcbdff8d8e99a04f0ac1ad90034e4d88997db149e0e99000ed5000ee9000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b43 : CertifiedPair 20 :=
  ⟨(5,15), r 5 15 ([b33,b16,b18,b19,b3,b0,b32,b30,b29,b6]) ⟨[(56,0x12e500138d0016e500198f0019cb001a9b001ad7001ba7002dec34198f0019cb0013e7001a9b0006dbf8f2340dc70016dc000187000ce248)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b44 : CertifiedPair 20 :=
  ⟨(2,15), r 2 15 ([b27,b32,b12,b18,b19,b3]) ⟨[(20,0xccf000d8b000ddb000def000e97000eab000d34)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b45 : CertifiedPair 20 :=
  ⟨(1,17), r 1 17 ([b41,b36,b30,b25,b31,b38,b17,b37,b13,b9,b22,b42]) ⟨[(128,0xacbcc80ac6d8f9d08f949f379fa6f05ec8def8b79fb284c1e7a8a8aca2149e01bffea1fc9a0fae2f910016b700059ef2aed5bec6d7c50b17c3b59dbeb3ba8e08bcc894ef0198a38ea69482e6fe099f32cab4d3fb0125a1eacfd8bfbdda9d9b928e028bc4ac42c50056aec982c9d990d480a4149e390008fd9897500e99000d30),(128,0x3bb9007ec6e8ebcbde132b8ec184b5959eb50105fbd39aafafd3ebbf010290bfd18deb04f0ac27d500259199a1cad58b05d9b4369e92b0149e20ad14f001e7a8afd2dba9a7d2f7b034c6aeae01e3ae92da86f78495e4149e0deebbeee6f6ce926dafa2ab02a68ca7beda8ef1f6ebef9d92effc149e04b2ae94eba6daf3ee8e01),(39,0xddd0025c8001cac0026d40001d90001bbded0e2a9fc04f0fe14f500220014ee88cbc0ff05da86)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b46 : CertifiedPair 20 :=
  ⟨(6,9), r 6 9 ([b21,b38,b41,b35,b26,b14,b0,b37,b33,b24,b17,b9,b34]) ⟨[(128,0xbc92119a16969dd5c3a69dd3a0db840103a68cc394c0c6bdf0b490aac7c9011ca18cd3a7ae8f0894900b9a0056c50040820017402782000b8900079eebaf13e2168cdce4c6b804f0c20bf0eb83d989e1bdfd14b402bc91d4cabd0f9e0ed5000feae1c4a39711e6198a0003a2af86ec9ddcb48fbf3e4013dc0ee18788400ce246),(128,0xdeceafa5c5ecaee5c318c72cea93be90e9c2ca90beaef3e682c3ac1d0b97c6e7bc869eef88f717f719b8e1f6c8c59316810183c9cca8a40129d90037ddebc6a09f8f9cc1b817839efede03e497a59fdbfbb19a01e1f39427820011a90003e497a5d29fe2aa9d0283c6dc56fe9e07948016f7001382000bd7000bd9000294e7f9),(128,0xcdedc7874006d4b2c9bce419c401c7df0b1cac0001b8ff9ab79fd3811519890026c70014e7a0888ed5f7b1efeb168126c70006a3b4c0a09114e70fa8defcb5f399c1b212f107829486010299c0c0a7890720acc0f7eac2c89dcca94001c7f00b24acf3a00b36918587bad8ee9f9e8acab5e8400cb5f4f5d9d9e0fef68eff0d3a),(18,0x1fd1dcffe68119c4618f0005fbd3eb9ac7c4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b47 : CertifiedPair 20 :=
  ⟨(9,17), r 9 17 ([b42,b24,b36,b45,b11]) ⟨[(17,0xcd1000ce5000cf9000dc9000ddd000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b48 : CertifiedPair 20 :=
  ⟨(9,13), r 9 13 ([b35,b38,b46,b26,b17,b28,b41,b21,b14,b36,b31]) ⟨[(128,0xba890005cffaabd4ada3bdf5c30283c8c40bc50007aea7c10795e802e1fe18e40d890025c90027f8c0a9eaac072a8ba5bfc88698b9dc8d0d3ca0f1dfc89307f7c7078f8cb79c83a8bd17f7218ed6a69f99a283c2017de6a899a7e9b0f7b406aaf214ca0003d6e789d5ca81c8a8169c1d91002da2005ba74014f50001c2000d38),(77,0xce10012cddfc59c85a8ec928a0d05b78bdb8090b9b6f2e6adcb8f4035b100090003d5cbada1012fa90018990008b381e3edd384e305c3d82bea000290a38cf4bdb990a2bdef06ace019c90001)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b49 : CertifiedPair 20 :=
  ⟨(8,17), r 8 17 ([b14,b41,b24,b30,b36,b45,b11]) ⟨[(23,0xcd1000ce5000cf9000db5000dc9000e99000ee9000d30)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b50 : CertifiedPair 20 :=
  ⟨(2,9), r 2 9 ([b29,b34,b17,b36,b37,b1,b39,b41,b45,b21,b35,b48,b0,b44]) ⟨[(128,0x198901f4a8daf7c38ff4c2bf86fb8a40390006edd1a0d5eaa1ffbb8d02dfd64ac492dee3a9e391b79815f91989000cb8d8aafad599deb8168708f084ec11c901c2c3fe86bafc89c0a209a114bea8dc8dc9dfbac7b4aea0914045aabdcad9edccdf8f15b74f89d48a82a2cea714e75dff0008f8fac3b510a948ba01169d00094e),(128,0xd115b701a0facf868fcda2d4a614e70586eab30116a7001382000bd7004cc1007fd0d1a9d794bc8fe04017b20003f6f0b09811a212ea0019a50026cf9ceead93401584ca88ac9b05bede0b890054cf0006b3cbb3ada8a4e84003e288f58b13ea169f005deb000dfe8defc6e7c3bb02fba76ab9dce00738c200018af2a4cd9fe7),(37,0x14c6dce4e983970d57e2002ef0c8cbcfecfa90be891519890002ef8bdff6cc86ffa1b5fcb1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b51 : CertifiedPair 20 :=
  ⟨(1,6), r 1 6 ([b22,b9,b45,b37,b34,b36,b16,b31,b24,b48,b35,b50,b41]) ⟨[(128,0xb3e4b202b0cbc3928474c0df09cf0009d20035bea6e5235e820001a0c9bef5a490b813ec0681a0ddbeb0fa4601c7bb50250005d3a5a8afc0add307cc0d149102e88f94ec89af838af813c103def4a8d789d8c8e5a0f6f5945049c38bf09299e7f6864603ac000cc80004c990f7c6dfe3e4de06d9209eaca1fbde465706fa0901),(128,0x2fe0dfdfaee1e397d61b0ff5003fc9a9a296f384b0ea871b0bf9ced3dd65b701b397c48d8d84904603e4db8790b59286e44609d20009d500458e93fca4ca1b06c49416d103af005e810029bc0002b5bb94b2c2fbf7a28802aeceac10890022b0fd87bf99c0f6e302f9c722000efcc3ad09c206f6a4d987d10788c650f58021c4),(128,0xe5c7a2addcb4c7d5890d07ac8983a1ec13e209d29eed0788c668d24608b1a7c48cd7c4951303a38edf85d289e89dc1d395029fe635b10055c6b485d68f9703a39006a6a3fbb59c18bf01f4b2fc199126c90027b7b5c4ccb4b7d6b681e498119a5e81002b93ed86bcec9d151ba99ff3f4e7ebe7139001b4a8a5460fef003bd200),(128,0xb3b18db6f4b7465dfc000dc9c75027990073a2d7fab5ee86c7d58ee9f6d708b508f8fb8fa35057f10032f8f599fee95022cf0048b90b2c8200278200629294d5fcb2ffc8cef7119a3bd200069a909ea7a382d3db0283bba259810045d48e96ee8006daac11db830788c601eda39ad797139009d29eed0788c63bd20002eab7ca),(8,0x19789001fa79aff)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b52 : CertifiedPair 20 :=
  ⟨(2,3), r 2 3 ([b40,b10,b5,b23,b28,b25,b19]) ⟨[(128,0x13ab0013aa0013a90013a7003bf7000d8a0021d8b0dbdc18a8288ad083a3f718a8068799bcaf0725c30004c8f2b9f2e493f0e218b926f5bae0a9d09f06acb65ea90009c0e4eee3ca911701809dda96a7facfa7e1e5941d4a0022e0b3878107d204d3cbbfeb058a04dfd290c7c810f906a3000bddab9b0113a30013a2000d4c),(2,3267)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b53 : CertifiedPair 20 :=
  ⟨(1,5), r 1 5 ([b51,b16,b6,b35,b29,b11,b37,b41,b14,b38,b49,b30]) ⟨[(128,0xb500019ec90016f689c2edd105bed8239de6ac05d8fa53c9007f94de85f396b205bed807f900220002ecde13e45df1002af2c0eec9dc0db808d0a2e705d2854ebd003bca000492da89bde2f5501e85c095aea10b3af3fd8dbcd1c903eee301cef894dacec09615ff0e820009c0e4eee4a5b914b6050045e30113cc001a000d48),(90,0x13d50008c90007f90022003a87a8e006a59809d20002fc93f8e4d0a8c2c416a204bcb88ac2ae0102dafdddaa119c53c90039ab82f5b6a6c191bf0109b1ea05bce208b5000dac0007d10002b0cda6c19106daae07d1b08411ee53)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b54 : CertifiedPair 20 :=
  ⟨(5,6), r 5 6 ([b46,b24,b7,b43,b41,b32,b50,b38,b14,b31,b26,b37,b0,b33,b28,b39]) ⟨[(128,0x1ccf3e29b03f302fd8fa6b30706a7ce0187a13cc2fe0b018ae6800b5902832099acfdf8b083c60d04eecc938bacfcd983e00102dafdddaa11ec03de98c59113e25b81005bb107fcb804910014b70014b90073000cfbc6b294c4ddc513e238ad0017cdf587b9a606daac208e94d683f8dc05dbc204990050cf16ac13e1000d46),(119,0x2f9f002fa10054f90005e480fda8f7c884029bfea013fad4d9b9aebad9c89c8506acee08f693e718f213e90013e70004ee90a9f29307fcb804910025e2001587002dca0006adf8ba119a25e2001589002dca0014c6cebd95e598119a04990050cf16ac0ccd000ce10015890001bbd68d8197119a08b500)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b55 : CertifiedPair 20 :=
  ⟨(13,14), r 13 14 ([b14,b20,b39,b24,b54,b30,b29,b28,b0,b44,b18,b41,b47,b38,b26]) ⟨[(128,0x1b9a5007dea00329ac1c4d998fcd7ec07aaf80182c3dea3118c03aafaacfdbc87d307168384cae585daf9afafca94cdfcfbd2fde381c282a6f50d02c3e59880d8f28ff7b6c4f4c8df8f9c860145ca0055b90058bf000d8adba4c5d1f982e20790d6458f0045df0008aeff8798c7faaa06f6b415908f8a9513d21589000d36),(128,0xc905c18e19ff000b890002f4b3fae7b2d4169a2c8f002cdf00308b00069686d9a215c854e70024d70002d6c2acf4d091e8c88ef0b2d1d092a801e2d8f209d7f592b7ff88d8d4e5d201e2d8f20ae3cbd68bb8ccdba5c09401eb8de44bc900028fb3ab84e9a1d5d6dcab07f9de01afea001880b899b4a7a882abae07aaf801a98d),(128,0x90d1f3e75e95b7b20db4c0ab829ef4f402c5b5ee21b5002bf9dccd05dc8226aa0013ca000488e7f116ec0af50005cddcc2a2d1c3ccf64604fffa84c9d5a5cdbce7b98cc2ca16ec03f7e3f8c09906a58808c90030b5118c489d00489f004bc90008a3e4bfe0c1a984b38b07fca62cca002ff90018990002d3e59fa1d19396a2ed),(128,0x970030da0001d78388e499f9d588e9fcd505c3d6028985e9dbb28fc1e2ec05c3d60290b5bee4a6fef8aad5da05ddf805fcab96e4cc070497ac88f7d69cb38690cfb2c4b2a3e68a0d04defceff5a09ed4ead38b06a4ed3a8bc1ef8cac9ec28d0ccc08a4838cc7e5959eb7d6014900018afccfc6fb18e23eed0045d5001c8ab285),(4,799473688)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b56 : CertifiedPair 20 :=
  ⟨(0,1), r 0 1 ([b45,b31,b34,b9,b53,b1,b47,b50]) ⟨[(128,0xcded5bb3b8e4b101aef18660e997dbf59cd599d95006b0b4a9d3c0f6d5bb9519f902c0379f9bfe108aa98eadfdbdd380a5c4bfdc01aef18601b5c50001b5bc0003b4fd502a20818f03d4eeea9f06dd03e796ae01aef1863d81b7c38bf5500c9f829fcf19f95dfc0005eec7ccb3a6501a23b284f58d03af0003b10003b5000029),(123,0x3a90003ac003ed3f4ba9f37a1c1de0e9eea379f9bfe08afcb07af04d8b3d7aa9df4fec401acb1d62a06c89735c100059eb381f4cbeee9ca50078485cc99a5a2e019f94fd50001e9f207af05a08fe8add084d2f719f90b0008f4bab6a837a1c1de4285d8df8c9ce802d59103a90005f0808b84a401acb1d61a6ebc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b57 : CertifiedPair 20 :=
  ⟨(5,9), r 5 9 ([b41,b14,b21,b20,b2,b48,b35,b47,b54,b46,b30,b29,b53,b6,b50]) ⟨[(125,0xcf1000dc1002be5002bf9002c8d002fe5000dc10059810012e0c4ea8cf1b113e46a0005b3cf4814a50014a20014a10003b38994cc07f9e8058294b3bfb59989d3df3e03fde7ae8ab6f8483ec7003fbf0006ace4b206f6be4b8a0023b1afdd86aa89d311922e9db3a7c63e53c90008d0a2b905bed007f9001a13dc0d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b58 : CertifiedPair 20 :=
  ⟨(6,13), r 6 13 ([b55,b38,b48,b33,b54,b40,b4,b52,b36,b51,b28,b31,b7]) ⟨[(75,0xccd000ce1000d89002bfa0065c1000589e6ca9ed4ea828a14f83be90057eb004bc40032c40042003518f22ca2002cca002ff700018ca7f2f6e4ef119a238c460e810014f5000292000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b59 : CertifiedPair 20 :=
  ⟨(10,13), r 10 13 ([b55,b38,b16,b22,b35,b21,b32,b26,b43,b29,b6,b28,b52,b4,b44,b36,b7]) ⟨[(122,0xccd002fa9002fa70009f40019ab0002a4a9f6cd0731a7cd8dc998e3b18bdf99bc0159d88de487d0d5e6973e07b4c8ec18e40d89002be5002c8d002fe30017da000b8700359bb4fdcdb716ee25ca0057c80058ac0001bc9814f80af2005de8005ecc0024aad6cd98b514f8408ab3abcc923e14f5000292000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b60 : CertifiedPair 20 :=
  ⟨(7,10), r 7 10 ([b15,b55,b14,b0,b23,b32,b41,b42,b20,b39,b2,b18,b10,b54,b29,b6,b50,b44,b21]) ⟨[(128,0xea070023e8ada186012be5002c8d0026bf0019ea000cef000d830030db90cc839406aaf06e8916f40acb002be7002c8f002cdf000dd395b2dae1a7a8f0a0a1c68abd02ceb786178d0002af9df8f0ea06a8a805b3c14414b90014b70004f8a38d9dd0d1aebc8386440d8a0008c70008c90008b20002eecea2e1119201d3000d3e),(119,0xcca0004d6defdc695cdb8098306d70005cf9a0747dcb998eae8eed1441be6d6db9a80d0c7ad9f80c10d4bc30025f70003bdbd968b86f5cbdf87dc8385f8199306d1c4baa1cab8a4c6153d97d59fabcb1d08dee1a3e19fe8ef01a9cd32b1000188c7cda8d89dc898f417f93fc6a1f288e5bea7c596c818)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b61 : CertifiedPair 20 :=
  ⟨(6,11), r 6 11 ([b26,b27,b8,b18,b0,b37,b39,b25,b34,b1]) ⟨[(128,0x7a2f722d6a1fe0d0586b6f6c0028324cab1ed8dd2cf0d01ccf685a2028502fbdecbf88ed20f2eed978ac0c9dff30cab05848bd0d1b984a8cdde17f10dd6e18f9198b98203f78f01fbcad8ee8cc89bd2cea2e48016db04a9deb70138c20005b70004dba9f8acfd01e1d39004ab00018283db06f3fc0deb0014cb0014ca000d3c),(128,0xccb000cdf000d870006cf0017f3a233f98d03f5c7c183bed6d003f304fbc2bf8c03f311dbe153ab0595e2d2e6c4bad9c704c536bae787ad8b8ebc0730b49e9b0187a10696cc0b01eaf69df10b01ed8ebfdb02830ed3e8a7931ac0ed0dd7aa01a29768b9b981ead3fd81c8dbe0bb920889b71dbda9e2e9deacb5cfade0e0b3da)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b62 : CertifiedPair 20 :=
  ⟨(7,11), r 7 11 ([b26,b27,b15,b8,b61,b10,b19,b29,b34]) ⟨[(65,0xcdf001380e8f1d1be83aba5e69502c7f3822683002f9d002683000b9b0019cb0005ebaae10795ec430007b4c8de18e80dc3000deb000e930014cb0014ca000d3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b63 : CertifiedPair 20 :=
  ⟨(5,14), r 5 14 ([b43,b14,b55,b26,b59,b15,b41,b29,b35,b46,b58,b24,b51,b30]) ⟨[(128,0x118e8987a783bfc64812b5d58bd3dce8e6e06983ec8803beb1e7d69ed4a7fbf801e2d8f20ab10002a9b9dbe5af07f9de37efbeaad093bf8f02c6eac246a2001ab1cf8a95920790d65e8d000fdff8ff9ef2ef8bcde2d20282f4cc379d9b92f3a981a3d3c8ec482db9001ad3002db500338713d20eaa000ed20015890073000d36),(128,0xf3019ca7fe9ef6a2bb0757d59cfdca870187a103c9859ba7c30b12c2d5c1eae10b018a8f8fa80283028fb98394ffa3b88cbcf8c9af0d0183899cbaedb4fce3ac91b818bf14efcfe68cabb587eadec485ead3961d7384f99486eef5a1ddbac2a7cd13bf29e9d986bdcd968687cbc2bbf8f89512ef56b5c5cd013382169a14a200),(124,0x3aea1ac89e5c487a8b805c3d658b50003e2e69385fdcda18d4808ff93d3d3a6c105ddf858b50027e90003eed19d91d381eb119c069197d897e0c0b99cd9a74808f693e718e225da0033c4e7dfd0cad7d58307fca60380e7d483fdf50790e82ce9001589002fc9cfaaa3abcadcc305c18e2ce50001bbfae9c4babc03)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b64 : CertifiedPair 20 :=
  ⟨(5,13), r 5 13 ([b63,b38,b59,b54,b57,b30,b29,b6,b49,b16,b22,b28,b58,b52,b43,b36,b7]) ⟨[(125,0xccd002fa90003aea1ac89e5d3e1bfa205c3d858b3007f94b490c3b8072c8de28eb5db8091e2b3fca1c5fcf0a501189ab791f3d8a7e64819ab000ab50038b7bfde870795e808f693e718e40d890025c8001cfc002d910038a50038cd004f85004efd004f82006a0035ffa7a84807acf9b014f80e950014f50072000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b65 : CertifiedPair 20 :=
  ⟨(7,14), r 7 14 ([b18,b14,b55,b62,b26,b39,b61,b52,b10,b36,b37]) ⟨[(128,0xdb8b97c10c8804fce6dccb9cbaeeecd9ce8884d94426d70025ef0003e887f3b3f1e2e7afd016d33ec8c7d6edefa5cdcbb1dea44457f0c580d59497b1fea613c32b9feddaff010ac70061a9005883004bab000ab30002a9b9dcf9b907f9de57ef0014ca006ad9d6b34423c7000197000188dac013d20ed200158900019b000d36),(92,0xce2000eb9a4ba9ed190e985c0f58418e22796e7bcc3ea073bf58c85d7d94401c1c091a5ac0b36f9bf880b0ac3b0bfe6efb2f78ef007931380e8f0c585d48ef0edfa0d25ef0044e8d6d6dcf1a3efe2d9afe0ac19930484eca5a4cc87)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b66 : CertifiedPair 20 :=
  ⟨(2,11), r 2 11 ([b26,b27,b15,b8,b62,b25,b34,b1]) ⟨[(26,0xccb000cdf000d87000dd7000deb000e930014cb0014ca000d3c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b67 : CertifiedPair 20 :=
  ⟨(2,13), r 2 13 ([b52,b48,b64,b7,b55,b38,b49,b66,b63,b14,b0,b37,b44,b36,b31,b11]) ⟨[(128,0x59498d811a216a300198d0058f10033c10049e18ae2e514f81ac10027d500029200028aa5e1380ec1fd9ef3cd0725cd00029cdacb8eb2faa1ce0afd0388bed1e9bb86e83805e89cd69dcfaeb116c942b8c4b2f4fab5ae8115f907b0f9b0c4e7d6df891489198d0032f10033c1006dc7ff88b6e4f69b3801c290ec012b00094e),(111,0x1fb100348cc4d382e3ddf30d51d90051d30023a08eda07ffd857e2000d99fb988fe7a58fc2cbc9151cb1004d950002920006e7eda8b8df38198d000586eab30116a90016a7001382000bd7000bd9000bc2004f82003d8ad0edcfd08bd014f84d950011f6c8b590e2a8b2f93816e200)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b68 : CertifiedPair 20 :=
  ⟨(1,9), r 1 9 ([b41,b14,b59,b60,b21,b49,b56,b48,b35,b47,b46,b57,b50,b31,b37,b45,b17]) ⟨[(116,0xcc9000cf1000cc9003ec100458500458200458100139100310002a2fd500cf1000dad000dc10020e50020e1001f06c39e14a50014a20014a1002be1000194dcb8a1c3a45004c10025ca0001c4f2819bc0d1aea7ef0a8c06ccbbbb010dd60007f50053c9004ec8e28d05bed007f9000013dc0d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b69 : CertifiedPair 20 :=
  ⟨(8,9), r 8 9 ([b48,b47,b46,b57,b50,b68,b17]) ⟨[(23,0xcc9000cdd000cf1000dad000dc10014a50014a1000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b70 : CertifiedPair 20 :=
  ⟨(1,2), r 1 2 ([b36,b66,b68,b50,b51,b67,b29,b37,b24,b61,b1,b7,b11]) ⟨[(128,0x52a90031d3b4ccbcf5d49aeabd31bdf3e007c8bc83ecd907968006d5001cb20006d900769f18fc06cd0057f90025faded0a5d4eddf82f9f283b1d606d10595dbebbfafa297a1a64e06d50056a893d4cd89a4078201e9bd18fc06d1005dfa001fbba389fbac2306d30006d9002c18fc06d10003ad0006d30006d9005704ba0901),(128,0x1306d90005b283898bf818fc25ed0066894e25f90009d20025f50002e7dbbefb9deef9ac81e702c2dff90dc90007fcbd98a3aec4b9f916b225ed0011c0e1fc4e25f90025f5000ccb000dc3000dc9001fbba38bf0af16b225ed0002d48a4e06cd0052a90052a3002ae2a7abb8bc07968006d30006d50006d900769f18fc06cd00),(57,0xcd10025f300168d0025f10066890b25f90025f3001a00119098ac99dcfdc30c9225f10030c44e3ddac3cec092130ccd0006f4978ac1bb8fa4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b71 : CertifiedPair 20 :=
  ⟨(3,10), r 3 10 ([b25,b59,b19,b0,b65,b10,b32,b23,b61,b26,b4,b28,b54,b52,b5,b70,b31,b56,b21]) ⟨[(124,0xcca002be10025eb002f91001996002b006e8319bc09f7002be3002c8b002fbb0032ea0014c2a09984e7dd06aaf026890003a8b5dbc4b516f42fb40005b3c94c2fba000b9a0058c300268a000389cdcfd295e4e416a22fb30003c3aa86a7e8dc4c14b70003d3000dda0008c7004b000188e7ec119214b50047000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b72 : CertifiedPair 20 :=
  ⟨(9,10), r 9 10 ([b59,b14,b63,b41,b60,b20,b24,b67,b70,b51,b39,b36,b47,b31,b45,b56,b21]) ⟨[(128,0xd60007f5002baaedeac7c005bed0768b13dc2bfa0001a8f60001b8e50001aca50024ab83bd07fcae1a96000588fdeebfc4fd88ee05bed002e88e8fccb98bc213dc2ff90019ff000dd60017f5e694b416a20dd60014b90003db98e69aa1f3ab830790e003e7a2cec9a9d8e6f313dc0db20008c90002dafddd97119214b5000d3e),(120,0xcca000cca003ec10045850045810025d60012f60001acca83ec19bc0af50052a90019ff0023b5f79bb8a10790e00dd60007f500428380dae9d605bed0119500058e8fc8a0ee91fca3d40107f9000013dc03c9003ed6003ec2e8e305c3de45950060fbe5a5aa18ea32af0019ff0023b5f79bbdfa0790e00d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b73 : CertifiedPair 20 :=
  ⟨(8,13), r 8 13 ([b69,b58,b64,b28,b67,b7,b49,b16,b4,b9,b22]) ⟨[(38,0x12e80012fc0013a40013cc0017a100198d0019b50019c90019f1001a8500193801a90008f242)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b74 : CertifiedPair 20 :=
  ⟨(1,10), r 1 10 ([b34,b59,b14,b63,b51,b41,b72,b53,b35,b52,b37,b71,b50,b67,b36,b70,b21]) ⟨[(124,0xcca001ca6002c99001589002cd20001accab79705c3de2c950019ab0027ec8085e6b587b9b68ce0daffd98da1a4bd014e89aec507f9f82c91000d18ea0d86002f920032ab0014b8ccf89afe97cc18ea0af2002f8a002f89000de481c1e7500dfe0014b9002f8a000db20008c90002dafddd97119214b5001f000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b75 : CertifiedPair 20 :=
  ⟨(2,14), r 2 14 ([b44,b14,b55,b26,b66,b59,b15,b41,b72,b60,b39,b58,b35,b20,b24,b54,b40,b51,b70,b71,b74,b65,b63,b23,b37]) ⟨[(97,0xce2000d8a000db2000dda000e820025de002686005df60001f3f88ecab6e28f4e57da0058820058aa005ee9004bff0046a2003396005ee5002f0001cc0790d626d60026fe002db9001ad3002db50033001313d20eaa000ed20015890037000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b76 : CertifiedPair 20 :=
  ⟨(10,14), r 10 14 ([b32,b14,b55,b26,b35,b65,b63,b23,b75,b37]) ⟨[(32,0xce2000cf6000d8a000db2000dda000e82000eaa000ed20015890001d7000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b77 : CertifiedPair 20 :=
  ⟨(6,14), r 6 14 ([b33,b14,b55,b26,b35,b65,b63,b23,b37]) ⟨[(29,0xce2000d8a000db2000dda000e82000eaa000ed2001589000187000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b78 : CertifiedPair 20 :=
  ⟨(5,10), r 5 10 ([b59,b76,b32,b41,b60,b77,b71,b50,b43,b35,b51,b52,b75,b36,b21]) ⟨[(64,0xcca002fa9002fa60019ab0012fa002686000af20073003db2f6e5e5ef0795ee2fa10008f693e718ea0d86000ab6000dd60014b90014b70014b60014b5000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b79 : CertifiedPair 20 :=
  ⟨(2,6), r 2 6 ([b52,b29,b39,b50,b66,b78,b60,b72,b41,b33,b76,b40,b15,b74,b67,b36,b70]) ⟨[(60,0x12f60016a9000d820016a50016a30012fe000b83000d82000b860026c7000b89000aee0017860016de0033002d13ea16a100169f00169d002b00004e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b80 : CertifiedPair 20 :=
  ⟨(6,10), r 6 10 ([b61,b59,b76,b32,b41,b72,b60,b78,b71,b74]) ⟨[(32,0xcde000d86000dae000dd6000dfe0014b90014b70014b60014b5000183000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b81 : CertifiedPair 20 :=
  ⟨(2,10), r 2 10 ([b66,b59,b76,b32,b41,b72,b60,b78,b71,b74,b21]) ⟨[(34,0xcca000cde000d86000dae000dd6000dfe0014b90014b70014b60014b50033000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 20 (initialMask 20) :=
  compose c 401 ⟨[(2,1)],[(105,0x902240820220a2080484890251)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩,⟨_,b42.property⟩,⟨_,b43.property⟩,⟨_,b44.property⟩,⟨_,b45.property⟩,⟨_,b46.property⟩,⟨_,b47.property⟩,⟨_,b48.property⟩,⟨_,b49.property⟩,⟨_,b50.property⟩,⟨_,b51.property⟩,⟨_,b52.property⟩,⟨_,b53.property⟩,⟨_,b54.property⟩,⟨_,b55.property⟩,⟨_,b56.property⟩,⟨_,b57.property⟩,⟨_,b58.property⟩,⟨_,b59.property⟩,⟨_,b60.property⟩,⟨_,b61.property⟩,⟨_,b62.property⟩,⟨_,b63.property⟩,⟨_,b64.property⟩,⟨_,b65.property⟩,⟨_,b66.property⟩,⟨_,b67.property⟩,⟨_,b68.property⟩,⟨_,b69.property⟩,⟨_,b70.property⟩,⟨_,b71.property⟩,⟨_,b72.property⟩,⟨_,b73.property⟩,⟨_,b74.property⟩,⟨_,b75.property⟩,⟨_,b76.property⟩,⟨_,b77.property⟩,⟨_,b78.property⟩,⟨_,b79.property⟩,⟨_,b80.property⟩,⟨_,b81.property⟩]) (by decide +kernel)

end Order20

namespace Order21

def c : ProgramCuts.Config 21 Trace :=
  ⟨ChordWindows.pruner 21, readVarNode, Rotations.oracle 21, List.isEmpty⟩

abbrev B (i j : Nat) := ProgramCuts.Block 21 (RebaseStream.seed 21 i j)

theorem r (i j : Nat) (b : PairBank 21) (t : ProgramTrace Trace)
    (ok : ChordReplay.checkRebased c 442 (RebaseStream.seed 21 i j) (pairLookup b) t = true) :
    B i j :=
  ChordReplay.checkedRebased c 442 _ (pairLookup b) t (pairLookup_sound b) ok

set_option maxHeartbeats 0 in
def b0 : CertifiedPair 21 :=
  ⟨(0,12), r 0 12 ([]) ⟨[(128,0xdab33e0e90dcdbedf7ea3e02bc93f9a7d503d95e2b398ba1ae8b9ed29a2b06b18af0a792f8bb2b02899bddffca9f3e5ae5a0fe8cb8972b0dac99a8b5d6f32b14fabbb4b89ca22b37e194db11fa079edb983e01c48b8d85edcaace298c590acd1aefa5639b7b3cdb9ea8cac1cc70e90cea1fbcae911fa4fe4b704e8cc0d09d9fb),(117,0x5b68ab790a02b2295d493aab5fe1cc710b8df80b2e5ea81aabc2b0f92ec9cc7e8b0c8af3e0feaf5c898b72b08fd98a6567feaefe103a1aab74f808da8ffe6b0fae704e8cc0ad2fb9111fa02899bddd499f73e0fa78be3e7fe292b8896dfe8819f96e3b018c1028fc3838ea2fb0be170eda0f7c392)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b1 : CertifiedPair 21 :=
  ⟨(0,7), r 0 7 ([b0]) ⟨[(128,0x1797bb8cf1de902b109dcbde09d9fb01edabdc01d0d5dc5baea0f889f6ae01a4f913d0bc8bfbbda7f389e6f109a78f14b8c7d3b381cbe004edbe018db9eb93fbfa9014bf01d795ba83af5622e4e8ccddd6fae8e94801848be4a589ae14bf0dd7e0ddd391efefeb2b39bad3ed82e2879609d9fb01e7f687de01d0d5dc0ce20ee4),(128,0x1a4f901c2f38ecde8eccacc566af30018bbd7e7dfd89d855601fbcdf4ca14bf01e79dd7ede78bbd01d0cdc6468396dacbc007aba420a986cdcf9fdaa55615b5acd3e6d72b69fdfecbdbf714bf02e9ed82a08ffd0b02dbf0a5d185bad7c2c5902b1880baf2f18ef4e004edbe13e08dc9d5a6a1a62b0290a1c6c69a97b009d9fb),(55,0x39e6f39e96d8f7d301a4f9019df2a4a3c1eebfc12b0189f59eb6beffb0a1cf5606fad7d505fdf84a9397c6939687cef34801e48ce0bba0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b2 : CertifiedPair 21 :=
  ⟨(0,15), r 0 15 ([b0]) ⟨[(128,0xf4fda2a88604edbe0190f688fe868c0ee406b491a385e3abea17c6a1b19444b2b89282b6acd23807d3dbd98ef7e7a498f22b02dde2e7c0becd468cd7e60e9abfd509d9fb1e83c6daacc7f1d3b48c09893e8cf8f7c5b9a4e73806d3ccb5b3ad1cc727b2b1f1fb2b33e30007a9a3e5a6b9aae706c994e5930c0008f2018c95fac5),(128,0x94c1e11cc775f8a0cbad81931b06c2bbb2e5eae2e4c61cc77dcdb6bf2b05d0a5b9aed010c80180e0a3eb2b01d194f23801d193ba91ce83dbbef1c016ec0581f98e93bb87a48301c79b028ca1e5958fd519ef0585b4ece1c88cdbc907e5882de8809de7c68be35605f7bbcecebdea2b04f1b7faa598ff381fb7c1928d0ee407b7),(10,0x2e1d8c3e0a2c5c9b296)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b3 : CertifiedPair 21 :=
  ⟨(0,4), r 0 4 ([b1]) ⟨[(128,0xbfa801d0cbca34f2feb6d6e38cc0bb17f384b8e63096938b8eb8fba29ca111e701c8c3d8f1f993cf86fed1dde912bd0181be956186d14bbbd3c45602bc989ff1b10186f298459ec3b1d8eab2c14e1bd79b82d2cb9811e7549cd8d1fc8312bd01cfffd1eeb8e6b2fcfdf62b01bbd9d2d0f803a1aab702919faf3a9db90d09d9fb),(128,0xc0c4c199be12bd218db8cd9117ba028c982b31d2c486d8e6bed6c6975602c993ecc6902b02a3bdb7e82b208ea4cb97de8c04e3ac038881caf22b1787b1c587b8835613f4a6cf92c4e401ad8102ecd51cc751d1b896b308b305ead5c804af07d19ad72b22d5bf8ffc1cc7070001c2b6b401d0cbca02a4a7a59502f79f06edca99),(57,0x1d7f494f0dae4e9cd2b13e4b6cac3b1891cc706a6b5bffba9dfe902ecbf40e399b4c588ea93b62b05e381bad2f711e726e5fd9ed712bd03a4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b4 : CertifiedPair 21 :=
  ⟨(0,16), r 0 16 ([b3]) ⟨[(128,0xe7ef2f8cbf918503eed19e8398df91b8dff2ed08b335bd92e32b01d6ebd69581f1fe2b148099bfc4fbe9cbd19c9ef402b6c99502af8daeebe2f1e6d78cf10ee42496aff0d5c4eec8a25415f391cad4cc8d562897d4fbd895d6e3b98be2d6c75605c0c1f0888fcccbc609ad8370fd87fef58c85ad84888fcd02bdbb161cc70d36),(128,0xceff56269bc1f2ebd0892b1887b4f6e60ee4099dfc2b04a8f383cad0c193e0ca5602b3c083b4ab07e2e5018e8683b9f0b2c68c8b9007dd27e5c8e82b02f4c49484b58f56058bede1fe9cdbe5f4b41b9905ecc4bb2b63a91cc73fef91d0cf8ed5c5d3da1ac5089db1faa5b6dad79316cc05f597f4aba0a3eb9b039dda9501fb9b),(128,0x5602ca818ae1cc87a3fdc8a9dbf8df5601b6e21cc704c0bb9491a6b0bea1c5e481c88e5608dc94d595968b8fec1ac503f4e192b5cffe9c83dcb50ee402d9ed2b15fccf86bddcfed8d7c4018c95dea909aaa8e9ece3aadc9ba2e5c00fe99ab395f90f9388b4dbf4a5bec21cc71793dad7b4f9efce8d8d79a98602d4d6e5ecd8b2),(17,0x1893001cae8bf6bdcbe882abfacdefb3b4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b5 : CertifiedPair 21 :=
  ⟨(4,9), r 4 9 ([b3]) ⟨[(128,0xe8b88bdc8884dc8bde01068184c2e8a3989caf440db2cc08a5c00e9295b39815b8040012f6a98892fdfc80ada8caf8980102c6f295d4ec8216e405ded397fb9518dc018094fb86bab487bc87c5bd0126e0b60792fa06febf13ac32d6ecd0445dd8aaef7e81dda6049af182b8fd9544038983c484c08caa0686ce1917ba0ce24e),(128,0x93bcc1eba81501b0ae9997821bdf5697ccd318b10383ecbc91b592b41d57a5eef0f3dd158d44b696c690e418bb019491ac4444b696c4c0e817e705ebd7f39db14404e5b99fe093e516bf01c293d7011795d487f7fca7cfabfcdbaebfbe860105ded9e3a8a14426fbdcbff29d83d7f1f6a396dff9ed8a010195c386fe4415eb8a),(118,0x14da00308dc4f580d509c1bf33d6c0feaaab18dc1cf6f1a8ecc4aab8c2f2eabbbd010af9afe49a4401e888da9bdfb69a85a584fc8101078e88cfba4401e1e61c9413cbdde7e4f1bc070ea5b5cdfdfaf7089bc90499ad94f291adf607ffad5fc687f10b0696f99088d5c1e31bd504dfb7a8924402e59c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b6 : CertifiedPair 21 :=
  ⟨(0,10), r 0 10 ([b0]) ⟨[(128,0x89d71cc7029cb5daa69591f8facd4203cd86d59f87edeea9931cc778dd44dddbae0187aae7d3d6dddae21cc734d88eb0c8fed989b4a2c1420387fad49ebbdfb8cea0dfa001d0d5dc0187aae7e0d38a9afa1cc71483c7feee01d0cfc21b8d9de6c1cd965601c38b8ebdd0fb83b682fdbec0d404edbe1490f3d7d31cc70d04e7a4),(128,0xbd0e91e391b403a1aab703b7c9ced2ecbc95e1b91cc70480dc8fa6d7b896fdf62b6ca990f78f01c6f59c42a1b186988fefdd2b0a968ce7b799c7f1c98f8a04e7f803b6e6c0ebb716c113b3a6add5424efef5c383eb16c115b593e884df4202af90c09db3420a82c8dca2f48e42029cb5daa69591f8facd4203cd86d59f87eded),(128,0x9cc6cdbdddd28d16c13be38fceb0e126e8ed22ddedbe9302ad05a3aef209d9fb33e30012e2bfd8df9cfdea0cb7398bb2a7abe5efe72b089aa1f18fd78ca2d504bbb724ac81f185d7decb902b0de8dfb49b16c101d2bfe3f99e9da7db2b07cf9b9dc4be09d9fb01cdd0f5f086ccaa8cfebcfcf54224a1c49dbca2ca8dd8039f83),(89,0x595bbecd3e894fe96b51b0cf3e6efe9cd98ff1b0688e4f8f8b0a3cc0dfa0ae08196d6d4b0ceb6468cde8801df889b01d0dbfe04bfefdef8eda4f4ae80cc80fe2b0cf99895dfe2dbf3a54207cfba8deaf2aed284f516c101a0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b7 : CertifiedPair 21 :=
  ⟨(0,9), r 0 9 ([b6,b3]) ⟨[(128,0xa3ed1ed4a5eaf6aed20703cfada5f28004edbe07d3f8cbfef28a8dfde34428bcd2b0c5e5e1cf8cbdc8f34401ebc9c19fecad2b15e38bead1ab9015eb04e0cacf0ee40aed9d84e4e6aae5b701d0d5dc03b5f1d4ef83aad39e09b6ad26bbf5df90b4b9098957df8583d0d9bfc8e5b1098913da9de3cb018c96dda708f2039f9fd9),(128,0xa2d34404fc87b8b515eb0184aed1dcff8eb404e6d02b8986a68b89bba0afbb15eb03cab5959ec283ffa88ab49abab515eb01dfebc0a1c59bf40ee40488cdb0e104edbe43d3f5b1dbb8cd84842b08b0c1b7e6f9f4b3ecdc0ee424958894ac04e6d00484f286b8f886fa9f03a1aab725c0ecd5bba68904edbe0488cdc0ea018c97),(128,0x6af10015a58af2858599b2566af10015a58af286dbf1a3565490a6ddafcb979515eb02a6c0f4baf015eb2fb2e986a9acaccb86d8ee2b0d8da99082bcc315eb01bb8cc0468cd7e605d1bdbfad9ee7b35620a79ec3a7b2be0188f5f98b08e2cd90b9fdefd0f1560280f8b09be7d35601b8c3c4f9d1ec91e9f2cebe039fbbf508d0),(64,0x33e10033db000bdda8c45615d3f3b3a6a99eab562c8fffebfda1a3cbe0c1d8d9567fe4ff8ff9f18501d0ceee15d3f3b3a6a99eab5602dde2e7bff0fb0d839fff)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b8 : CertifiedPair 21 :=
  ⟨(4,8), r 4 8 ([b5,b3,b0,b2,b4]) ⟨[(128,0xed8aa2919cbe9a04e6b0f7da88f208f6dc85d581930683ee02cdfda080d6fafe0685e00dd6fdecd0a3e016cc30a914da38c6a8f6dd910760c00003d2e1f894f6eff59fe60113f8dfabc5b78f808a14da01f5bf8f9fcbdcd214da06abfdef06f88c0395e10684c406abf89606a1b602bdca9281d10684c402eccb15b05d000d46),(128,0x8d9e189003fe82e48adbdb4e20f9efa10681ec02e9988fb7c9d2073e9100019d9deafff2fcbf010188a7f5b4d5f8ac14da0a98d40792a614b9f7f9cd12d80df00015b7db82c38fa809f2fca490f018fdffc49ba283fed98603b8b3b6c4d0b409b287c6952ab6dca69c0190dd88bd9fa1c3c00683ee02bdc8afe0fc06a0e002b3),(81,0x5979bf19fe10729b00014da000dd0d5cbfff6dcfa95028ffd06d1c58cacc6fb949417e507b4c8de010df40012f0fd85a7addc16d414b9ffd8f712820df3000ce5d6c884f1cbb38971ef81fc0df484ae97)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b9 : CertifiedPair 21 :=
  ⟨(0,3), r 0 3 ([b3,b7,b0]) ⟨[(128,0xb49d03c39506c395f9aa82ce1cc72cc59890d096d904af02a9ecccc1a4b3d4d3c1c58aaac1561085bcc5e4b002ad05a3b9dd2b3dc7d7f397c102818eb405ebd3adaa8c01d0caf62ba9d58a8fe3bcabe303a1aab701f3ad9c83b880b256368da4b4501382f0fa018c99aecb4bea001b8fc2abd1fac02b02e6ba04e2d80ce211e7),(128,0xe409a4d5bfc6b385ceb394d6ce2f8cc2e1a70c0005a3d1ec01878eb44fa8000581acbcea86bbaa87e6565ae2dcd4ffd9e62b1cc4d29197998094cbb6a3560188e5bff29c8fdfe5fb17c6a1a6ae01d895baf7e98cf1ab01d0caf605a3df9f09d9fb05dda2f38b5604000cc5cdd1caad9cab5002bbc2d0cbfe81908d5601b6dcdd),(128,0x1af022ce8eb98b81561eedaab3e4815678ea04e2d80389cdcb9694e1bc04e2d80486d2e3dfb5e3e6d602ecbf6cf7cfb4bdb4ffb8e35005c18e468ccd8002a298c4f8a6818a560ca3d0e5af8bbfd3fcbe1af03ba2deb98dac566cf7b7cb8185889eea2bbca5bf27d2ebf196f6c2fb9f56089bbedc8ff692aab8e9f5cdc14fa790),(54,0x4fa8004bef0016abc85602fd9efcefdf94561efd9eadccc45603d588f6e0bac71cc702d4bb8acde1db84468ccd80059db18dc782f1b7)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b10 : CertifiedPair 21 :=
  ⟨(2,9), r 2 9 ([b7,b0,b5]) ⟨[(128,0xd10734fccca1eab8e8ad089bc901b9e6d3e097c388dc1566c9ddea86178511beb0a7a0b8c2f6e319e30da99195cf93f88a82179301c2c98f0167ba0001b0a7c6c5ecb6be0702e3bee782d6f6b503aade5896aae18ffee79bb9da18ad1bd10047ea8bfeccc8cfae814425c2b8b52509b9959a9088db2905d7dac0cbde85010952),(128,0x23b5fa97d7c5b00711c4b090ae1bd128d7d384c38494fd152cdacbbeb3f4d490e1ba0103ccbcec8a8713ac0f82c5d2acd4b806a6e231f3ddca16846bf3a5b3a0bad8881adc19441ca500028b858db880ce9a16e849fed1fde58d070aed9cd6c49ef8ba84010187e6de97e3442e80acfbd68ab3ebacb107e38d0cb2cc9bc9e9e6),(128,0x9aa217931cb9e7fee0010286e2948410d40fb0ce93fbf9b4ffec44019ca8c4a49e86c30728f2e3a6e2ceb4c79cd8445896d8e9fe85d2e0aef50101bb87af12e43087e78de8ffe58fc01d21fcd6cfb49c95a0f12702dbfc93f8d28bfe0126b2b5f0c7e8eddc028efdb402cae3ceb8a5e502d2f5be61d6c7c2c691869eb408f7b2),(92,0x5a4a0f19a9698dab287ad440ab1b68a8df8f3e7b9dfd68509c103cdefbfcd9c0d1bd1000adc869ba1998ada84c9ddaf1d058998c483b4979995924419e180978ade81099fe803be84a2c485d39da8baa288d027019b898eacfbc2e0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b11 : CertifiedPair 21 :=
  ⟨(15,16), r 15 16 ([b4,b1]) ⟨[(128,0xdfa816b5b3cdc296f807e89830b511f40df40019c1fc8bc5caf09ce908f49d33a2c386a4d8e0e5dbec09b2b601f2e6c4bd8c82b1c6bd80dd09ace31fdba0a0a2b591df9305ccd26f999184819d9d8f17a225e5ad9aaefaeeef8cfd07cba63de311f40df40007e8e6d4caaec599b316cc7083d19cabefaebf16cc3de711f40d36),(128,0xf407b4a39d1bfc0df40055dc81bfb2810dbf1bd8000ddfa8aec6d7dc0144fb0025eab4bb8399d601f0fc9a7fd692e7badcb2ae08858a01a5cf9311f40df40019c3a8cbdeac9190e608f49d09ec959bcd978b09b2b660c30004acf0b4ed9fdf99bf05cda813c3b4d69fa38a17f8389a84dbf5d3df0dcd17acc8e1bfe8e8a201f0),(70,0xdf40005f59890ddc2c411f404b7dc9987afe211f407d48f8bc1a109acd503d085d0ad96ba11f41bd8000180e0a3eb11f41bd80013d7f19feada90c5ccae9b079bca16cdd311)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b12 : CertifiedPair 21 :=
  ⟨(3,8), r 3 8 ([b9,b8,b1]) ⟨[(128,0xcae1e2f6178703e288e2aa46018ab6c6d0fda8c4d0ae4601c5debf82c8e24601ed8296efaffc9c9e8af4e49103a1a7d17ddbaec8b2cf19e11ca4000383d1b5edd0fdc7f5460196d6c7f52314dd005c005df2bf501ccccb85abdaf6a996869015e909e1eb9a9ac29cd4a0f35009d68b86dbd291fe2917f4cf898e12bb03000901),(128,0xd99296b60d44fb0019d0baf797d5a646079aefd6878e4602ccec90f9b7cf89e897a8f009c71ca40044fb0049c683c4c084b3cd03abbc29b3000298b3ea130af7f8b6fb90a2c6bc8550508de68ea5b1c5d40aa306eff2a2f9ddce1903fe9cdda3c3a817873ea583c4fab794828a93bd029d04d599a38f959eae07019488eba3da),(85,0x24f1bc95b380c58fb5b6c35003fbcab785ea461cc28fcef90714d9000de6c6e9a19decce08e5c001b0a8868dcde88d1bd31ca40003a8bea5d29fcb8caaefe9991bd34bc2f7fea6ebaae5d4aa9ec51bd35c0004cad0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b13 : CertifiedPair 21 :=
  ⟨(0,8), r 0 8 ([b0,b1,b4,b2]) ⟨[(128,0xcda08edfbed802ad05a3af802b17ced3f1a8ddefaebafc56019fdba591fdbee0b0e7466af30031bfeabcb74610a28ba6d8bd462885c7f103d93bb5f8bdebb1c892c3909302ad02a68494c8c28fe882f29d159525f1d09a96e32b059b96a689cdece0c15606aceff80ee401b1f9b4afa3e78c0ee40e91e2fbfb2b09018c97c089),(128,0xd7b88a460ee0f4ae468cd0a401b2d4cc9cca560bf9e5fbed98f984039fbbf501c2b0cec3d1fd8e98838126e8ed0598c58ddfcae78ef9af018c99aecb1ebcc9ddc1b21cc70188ee8de18ffab6c58409d9fb10fea8b8eb88f9bca5128201d4b0b6efbc8ff7b6f504af22d7a0d5b44619b0cff8a7e3b593f990e4bf834656a38a94),(128,0x1d0d5dc018babe1dae0d487fd960ee44e8695e88bd380d083a104edbe6485000196a3f1f5e3fdf5560182c3bcd2906beb09ece6e9bc82d5bd9c6beb37e6a898f8d2edfbb19a905605c1c29789c780dc8817c6a1a9d226bbf5e5de8f8546070027c6c39fcf15950dc790d39592f6466cf7c0b0f8849fd6b101d0ce9a21ecb4d7),(128,0xf4c796f9028f4fa600019b9aa8f95601e6d495e38984b64602a7eabee2fbcf94c084f8e5f7159501c291860d189f000183c395ffc1b3b3d5df85a71ed1b301e3a185d1adf32b0a8ac99ab5869aabe0159512f5aaa5d4ebc4a4c791a401d0d5dc15e9d8b6a18bccbeb5dc01d0d5dc02ccbe0ee433e6004e8691e4fb99dcb6c3cc),(9,0x3c79ddff5e00b03cd)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b14 : CertifiedPair 21 :=
  ⟨(4,15), r 4 15 ([b11,b0,b8,b6,b3,b1,b9]) ⟨[(128,0xf1ac84d3dcf1e207ebc605bd98dcd7af8c89e714cc29be91a59fb3ecaee6d74e138585958d85ebd23e0189b0a015a229b80064b2d198929afcbeda4e649bc887ee9bdcdef6edd5a508e4d442e0d1999fd49807eaf013e697c7f7b0df06faec3b96afbc189002d6e2f989e389dcd1c4814e018db9e987a7bb8b14cc02cb000d38),(128,0xe6d3b0e302dcbd86049cf1f5e593adae9be308e4d40381b8f5c8acf9128a148e88ccad8a06a0e814dad2d18da014e252e20003af94fff5fa15a2039482a0b79d91d115f804a9c2c9f9b40797de3ebdee18900488cdb0e64e01aa9bebc8f1b9a2acb5d7d00a8226cf0026cf0001b8fa8798c207ebc65c0033da96ce0888b805a2),(128,0x9ff3fde2e7ec830dbf01b691879caa0767b1001ecefa95fbfa9195e88ee64e04fbadb4b8eebcc0e2a80b30a20029b30023a9b78ea5a3e6c2ebf3acbbb815b811a49abed7a98cfac94e04bec7f185fb0df00196ee96eae696b2c94e06889af3fb29040001c290ec0124fae2c0ace5f69d0701dfc0cfedf8daf0eb9cf0b3890159),(17,0xb870036d9f498b8c388b5f8eeafe04e01)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b15 : CertifiedPair 21 :=
  ⟨(1,4), r 1 4 ([b3,b5]) ⟨[(128,0xeae7b24e05dedbe6e1f3178905c6e0feabe9df904e019ba789ec9dbec7a3bd1d0daee5925426d587bbdac5c497fbdedb1f60ec8ef2f608d632f9c3eaa180540de8001ef0fefab5d7bdd393a91f05d4cacbc9d35406c49a16b52ec3a5a49f97a8cbf2e502c9d6e0039bfef1e88af7e39482547c94a32511a9fc9606d404000901),(128,0x22a0a790b4e4bcb0f0985404e0a191a79b0c841b859d8bcde0fe542ef4c6c3c31501f3af85ead8c88c18b12a890046d2c6bcb8a24e2098adcafdb6a482e10a820de80005ead4deb39bc292bcdd8b17dd3ce5cdd59d8703c94ec7fbfe0dd304f1c2d01b0eb6f4b1b08fb5f2cc018c99a09906dbe9adf1ded21d35bfc0d14e0895),(128,0xe6a5af02929705e5fda996e90e9537bbffbd8c02839d9a03b5f1ffc68aaf06f1be3aec99e985ecfd8e0e9502b992e498c093f0a1ea03a19c8502b992e498f2d5d3ae9d0e9501ec8f0ee20de80006f1e1bcf4bfc20e9504b19782acf9b21bd51bcc0005ed83ac1bd555f6d595eabbc31bd501f4b2fc540cf4d1a9fd9eeaeeee54),(21,0x69a988b8fc48c8cf602d3c9d532f6b883bfeafefc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b16 : CertifiedPair 21 :=
  ⟨(0,11), r 0 11 ([b0,b9,b11,b14,b6,b1,b3]) ⟨[(128,0x3a9db904fbe485c0cff7c8b6a24002c9e7e789f2cccac1da2b49f7b4bd8fa7a4fabcf8fcbbc926e8ed74eaccad84ceb19ad8f0d1af26e8ed03dc8af1ebb68bfdeda65b8530a901d0d09633da0024bbcd9ab3c7e3edf901d0d0960cf7e5dfd0d285c4beb8ebd24014e2003590ceb0d2fd80959701cccb07d0fd8802ad0d09d9fb),(128,0xf601d0d0960a0013d9b9a2c0179721a391fcacb89ae9eabdea0ee40ec70009bd0005d49d8bce929880b605c88201fdf5a0f7cdd02b318f90d7d704e7f802dafddd9712d203a68f81b3a4ae2b39c5c7fd83f4a98903a1aab703cafb89b2aea68eb69103a1aab70ce88dd8a399e8dc039ee7a109aa8997dfb2fe8201d4b6ba1dcf),(128,0x9702f0cfdadf8b98cdecc36ded0cc6e4b98bbe9f84eebcb99417970ee0f6f80187efe9019bd1c3a0dfdee0f4e8d1eae8da1797039ae6b2eff9d002ad2ef4cbdab9c8d7a0c9bb974001d9d2d296bbfac8e02b06cabaf787c5d207dd06efddfca280aabddb8f2b01d7b8a3b7e5fdad871797070033bad2d97e95c31c80d5f2e1cb),(128,0xaad0be87abdfb281bcf8f01797030003c3b2e6dfaf8b04edbe66c9cee78da598839ed6e2e7eec0c09e4008fbee8f9bc3eaebedd42b2fb2d6b1cb82bff9c98cce561e8dc8b8b4fefcc7baa80aebf08f0494aec498a782e7179707e9f596bcdf11fc3aa7ec8303a1aab71db1c0969cfd8bc5dc95bba84031c4d0f4f2f6e9b9cc17),(30,0x18930008d682b2d5a4e5f6c68c0ee41cff8094ab89c8c9a4d9addf884001)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b17 : CertifiedPair 21 :=
  ⟨(12,16), r 12 16 ([b12,b14,b5,b0]) ⟨[(128,0xbde6dfb5c3cc3e05a2fdbe94d5b7bbd802dc80b205a4ded4a6d4ab8debafa9aeec0715c1fed98e9f83fbf5e6f0d0c0978ef5ff014cc9003e9085b98b3e45bb000783edb4aabccaf4447ca58ce58fb5b44601a7b0a9c08b17f80cc580b1ecbae98a3e02cdfcb9b9923e20b0a1dafac1e38c8674b88f8004f19aae02a9b69a0d36),(128,0x89e818ce01c8a8dcfafe860711d189a48a9385d9f8eeecd6aa0113d7e99cee9dd4b6e28bbd06f884199ede9097fec13e29dde083aab58988fccf8ada84bed0a5ab0110bcc8919dc190fc7ef5fcba03d6d4b9fdded6c2f398b39df408e1e40190a5d389dcd882808a3e6a80eeab9db7c6fef8b1dc0181f084a01ce5e7f7bc81c6),(128,0x97d9bcfee2c0e2d5010ca5bca8d6889ae6012bc6b8a6c0a0db3e26c589dd08ffac03f9bdb7c1dec7c3d9898aaaa03e09c2a287cdebd6bc05cdfe0398cde6f287868917f806c8caa19e088be437b3f1bca6c7a0eeefe617f827c490e2d5833e0ec18dbedcb910d802dc95e6bbeca5fde2e5e1b6b0d54803eae2c2e9b43e01fbce),(128,0x19af2ace9d284bf819af8b8c39ab9f38588011e849cd5adf58e85aad702f9e7fc33b69883dba394a398a83e41f686baab02c6acf4018ca9b9a9eab006898e52e40001cc8000168bbee384a1baa794188003a7fca8dcd4f0f8eef3c7e716d401f5b78df9abbdbf9e3e03c0c2c4dab8cc19fa0393c2a9a2e28593a3af0701b1dc),(128,0xb392ba9ca0ca92e0b5ac06f8844a8dedb9acdf82fbd73e59abe096bca2f0e5990701ab8c84e8e4c8ac08dbbb03fc90a0ead4baa50703aba0abc98f08a1db08a4fdf4b2f0e163f1b88a29b8001afcf18ef689e223608584c5ee9d0101bce7acbfd2d7a9d2c9b1fc3e15fcb38bd8cde4eef657dcbff001d2a2f2d8a9ebb7c2b607),(14,0x52b0cea78eed85ddfde4fc1ad00a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b18 : CertifiedPair 21 :=
  ⟨(4,16), r 4 16 ([b17,b15,b3,b5,b8]) ⟨[(128,0x88cb9df615a01091d9ae91b713b6028c0001e7facdccdbe1e915a01099e6a7a48115a033c6f9cfa69915b816938c93dbc3c583a607078a83f9bbec9e88cf069114fdf7e88ebad697b7bc0b27dea6ddfdec1301defa96bc9eece5b209ac019ae8e9abe3f6f2e8eef9c1d29115a00290fdd89a8fd5011cb9f18dc94e0ff0000d36),(128,0x18ce6b800025f6a289d7dad4fbb4d31ebad0c79e68ffd5aadff9cafe09b78e1fde0001cee00003db82b2f88ad2cab3eeae96ae4e13eb97a0feb76889f58825eefaebb5b19b0685e013d9b29bcd16cc30b7002e85dae2adb7eefaedb3bfb58a15a001c5e9a8b5d3fcb0e3f8cb08e4d47a9dd8b5acb89694baa3eade0102aed0a8),(123,0x9f6d780a6a0fd80db0729b000339ce0f4bde5d3804e05a69debc0c8b1cc8907cb8b14da00608584c5ee9d0160c00057efcac2acaf830104ccd4cfa0ecf28fdda0bbd00102d4e6d1c6ded5cb0687e27590b1f3e3bd80e7a8d1b0cfcb0108ad9d92968f92b906c1c60199b9d5b1d1a3d613b05c004ae2a1bf4820c1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b19 : CertifiedPair 21 :=
  ⟨(4,14), r 4 14 ([b8,b5,b14,b17,b12,b18,b15]) ⟨[(128,0xc2f490d2e298f5a613b61ed18b8ff0f99aecf4fe9efc150d95c3868a8690cfab010ac693b9bb828bb513b602deeddefdbe82e58dc6f60115b300108588ad979f13b675aeadbff7fe8815a427b481db9c3a0af20002ea8781e3adbf14e21a9b0018cfb7d1da17fc2a8f002887a08f15fa63000ed9dad23a18ec0018eb000ce24e),(73,0x14ef0007cce5d5c3fb83f986ff0733daeebea4d78aa60c8402a3d4c6e7b89e9fb48f1505eda6a0cc948e8803c908ffd1dd8ad1871b3be3eef4b3f30d9c0183c9f29fa20118f30004e4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b20 : CertifiedPair 21 :=
  ⟨(12,15), r 12 15 ([b17,b12,b14,b7,b0]) ⟨[(128,0xf084a204cab286c4baf388a989fdf73e05dec2e9b7b48fd0c6983e3aa693de93fd9c94bc5e81adec02a7f9f1c2fc02dc80b429f3000cb70027dfb8867196e6f8019593c1c9c7d99b17aa05e5e5b497c6edf88bcfae0703dfb3d883a7f89a8dc2e3d6ccb7eb012bde9485c8d2e63e07e5f79e8b88df9817fa0cb700028c000d38),(128,0x22e8f8edee8793b3b4bfc3e53e06a5d6e0dbd6c4f43e15e9b6d79db917fa14df00108bfbf89c06f8841ce2f3e2b4fb8ea6abbd3e11a28107d282069686d9a218d038c793c189ebbeb6c717aa0bb7ebc0fbccbaf1b07196e6f81e96f9dde3d2baabcdd7f0803e68910004869581d58a8bcfefe78d3e76d09ce4feeaf582840181),(128,0xcdd7bfe2f582c6fd90983e0780bc8ae68dd7cec6f19e3e2ca1ecb69cce8a1beb07adf4a00df00c00158b82d0c7010ec70052e40005f2918be9c3c708ffae5ba7ddf9e7f8e9dddc8b3e01838df7d9eba9aa86a594c403808fca25c8cdb9a49eb002cfcc8c01b19505ce8010e2c5cfb894e98a8ce0188062c80001a5c474c289c8),(39,0x37fcf9cc97a4e690a5efcecbaa913e03d2d187aecc84f0da89071ed4b1f0d5bebb08dc91138cc3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b21 : CertifiedPair 21 :=
  ⟨(4,7), r 4 7 ([b3,b8,b18,b11,b14,b1,b9]) ⟨[(128,0xaf0001f5f89a8099d0cfa31f10af006de8fcae8012da26ffeea0bfaad98ce816b50ea2abded504a334d1d1b59cb01f169da3fbd5990ad255c8a9b6f7ddb004ccba01bb89fe4849c38bf0929becc99848038bf888d1f7d7f9ddaef7f94e01ceb1cfd48894cc02c9828c04f1d2cd08d031820030fa007dd9c88db7b34e04000901),(128,0x7c5c922bd000acee38b0b14da0006f6002787dea5838b87f8a8ddff0e8068920016f794d6bbbff34e1ba99ebcd5af85a606fcb611c0e1fc1529b3003c869c94c6f34835e5b5f5eafaf49602d89a058fd8d8d21ab31f850031820031810004c4dbdcbeac97a2bbe1dbfd1b27afed81fa8a8fcff697d4ec0bfe058fd1c1db4e10),(128,0x88ab99b6f49ce8e0e34e15dfa4b5aadacbeabca3efc8128404c2da84f094a8c5b5a0ae03c8f8019db3b3f196f19aeda8480a92d0b9fbced5c2ffdf4e0cbece96af0714d90001afcba1b3d8a691c309a7a91bcb0061a0000a8decde9fbe80b1c84e01ac94f88c86ff4e0780fac195df48249fdc809de0caad4e09d1dfb9aa8291),(10,0x3af88ca3eafcc6a74801)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b22 : CertifiedPair 21 :=
  ⟨(2,7), r 2 7 ([b10]) ⟨[(128,0xcd158903bbcc9fe1abd1c1efb34815edbfadb5b5b71f17f5b492d118b70383eadbcbc2da924807a7db89be83b6482cbabbf3ebfecdddb89dd302c9bac422b19ed2ace3f7fece48509da6cbd8dd3205a6c7b8bbb9fcfa94138d4badb3aa8384e6e316bb30ca08d00184b7c7da4807a50005d3b2a8d8ab908b295de2b511e50901),(128,0xf7c1c8fcd6aa178508d1efe871894daab3e8c5f0a1971904c8a6f6a29ed317857ddcdc98ded61ab302fc8b9fcb9dc3aeadfa0bd102dffea59ad696ef1b4ef5f4b989a01b05c38ba9a5482ef4ffd9cd19df01bfe7c4029109fea1b8b4a6f9c4c9f15201ed87afcad5b56f8d3ec6b29c10e201bde6b89583bc5203bededda6c2b5),(128,0xdb818782cffc4809f6d297bff69ff39d5204b28c029101f5e79286c9feaaa25203fbdd82f8029111a485ff8fe29e93f1520bd694a40f03d2a8fdd38e029104af8bf396e30f19e0d0c0da879772b102b7f084e880a4fedf1508a4a79cb581b9ccccac0e8001ba96bfca939cfbb90e8001b3e2e31bdb059e90bfb9bce6ff19388c),(128,0xb9b4e0b8d39091d8908abc78bba998069bc8fbf4f4f884a03801baa398d8dd03c8f804b7af8fcee1e7e7e7520494eedabca8f8835256de8f81a7be9207c5c50acee38b074c9900518ea58d5202a5d3e39fa4ace70db42de4e5adabaaa8bd5258d5a0f5e6d4c0a5a90db40d9ee99fa10d0187e4a5edca92029103b7e198c9dfce),(126,0x4b1d1f1f98f865205bbacf7fcf8bdcf048b0c8abeada9ac92e5ce10e20486c0b9fa9384c799c399dcc504e157ebe2a89ba4b9facd83b7bb04e133c9fb8dd6d9e7ce4810d8da96d1e8c9f28bfdd78ad5f304e17ae5f49f8f815201c797e6ceb6d2d6d548018decffa489d6fe9d09a7a544aff88edaf0bbbabc520394c990)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b23 : CertifiedPair 21 :=
  ⟨(2,15), r 2 15 ([b7,b13,b1,b22,b6,b16]) ⟨[(128,0xdddfe774f48f9c4cd4a2a3bfde01f0faee02accb9eecc0b98a0883de44fc0065c59e8b8fd5cbb1d5d4169269a8fe99f5eaeb91f0bcf8524997eecbaee8a39597520288a5ca89fc01f0ddfc1ee6b69be3a3a2e1bf07e6ec44fd00088ba383fae4b1b9f9f1b785a2aa5206a5d7c1a2adff88420dc0a486a1c507c9fa1210c80d38),(128,0xfbaeb7f7d4f3bf94d48c070584dde7dff7faf9c2d6013382fead8f83bc9801f0ffc875f5a6bd96e4ab0888b808ada396ddd599b105cad201fcd6b19f15a202ab8e8faea69ba4bf8c0adc0187b4d7c689d1d20102abd7e08ddebeffe5c9c3f1070585d6c886fffcb7ce0d099df3edf2ab97e3ec017c8b000291c5d4e0d9e5a29b),(128,0x82971d01c5deb1cbb1821beb028fc89ae3a30101aaceb788fa9edf10e24fd00023ddb59991c8c4bd91ffbdd4a5505f8f8d99a0d1b78c5201bbdecda3fbd405cba814dee2f0dee1ffd9ec15f853b3adaf8da1c6e7d1b80733a7e7dda4fac7a90102bebdaf9bbcf4da0382ca9c05bef08c9c01f19cba76c494c7ccd08408a5aa72),(128,0xaab85203d3cae08288b381f4088f8102a7f99cc1e7b6f9138d29b600298f8999a38894e7caf2e6b21ac301d4a2bbe697291888a0a9cc016fc5cc9582aecd9a8dcd520ae5aec2dec5ade1fbbc895205b98f9cd4ece99c071696cdabefef84d1c8523bfa97f6e9e68098dd0d01e9f3ddcfe0cedac11aa9119f88e11913fccfe7e4),(91,0x18c00001adcabda2b3caacc9b68992a1f1e1dd07b936c7a48dc0a0b7a0dc9c02dd858702d5a0ff96faa2f999f8c907059ca2ec8e9091b19a0d02ed82f0bd828dadcebf52028cf782c6efabb19eb4d51730a9004c970053c39cc994)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b24 : CertifiedPair 21 :=
  ⟨(9,12), r 9 12 ([b17,b10,b7,b21,b12,b1,b5,b15,b0]) ⟨[(128,0x22feeab107eea40696eb9d83188006fb001880c7d3c3bfd09a89b70dc4c6dc9fe62efcefd2d0c195bf4407aea7c62583f8e4de19d8f690aac5bda68086d4bc440d8b89e0ba02c6aaa430a700019cc5f9d4a08987dd98c1b4c99da8e5cee4f4bc010196cec9ca06f88430d10002d7da9594eab6ec06f88433874416e2000d3e),(128,0xdba208aae007e9f186ac9cb6ef8684a2df961ad808f6a3f1441fde0006f088ffeb9cc04430a5006bae002996b9b4d3e0ace4ca8ab2fecbb08308fede02d2e9abbcaca3cba814d8038982bee48bc0854430f90044fd000ff9cedab6e48caacaeaee8ca6ed9facac0102d5ff8b93dd8770f981b61ca1b9a8e2add6ef07d0e20ded),(128,0x3bdb4a69ae683068b983eb50022d3000fbbdfae1c8429df000593fcdaf6919a06f8840cb78107d0e202bce587add3feb4fbc9cadd1c8420a64429df002a890019a28da4d8e6f5afb7a40714f4f6bfb2d6c691fce0998309b4e304debce8d09525090013c5f18383cfb6b884a68f011d8f88b781c5d087cb14d80199a5bae4),(8,0xdf00029b5005d8c)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b25 : CertifiedPair 21 :=
  ⟨(0,18), r 0 18 ([b6,b16,b13,b8,b12,b3]) ⟨[(128,0x83a6aa04af05c0c19eafdfdfbfef63b8d8d84fa70002ad91beaff3a8bf5602eea3c2cb01d0d5dc6af2006af10002f7a8afe8bc566af2006af10002ad928ec7b09e8d5601a9fdd1a4cdcdb2a086d4910fca9c8feebf05afd2e0a8abf092c9ad5602d584eac49c94a91bf102d584eac4aa90d31bf101a8b6c0cc8d01d0d5dc0d2b),(128,0xa19f98e4f4ac01d3c5ca01ab8294c8b9d5f39fddc0ac01d3c5ca13d9e4aacf039da1dd03c59dd7858a93ce82dbd1b497bc564a88f0b88598c3fc981bf102e4debed7d88e8ffab5baac5608ad9dfa8b92cbc101acab24e8a4d7b6d401d3e1e61ebcbcfedf90e0560195dbea8fbac7af0b0da683c4ffd88399c104af44b8a9a7e1),(128,0x6fc2d20bcfe19ebcfbc2c6562fac96d8ebadcca9b71bf156b8d20ee414c1ef9eb590c991e99501d3a9ae03dcb190e291e9bcbaab560b0008ad9dfa80a1bba35eb342b4a3a8c1bffe05bdb8108ee1c6fc8ce187d0fb039da1dd05a2f1ac839fa5d1c201d3a9ae35d6c7c09be5468fabb818eb0001edfcde81e48a1bf11e83c58d),(128,0x8bd009df4dbbfd89edd7850b45b5f9dda7daf39b563ca782deb1b18dc3f81bf140bcf5c3a1a701d0d5dc0189a293fba4fc9a89b8d4adf7018c96dda733df001fce8a87fae9e78da3bdaa018c96dda71cb9bfb2ec56489dd8889ae9ebc8fe070199969bc886eeddd5018c96f9c302f7acd5c687560180e9b89bb2b783c799d3cb),(128,0x8c95a5f144adbfd8c28972c705d0f1a9bb8372c70d8d828ba0e58a01d1e3ea43911bf167f5002ceda5e08e039da1dd03e6efb0a886e2acb1efc283a756018bf5beca89b8468e829003adbf93c3e1a0d0ffff83c80ee404ddb6e2eccbe9e1dcd0b1bcac56059fd397c4e493abe20ee413d9b9a2b90fe99ab2ddc1019dcdb28fc4),(67,0x2ce9000199fde8d1d2d483c9468de5f403be8489a6c7cdae42ecbb920ae98ab5b1f8fe928f95d79917f0edbba8019a8098e6efaaaca2468de5f401a4ddc2db8087e101)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b26 : CertifiedPair 21 :=
  ⟨(11,12), r 11 12 ([b20,b17,b24,b12,b13,b10,b22,b0]) ⟨[(128,0xf0e28837c3001d910001c3c984b2d307eaf80fad0008fd0001a687ba14d42d98001d910016b4ffd6e6c2a307eaf80fad0008fd0008fe003b9114d430a6001082f8b6f8eae5a1d514d430e5001f809c8cab05ccda0290a7b98daab688cdfb05ccda01b2b6d3b214d41d91000fad0017f4fa948017aa0fad0016e20016e1000d3e),(111,0xdf0000df0002bd08fb3f0f3abcc8ffa83f1e5f50998a411ce0002cac6c0bccf0184a6988802d3ff9ebbbab4dad601f0e28838d90001c9de93ffca89b107eaf802dcea9de614d430b7bfce91ff98c8fee586b71bae18c00022ff98812cb8ea8ac2348a001bbfb0e5b1eaddcb88ec01)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b27 : CertifiedPair 21 :=
  ⟨(10,15), r 10 15 ([b1,b6,b14,b11,b21,b9,b17,b23]) ⟨[(128,0xa6b5d5aa0104939a9790e0ffd9c98c74f493f602bcd6eeac97e5e8e5a60888b808ad9ec9bdf7aff405cad25ddfe415a220fb91ec80aa92d1ac88939886130a007ca6838fddebca011cb8bf89a392c3e287befd010197d30003d3e9b8b3d0e9fdb9481f8486dcfdf7c2a79f08a0d002b8b892b5be0bd7f1e288ae1dcf10c80d38),(128,0x9bea96e69ddcaabdd0028f82822a8f0003ad9df382bcf7cf90ab08fc807094d989f6d382e983d5cc9a0702c8f4d9cea297acf7b08ff5eeff0105f3eb8c88b301f19cba01d2c6bbe0a8cfd60888b804cdbaa282eda6e3ca0885ea57f1cea2adead808a5aa01948ba9c7ecc0fed3b98edcbe84070295ecadf4c4fc9adc8b849baf),(128,0x3bcfb8090adcab4bb8dd3c5d5ae074be9000198dffca782afcd1752db0036d685eac9abd2bae7a3c4010b918ab2baefb7adb7d5de17fa01ed87c48bfdca10d228b691bbdcad05cad215eaf487cdf2dd15a23edd0022c2beeca2bd06a4802399c1c9c1bd93a7ac80f617fa058fd8ebb94236a28f85e5ebf00285a7dc36a20003),(128,0xa5a2df990883e804cffdaaaf10d214be9c9d99e0bdf9f789ecd0d6f50724989fc3818a9d94b792f0f49e93d00112deb69b83fac7cd05cad260e3ffc09415a201d9bba0aefcc1df87f0b6ceb0b71882229bb0c3b687b4c8ebd9f89b9a94fde21ad215eb99d18c9dfa4011c0f7a0420ec70029b60006a3d4abecdad3efe0a507b9),(70,0xe9d0029b6002da2cff6989be8baf1e8970383dfec109fc196d3bbdeabf9a9079aa027d49dadbbbdc5de8dbae81ad216e20025f3ba958d83c98ae4ba188401a88efbeb9feab6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b28 : CertifiedPair 21 :=
  ⟨(3,16), r 3 16 ([b9,b17,b8,b18,b6,b16,b7,b15]) ⟨[(128,0xc1c23614d90014e00037f400399c0004e6f7f993a4361f92b5cbf0f1c7fad2af8a3638d0e592d28ff1e1dae2a316b304e79785d8b83602cca2f28c97fdb695a1b6ca08e0a023bbacd081c808d81cac0037ec0004d5f59cfac9ffcecad85071e0a0ccbb9487be231dd4007685360195dafa8ede848212bb04f19fd82903000901),(128,0xb7e3f4daf08d7dbbfe05878ff519d74dbac7a1edbfeb07348cf29b95af90b71714d90005d58aaf8136029f8ad7bb960190efa201f1a218af3ae200399c004b9784b9eeaee9b60a8444fd001b858d9dc5b887191dd40011ba90ac3641de8c8ec9820701c8a2e3d58b8bcae78196bea59fbe5005e886eea4ed9b90178729b70006),(128,0xfab8de360daee08e0714d9001cac0037ec001cabd184f8dbb9cfc88dbea1e4b60d14d9002fc3fb60af880889e99ec6b0a1b99f1bd337f40012a6b5c4fbfde0fdc4cafdf50d0bfab5aa3605d9d7dbe4db99f8130683d3afc994c7bca59e973614c6e6fcedddd850139695dbf486941307dcac9aa6c6361b9890e090dbedee3627),(50,0x399c0045c2d4ad9ff63602d3f28df485c18d3602e981ebcc8dd6bbfd84e5d5503e9faed6d0f1faf0c7d8d2c317a225e28bb5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b29 : CertifiedPair 21 :=
  ⟨(1,12), r 1 12 ([b17,b26,b24,b22,b21,b3,b15,b9,b0,b10]) ⟨[(128,0xea48edc82eb85088efb64f187840df67cbce0e7d8a8dbde0bf44cb4919df6ef012a870001c9000d99d39bd6cb8805cdb002f7b4dfa396e5e294b6cdbdf80101deb40797ce2de7f093e4d98399129037c1005f8ce5bcfbddf4da54028ed7d7bf97b9e28ef5bc4605aec4f2be02d0a29258c918800fad000fd70016e2000d3e),(86,0xdf0000ade0029af000ade000f94fcc6bbfd8ae1d805d0883e9b0013ebfda9fcc2ac8ef6b2d51a8202c1a09b90aad8d80e950c0049d6d0eea3aef9b1c29701190005c0ee1ad844f7000dfd0041d3b8850b29b0001bcc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b30 : CertifiedPair 21 :=
  ⟨(9,16), r 9 16 ([b24,b18,b28,b4,b7,b5,b15,b3,b1]) ⟨[(128,0xe0a20115b3002cdce3dccaabc28bf5a589e7b1014bef0001cdc6c7e9f9b0efd407d28e01fe83edf2e2e218dc22c3001fbef8a0b8b5bfa2affdc302e583ba37a00037df0012e60005aba1d33655e8d9d0a9c507d0e21bd80029bc002a900004cffd9efd12801c97001cac000bf40075f7eb98aeabbd15a02dec3619d8000ce244),(111,0x14df0007ebbeb1d7bec9c3f5b1d6eb04fae404d4d696a2bbbbc4e8fbc7cf3603b7ff94b3e390b7eb0f01c0ff0003e789ae95b68dfd9e1305b7a589a6a49c931c8a29b5004bea0001c9001cf7cb86baaa8dacd48e1d1a888aaba403d12ddcd6fd84f0d2f2b12303d20009000183d4f9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b31 : CertifiedPair 21 :=
  ⟨(1,14), r 1 14 ([b29,b12,b19,b15,b5,b22]) ⟨[(128,0xe0a3f18e1b06c2e896d9bc1b05d09d8afabd10ca2de43a03ebcfbcaf84e981d6a0b4fa08f9e30c98a09806b0a843ffe7bddeb210ca12838fcba93a7c81bca2e6f998fdb0cb8502b6a2e822b4ada2dfa5a5ed8f078dbf43ffd2faafe805c3a2768a0df203da004ebde8e685a7b5e3891b9544f4c8efeee63211a6f2a10d9c0901),(128,0xd2e4f2e583b1195ef791dbc6beabf308dc05e9b3a884dcd1b685ddb518d201dacfe9ccd987f85407c6fb97d217fc0384b2f5c4f2a1c01901a9f28293ccde1925e8cdd3a5aa06a1aa33b9cdfa15a41bb6e0c19a9ca9c7bdfaf9e55403a8909510ca11b9c89a3a1caa0026ba000ac691b793bfc8951b03dae9e7f3cd16d001ed87),(128,0x86f2eeb1afb2b81332ed92cde3d410ca03cf908ad4a1ed3a1984dbdcf5c0d0923a08af93fa9b01ec96aa1b9db6a9da84c99c039f9a0c541caa0005c2d382a5e996a691f8d9885401d8c0e1a1cb8dd08cd1f6fa1553b5002cfe0005e9eba79dfea7cad6e5950789d606d6bc16d007c8bbe1b4cb10ca06dae39b3a02babdda83bf),(128,0xa3e0e082a5d9ce5401efaec3a1d7c2fdb7c9b5a79ba50883e0058996f4debeeaa5aac307e6ee01aa889fa010ca02c1a83a09c686d4d2c98e029121dffeacc2d8ab9c8e3a0188bef0f780dd0c8a02fcbc9bb7e69f10e4019afefb8aba8d9880fa5407b0e9e2f5a7a8a9db5401daf5b7dbe30f5690b2d4dacfbe1290048387efea),(128,0x540cae96ded2cec9f5b2e4f4fdfecc03bee403eaea90aedb540198d29cce84abb7c73a25e1dcc05404f894930b23c180d5b9f0febc0784d3ece91888c2818fcfd1c7b0adde5401f9cd82a4b5ffb0a1c1850d1384e78ff9d98205cc8010e5b980d08db7b3accdbfeddb85547ddf16d015870002d3df9a9ae9bfc4d20d02d5baf2),(42,0x4acc7a0ad9abae380ce93b79e03a1f20296d2ccb1a0c0542ceaacbbb1d3ecdcc09209bf1efa83b797d8)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b32 : CertifiedPair 21 :=
  ⟨(2,14), r 2 14 ([b23,b13,b22,b12,b27,b10,b19]) ⟨[(128,0x83aa2bcda8a3e6c2b9f4029880fa07ab0016f7939dfeb6b908a0d20282b9d7f8fb83b0dd98d4c474f48f9e4cd3fca2d3ed01f0faf003d5b896c8b6cbbe50ae8c9202dcebe7c698c388faf4028e89e207ab000180f6fbc7edbce50883e044fc0004bab7e8dbbff5afae8f71c8eda40ea9d9c193c2da07e6ee1dcf10ca39000d3a),(128,0xb5c916d0118ab6ce9d05cbaa1484d5d5f8dec615fa01bfffe4cbc010e22dd9b5cdabb9ad05c8ea01bbbec2fea3879e9cb215fa79bf80edaf8513ba0af20034880001eec6f2a1e88310e0028fe58081d4a9b3a0b48bc6a315ba7cdcdfac91d98bbe500ddec0e3be522deafcbee2b6c101f197e205c0f6d1a8c28f99d9dbdc50b8),(128,0xd8a282a0ef523eb30007ffe2cae4c3f3a5a7156291eaa1eae995b3e9940a862dc7dbe0c080d5ff90bd1b46cb8bedb486dcb652119ed5c21f15eaf480e2999e11e5028fc89ae3a3011fb40016b70008ad9de78fa38ee905cc804b8ff4c78b85fe07b3902b86c6c897e2cde508a68213edd0f3d4b5f905cbaa09c39015fa13da8f),(51,0xec60001d7f9c8f4f38a8ca987b0820705c1bfe0bae0abb0dcc2daac08e906eeaaeeca96fd9aa2c40b02d584d98fdeb40d4dba)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b33 : CertifiedPair 21 :=
  ⟨(3,6), r 3 6 ([b9,b31,b17,b0,b10]) ⟨[(128,0x95dac0aea48cdbf6c0f272f5b6018ffcb8e29caef4a1f4cd854a3d8cebdbd096eeeafdc18703a1a52adb8e968caa0721e6beb607218dbef2df8b98bfe81bd3069dedd3b6fbbfa34a02a0a2a0e6cbda1aff06f5003bfaa7c68cf287eba916b338988af2d4e9f38615df3399cce6a3ac073386c2c7b1a2138f0ebd98dc010ce250),(128,0xac15ba52fb0042ecb780819388fbef169059f1c1a5a785ea84d1f3072ad5c6c1c387c4fec91f3deae3b1f8b50167b890be96869584cd9fc08b1690068dbb9d10da14bb9cf8f9e7e6ba05c8e277f2c6acf3e2d3eaf413b21d9b9892ea98f4a1fb070abde5c48e8aca94c6bfc288169005c6ac9ce0ddde8da6800102d3d94a02e3),(128,0xb7c14a079293e0ddcd01ef98d00483adbb809cd2bda906a1c004faffd2f9dff8d8f7f20703cdddc7d8feaee9015abdf8d897b08a05caea028be6eeaf8eb1a0f8aef3f88384071ec394dec2bbabf7f61703d99eb8bde9ff90c0e3b70141cadf9d8f9995f3e897482495b1c49c914a01c082f9dbdfcaf5f407ebde02899bddffca),(128,0xcaf64a0c969cabd5dadded159158c4012ca5d4e0aca3edaf8a4a44aff7c39ca4fea881078cb701b0a4e7edd5d2a70714e20016e20021a28f95f381b74a448cc59bade4159126e5fd9bfa010a97f6ee9e8df3f2e89aac961bd3229dba9fbea2a29ee60144cb86d5fbe38ae010da0abfe196d7d605c88c01ffb6a1b2ae12dc08af),(128,0xbae9cef4d296a1f8f9adf9e3bad61f42e3dc97f3caa5dbf7829109fe0bf89bcddc17e1058790840133c9fb8ddffae9c44a0587cfc5ec969d93dc4a298df9809aa9f9b7a79cbeb412e25fc6b5b90705ef81b5c2074ac49bbcf694fbb3b2bd1bd33ab9df9f81b7d79196c612e26dc7f7ef9ab684b6049b04b08ab89b8de1b29c83),(128,0x9084fe23c390a504e105db8288eb8ba1f0a9fa0899c3058d9fc2eea9edda92b1e6a707fda701c7cc0720dc93a3effed7bbbbb94a06979594ddced94a31d09af7cbeab08de68b83ace803ace44f86dfa2b5cf849802b99c6bfcc8ef0f05aaaff584a0e5928ec64a0383a28cbaacc59a18b579b6cba4f8f4de97e1ccf4049fe511),(17,0x3eb50019b8f187ed828094a2a5dfc6cf01)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b34 : CertifiedPair 21 :=
  ⟨(3,4), r 3 4 ([b9,b3,b21,b15,b18]) ⟨[(128,0xc0a5f50cfb7ac4c3bf1929c50014ef00019db58adf070fb7a3a3ade3adaaa24e06f50014d90005cea68fbea8e5821a9402a6ea91178714d900448d8fb38dd609a9ee3191b4d4de02d2fb9e07cd000188b1f2a68aff1a9407a5edd5b18a09ac01f5b6cc8ba3b397b002b5eab003bfba92b2a523078f9ce107aa06f60003000901),(108,0x1be10039e48be6ac8491e5cffcfa088f29b00029c50053bc0004bff3b98dd14e1de68ed4ece4dfcfe3edd7fc0391960dfd0001ded00714d9000de80009c0e6a2faacb80cda55ca93a7add2a30799a666891306f50061970002da9ed7acb487bd4e6af2b6c6fc07ee80449da3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b35 : CertifiedPair 21 :=
  ⟨(1,6), r 1 6 ([b15,b31,b28]) ⟨[(128,0xb7e5b6d4eca98e2305a087f2c4f68e8ff5234986fd9416b9458df19bdfac16b901b7dcbc8ba09192df2322f75467d10003eed48bb6cc82e0daefbf9115e536ab85eed1fdb8fa02c9d6e003d20005f1c7dca0b1a1a2e5f8ef4a1ac29a8885c597c1bca2dac6d94a06cbf3c493d9c8c8ef2501ac89b68b322eb7bd939607fc0901),(128,0xde4a27d296cf935ea506d59d4a0c969cabced0eef418b538a281fbdc18b506809297d9baae9d06f90ace0009b8d5cf89fde4029f18a8007ac7a09e1d07c7f9b58a816eb704b08ab4c8848fc8c9daaa8e1f0ace0049c9a0a29881d5ddfdd51f12b3a6f9eecdda9609fe22b4ad8faafa84e69d5401a7b9fb99ab17e130c10032a3),(128,0x86cc028f0595ea8bae92b884e8c4b85426960004adcb0d03b48e9bcf99f21bd903b48e9bcf99f21bd901f4b2fc5406e2858899c310e430c10067d100019ba6e4ebf4fc97f5da150896cbfacbc5d5a78192152ef49b839454069690e3d8ede8d992aa19dd1b859d8bcddb955404d48acca6e61923eef3d29796d319dd1aaebcad),(128,0x6b2c6b9dba0b3a24a0187e4a5edca92028f07e7b7e8bec410da50a5a19dc88aef954a01b4a0edbcee028f3de983a389e98910da0596c9c88baef3fea3a84a5695d0d6bd8ca6540392e2e4c08ae396834a27d8a6aaefa08c543ec5ea91028f7ff6cab58092dbe9fdf2e309c140a0a1c8d24a218ecba8bbc992a7c65403dae9ef),(86,0x26c20023bf8ad30b03d1eddc97d0d4e310da02fcdc92cfb6aad6df954a0b81d2f1f10b05ef9287d1d1b74a6bc6bbcfcb0b3ea7a9baa8aecf08930483b6fbadc7988ac80e8a0c919a87b90b48b9540293b5e5c58d10da)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b36 : CertifiedPair 21 :=
  ⟨(10,14), r 10 14 ([b27,b33,b28,b20,b21,b22,b19,b34,b32]) ⟨[(128,0x4230f90002d4e98abc8d9a9593dec14206a5d6d7ee8591c04206e7efccbb810797ca0cb60033eea8f117fc64c4000588f09dbc97ef9ade0709d1dfd0fcf7f2eb95f7a80151faafaaef81a09508f7a85a8f0001dec48fd8cff210d22ceecaa8bfe0f0fce095cb4202a7af8280e687b7a6a19208a0d20188e7ec10ca01e1000d3a),(128,0xc783c4010290a38cf4bdb990a2bdef079aa21c8b000cdad08ca6c5caab4205cffaabd4ada3bdf5c302b4fd8402aed0aee7f6a0e7f7d40701cae5fdb6dafbc9a1b40107add7f1088dea02e1fe1ad40ec60030cf0078e38df5dad187eeeeca0182a19eb806cacd958693f4d10298df82068be6fded99ff08feda199eee80a4fae4),(97,0xe9c0001bba7b586f1fb8f83c00705a2fd8dd8a796b5e60114d9c98fc78b8294e54223958badbcb6da9cead3cbde02e382dc1393e5ca979bbcffc6e08905d08415fccad1fea08ffc8401ef9dea2feac593df81adc9f506a6da0fa4aff4d5b08ef3)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b37 : CertifiedPair 21 :=
  ⟨(4,12), r 4 12 ([b20,b17,b24,b21,b19,b14,b15,b3,b0,b34,b29]) ⟨[(128,0xe10cca6bf3efb0b6c3f3e31391040007b490bb0129b0001fc40031810031800002fadacbd3f0e39fc586ea9eac0760c00030a20006fe000190a0abb6fc9f89ca25040003b3ebccdba0a30108f6b9c34e30b70034ba0034b9003edd000f9fcf879e99990797ce2bddeebe8de1ad188013d9b9c7fc4e0fad0016e20016e1000d3e),(104,0xe850017d6dfabeaea0dbf19000d9495e5d3bfd407539b0001e395ddf4e3e8b10b539b00029a9adcfe95beb594efc01bd510c999cc8798bb0f32d5d7d084ddb9ca891b0ae6ceab94def391864e03a88ac3be08a70393a7f28ddba90df60592f684f1ee06efa5019f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b38 : CertifiedPair 21 :=
  ⟨(1,8), r 1 8 ([b13,b29,b16,b35,b26,b15,b3]) ⟨[(128,0x89ba5411c0e1fc17e5058f9fb2a2e2e3543beff982a8e501d5b2860def0067cf0016feefee9cd6f25406d8d9b3feeab792ddbe540e8091aee1ac2507d483f7f3a2322eb7bd939609a40ec6c89685969ac6543e8a0021a1f89980fad7eedf542ec3b7fac6fde388f6af4667cf000187cde3ecb4c0b4c85401e9bd08ce08000901),(128,0x30b70001f4f8b85401f3af85f8c4b1e21b89089ffadba31959c8a8c6c01b8912b5eb9bd38ad3994641fddd96f9b8d389fa129030bf0016c90022a18df3c0dceaf4b915be30b9002ef5b992d5546bc6abd2d201a89f50ada1d599b0de540cf5c19885d09a84802312e0c4e3c1ca884601cab4acb8b8e987f309fa36b09fc7d494),(128,0xfa8fd0bbdc79a9841aacf59ce59c0ee201f8b2dbf5aeb501d0d5da18a8000383a1e483b991bb46019b8ae5c2b1f1b0cdf008d3ad269400190001c290f00d07fff4afbcceca91df0f018f85f597accaf6b6df0f50fccab1d693dc0c8a30b90048b9540dec0001e093d6dabb8ffa1bdd2ca2c4ab8dd6851703b3e8e3cefeb01bdd),(73,0x1893002d82bb96c7fb0ee203b5f1cdce83a401cea08633deb7fe8befe4c1b0c5c0daaaac4622c6cbfea5dae0f89cd7eca89201cea086179696eccc0ee235cd92c0b580b4bf460bdbd0)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b39 : CertifiedPair 21 :=
  ⟨(7,8), r 7 8 ([b16,b17,b38,b13,b30,b20,b0,b27,b11,b23,b28,b25]) ⟨[(128,0x17b4369391f5d9def5c770fbbbf608fd0008fe001d950033a214da06fa00078f0001c799e7899188d1c2dfcb8aa90701cfbaf6a1fac1c7fde7ec9993f8a8ca01589d00208e94dcede2f306fa9044ff0010baa39dc5f897ebcfcda7b914dc0181cf808cf8a09cb7b2ec50d4a3ba05f3cfe5c3c2cad9f902b4a18a339217b40d46),(128,0x29e50019b89bb4d19e84b8af9e84f49e06a3ba4f999b818ecc08f9b617a10016b70006adf8ba12d832f495dffce08808f9b601959fe383e5c58a05c888039583f2e8e1b5f59312d807d0fd9a17b40df0000e810028d59f8298ebc891becde70702f486c48cfb86efcca1d3a5e2bcf2988b0179b4bbb117b414c5fe8cd2b787ed),(128,0xe8c5b4a7f80480b8ad9ac582e3ee05cce406e7adb8bad75a99ffda10fea781b3a9ccaca7069cdc0be9faff85adb8aa8767c78ea0318cef94ac10d6339217b406fa0029fb0003e98df1f5edebffb4e071a2a2b60d8d9c8ae7ecb9128278f4c980ce8f83c48ea5a7ac04a78fa8c9b59a09ae929893b0bb8205cce4018985bc17b4),(128,0x4a199fce892e9d41b8ca7f4b0079aefcff0f53e01bbd3a89abc67c78ea03e8e0026c8ea8a8cca25f9bd90c4589d0006adf8dd06fa9018ff8da386e2d68ddfa90ce8c5b4a7f81282e399c8b9c5eabf9210d629be0009b4fcf1bc8495f8ae9b9aabfe8db2accb010989b2b2eff1caedc0c505cce43ad3eee0e6f38adb86f50c),(14,0xdec000e810006fa00078f0022c5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b40 : CertifiedPair 21 :=
  ⟨(2,6), r 2 6 ([b27,b35,b32,b23,b22,b33]) ⟨[(128,0xe59ffeb5c3e9bdd2158921a9f8868510da16b7005582bf81f4d8f41f01d0a480e9f8868aee168a7ca2e4fdbeadc5158901cef8f182f398fd17e12ef4c6c3c34a0796d0b9b5bcccfc4a07c2cad298f807a60197abfc8be7d4862706e1ffded6b54a378ba4fa84c0a1fcde2701f4c89a12b903acf58680bf14bd56cba511e50901),(128,0x5b6e5beadf1dcdbd1f0b6171b859093e7fac41ab12ef4c6b0e94a01c58bb98ae1bb9aa6aecdfd88a501c4b21b0010c798ffd8ac178521a9f8868510da17d4fabc029f55c79bfad9fbd21d028ef301eda6da01d6b9b4f9d1b29c04afca0dcab4b005c08438006e8bfe8fc9e995c40ad41b0001c1b6e0d2e115dd06c49a4a01ca),(128,0x1fda8d4fe5242bca4caacdea00d04f29d93f1ffd21afd18f9d59ef88bf8a1f79d8490f84a02b1d695bb828893a6f98accd0990396cd50ea90aedda380c310da0394f78b8187e8f3954a518f91c9029101a5f6bdf9c2b4fe1aa91780ead6c5a38ea1fac65262a1858dd74a1d98e1b2b9ece51aa906f7dffacac103ace420bb0f),(128,0xe20e8a01c2ec871bd101c8dfcfe7f40b24f7aa8ca184ea10da31a29dfbadebaad9a1c5814a02bd99b4ed52198ef5a69fb799c4edd8b7dacf4a05bcd0d5ee948ae7be9dad169204ff85d6cff05239cab7f3cdef10da02f2affefdf88caacf1afd38848feecce6fa5233c7e389f7cc4a04bbe5c6f9e7e988a5edde5201c291860d),(128,0xecb18002aaaf06facac4c9868efb609113d6bd87eeddeac082c009bb04d6dcadeca3f3f010da05eff09cb9ccb5b4e89a168a05a69da597c1d7a6e9e8e2a2820a912884d0fbefe7ad4a04d4c8bb0701c2ec871bd101c8dfcfe7f40b67df0001f3aab8e1e0b9960b67e70001f3aab8e4e6f1c50b61b9b095c6f1b0a1fa0b11b9ba),(59,0x7783dfe0e4eff0cb87df048b25aedb87cfca05cbc203f6a2afcd908ad1f484c51692450015c7e7e7e8520492daefa3c8f0bd0899c30bd7c8e49bbe)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b41 : CertifiedPair 21 :=
  ⟨(14,18), r 14 18 ([b33,b11,b28,b39,b12,b13,b36,b1,b9,b16,b20,b25]) ⟨[(128,0x9dba9bf2ff8cba08fbfa01bacb0002f7cefa8b84eb01f19cb4029bb9feafa49cf0cee80888b203d6d4acdcd1a2c6ab90e5a38808a5a405d9cce6e4acc5bca28584bc8bf2ba0702dfa886e780eb99d0aedbef8e98b3c5010ca286c49ecadef0cbdaef74f493f02ff0e1b59efaf3fda4c80888b24bbcf4df159c01f4c2f93a0d32),(128,0x3bda9c7d4c7c9dd1ad42db7c8aaf6d29cd9ca849807ebc005a48493a7d3159c01bacb0014a9b583d684a4e8b1ff8ffeb418d20b87d18f90accca289159c12c5c6a6b0a0e8b7d0c00298dca201a886fcffe4f0b9ea95c0a408fbfa619bc184baeac592ca159c01cbf2005fce0006de9198a6b9deb3a5c5028f81fc0eb8ccdef6),(128,0xecbdd992e6f38ef5b2d8c750fc82de05990003acb49cedc6b1c6adcf02dc80ae03899693ede1e0c58b95aad8b5bcc305cda401e683e480c48bd69cd1c58fe801ef9b8a02d3e59fa1c3acfeb6eeb506a3fa1ce3003ebb8b8117f430a60030e50031b900028f97b881fec4d70686b23af1d6f2f1d185c687993a01fbce89e8179e),(128,0x84a38be6ab3a0bfecbe89eb8b1b606c1c201cd89dcf8b2a9c3ca91f3b4a7ebae05cda40de7c4c685a9d717f409b1dec7c6e9d8e318ca30a500058cb18ca79eabb98180e1d20701d987eeb9feced5a6f9beb401058cb18e86c1d484c793bbaa0702f7f5c3c6b5bbeb99acc3fde2dcf1af8a0139c8fe99afcaa1cdf1b43a04808b),(128,0xb906a6d214a3bfcdafd7caca8be78cd2e106c3c419baa58ea3dabc3a2ef28bb1a5c1ecafd3bdf5ed0767b10030a900048dbca1ec2737930003d0e3aa8fe8ad01018afccfdcab1acc30e3001cd2c3cff610ca02d7a1eab9c802c5f1e0018adcc2d7fbfac805cdfa02e38bc2a6a397c39cdacc3a19b9e2b6d2aaa8e001efb8d208),(23,0xdf60030a10034a6001ada0035e2003bd4d6a0f882fa9a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b42 : CertifiedPair 21 :=
  ⟨(6,9), r 6 9 ([b30,b13,b7,b36,b5,b20,b11,b2,b1,b38,b40,b35]) ⟨[(128,0x27c5deebff12dc17a1cd96b7f0ff84d0cdf10150ec0001d5f486c0dabb1c8a1ca50002bcf0d3bbcbd190168a068bf3cf10d40c8b0019441bd10029b40005c48becab96e805cc9001a8fde3e387d3d4e416e001e6a0feeee9adf0ea16e003b2be86e2d510d42af90024fbcc05cc9032edaece8da7cbb116e067a6b5aa440ce24a),(128,0x1b2931add9e98b9bcfdfbe70d04b59da692028f02d595d889d4d60d01c3df8e93029105aee8d9a20f17bececfd1a0a4b815e50291a8e399e9d18f14bd2bc6bcbba89689cffff2cd0160c300069fe1df94b6a69a1884194414e5000cf6003799000d95b499fbb9a904e6936ea9002d9caf88efafba9cc70105ed83a3441a9a00),(128,0x14f1001586001bd10030dca3c5eed59ff4ffa008ee976b840001ab90a4cb8fa4e91c8a0cf60034d4cbc7fb3bec8d04c88b83dbcebaafd88ebd048b7293e7d3cbc7048b04f69ac0955bb709d3fd04e11ca2f0dd9c9f9df1070affb7efcc0194c92cae90c8e78ba80b01cd80aef30b01cfa8dbbd028f21e0aebb801ec18514e59d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b43 : CertifiedPair 21 :=
  ⟨(3,10), r 3 10 ([b33,b9,b12,b34,b27,b36,b11,b23,b28]) ⟨[(128,0xa04226c98495ae9aa490aa999c8f8b0195968a07ec91a180da86a8ad0730a1001fa5a2af32019b8af3b59bb6adffa003c6fc18edb496e5d988fdabf7171fa5a2af323ddaebfeaff0c6a186c503bc887fd5fbc99ecbddd49285981d229bcda6c6f0b6d5b68a1d08dc99a4dacecad8a41b8d030005d7dac0cc93bd0118d4000950),(128,0xd794bc8fe04219f00003f6f0a5c012e20fbbc6a9e1ecc8e04203fc0026cf9ceead934215cff1ae8b9306a1c003fc0002b0cbe3c9dc4202b7f19492debebfdec5070292f0d790b9e2e2e5f188b6adc4cc0106b3cbb3ada8a4e84203e3cac08715ba18d600028de4e3d4bcc0e99d85b5d696c0f104dc8a04bfaddb839eba8985bd),(110,0x14d90002cda7a182f98fa004e130a5ccc3eeef88e20722bd00208f86afaad80f03c79dcad7e301badd60f50002e8b2bc969e8ba50380a17bfb96c1b4ca1b8d01cf95004beebb9bbbaefbdc1ab916b7cab9dda1b5bd0cce030004dd88d30118de00158f000cf60054b8007fd0d1a9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b44 : CertifiedPair 21 :=
  ⟨(2,12), r 2 12 ([b20,b26,b10,b23,b12,b38,b39,b22,b37,b43,b29,b0]) ⟨[(93,0xdf0000e85000af4000ec4001fb200330075f7f89ba7acd905cdb01ce30027c5b3e199188029c90029f3001e8dcaacf7e0afafafeb05ccda04f6dbbedeadb7bdfba002e4c9d009b1f70796f8158f003300338717aa0fd70016e1000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b45 : CertifiedPair 21 :=
  ⟨(7,16), r 7 16 ([b11,b17,b30,b39,b12,b13,b41,b1,b38,b29,b4]) ⟨[(128,0xcbd5c5de9a02db8dc00594c892aba1c501f183862dfdae97a7e598edb7b402db8dc001ca8af5df96088bf609c982b8d3c98710d8178e0009c990e795b89313b0019b00058fd1c1c14829b40029f300209c001380bd91c2dde9a5a5f5b805ccd208a6f3b2f2d8d59e07ebd61d950001e8a7e1a817a20fb1000ff00010af000d36),(67,0xdf40063cde4e0f4b097e1c5bc018c999e9733f800019b00018a96decd9dd5c64833f40035d91bfc29b30002e3c5a8f3fdbfb1f4bfd99bac9ba5feba8e1ae20afdeebc)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b46 : CertifiedPair 21 :=
  ⟨(8,9), r 8 9 ([b24,b30,b25,b42,b10,b29,b7,b26,b31,b6]) ⟨[(117,0xded000ded005d8d0008afef05d1ba4c890029df0015890060f81c8a0e970008bb000fd70004e8aed5c9dc05cc8c30ca16dc0e97000eeb0006fb000793004ec8e29810d407a50007f90005820029be000adeebf393ffc705cc8c04dec690dac805cc8c3aa5f6ee10d4339216dc16a300169f000d44)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b47 : CertifiedPair 21 :=
  ⟨(3,18), r 3 18 ([b41,b12,b36,b26,b9,b39,b27,b43,b33,b10,b25]) ⟨[(128,0xa1a20ddfa8aec6f9de159c24e0f3898ffd15f230a1001a820001ba9b9a98b58afaff940888b211ffc0b89adaa5c306a1a275da82ffeedf91f3f2159c35b70007f5820684b0108eafe182c286a9f7d7159c4cf1af93d5dbf313b8349e0001a994d4cd88accf07ebc003ebeed1b0e3b3e7b1fabfed159c0ad0c0fa50109c000d32),(128,0x97b9f2cb99b587c9a8ec5054b90003d4e987f706bfc007bb0024e0f3898ffd16c83e85003b8e0003b6c6b0a29dee849eae82929fedb150119dbb83b3e188e4f30ecfcd9eefe41fca00470012fdaefcd3f7f3baaec59408898831ff0031fe0001a6cb0028d9b9e7cbc08599860888b2058ac08df28107ebc024b58d8ab0d48906),(128,0x22f75030a10040d2a0f6a192e4a0ba079898339bccc69ea18bae18ca5e82999d8aced98a81c8cb0703aa91b68cb5debaa3da98e28d01049ac6c38eccd918ca02b3fefa80b0e184ffbce7f9aaa39b0144b69e91aa8418ca0196f39594b7fca5a2c60684ce03efd98aa5fcb0a2c0bca694eeddd815ba13da9dd3c15029df0003fb),(81,0xdf60029af0001c59692fae6d6fed1d9c5bd190188c3b9f1dafa9fe89c0103a8bec2e6fad9bebda7a7d60102d691859ca1fef290c7b814e416c90032cf98e1cf83ee890102d691829a97dfd5f0d0fd15ba)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b48 : CertifiedPair 21 :=
  ⟨(1,16), r 1 16 ([b11,b29,b17,b12,b31,b19,b30,b4,b13,b15,b38,b45,b16,b28]) ⟨[(128,0x1bd0000b9eaa0dee10001cb9bfb2ec010fb100059a91b1a883a0dcb1f3ceaad512904c890003ba8893c9f7542e8dd4a9e89693e3e8e79a010b8d0009d99ee383b4bbf4adb9546b8a001dcfe5a1ecf5abb9caf8bcccc1010dda8c8ea3ff8b9bda546183004df20009f3b0b1da85a6a98807ebc4210007acf9b015a010af000d36),(128,0xa098b0ef0101ffefffe3a184f5ca899de8010acba89bbed0d48d15be1189cfc8b6ca86a9880687e238b30022cae2e7e2b790ddb0c8cef518ce33f400028fc89ae3a3540f870001a4d9e1ea888feec788a9f7de01d0d5da67c7000f9db7bfe98febd4fba9d6cd540e81001aa4d09ac6801367d10067c70034ab9dacc790ca9654),(50,0xdf4000eb3001900088387fd98ddf4fc8f04edbc04ffc4e797a5dfc9a7d0011ab1c3d6b7a6129030a9006eaae99b98bafa9e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b49 : CertifiedPair 21 :=
  ⟨(8,16), r 8 16 ([b11,b30,b45,b39,b8,b33,b35,b28,b48,b4]) ⟨[(85,0xdf4000e89000eb30030b90030e30002b8c5baf3eeaf128201ca8fdef6e4461a9580a2d7e29bc7b610d60198a80004b1d3defcf4f506c1c601ec92c9ccb481461ceb00019b0035e518ce0f87000fb10010af000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b50 : CertifiedPair 21 :=
  ⟨(7,18), r 7 18 ([b39,b46,b25,b26,b1,b41,b27,b9,b22,b43,b6,b42,b7,b2]) ⟨[(128,0x938cd6a61ae2019b0014da8dfab7b3481386ccd8d9b9a7f6d2c98e05cba231ff000cd7b6c8bc15f2109c0030a50059d10036d1d5b6d8c2ca93aac301f1838613900001baed9680a5af9ca9fe12c403c2a9ec9dd0088bf630b00001ba9db5c3eeb2d5cea107ad9803cfaae0d1b410d804ea00019b0007debc9cc4abc28e480d32),(128,0x52e2000197d3000197fd0014eeffaebaea48039cbce8e8f5949505cba20ddf9ce8d4e5a815f201fae9c5f816c829b60029f500048fbc96d9f7abd1e1d29f0388ebd7a4c2ec018981a8f2d2de82c4d3adbab80d8edd81a5dc44fb0045a5004be9000680d9d3a7f9d1e5f40383dffc0290fddab7ffadea9795b7079ab00290d0ba),(127,0xdf60001abc7a0fb8ba4c4f0bf8ef7018bc98fad29b30003a4a6d3bfbab0f8911bf8099890b6b0f4e91ab352e7004b9790b5c8bde4c6231bda0004de8fac0129b50005f096c3a0aad2bcdd039c99dd52e10005d299f4bfa3ddbd81eccbb1dc012ab3002add0029be0020efb4e28ce898a3a50795ce01bbded0e4a49a05cbf8)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b51 : CertifiedPair 21 :=
  ⟨(11,16), r 11 16 ([b17,b30,b26,b47,b42,b33,b35,b45,b18,b28,b48]) ⟨[(112,0xe89000eb3000ec8006181001a8aacfddccb0687e2019cbab2ccafdf90ed18ce02acd7c4f5f890ff92da88cbc7cfcf06a6e042de000f97c6a2fcd9a6d49be69ad31ada1be3001c8d0050a60033fbbad818ce29fd0001a4de858f948d8910d001f3000cda978186400fb1000ff0000d36)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b52 : CertifiedPair 21 :=
  ⟨(15,18), r 15 18 ([b27,b26,b42,b7,b23,b2,b46,b39,b25,b38,b13,b50,b11,b35,b16,b29,b31]) ⟨[(128,0x1ced0009b1f298ba948efb18ca0f890030a60030bb0031b90030b0003be40025d5c6bbd6a5069fa63ee5c0a59c98384299dd8488f5fd83e905ccce1cf90001a7adcbc6b7179e29bb0029e50060c50001fae8fffba780d88ac7d41ad261c30011c1e7acd3db8bc79616c80c9e002b8d0003ad99c5baec069fa656c683380d32),(128,0x879309caf30185c7f7a4b7e7b301d0e2f033fa0033f80030a9001a820004ae8392f98091e5b5b19db8db0113b2a0a7b895bffd079bc629e50007b4a39d1bf830b90030b00001cff7000fd692a7eb069fa63b9eacb7998baf3805adb9bfc0d2e702c5f1e0468f0013e3b7cf05cdfa1ada0029f2aa8cb4c9c3a5aeeb0687de04d4),(27,0xdf6002cb99db1b6f595dbc599f7898309caf344999fe1bcd98dcf)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b53 : CertifiedPair 21 :=
  ⟨(6,18), r 6 18 ([b52,b41,b42,b7,b13,b12,b38,b47,b25]) ⟨[(128,0x29b40061b991c7e1ceaf9df11ab106ed84c2d6bba1cac2f716b901dfbc80fded8f6cbb2a858ab6d69d89b9a7b215e503ad9d95a1cbe1cd87bc15911bd00022f70129b5002088002fc9cfcbea8892a4ef05cbf822c4db9d91ce9097f9f6b4a6fc4a178e002fc9cdf68ed0e5c4b806bfc034e4d88997db16c8109c0010b1000d32),(128,0x95cf07a8d302f4bdddafdd07028fe8b9e2f6d3ee0194c937d70008ce93a3afccc60b0184e1e0f9a1a8a10b7dfbb089a2f1b2f2028f1ce4eed199e2eecfca1ec18518daf9ceeac8f001b29301c1c2b5cf8f0d0dbdb791f58c80d5e6028f0ce2a1aee1d20d0c8ec7aec995e5029110c9a6cefcd7b50f23999aeff7baafb4e81bd9),(74,0xdf6000eb5003298a1c4d5f98bafa6a9df3bec8d7da58392a2ce82a4048b0db6b7ed95bb87dfd8048b0db7a4f0bf92c693ac5bb72bd58b9af6cc8d9e04e152f5000fa4a4988bd3b1fcb6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b54 : CertifiedPair 21 :=
  ⟨(8,12), r 8 12 ([b20,b17,b26,b24,b11,b23,b49,b13,b12,b9,b39,b38,b44,b0]) ⟨[(128,0xb9f2cdb00b02fe8afeeb028f4b928693c51ec185039889b6dfb588c001b2930194bbee8cf2abc00d09b0b1eccd028f0392fc87da838efe0d17e3b5d38f960291059c80b180980f60c40030a60001c2f8d1d4e0a6aa80f5cc0120b90007ab0006840037c1e0895ad4a4e804f19aae02d0a2920fad000fd70016e20016e1000d3e),(128,0x1d0009f6ecbe97d2bee3d90730a1001d0006ff8d071381edd19095980997f353f30001f98ba0a0e2a0ef9d461bcb000800359bb49ffdf70107b90072a08fae3bec8d17bbf583ebe9048b2792d7048b0af6b15bb730a69ad4fc879acc04e16cdafcb9e8eff2debdd38a840701ed9d8e8c0194c90ae3b5a697e1aec4bf9aa00b04),(27,0xdf0000e9a0001d791cfecf1e21ad80581c2fc83d79d93f7d604e1)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b55 : CertifiedPair 21 :=
  ⟨(3,14), r 3 14 ([b52,b49,b39,b41,b34,b5,b28,b47,b36,b27,b53,b42,b17,b31]) ⟨[(128,0x2d1c68d98a295d40102df9716d00fc40034a80034a6000b88000f939b8ccceebe99aac5fdb00888ba0581c2c3d0b8818ce2c518920995d0ffade2a8e915a443001486a5cfae50178e0061d70068e60003f5d89be8e2ea17a404fda587a5cae6c312cc13a8af8f95b9c112cc7083d19c82e7a4c015a22bf90001bb9ccb380d3a),(128,0xca97aff505cc801da80011abc68ddebba3edd89291eecc93f05004f39681c4e29aaf9ccc85bfbea85014fdf6d9b3f582d582f3070ff0eeccbbe5f7e4deaae387868ddf1bd301fb9ea9b1fad51340c58be5a719d72ac6eef398e8b99fea071bfbcdce8babcea1e7f5eec416b302b18280e3dae10705848aeac9cba9c2b58b138f),(120,0xe870034a8005784b69c84ede9a6d7dfd1e3e212e21a9b000194e1e7bfb2bcf7decadbe00702898e86e4f2f49006a328d9abc3b597dee3a9013bebb2f08dc318d2018ff1a1aeef81ce929f18d206b0e1fdd0cdcada1892430034e6e5baf0d7502ab3002abc00049eafadd1d4b0f402b2bb9a16b70001bbde)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b56 : CertifiedPair 21 :=
  ⟨(3,7), r 3 7 ([b9,b34,b33,b12,b43,b55,b21,b47,b22,b50,b1,b45]) ⟨[(128,0x9e06f500359cbc8feefe15df01b5fbbee2dea2cdcda0a075e3921bf90008eefcd0cf99b709a601f4c89b14b70195c3f3ce5019e6a7dfe4fc85ed884801c7a48d81852717f5b3e2b4138f1f84000794d8f0fc949de0b8eadb159330ef001ca30030eb0007da87b6e690f794fc159330e70030e50030e300430002b85003000901),(128,0xcaaaa18da6c5a1da4805909b9ff9a7cde0deb5480ccec3e9fcade9ffbdc49dfa17db53b30034b98da49a868687d7db4801a7d7bfafd6c9e199cff98dab484900261914d900310010c798fffb9717872bd2c2ab8c82c6b2e580cba1bb9db4fb1f20fdcf83be075a9b005a970005c89ddae3e3d5e3ab94039cbd1feed3bfe10982),(128,0xcb48618900618500618100430004b9b48582d4c7500acee38b0714d9000dc8a6efda95071bf90008ba8a500484ded4e793d2c8c897d60f3ed30002e2f6918287ec957dbda623aebcfa1aff0deb0003e7aca5dfb8f1e789480195c4c8f350408cd4b5cfbf18af03e7aca5dfcdb595ca4806f50030eb000deb002ad10047005987),(128,0x1b79a0041ceacc4b3c6cda685d6b604e1618100038c9c9c89e7a5c25037c1004cb0f4e88a88ef5018ae86cceae5ccd7ade3c4500f938183d789acf8b44853fd0053fb006187a1e382b9f296dea703c8f827e285d082b8b987d5aacfd3e4e4b215b201cfa5002dd3a5b8fbc7e6b2a2c6500183e49fdc96c6f789f1a898bcc4),(9,0x618d0061890001b792)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b57 : CertifiedPair 21 :=
  ⟨(0,1), r 0 1 ([b52,b16,b50,b34,b48,b29,b26,b15,b38,b42,b46,b24,b10]) ⟨[(128,0xf3dadfc302bfecaf04869bc79ec401d0c9ce01e5c08f99c9b202dd8513e994f9a8c5d304b0e584a13a91f798eb8ef488a45401e69fd4cea2910188f7ccdd068ca6e7018c98f7bf04a59ac1feb5b780874788bdd22cd095dd818ce7c8e4be4788bdd202b3bafbeaa4018c98f7bf0b001f88fca898d902a3a121ce000002ad002b),(128,0xeaf3018c9795df01beca8c809807f2eb7da8c0efdcfcba09d9fb1d96a2d6d98894ee5401e79ca88e9be3bb0d85aadd239de0ed09d9fb18d20011e4c5dbfdd897e3b6a707871390000489a38ff1739d07d0fad303a1aab703da0003de0007b50020a6001ce1e1a990f88ae201c6efa819aafbc397d8bd8ccf0ca3ecd51db0988b),(128,0xf5eafd299fc89fbab610e431f6eab8e7b0c610e44eeae6f8018c9795df30bf0067cf0007c386bcd304e1b003c8d7c4f58fea07dd30bb0030b70001c2b6b45442c892b0b75403d20003dbf482bee8ae04e1b00280ebf19038b6a901e6a582c6d8d02ab1abcf37ad87accdd6a288bc935408d485a599d7f9ad07f2eb05fb98cbe5),(117,0x3d20003d600299fc8a194f010e432d2a3bea691018c96f9c33afc0057da00048ab49ffa08b3738a0048a794b88b08b331a5000ea5f6ee9d1cc73dd8e9e5b1a1a7fb0d85aadd05a6d3d8cce09ca3a1739d0edacbc9e0d3a703a1aab730bb0033905420e78784f38d4fe6f1d83fe786efc3fab80188)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b58 : CertifiedPair 21 :=
  ⟨(3,12), r 3 12 ([b9,b0,b20,b17,b26,b54,b37,b44,b24,b29,b34,b2,b55,b43,b47]) ⟨[(128,0xb8002bb70011ba90ac3e14e2001bfe001ca8001cfc001dbb002bb8002bb70076853e0df0001af6beeff182f88f14b718c8cbb3c106a92bc798acf8de9b3e02b7bad7abaac814b70c969888cfbecbcc3e01b4a8b22306f50002c691b392d781ef3e04e4b8cfe9c1a3c699c5078501adfd85ec94a2b203d704f19fd82903000901),(128,0x9fa2c5f63e1be9000482000acee38b0714d90014e2001bfe001ca8001d91001dbb002bb8002084e1c8af3e0193c6b1a6c8f60d0ec1dfed8d8e04932a8c0023bed7b15037f00001c4c2ddbb889dd45067fb000d8daac29498dd5014b3b384f88e8c8f1aff01c291860f14e5001ca800430004f8cc9b501be9001bfe001d91002b),(81,0x29cd003983002ccba3bedca3a197eacfbc3e0ae10011ee000adefdacf4ffa7fac1c55013daa1cdf4a5e704e129b80037c60038d90054e40054e30004b9a78f83df8a3e29cd0037f00039830054e4000783)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b59 : CertifiedPair 21 :=
  ⟨(2,18), r 2 18 ([b47,b40,b22,b34,b44,b25,b26,b43,b32,b36,b23,b41,b46,b10]) ⟨[(128,0x15f230b00054c0feb3cda7949abe8d9de4c89c87f515f201bffea1fc9a10e2348f0029f500348800348700510008fd9897521a820028e9c9a4e090c5dec9fe9ce3d3099fe801d2c50022a0a3e0a3c589b7e085099fe8119f9fbbe6ebf4bfa0159c30b00001bffea1fc9a10e2348d0003fc00348800348700510003acfb520d32),(128,0xc6520290bfd18de305cba2629c0002b4f3f9b6c915f207acf6e016c802d6eb005182e6d6c198c4a6c3ff07b8d801e6d4afdba0a2ddc48eec099fe840dcaf89ead6a19f85d891cf84eabbe3e8e40133ca87aaa7baa1f9d5099fe801c5fac595819f92f505cba2629c0027e60005c7c1ce99acedd5159c629afa9bccdccabaa8f7),(128,0x85ffd292ccdbb052028fc3fc91f1013e940001f6c8cea494038adbd4858c8e0af4000ac68efdf0c5b2bf0efed9e1eefe1fb4002add000ce3cbcebaf4bfaeeb0795ce08ad9dfa809fc18505cbf8178e00390014ee88cbc0ff06bfc00ccfece8fb8ec79b099fe8019ef60003c0a797f1dbdff8f4f1520580b9f8b7def7fd8eb6e6),(99,0xdf6003bddd69ed7cfe7f5d00736cadd82a6f1b5e29dc4179e0293e696dfaffaf50b2eb5c1bfade8b60b26aab9b5cfb5f7d15201c1c090adbc0d038ec7dad6e7e885d3fb0993f9018f85f595909abefb881967e70005bcbdd0c2a994cae1b2ab1b11a4)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b60 : CertifiedPair 21 :=
  ⟨(6,16), r 6 16 ([b45,b42,b49,b18,b48,b11,b51,b4,b53,b33,b35]) ⟨[(60,0x14f100159b00199f001bd8001bed001cac001d80001dbf001e93002dec361bed001cac0015f9001d80001280afddb7360f870019960001a3000ce24a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b61 : CertifiedPair 21 :=
  ⟨(8,15), r 8 15 ([b49,b52,b39,b12,b13,b54,b20,b25,b9,b23,b2]) ⟨[(128,0xb5fb461bcb001bda0001c9f69ae2b6a4bbaa0df0080013eea198cc010bdf0003dabca1abe7fcc0f1fe0724eeeff3c6f1d0a2c7fbc3db133cd8a0aaf0eb8219080002a7b18cd9d6dfa1b7dabd0161830016e10004dfdba0a3df4627a70001b4005ddfe415a230a60030e50031b900358f0067fba2cd9ba34617a30001b8000d38),(78,0xdf3000e9d0009909690b2d4abdaebf295d8e7c404e139cfedd7d2b4da98b7088f3184c1e4b7d0cd9c0730a10001b0d5fa86d0e1f899e3b51ad20389cfe3afb9b4e51953f30015e9d6eb93b3aac6)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b62 : CertifiedPair 21 :=
  ⟨(11,18), r 11 18 ([b41,b11,b46,b16,b51,b12,b38,b13,b61,b58,b47,b59,b32,b43,b29,b57,b25]) ⟨[(128,0xa30795ce4088b9f5f8ed400ea0000eb50029b70060d90023850002e4e9e7dafae3d1febdfcc1179e358e001bd0001be5001c8f002add000bbdc1179e3295001aaebb8ffc4029b70061ed000daacf89a3f6eb8bf9d6ec9697e8c6b6938e014bbcf68b16c80cf600388dd4c6ecebd3c40795ce01abd6d3aed89cdf40109c000d32),(94,0xdf60029b7001bc9005100028897ed05d1a837b10026bc0029e800018ef51bf818d80001cbdb001291af95f5cbf1c20b04b89b9efacbcc9cc8b69c015498f8abfe86af8c9cb502daee800395c9e8e38683bdaec485dfa60109eb93cbc389)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b63 : CertifiedPair 21 :=
  ⟨(7,12), r 7 12 ([b20,b17,b24,b54,b37,b44,b29]) ⟨[(23,0xe85000e9a000ec4000f98000fad0016e20016e1000d3e)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b64 : CertifiedPair 21 :=
  ⟨(7,10), r 7 10 ([b36,b6,b27,b45,b52,b11,b23,b2,b62,b50,b1,b56,b22]) ⟨[(128,0xaa9d02b4fb9056fe9e088bf619b20014e500158f000cf6000cf8000294e7f9bc9212da0287c9d2ebb3f915b219b20016a3f592a6e910d22b8d002b8c004391421bd200168cdce4c6b805cbb80bf0eb83d989e1bdfd168802bc91d4cabd10d22b8c00629c0003c984b0fc8505cbb801adfcfaa6c1b7c416880ee18788420ce248),(61,0x14dd00158700159c0022c1002e8a0004c3c4e5a8efd0c4c2d881a71ea6e0b2a203e497a59fdbfbb19a028e91f852e2002b8d0013960003e497a5d29fe2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b65 : CertifiedPair 21 :=
  ⟨(6,10), r 6 10 ([b62,b52,b39,b38,b13,b56,b16,b36,b27,b50,b59,b64,b53,b33,b40,b35,b22,b43,b6]) ⟨[(128,0xae010ea00005cc929f01f0aaa8249a0030bd07b3980ea0000f890014b9ffa3bf10d216b70016b6000def00159c00058294b3bfb59989d3df4003fde7ae8ab6f84a44fc00459100468f0006ace4b207ebd014faf8f7f18aebfbfda5d1af0123b1afdd86aa89d312d22e9db3a7c6405c970008d0a2b906a1b208eb001a15ac0d42),(88,0xdee000ead000f810068be006da3b9a7b3f7bc914a68be001bf900019d0005a9b89fee4a458f0045a40045b9004cf6001acf8be7bfd5b1a115b40bfbf1b6ca4a0f810001e4e0e7bfe98f849ae14a26d9d9f399d3e6e395c2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b66 : CertifiedPair 21 :=
  ⟨(1,18), r 1 18 ([b52,b62,b59,b35,b43,b29,b57,b10,b31,b13,b50,b47]) ⟨[(128,0xe2c19797c216ea6c9cf1bd8ae8cdb3cb94ddaa179e33f2003c0008fd95c154309f000298f5f59305cbf842b4a69bb399e8aff716c821dad8a410e433fa0029df0033f2003c0008fd95c154309f0037d9000dc09af686f510e433f80067ea0037d9001dfefdb8c7dfffa8c89c0999c233f2003c0003aced540fdd0010b1000d32),(40,0xeb5000f8900309f0067af0052e000509bf5e0a0f1f010e4010002f7acd6bdd40133fa0003d7c4bf)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b67 : CertifiedPair 21 :=
  ⟨(11,14), r 11 14 ([b52,b33,b19,b28,b41,b27,b42,b5,b15,b51,b63,b60,b35,b55,b31]) ⟨[(128,0xeb1000ec60030b90030e30034e5000bca000ca200359bb4fdcdb718d204fbebaaeac4b4dc9dd8a0e1be4020f80003d2005bb78895f8a885b3d00130fb0031a5000c8c0045ef16d0178e004fee00620004e8d69881c9c38fd2b21ad24cab000cf80003db9ff8fdc9ab8cbf4008decdf2d2e4cdab18d02bf90001bb9ccb380d3a),(3,952064)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b68 : CertifiedPair 21 :=
  ⟨(1,9), r 1 9 ([b57,b38,b66,b7,b46,b10,b15,b35,b0,b29,b31,b3,b42,b48]) ⟨[(128,0x14da0003dc0003da0029b5000df00003d40003d200538b0002fccf8f9ffeabeb839fd1ca9f9bf7e1540d81c5bfecefa78fc104958b03a2dec7e8d0de9aa9c8db4427002c09f8179d84c6a01307c7f988ebe76de91cf90012c18fac09a20ded0001c8910003a486b4f8a5b697f2e4835406cbab09a21d0006c4a1179301000901),(128,0xb1cebbe40486f21d00001bdf07d6f1cfc4f0545696a48be0c19971e108dfa7e28082c1e3fb5403ba004ec995c81b019db292cdc89888ff8f4409ee9bbd1b8b02edb88af49596cbc5e3b4a9a4e719e30dd7eeb88cccf0a2faa59906fb0ad00018aa001aaebcabfd1f1bfb001ccf0033fe0001a8f1cdb10ace2297dbfb4403ba00),(128,0x3edc94ddb8d15401ec8f0b30c50030c10033f8e8dbe1f69aee97b3f14430bb0051d8fdbf540ad000268e000594bcd6f68fcbb894cf038df401ec8f130ded00458ebda38bf05430c10018aa0018bccdc4f2f0dc190d8d82ebd8a98a72b51cf90029b5001ba484d7b1cda2810393aa06f4f5ded68ae3bf8cdfd003cd8e1ba484d7),(30,0x14d700019ccfaf965467d3000fdcf8bc540a9a9088bfaab4c0f3f3a2ce44)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b69 : CertifiedPair 21 :=
  ⟨(1,10), r 1 10 ([b67,b62,b39,b33,b55,b40,b66,b16,b36,b57,b59,b25,b65,b31,b6,b64,b43,b32]) ⟨[(128,0x4c89003b85000ea0001dedd75426af000eec0023bfa5c2d101f0aaa8249a00018107b3980df6000ad2000ea00067af000187d3a4e8b680d6d754018810d216b6001bd30003e00014fd000adb000fd9000fdd00019d15ac67fb0067f300018af1bdbcd8dbf2b0f11ada61d7001eeda9e6b9bd17ac2ba5002ba1004391400d42),(89,0xdee0041f70041f30001d790b3cde6038dd7e430da0030d6001c910030ce003e830001dacac8b4d199a0f01d03edbdf6f6d48a99e39fdd18bd01000fbdddaed4a8d09ed7010ee19cba1bb20ead000f81000dee0044f5004c8d)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b70 : CertifiedPair 21 :=
  ⟨(10,18), r 10 18 ([b62,b64,b69,b6,b50,b47,b59,b66,b25]) ⟨[(63,0xdf6000e8b000ea0000eb5000f890029b60029cb002ac9001fa2eaea01f0aaa83bebe1d6cec3a3b0cc07b398029c89fddda5e410d201f90008f68193420d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b71 : CertifiedPair 21 :=
  ⟨(3,15), r 3 15 ([b9,b47,b52,b2,b33,b27,b23,b28,b56,b20,b61,b14,b43,b55]) ⟨[(128,0xb287f8b1e9c5b30d9a2389fdb789f3e8c0c9ea9daa3807e5f79d83fda1f6138f019ba6e09b96b3a483a83806f50030e30005c3ae82c18cdfadb68c87bee112bb55a500018aefbe8386f18df5813801b398bde58feda63802f8f2c29aacecedf5a8072ce58edbd3b38ea39a86858d839012bb0df3002bf9005100192903000901),(128,0x1dd3002dab000281d0bfe0d39acae20759cd0003a8d9efff8a89cc96ee17db2bf9004f0006c1c23804e8b3bfe3c9f6d4e33803cfe4d1c8e7c788ea02e48514d90063dbf8d5d29eecc6e917871c81001da90017b5eb92ea89ae8c0702faadddf788bc8ee78ae715df2bf9002990c48ef4380df30045f4cd9ab8b3a4fd02ede701),(128,0x8de7d73838c7003fbfa38f96998df4e0a49d381c81005ee1c4ddc41aff4f000181edf8c1b6cff9ed80bee68bead038028fd9a5f6d9d0e17dbbfe01fdf7b0e6cad319d70dbfebc4b59e0755a50014eea5a5afc0ab98a2a7cd9f9a38390002e0e8d5b2fb9618af14e5001c81001cab0048b0001afcda85b3dd82501cff001da900),(128,0x8d199cabba1d15038c70001cfa90011ecbac0a2ca98c15055a5004f0019aaafb287e0fac93837c90038f10048f60048fe0013db9cefd0eec6ecc3cc9ac198cc0a9155a50001affac3e880f7acc93803ff000daed0cc0714d9005f86aff9fbfde3d5e0f4ec8aeeec0f01c1b6a0d5960729e50055a50016e6c3eedeed8ebae8e9),(71,0x618d0061890001a7fd0003e8d39dc0ec86d9fdc0fbc0d480f39f92afa1386185006181006df888f8c850618d0001b99a002cc1cef89784fca39d9dd5fece01b4e5618900618500)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b72 : CertifiedPair 21 :=
  ⟨(4,11), r 4 11 ([b3,b5,b37,b18,b15,b2,b51,b14,b21,b67,b34,b71,b8]) ⟨[(128,0xb5c317890192d7aaa7fcf1a1d901ac9d01c5c4bfbcfcea0df801e8a7e1c11be3318100588a8990afa2daef801f1580ac9ebb9cd5c6fff7e6a74e01bb9ccb1b8f15b600688b0007d7bcc088d197a4844e2ba3000df300600004f1a2af4029c50031820030fe0002ccbacfd18bebc399bbb4fd15b830fb0011c0f79a4e04000901),(128,0x8ac4b883a1e04020a50c8461a00061970001ca8af6fec84e01b1b28080bab2fdaf9da803eed90590c0dacdc4c5d6aca0f5a94e0af3becf03c775cb8ea4e5bab7bbb20aa33b9f8cfeda9df34002a29f87c39304809620a51906ddedfd9699e3b3f6178901abf498f8a7b8fee5ac8bec02bcd714e0ceb080d195ec9b1d04bc91b7),(128,0xb9a1e48d8d0f61a000619c001bd6c1c2959997d80f20bd1bd5619c0008f784bf8c8eb54e688e000bc2dcc2f4c5dddedd4e2893aa93bba49ff8b886864001d4a7a4caee04809040a6a4c985bbfdaeb7cc4e20bb1361a00008f782ffc2baa24e3edd0003ea8f85dda1ba8da419d92a900004e8b0f79e8105fb9854cd00019ba8b6),(128,0x4d49de20729ef00619f00619c0061970005bbaeebf396a5da4e3ec50061990061980003c2a9acfb954e3e860003ee8584859ce88b954e0ce39edec78393b34e54cf001c960003ba9aea9de78094eb40430004d4c8bb0b14da0022be000dc0c3fce49b72ab29ef0054cf0054cd0009c8fb90a3d5dab7d4cd403e860003eadfd9),(91,0x29c50054cd0060000391a5bfa998cad8fffeb1b1401ed0d7c2b2e5d7cca9b4a303b9bd14adc9f38f088f619f001ea39ed9d684c1affde54011bba7c5d9f2a9a8d3098de12ca5999aeb8edc918a02aeb354cd0005cc8cf90dbf1900)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b73 : CertifiedPair 21 :=
  ⟨(7,14), r 7 14 ([b52,b61,b22,b2,b41,b36,b45,b21,b56,b19,b32,b31]) ⟨[(128,0xe0c9f81ec18501b6b5f9a2a0f201b2930dc6c80d04c7bdbdbddda1028f17d9ec0d02f202911dd3cb909efadd0f369fa5ff87a4e00156deb8eed3d0ba16d034fa00018c8184bbbd9712da5e85a6480fc400178e001bd70045a50002c489b4dc95c007929a29a499e7f3c6da12cc0de7dec3a6ed9e481cff002bf9004391380d3a),(93,0xe87000e9c000ec60030cf0030e40030f900059bfee9823bec8d4c9cff048b0187c6fe048b03c45bb773a2d1f382df04e11fe6cab4dfed070182d8c6880194c9019fe09982dcc4ff9a0b01a5d0adcc86da0b01a6e48e8af6aa028f27e8)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b74 : CertifiedPair 21 :=
  ⟨(6,7), r 6 7 ([b64,b60,b62,b51,b50,b73,b56,b67,b52,b1,b16,b20,b23,b45]) ⟨[(104,0xdeb000eaa0015fb0015f90007b80004d60004da0029e50017a30032a90014c6cebd95e59812da04de0050cf188c15f7000def000deb002fb20003c9cdb3b1b3188c08e70007b80004d60004da0004de0010eefb188c08e90008eb00018e0033a215b215f3000d48)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b75 : CertifiedPair 21 :=
  ⟨(2,3), r 2 3 ([b9,b71,b58,b33,b43,b47,b56,b32,b70,b59]) ⟨[(128,0x7bb0007c30004f1d2e61aec0aae0017dffbba84af1b2b8ec8fc04a12785f1be9dd4a11d049cbda7fbf8aaa1500bb4a6a0f7bfdbc515dd01cfaa00039cd6948184a6bfaeb7b696ac5005ccc5f205be8838003381d5f4c38308d80aae0007b800618d0061850061810014a0d7e7b7f4ee5007bd0007c0002b05aa06f5000901),(128,0xc30005b3b4d9f89d1aec29f200078fa78c0d30d600118799fb96c1d6f8f586c0b6502ed483b38be0c0a5e117d9019891004bf6b49ec0a5f3c0500183c202991b90e4b7b4f2b001b9cf01f9dfb8c6f6f9cb0ada25ebf5e495b38a5001d5d0c9b0c10ca302c8add0ee881714d90029fd0029f50029f100078daad5500aae0007b7),(128,0xbfd19c0b8df3e8925060f400159200048884ea998ca2c1a39798ee07b953a900539d0002ecb887feb285500ea9000eb50005bae685dd9c82a81aec3ebe0038004ab4c488a4e2c7a1e1b502f4fa249e0004fae7f7dcffc3db929fcdc79a6bb58da00eaf001bd7891aec01ded0070de70014d90029fa0029f70007b70007bb0007),(24,0x53a3000184da000498e19684d8f7b8d281d4e99fb7d9b802)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b76 : CertifiedPair 21 :=
  ⟨(14,15), r 14 15 ([b52,b39,b12,b13,b50,b74,b56,b1,b73,b53,b33,b19,b55,b71,b28,b9,b16,b61,b70,b41,b2]) ⟨[(128,0x9b0002f4b3fae7b2d417fa0f9b0030a9004be9005dd2005dd1005dd00053ba00028fb3ab84e9a1d5d6dcab08fc804cab005e930061c10053f90014d6baf5ebc5d89d08a5aa4bed004cac004ceb005ea80061d7000d8adba4c5d1f982e20888b84bee004cad004d810008aeff8798c7faaa07ebc615908f8a9515a217a3000d38),(78,0xdf3000eb20030e30034e70030eb001ac70002f2fdf2f0c806c1c81ccd000c8f0001a100018afcd094db18d030a50030e40031a30034fc001adc000f8f9bcf86c79883ad87feb106a4801ce3000f)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b77 : CertifiedPair 21 :=
  ⟨(8,18), r 8 18 ([b52,b41,b62,b70,b53,b59,b66,b25]) ⟨[(26,0xdf6000e8b000ea0000ef4000fc8000fdd00109c0010b1000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b78 : CertifiedPair 21 :=
  ⟨(9,18), r 9 18 ([b52,b62,b50,b53,b47,b59,b66,b25]) ⟨[(26,0xdf6000e8b000ea0000eb5000ef4000f89000fdd0010b1000d32)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b79 : CertifiedPair 21 :=
  ⟨(2,10), r 2 10 ([b62,b52,b67,b59,b56,b40,b70,b16,b36,b27,b64,b65,b43,b75,b32,b23,b69,b6]) ⟨[(128,0xf1f6c5ce099fe84ca2004c9f004c9e001583002d0002a2fd520ead000eec000f8100249e00249a0002d9f607b39816ba0016b70016b6000def000c8f0003f5000194c30004fd88fd9bbac7c6bff4523ffb003ff70007d6f899d7f2400af10015920018ac9bb9adedbbf04008e7005c97004ec8e28d06a1b208eb000015ac0d42),(20,0xdee000e83000ead000e830001c4ed003de18cf9)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b80 : CertifiedPair 21 :=
  ⟨(6,15), r 6 15 ([b60,b52,b76,b20,b67,b26,b62,b33,b27,b56,b64,b71,b75,b2,b1,b73,b50,b22]) ⟨[(128,0x84eee9e28aa515910781003fc9a3f5f7010188e7ee17fa16b700118e8987a783bfc64a67db006bb5000bc8000d9e89dbe5f5eb08fc806182004dc7000196a4cbb0f2d0900888b867f3000fdff8ff9ef2ef8bcde2d202b4a0fc379d9b92f3a981a3d3c8ec4a3297001dbb00329300338715a20fef0010990017a300018e000d38),(128,0xd7a4fce20b1be3e895c0f2028f0cb198fe8f9fa39e1ec18502e4ebecfa01b2932bf9fb920d74af8c99d8a6028f018a8f90ae0d018a8f8fa802911e93c9d49d92ebee8d90db0f37970003c9bac9a199adaac09cdf8ee7a596b61beb2ea5ef9efd9eae99b9efad8ae915e501c2ee9bf0f8dd9285fec88495dc9a951b9701cae6fb),(128,0xa3abcadcc306a48031bf00038eacdc88c9ce3bec8d12c391adc7a7048b4c8bb888f88c048b02f1b0a4925bb703a5f0d6ac9187a9eff38bfa8004e101acc2d8d6d9fec1809b95f5c7b38de607a8d301e8e6ee9fc689ff80d182a5f49b078cb71fd28293cf930704edf794f8fbed0194c96ee6000eb20001a5aa86d69dc90b1bbe),(22,0xdf3000eb20029dd0029f20031c30017a3002fc9cfaa)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b81 : CertifiedPair 21 :=
  ⟨(6,14), r 6 14 ([b80,b41,b67,b74,b65,b53,b33,b35,b78,b42,b68,b19,b55,b31]) ⟨[(58,0xe87000eb1000ec60029ca0020880031ed003e9d003ec70057a100579900579e0001850035ffa7a84a07acf9b016d00fd900178e00018d000d3a)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b82 : CertifiedPair 21 :=
  ⟨(1,2), r 1 2 ([b40,b10,b79,b59,b32,b72,b44]) ⟨[(38,0x159200158e00158c0003e90003ec0015b50003f10003f5001d1bc4158a001589001586000d52)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b83 : CertifiedPair 21 :=
  ⟨(8,11), r 8 11 ([b54,b76,b52,b11,b14,b71,b51,b62,b77,b39,b12,b38,b13,b49,b8,b74,b33,b35,b9,b30,b15,b31,b57,b16]) ⟨[(128,0xada1d7a78718bf080013edeef4860130b90030e3002ac7001ccd000eab000ec00030db90cc83940798a66e8918d80be30030a60030bb0030e50031b9000dd395b2dae1a7a8f0a0a1c68abd038bb1be19c90002af9df8f0ea0795ce05b3c14616cf0016cd000eb2000ec70009bd0009bf0009a70002dafddd9712d201b4000d40),(101,0xdef00309f0033fa0033f00033f2000bf80007ef88dc1c861d0038c5efefaab8ff81c68d0730a10053b4006ca08693fcdde5f7e6e49f8c0d01ccfdfee4f1d6a1c4fae685d9dc1ada1bcb000cced3e5f9f39e8bffef83e308e3cd3fa38accd5e71ada069ec5)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b84 : CertifiedPair 21 :=
  ⟨(9,10), r 9 10 ([b36,b70,b64,b65,b43,b79,b69,b6]) ⟨[(26,0xdee000e83000e98000ead000eec000f810016ba0016b6000d42)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b85 : CertifiedPair 21 :=
  ⟨(11,15), r 11 15 ([b51,b52,b76,b20,b27,b61,b80,b14,b71,b23,b2]) ⟨[(35,0xdf3000e9d000eb2000ec7000ef1000f9b000fc5000fef0010990017a30001f7000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b86 : CertifiedPair 21 :=
  ⟨(9,14), r 9 14 ([b84,b73,b81,b19,b55,b31,b78,b42,b5,b10,b68]) ⟨[(38,0x14f40015890015b30015dd0019de001beb001c95001caa001cd4001ce900193a01c70008f244)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b87 : CertifiedPair 21 :=
  ⟨(10,11), r 10 11 ([b67,b85,b62,b83,b39,b50,b56,b22,b1,b12,b55,b71,b75,b9,b47,b43,b70,b40,b32,b59,b82,b38,b78,b29,b66,b57,b16]) ⟨[(128,0x8e70008eb003dfc15ac30b500349300348f001bf5003487003488000c8f00490001841bb0048a0044f70045a1004cb4004cb30060fbe5a5aa1ada37d7001ce30023b5f79bbe840888c20f970008e70008e80002bcb7d315ac30a50030cf0030e40034fc001ce3000f970017f5e694b418820f970016cf0016cc0016cb000d40),(41,0xdef000def0044f5004c8d004c870029c30014ed005bd31c860bfa005aef0037ad00398f88c40888c2)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b88 : CertifiedPair 21 :=
  ⟨(2,11), r 2 11 ([b44,b67,b85,b62,b87,b50,b1,b23,b72,b71,b75,b32,b9,b16,b59,b79]) ⟨[(128,0xf283b10df8079f0007c00003d5aeb7f0abf10aca1888a0acb7010ec300158f0018d7ddbc90a786838f8d98dd07039ba4fbdda3988fc4b7990d0595ea8b9cb986f5e8afb909b5c10595ea8ba6ecd3d7c4fdf008fbe11bcf0061e10004afe2aace8fc8dc9fd4989e1be3028fc89ae688010fc10016cf0016cc0016cb0036000d40),(114,0xdef000adf004ca20011cee28cbc9dc0e59cbaf8e2fba9c48907b90191960064a19bc0abcfa5f1e5ffb68a87fe04d6da11f1ee87e3fc898fcaa8bfb9073eaf00618a0008a5d3eebbb8d1c50d67e6002b8ceeda029971e0a0ccc6a8c2921714e1001bcb00569e8e8005c3a8380035e4e3e889)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b89 : CertifiedPair 21 :=
  ⟨(1,11), r 1 11 ([b29,b67,b51,b62,b87,b83,b35,b86,b40,b48,b72,b15,b43,b12,b33,b34,b55,b28,b47,b75,b9,b88,b16]) ⟨[(81,0xdef000e990029af0029d90030ef0030ed0030eb001c8b0030e30030e50030e700190002871ada0ec30033fc001bf8000bf60033f20005d7d09cacf3b5540f97000fc10016cf0016cd0016cb0021000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b90 : CertifiedPair 21 :=
  ⟨(7,15), r 7 15 ([b45,b52,b76,b20,b27,b61,b80,b14,b23,b2]) ⟨[(32,0xdf3000e9d000ec7000ef1000f9b000fc5000fef0010990017a30001a3000d38)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b91 : CertifiedPair 21 :=
  ⟨(6,11), r 6 11 ([b67,b85,b51,b62,b83,b90,b72,b43,b56,b34,b71,b47,b89]) ⟨[(48,0xe840034a80034a5001c8b00349d0034a00017f4cfaecf1ada0ec3000bcd000f970016cf0016cd0016cc0016cb000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b92 : CertifiedPair 21 :=
  ⟨(7,11), r 7 11 ([b63,b67,b85,b51,b62,b87,b83,b91,b72,b88,b16]) ⟨[(35,0xdef000e99000ec3000eed000f97000fc10016cf0016cd0016cc0016cb00019f000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
def b93 : CertifiedPair 21 :=
  ⟨(3,11), r 3 11 ([b58,b67,b85,b51,b62,b87,b83,b91,b72,b88,b89,b16]) ⟨[(37,0xdef000e84000e99000ec3000eed000f97000fc10016cf0016cd0016cc0016cb004b000d40)],[]⟩ (by decide +kernel)⟩

set_option maxHeartbeats 0 in
theorem checked : ProgramCuts.Block 21 (initialMask 21) :=
  compose c 442 ⟨[(2,1)],[(120,0x4810902240820220a2080484890251)]⟩ ([⟨_,b0.property⟩,⟨_,b1.property⟩,⟨_,b2.property⟩,⟨_,b3.property⟩,⟨_,b4.property⟩,⟨_,b5.property⟩,⟨_,b6.property⟩,⟨_,b7.property⟩,⟨_,b8.property⟩,⟨_,b9.property⟩,⟨_,b10.property⟩,⟨_,b11.property⟩,⟨_,b12.property⟩,⟨_,b13.property⟩,⟨_,b14.property⟩,⟨_,b15.property⟩,⟨_,b16.property⟩,⟨_,b17.property⟩,⟨_,b18.property⟩,⟨_,b19.property⟩,⟨_,b20.property⟩,⟨_,b21.property⟩,⟨_,b22.property⟩,⟨_,b23.property⟩,⟨_,b24.property⟩,⟨_,b25.property⟩,⟨_,b26.property⟩,⟨_,b27.property⟩,⟨_,b28.property⟩,⟨_,b29.property⟩,⟨_,b30.property⟩,⟨_,b31.property⟩,⟨_,b32.property⟩,⟨_,b33.property⟩,⟨_,b34.property⟩,⟨_,b35.property⟩,⟨_,b36.property⟩,⟨_,b37.property⟩,⟨_,b38.property⟩,⟨_,b39.property⟩,⟨_,b40.property⟩,⟨_,b41.property⟩,⟨_,b42.property⟩,⟨_,b43.property⟩,⟨_,b44.property⟩,⟨_,b45.property⟩,⟨_,b46.property⟩,⟨_,b47.property⟩,⟨_,b48.property⟩,⟨_,b49.property⟩,⟨_,b50.property⟩,⟨_,b51.property⟩,⟨_,b52.property⟩,⟨_,b53.property⟩,⟨_,b54.property⟩,⟨_,b55.property⟩,⟨_,b56.property⟩,⟨_,b57.property⟩,⟨_,b58.property⟩,⟨_,b59.property⟩,⟨_,b60.property⟩,⟨_,b61.property⟩,⟨_,b62.property⟩,⟨_,b63.property⟩,⟨_,b64.property⟩,⟨_,b65.property⟩,⟨_,b66.property⟩,⟨_,b67.property⟩,⟨_,b68.property⟩,⟨_,b69.property⟩,⟨_,b70.property⟩,⟨_,b71.property⟩,⟨_,b72.property⟩,⟨_,b73.property⟩,⟨_,b74.property⟩,⟨_,b75.property⟩,⟨_,b76.property⟩,⟨_,b77.property⟩,⟨_,b78.property⟩,⟨_,b79.property⟩,⟨_,b80.property⟩,⟨_,b81.property⟩,⟨_,b82.property⟩,⟨_,b83.property⟩,⟨_,b84.property⟩,⟨_,b85.property⟩,⟨_,b86.property⟩,⟨_,b87.property⟩,⟨_,b88.property⟩,⟨_,b89.property⟩,⟨_,b90.property⟩,⟨_,b91.property⟩,⟨_,b92.property⟩,⟨_,b93.property⟩]) (by decide +kernel)

end Order21

theorem finite : FiniteClaim 21 :=
  ProgramCuts.finiteClaim_of_blocks 21 ChordPaths.initialMask_base (by
    intro n hpos hcap
    interval_cases n
    · exact Order1.checked
    · exact Order2.checked
    · exact Order3.checked
    · exact Order4.checked
    · exact Order5.checked
    · exact Order6.checked
    · exact Order7.checked
    · exact Order8.checked
    · exact Order9.checked
    · exact Order10.checked
    · exact Order11.checked
    · exact Order12.checked
    · exact Order13.checked
    · exact Order14.checked
    · exact Order15.checked
    · exact Order16.checked
    · exact Order17.checked
    · exact Order18.checked
    · exact Order19.checked
    · exact Order20.checked
    · exact Order21.checked
  )

end Erdos64SmallFiniteCertificate

theorem bankOfFiniteClaim (claim : Erdos64SmallEnumeration.FiniteClaim 21) :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  apply Erdos64BankOfficial.bounded_bank_H2_of_near21
  intro W _ H _ z hW low reg
  rcases Erdos64SmallEnumeration.of_finiteClaim H claim z hW low reg with four | eight | sixteen
  · exact ⟨2, by decide, four⟩
  · exact ⟨3, by decide, eight⟩
  · exact ⟨4, by decide, sixteen⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 :=
  bankOfFiniteClaim Erdos64SmallFiniteCertificate.finite

