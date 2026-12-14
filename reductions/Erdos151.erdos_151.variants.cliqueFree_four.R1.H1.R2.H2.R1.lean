import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős 151, the K₄-free variant

This reduction settles the range of orders at least 64 with Ramsey
independence threshold 13, using two explicitly stated published inputs.
The residual hypothesis retains the swap-structure comparison at other orders.

The order-64 neighborhood and incidence estimates build on the merged
R2.H2.R2.H2.R1.H2.R3 and its upstream reductions. The recoloring of an
edge with four triangle pages adapts @shawnveltman's PR #96830, and the
edge-coloring transfer is from the first merged reduction.

H1 is Choi–Kwon–Park, Corollary 6.2, arXiv:2609.33902.
H2 is Goedgebeur–Radziszowski, Theorem 7, arXiv:1210.5826.
-/

/- DegreeEightLinks -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight


theorem extension_of_near :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} {L : SimpleGraph V}
      (h : localNearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x),
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  intro localNearBipartite V L h c
  intro hc
  obtain ⟨side,a,b,hs⟩ := h
  let d (x : V) := if side x = side a then !(c a b) else c a b
  refine ⟨d, ?_⟩
  intro x y hxy ⟨hx,hy⟩
  have hinj (i j r k : Bool) :
      (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
    cases i <;> cases j <;> cases r <;> cases k <;> decide
  have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
  have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
  rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
  · rw [show d x = !(c a b) by simp [d,hxa],hxa,hyb] at hx
    exact flip _ hx
  · rw [show d y = !(c a b) by simp [d,hya],hxb,hya,hc b a] at hy
    exact flip _ hy

theorem triangle_false {V : Type} {L : SimpleGraph V} (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  exact hL {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

section Finite

variable {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj]

private theorem same_side_in_complement (hL : L.CliqueFree 3) (v : V) {x y : V}
    (hxy : L.Adj x y) (hs : L.Adj v x ↔ L.Adj v y) :
    x ∈ (insert v (L.neighborFinset v))ᶜ ∧ y ∈ (insert v (L.neighborFinset v))ᶜ := by
  classical
  have hnx : ¬ L.Adj v x := fun h => triangle_false hL h hxy (hs.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (hs.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (h ▸ hxy.symm)
  simpa only [mem_compl, mem_insert, mem_neighborFinset, not_or] using
    And.intro (And.intro hxv hnx) (And.intro hyv hny)

private theorem near_of_single_complement_edge :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v a b : V)
      (h : ∀ x ∈ (insert v (L.neighborFinset v))ᶜ,
             ∀ y ∈ (insert v (L.neighborFinset v))ᶜ, L.Adj x y →
              (x = a ∧ y = b) ∨ (x = b ∧ y = a)),
    localNearBipartite L := by
  intro localNearBipartite hL v a b
  intro h
  classical
  refine ⟨fun x => decide (L.Adj v x), a, b, ?_⟩
  intro x y hxy hs
  have he : L.Adj v x ↔ L.Adj v y := by simpa using congrArg (fun q : Bool => q = true) hs
  obtain ⟨hx,hy⟩ := same_side_in_complement L hL v hxy he
  exact h x hx y hy hxy

theorem near_of_two_nonneighbors :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v : V)
      (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 2),
    localNearBipartite L := by
  intro localNearBipartite hL v hB
  classical
  let B := (insert v (L.neighborFinset v))ᶜ
  change B.card ≤ 2 at hB
  by_cases edge : ∃ a ∈ B, ∃ b ∈ B, L.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := edge
    have eq : ({a,b} : Finset V) = B := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb⟩
      · simpa [hab.ne] using hB
    apply near_of_single_complement_edge L hL v a b
    intro x hx y hy hxy
    change x ∈ B at hx
    change y ∈ B at hy
    rw [← eq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exact (L.irrefl hxy).elim
  · apply near_of_single_complement_edge L hL v v v
    exact fun x hx y hy hxy => (edge ⟨x,hx,y,hy,hxy⟩).elim

private theorem max_degree_four :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hV : Fintype.card V = 8)
      (hL : L.CliqueFree 3) (hbad : ¬ localNearBipartite L) (v : V),
    L.degree v ≤ 4 := by
  intro localNearBipartite hV hL hbad v
  classical
  by_contra! deg
  apply hbad (near_of_two_nonneighbors L hL v ?_)
  rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree,hV]
  omega

theorem complement_path :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (hbad : ¬ localNearBipartite L)
      (v : V) (hB : ((insert v (L.neighborFinset v))ᶜ : Finset V).card = 3),
    ∃ b c d : V, (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V) ∧
      L.Adj b c ∧ L.Adj c d ∧ b ≠ d := by
  intro localNearBipartite hL hbad v hB
  classical
  let B := (insert v (L.neighborFinset v))ᶜ
  have hasEdge : ∃ a ∈ B, ∃ b ∈ B, L.Adj a b := by
    by_contra! h
    exact hbad (near_of_single_complement_edge L hL v v v (fun x hx y hy hadj =>
      (h x hx y hy hadj).elim))
  obtain ⟨u,hu,w,hw,huw⟩ := hasEdge
  have eqsize : ((B.erase u).erase w).card = 1 := by
    have hu' : (B.erase u).card + 1 = B.card := card_erase_add_one hu
    have hw' : ((B.erase u).erase w).card + 1 = (B.erase u).card :=
      card_erase_add_one (mem_erase.mpr ⟨huw.ne.symm,hw⟩)
    change B.card = 3 at hB
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((B.erase u).erase w).card by simp [eqsize])
  have hzw := ne_of_mem_erase hz
  have hzu := ne_of_mem_erase (mem_of_mem_erase hz)
  have hzB := mem_of_mem_erase (mem_of_mem_erase hz)
  have eq : B = {u,w,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hu,hw,hzB⟩
    · change B.card = 3 at hB
      simpa [huw.ne,hzw.symm,hzu.symm] using hB.le
  by_cases huz : L.Adj u z
  · refine ⟨w,u,z,?_,huw.symm,huz,hzw.symm⟩
    change B = _
    rw [eq]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  by_cases hwz : L.Adj w z
  · exact ⟨u,w,z,eq,huw,hwz,hzu.symm⟩
  exfalso
  apply hbad
  apply near_of_single_complement_edge L hL v u w
  intro a ha b hb hab
  change a ∈ B at ha
  change b ∈ B at hb
  rw [eq] at ha hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨rfl,rfl⟩
    | exact Or.inr ⟨rfl,rfl⟩
    | exact (L.irrefl hab).elim
    | exact (huz hab).elim
    | exact (huz hab.symm).elim
    | exact (hwz hab).elim
    | exact (hwz hab.symm).elim


theorem near_of_small_path_center :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hL : L.CliqueFree 3) (v b c d : V)
      (eqB : (insert v (L.neighborFinset v))ᶜ = ({b,c,d} : Finset V))
      (hbc : L.Adj b c) (hcd : L.Adj c d)
      (hp : ((L.neighborFinset v).filter (L.Adj c)).card ≤ 1),
    localNearBipartite L := by
  intro localNearBipartite hL v b c
  intro d eqB hbc hcd hp
  classical
  let A := L.neighborFinset v
  let B := (insert v A)ᶜ
  change B = {b,c,d} at eqB
  have bB : b ∈ B := by rw [eqB]; simp
  have cB : c ∈ B := by rw [eqB]; simp
  have dB : d ∈ B := by rw [eqB]; simp
  have not_v_of_B (x : V) (hx : x ∈ B) : x ≠ v ∧ x ∉ A := by
    have h' := mem_compl.mp hx
    exact ⟨fun e => h' (mem_insert.mpr (Or.inl e)), fun h => h' (mem_insert_of_mem h)⟩
  have bv := (not_v_of_B _ bB).1
  have cv := (not_v_of_B _ cB).1
  have dv := (not_v_of_B _ dB).1
  have bA := (not_v_of_B _ bB).2
  have cA := (not_v_of_B _ cB).2
  have dA := (not_v_of_B _ dB).2
  have no_bd : ¬ L.Adj b d := triangle_false hL hbc hcd
  have no_vb : ¬ L.Adj v b := fun h => bA (L.mem_neighborFinset _ _ |>.mpr h)
  have no_vc : ¬ L.Adj v c := fun h => cA (L.mem_neighborFinset _ _ |>.mpr h)
  have no_vd : ¬ L.Adj v d := fun h => dA (L.mem_neighborFinset _ _ |>.mpr h)
  have no_AA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ L.Adj x y :=
    fun h => triangle_false hL ((L.mem_neighborFinset _ _).mp hx) h ((L.mem_neighborFinset _ _).mp hy)
  have split (x : V) : x = v ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ A := by
    by_cases hx : x ∈ B
    · rw [eqB] at hx
      simp only [mem_insert,mem_singleton] at hx
      tauto
    · have hmem : x ∈ insert v A :=
        not_not.mp (fun h => hx (mem_compl.mpr h))
      exact (mem_insert.mp hmem).elim Or.inl
        (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  let P := A.filter (L.Adj c)
  change P.card ≤ 1 at hp
  have existsPoint : ∃ a, ∀ x ∈ P, x = a := by
    by_cases hn : P.Nonempty
    · obtain ⟨a,ha⟩ := hn
      exact ⟨a,fun x hx => card_le_one.mp hp x hx a ha⟩
    · exact ⟨v,fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨a,ha⟩ := existsPoint
  refine ⟨fun x => decide (x = c ∨ x ∈ A), c,a, ?_⟩
  intro x y hxy hs
  have he : (x = c ∨ x ∈ A) ↔ (y = c ∨ y ∈ A) := by
    simpa using congrArg (fun q : Bool => q = true) hs
  by_cases hx : x = c ∨ x ∈ A
  · have hy := he.mp hx
    rcases hx with ex | hx
    · subst x
      rcases hy with ey | hy
      · subst y
        exact (L.irrefl hxy).elim
      · exact Or.inl ⟨rfl,ha _ (mem_filter.mpr ⟨hy,hxy⟩)⟩
    · rcases hy with ey | hy
      · subst y
        exact Or.inr ⟨ha _ (mem_filter.mpr ⟨hx,hxy.symm⟩), rfl⟩
      · exact (no_AA hx hy hxy).elim
  · have hy : ¬ (y = c ∨ y ∈ A) := fun p => hx (he.mpr p)
    have outside (z : V) (hz : ¬ (z = c ∨ z ∈ A)) :
        z = v ∨ z = b ∨ z = d := by
      rcases split z with ev | eb | ec | ed | ea
      · exact Or.inl ev
      · exact Or.inr (Or.inl eb)
      · exact (hz (Or.inl ec)).elim
      · exact Or.inr (Or.inr ed)
      · exact (hz (Or.inr ea)).elim
    have x' := outside x hx
    have y' := outside y hy
    rcases x' with rfl | rfl | rfl <;> rcases y' with rfl | rfl | rfl
    all_goals first
      | exact (L.irrefl hxy).elim
      | exact (no_vb hxy).elim
      | exact (no_vb hxy.symm).elim
      | exact (no_vd hxy).elim
      | exact (no_vd hxy.symm).elim
      | exact (no_bd hxy).elim
      | exact (no_bd hxy.symm).elim


private theorem profile_of_pointwise_bound (limit : V → ℕ)
    (hlim : ∀ x, L.degree x ≤ limit x) (htot : ∑ x, limit x = 24) :
    L.edgeFinset.card ≤ 12 ∧
      (L.edgeFinset.card = 12 → ∀ x, L.degree x = limit x) := by
  have hdegree := L.sum_degrees_eq_twice_card_edges
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun x _ => hlim x)
  rw [htot,hdegree] at hsum
  refine ⟨by omega, fun e x => le_antisymm (hlim x) ?_⟩
  by_contra! less
  have hstrict := sum_lt_sum (s := (univ : Finset V)) (fun z _ => hlim z) ⟨x,mem_univ _,less⟩
  rw [htot,hdegree,e] at hstrict
  omega

set_option maxHeartbeats 1400000 in
theorem link_profile :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let localEqualityProfile {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj] : Prop :=
    (∀ x, L.degree x = 3) ∨
      ∃ H P : Finset V, H.card = 2 ∧ P.card = 2 ∧
        (∀ x, L.degree x = 4 ↔ x ∈ H) ∧ (∀ x, L.degree x = 2 ↔ x ∈ P) ∧
        (∀ x ∈ P, L.neighborFinset x = H)
  ∀ (hV : Fintype.card V = 8) (hL : L.CliqueFree 3)
      (hbad : ¬ localNearBipartite L),
    L.edgeFinset.card ≤ 12 ∧ (L.edgeFinset.card = 12 → localEqualityProfile L) := by
  intro localNearBipartite localEqualityProfile hV hL hbad
  classical
  have high := max_degree_four L hV hL hbad
  by_cases h4 : ∃ v, L.degree v = 4
  · obtain ⟨v,hv⟩ := h4
    let A := L.neighborFinset v
    let B := (insert v A)ᶜ
    have hA : A.card = 4 := (L.card_neighborFinset_eq_degree v).trans hv
    have vA : v ∉ A := L.notMem_neighborFinset_self v
    have hB : B.card = 3 := by rw [card_compl, card_insert_of_notMem vA, hA, hV]
    obtain ⟨b,c,d,eqB,hbc,hcd,hbd⟩ := complement_path L hL hbad v hB
    change B = {b,c,d} at eqB
    have bB : b ∈ B := by rw [eqB]; simp
    have cB : c ∈ B := by rw [eqB]; simp
    have dB : d ∈ B := by rw [eqB]; simp
    have not_v_of_B (x : V) (hx : x ∈ B) : x ≠ v ∧ x ∉ A := by
      have h' := mem_compl.mp hx
      exact ⟨fun e => h' (mem_insert.mpr (Or.inl e)), fun h => h' (mem_insert_of_mem h)⟩
    have bv := (not_v_of_B _ bB).1
    have cv := (not_v_of_B _ cB).1
    have dv := (not_v_of_B _ dB).1
    have bA := (not_v_of_B _ bB).2
    have cA := (not_v_of_B _ cB).2
    have dA := (not_v_of_B _ dB).2
    have no_bd : ¬ L.Adj b d := triangle_false hL hbc hcd
    have no_vb : ¬ L.Adj v b := fun h => bA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_vc : ¬ L.Adj v c := fun h => cA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_vd : ¬ L.Adj v d := fun h => dA (L.mem_neighborFinset _ _ |>.mpr h)
    have no_AA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ L.Adj x y :=
      fun h => triangle_false hL ((L.mem_neighborFinset _ _).mp hx) h ((L.mem_neighborFinset _ _).mp hy)
    have split (x : V) : x = v ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ A := by
      by_cases hx : x ∈ B
      · rw [eqB] at hx
        simp only [mem_insert,mem_singleton] at hx
        tauto
      · have hmem : x ∈ insert v A :=
          not_not.mp (fun h => hx (mem_compl.mpr h))
        exact (mem_insert.mp hmem).elim Or.inl
          (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
    let P := A.filter (L.Adj c)
    let Q := A \ P
    have hPsub : P ⊆ A := filter_subset _ _
    have pLower : 2 ≤ P.card := by
      by_contra! h
      have small : P.card ≤ 1 := by omega
      exact hbad (near_of_small_path_center L hL v b c d eqB hbc hcd small)
    have cNeighbors : L.neighborFinset c = insert b (insert d P) := by
      ext x
      constructor
      · intro hx
        have h := (L.mem_neighborFinset _ _).mp hx
        rcases split x with rfl | rfl | rfl | rfl | hx
        · exact (no_vc h.symm).elim
        · simp
        · exact (L.irrefl h).elim
        · simp
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩))
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (L.mem_neighborFinset _ _).mpr hbc.symm
        rcases mem_insert.mp hx with rfl | hx
        · exact (L.mem_neighborFinset _ _).mpr hcd
        · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have dc : L.degree c = P.card + 2 := by
      rw [← L.card_neighborFinset_eq_degree, cNeighbors,
        card_insert_of_notMem (by simp [hbd,show b ∉ P from fun h => bA (hPsub h)]),
        card_insert_of_notMem (fun h => dA (hPsub h))]
    have hc4 : L.degree c = 4 := by have := high c; omega
    have hP : P.card = 2 := by omega
    have hQ : Q.card = 2 := by
      change (A \ P).card = 2
      rw [card_sdiff_of_subset hPsub,hA,hP]
    let H : Finset V := {v,c}
    have hH : H.card = 2 := by simp [H,cv.symm]
    have hdis : Disjoint H P := by
      apply Finset.disjoint_left.mpr
      intro x hx hp
      simp only [H,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact vA (hPsub hp)
      · exact cA (hPsub hp)
    have lowNeighbors (a : V) (ha : a ∈ P) : L.neighborFinset a = H := by
      have haA := hPsub ha
      have hca := (mem_filter.mp ha).2
      have hva := (L.mem_neighborFinset _ _).mp haA
      ext x
      simp only [mem_neighborFinset,H,mem_insert,mem_singleton]
      constructor
      · intro hax
        rcases split x with rfl | rfl | rfl | rfl | hx
        · exact Or.inl rfl
        · exact (triangle_false hL hbc hca hax.symm).elim
        · exact Or.inr rfl
        · exact (triangle_false hL hcd hax.symm hca).elim
        · exact (no_AA haA hx hax).elim
      · rintro (rfl | rfl)
        · exact hva.symm
        · exact hca.symm
    have degree_le_three_of_Q (x : V) (hx : x ∈ A) (hxP : x ∉ P) : L.degree x ≤ 3 := by
      have hn : ¬ L.Adj x c := fun h => hxP (mem_filter.mpr ⟨hx,h.symm⟩)
      have sub : L.neighborFinset x ⊆ {v,b,d} := by
        intro y hy
        have hxy := (L.mem_neighborFinset _ _).mp hy
        rcases split y with rfl | rfl | rfl | rfl | hy
        · simp
        · simp
        · exact (hn hxy).elim
        · simp
        · exact (no_AA hx hy hxy).elim
      have h := card_le_card sub
      rwa [L.card_neighborFinset_eq_degree,show ({v,b,d} : Finset V).card = 3 by
        simp [bv.symm,dv.symm,hbd]] at h
    have leaf_degree (x : V) (hx : x = b ∨ x = d) : L.degree x ≤ 3 := by
      have hxc : L.Adj x c := hx.elim (fun e => e.symm ▸ hbc) (fun e => e.symm ▸ hcd.symm)
      have sub : L.neighborFinset x ⊆ insert c Q := by
        intro y hy
        have hxy := (L.mem_neighborFinset _ _).mp hy
        rcases split y with rfl | rfl | rfl | rfl | hy
        · exact (hx.elim (fun e => no_vb (e ▸ hxy.symm)) (fun e => no_vd (e ▸ hxy.symm))).elim
        · exact (hx.elim (fun e => L.irrefl (e ▸ hxy)) (fun e => no_bd (e ▸ hxy).symm)).elim
        · exact mem_insert_self _ _
        · exact (hx.elim (fun e => no_bd (e ▸ hxy)) (fun e => L.irrefl (e ▸ hxy))).elim
        · apply mem_insert_of_mem
          exact mem_sdiff.mpr ⟨hy,fun hp => triangle_false hL hxc (mem_filter.mp hp).2 hxy⟩
      have h := card_le_card sub
      rwa [L.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => cA (mem_sdiff.mp h).1),hQ] at h
    let limit (x : V) : ℕ := if x ∈ H then 4 else if x ∈ P then 2 else 3
    have bound (x : V) : L.degree x ≤ limit x := by
      by_cases hH' : x ∈ H
      · simpa [limit,hH'] using high x
      by_cases hP' : x ∈ P
      · have hd : L.degree x = 2 := by rw [← L.card_neighborFinset_eq_degree,lowNeighbors _ hP',hH]
        simp [limit,hH',hP',hd]
      have hnot : ¬ (x = v ∨ x = c) := by simpa [H] using hH'
      have hc : x = b ∨ x = d ∨ x ∈ A := by
        rcases split x with ev | eb | ec | ed | ea
        · exact (hnot (Or.inl ev)).elim
        · exact Or.inl eb
        · exact (hnot (Or.inr ec)).elim
        · exact Or.inr (Or.inl ed)
        · exact Or.inr (Or.inr ea)
      have hd : L.degree x ≤ 3 := hc.elim (fun e => leaf_degree _ (Or.inl e))
        (fun hc => hc.elim (fun e => leaf_degree _ (Or.inr e)) (fun hm => degree_le_three_of_Q _ hm hP'))
      simpa [limit,hH',hP'] using hd
    have total : ∑ x, limit x = 24 := by
      have he (x : V) : limit x + (if x ∈ P then 1 else 0) = 3 + (if x ∈ H then 1 else 0) := by
        by_cases hh : x ∈ H
        · have hn : x ∉ P := fun hp => Finset.disjoint_left.mp hdis hh hp
          simp [limit,hh,hn]
        · by_cases hp : x ∈ P <;> simp [limit,hh,hp]
      have s := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => he x)
      rw [sum_add_distrib,sum_add_distrib] at s
      simp only [sum_const,card_univ,hV,Nat.nsmul_eq_mul] at s
      rw [sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,hP,hH] at s
      omega
    obtain ⟨hUpper,hEqual⟩ := profile_of_pointwise_bound L limit bound total
    refine ⟨hUpper, fun e => Or.inr ⟨H,P,hH,hP, ?_, ?_,lowNeighbors⟩⟩
    · intro x
      rw [hEqual e x]
      by_cases hh : x ∈ H <;> by_cases hp : x ∈ P <;> simp [limit,hh,hp]
    · intro x
      rw [hEqual e x]
      by_cases hh : x ∈ H
      · have hn : x ∉ P := fun hp => Finset.disjoint_left.mp hdis hh hp
        simp [limit,hh,hn]
      · by_cases hp : x ∈ P <;> simp [limit,hh,hp]
  · have bound (x : V) : L.degree x ≤ 3 := by
      have hn : L.degree x ≠ 4 := fun h => h4 ⟨x,h⟩
      have := high x
      omega
    have h := profile_of_pointwise_bound L (fun _ => 3) bound (by simp [hV])
    exact ⟨h.1,fun e => Or.inl (h.2 e)⟩


end Finite
end Erdos151DegreeEight

end

/- Geometry -/
section

open Finset SimpleGraph
open scoped Classical


namespace Erdos151Peeling


theorem mem_triangleEdges_iff :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {t : Finset (Sym2 (Fin n))},
    t ∈ localTriangleEdges G ↔ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      t = {s(a,b),s(a,c),s(b,c)} := by
  intro localTriangleEdges n G t
  exact 
    mem_filter.trans (and_iff_right (mem_univ _))

lemma triangleEdges_card :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {t}
      (ht : t ∈ localTriangleEdges G),
    t.card = 3 := by
  intro localTriangleEdges n G t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
  have n₁ : s(x, y) ≠ s(x, z) := by
    rw [ne_eq, Sym2.eq_iff]
    exact fun h => h.elim (fun h => hyz.ne h.2) (fun h => hxz.ne h.1)
  have n₂ : s(x, y) ≠ s(y, z) := by
    rw [ne_eq, Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have n₃ : s(x, z) ≠ s(y, z) := by
    rw [ne_eq, Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  rw [card_insert_of_notMem (by simp [n₁, n₂]), card_insert_of_notMem (by simp [n₃]),
    card_singleton]

theorem reindex_at_edge :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {t : Finset (Sym2 (Fin n))} (ht : t ∈ localTriangleEdges G)
      {a b : Fin n} (hab : s(a, b) ∈ t),
    ∃ c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      t = {s(a,b), s(a,c), s(b,c)} := by
  intro localTriangleEdges n G t ht
  intro a b hab
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
  simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hab
  rcases hab with (⟨ha, hb⟩ | ⟨ha, hb⟩) |
    (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
  all_goals subst a; subst b
  · exact ⟨z, hxy, hxz, hyz, rfl⟩
  · refine ⟨z, hxy.symm, hyz, hxz, ?_⟩
    rw [Sym2.eq_swap (a := y) (b := x)]
    ext e
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨y, hxz, hxy, hyz.symm, ?_⟩
    rw [Sym2.eq_swap (a := z) (b := y)]
    ext e
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨y, hxz.symm, hyz.symm, hxy, ?_⟩
    rw [Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := z) (b := y)]
    ext e
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨x, hyz, hxy.symm, hxz.symm, ?_⟩
    rw [Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := z) (b := x)]
    ext e
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨x, hyz.symm, hxz.symm, hxy.symm, ?_⟩
    rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := z) (b := x), Sym2.eq_swap (a := y) (b := x)]
    ext e
    simp only [mem_insert, mem_singleton]
    tauto

private theorem endpoint_adj :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {t : Finset (Sym2 (Fin n))} (ht : t ∈ localTriangleEdges G)
      {e f : Sym2 (Fin n)} (he : e ∈ t) (hf : f ∈ t)
      {a b : Fin n} (ha : a ∈ e) (hb : b ∈ f) (hne : a ≠ b),
    G.Adj a b := by
  intro localTriangleEdges n G t ht
  intro e f he hf a
  intro b ha hb hne
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := (mem_filter.mp ht).2
  have h1 : a = x ∨ a = y ∨ a = z := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at ha <;> tauto
  have h2 : b = x ∨ b = y ∨ b = z := by
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hb <;> tauto
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  all_goals first | exact (hne rfl).elim | assumption | exact hxy.symm |
    exact hxz.symm | exact hyz.symm


theorem triangle_edges_linear :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      {s t : Finset (Sym2 (Fin n))} (hs : s ∈ localTriangleEdges G) (ht : t ∈ localTriangleEdges G)
      (hst : s ≠ t) {e f : Sym2 (Fin n)} (heS : e ∈ s) (heT : e ∈ t)
      (hfS : f ∈ s) (hfT : f ∈ t),
    e = f := by
  intro localTriangleEdges n G s t
  intro hs ht hst e f
  intro heS heT hfS hfT
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨c, hab, hac, hbc, rfl⟩ := reindex_at_edge hs heS
    obtain ⟨d, -, had, hbd, rfl⟩ := reindex_at_edge ht heT
    have hcd : c ≠ d := by
      intro h
      subst d
      exact hst rfl
    by_contra h
    simp only [mem_insert, mem_singleton] at hfS hfT
    rcases hfS.resolve_left (Ne.symm h) with rfl | rfl
    all_goals
      have heq := hfT.resolve_left (Ne.symm h)
      simp only [Sym2.eq_iff] at heq
      rcases heq with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
      all_goals first | exact hcd hv | exact hab.ne hu | exact hab.ne hu.symm |
        exact hac.ne hv.symm | exact hbc.ne hv.symm


theorem triangle_edges_no_berge_three :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      (hG : G.CliqueFree 4) {s t u : Finset (Sym2 (Fin n))}
      (hs : s ∈ localTriangleEdges G) (ht : t ∈ localTriangleEdges G) (hu : u ∈ localTriangleEdges G)
      (hst : s ≠ t) {e f g : Sym2 (Fin n)}
      (heS : e ∈ s) (heT : e ∈ t) (hfS : f ∈ s) (hfU : f ∈ u)
      (hgT : g ∈ t) (hgU : g ∈ u) (hef : e ≠ f) (heg : e ≠ g),
    False := by
  intro localTriangleEdges n G hG s
  intro t u hs ht hu
  intro hst e f g heS
  intro heT hfS hfU hgT hgU
  intro hef heg
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨c, hab, hac, hbc, rfl⟩ := reindex_at_edge hs heS
    obtain ⟨d, -, had, hbd, rfl⟩ := reindex_at_edge ht heT
    have hne : c ≠ d := by
      intro h
      subst d
      exact hst rfl
    have hcf : c ∈ f := by
      simp only [mem_insert, mem_singleton] at hfS
      rcases hfS.resolve_left (Ne.symm hef) with rfl | rfl <;> simp [Sym2.mem_iff]
    have hdg : d ∈ g := by
      simp only [mem_insert, mem_singleton] at hgT
      rcases hgT.resolve_left (Ne.symm heg) with rfl | rfl <;> simp [Sym2.mem_iff]
    have hcd := endpoint_adj hu hfU hgU hcf hdg hne
    refine hG {a,b,c,d} ⟨?_, by simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hne]⟩
    intro i hi j hj hij
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first | exact (hij rfl).elim | assumption | exact hab.symm |
      exact hac.symm | exact hbc.symm | exact had.symm | exact hbd.symm | exact hcd.symm

end Erdos151Peeling

end

/- Slack -/
section

open Finset
open scoped Classical

namespace Erdos151Slack

variable {E : Type} [DecidableEq E]


lemma support_mono :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {label : E → E} {S T : Finset (Finset E)} (h : S ⊆ T),
    localSupport label S ⊆ localSupport label T := by
  intro localSupport label S T h
  intro x hx
  obtain ⟨u, hu, hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨u, h hu, hx⟩

lemma support_union :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ (label : E → E) (S T : Finset (Finset E)),
    localSupport label (S ∪ T) = localSupport label S ∪ localSupport label T := by
  intro localSupport label S T
  ext x
  simp only [localSupport, mem_biUnion, mem_union]
  constructor
  · rintro ⟨u, hu | hu, hx⟩
    · exact Or.inl ⟨u, hu, hx⟩
    · exact Or.inr ⟨u, hu, hx⟩
  · rintro (⟨u, hu, hx⟩ | ⟨u, hu, hx⟩)
    · exact ⟨u, Or.inl hu, hx⟩
    · exact ⟨u, Or.inr hu, hx⟩

lemma support_insert :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ (label : E → E) (t : Finset E) (S : Finset (Finset E)),
    localSupport label (insert t S) = t.image label ∪ localSupport label S := by
  intro localSupport label t S
  exact biUnion_insert


lemma tight_union :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localSlack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (localSupport label S).card
  ∀ {label : E → E} {U S T : Finset (Finset E)}
      (slack : localSlack label U) (hS : S ⊆ U) (hT : T ⊆ U)
      (hs : (localSupport label S).card = S.card + 1)
      (ht : (localSupport label T).card = T.card + 1)
      {a : E} (haS : a ∈ localSupport label S) (haT : a ∈ localSupport label T),
    (localSupport label (S ∪ T)).card = (S ∪ T).card + 1 := by
  intro localSupport localSlack label U S
  intro T slack hS hT hs
  intro ht a haS haT
  have hSnon : S.Nonempty := by
    obtain ⟨u, hu, _⟩ := mem_biUnion.mp haS
    exact ⟨u, hu⟩
  have hUnion := slack (S ∪ T) (union_subset hS hT) (hSnon.mono subset_union_left)
  have hInter : (S ∩ T).card + 1 ≤ (localSupport label S ∩ localSupport label T).card := by
    by_cases hn : (S ∩ T).Nonempty
    · have h₁ := slack (S ∩ T) (inter_subset_left.trans hS) hn
      have h₂ : (localSupport label (S ∩ T)).card ≤ (localSupport label S ∩ localSupport label T).card :=
        card_le_card (subset_inter (support_mono inter_subset_left) (support_mono inter_subset_right))
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, zero_add]
      exact card_pos.mpr ⟨a, mem_inter.mpr ⟨haS, haT⟩⟩
  have h₁ := card_union_add_card_inter S T
  have h₂ := card_union_add_card_inter (localSupport label S) (localSupport label T)
  have heq : localSupport label (S ∪ T) = localSupport label S ∪ localSupport label T :=
    support_union label S T
  rw [heq] at hUnion ⊢
  omega

lemma tight_cannot_cover :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localSlack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (localSupport label S).card
  ∀ {label : E → E} {U S : Finset (Finset E)} {t : Finset E}
      (ht : t ∉ U) (slack : localSlack label (insert t U)) (hS : S ⊆ U)
      (hs : (localSupport label S).card = S.card + 1),
    ¬ t.image label ⊆ localSupport label S := by
  intro localSupport localSlack label U S
  intro t ht slack hS hs
  intro cover
  have hsub : insert t S ⊆ insert t U :=
    insert_subset_insert t hS
  have h := slack (insert t S) hsub ⟨t, mem_insert_self t S⟩
  have heq : localSupport label (insert t S) = t.image label ∪ localSupport label S :=
    support_insert label t S
  rw [card_insert_of_notMem (fun hm => ht (hS hm)), heq,
    union_eq_right.mpr cover, hs] at h
  exact (Nat.lt_irrefl _) h

lemma find_pair :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localSlack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (localSupport label S).card
  ∀ {label : E → E} {U : Finset (Finset E)} {t : Finset E}
      (ht : t ∉ U) (hsize : t.card = 3) (slack : localSlack label (insert t U)),
    ∃ e ∈ t, ∃ f ∈ t, label e ≠ label f ∧
      ∀ S ⊆ U, (localSupport label S).card = S.card + 1 →
        ¬ (label e ∈ localSupport label S ∧ label f ∈ localSupport label S) := by
  intro localSupport localSlack label U t
  intro ht hsize slack
  have hslack : localSlack label U := fun S hS => slack S (hS.trans (subset_insert _ _))
  have hinter : 1 < (t.image label).card := by
    have h := slack {t} (singleton_subset_iff.mpr (mem_insert_self t U))
      ⟨t, mem_singleton_self t⟩
    simpa [localSupport] using h
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hinter
  obtain ⟨e, he, rfl⟩ := mem_image.mp ha
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
  by_contra! bad
  obtain ⟨S, hS, hs, heS, hfS⟩ := bad e he f hf hab
  have hgap := tight_cannot_cover ht slack hS hs
  obtain ⟨z, hz, hzS⟩ : ∃ z ∈ t.image label, z ∉ localSupport label S := by
    by_contra! hc
    exact hgap hc
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
  have heg : label e ≠ label g := fun eq => hzS (eq ▸ heS)
  have hfg : label f ≠ label g := fun eq => hzS (eq ▸ hfS)
  obtain ⟨T, hT, hcT, heT, hgT⟩ := bad e he g hg heg
  have hu := tight_union hslack hS hT hs hcT heS heT
  apply tight_cannot_cover ht slack (union_subset hS hT) hu
  have hef' : e ≠ f := fun h => hab (congrArg label h)
  have heg' : e ≠ g := fun h => heg (congrArg label h)
  have hfg' : f ≠ g := fun h => hfg (congrArg label h)
  have ht' : ({e, f, g} : Finset E) = t := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact he
      · exact hf
      · exact hg
    · rw [hsize, card_insert_of_notMem (by simp [hef', heg']),
        card_insert_of_notMem (by simp [hfg']), card_singleton]
  have heq : localSupport label (S ∪ T) = localSupport label S ∪ localSupport label T :=
    support_union label S T
  change t.image label ⊆ localSupport label (S ∪ T)
  rw [← ht', heq]
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact mem_union_left _ heS
  · exact mem_union_left _ hfS
  · exact mem_union_right _ hgT


lemma merge_support :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localMerge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (a b : E) (label : E → E) (S : Finset (Finset E)),
    localSupport (localMerge a b ∘ label) S = (localSupport label S).image (localMerge a b) := by
  intro localSupport localMerge a b label
  intro S
  ext x
  simp only [localSupport, mem_biUnion, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    exact ⟨label y, ⟨t, ht, y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, y, hy, rfl⟩, rfl⟩
    exact ⟨t, ht, y, hy, rfl⟩

lemma card_merge_ge :
  let localMerge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (a b : E) (X : Finset E),
    X.card ≤ (X.image (localMerge a b)).card + 1 := by
  intro localMerge a b X
  have hs : X.erase b ⊆ X.image (localMerge a b) := by
    intro x hx
    obtain ⟨hxb, hx⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨x, hx, by simp [localMerge, hxb]⟩
  have hm := card_le_card hs
  by_cases hb : b ∈ X
  · have he := card_erase_add_one hb
    omega
  · rw [erase_eq_of_notMem hb] at hm
    omega

lemma card_merge_eq :
  let localMerge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ {a b : E} {X : Finset E} (h : ¬ (a ∈ X ∧ b ∈ X)),
    (X.image (localMerge a b)).card = X.card := by
  intro localMerge a b X h
  apply card_image_of_injOn
  intro u hu v hv huv
  change u ∈ X at hu
  change v ∈ X at hv
  by_cases hub : u = b <;> by_cases hvb : v = b
  · exact hub.trans hvb.symm
  · have hva : a = v := by simpa [localMerge, hub, hvb] using huv
    exact (h ⟨hva.symm ▸ hv, hub ▸ hu⟩).elim
  · have hua : u = a := by simpa [localMerge, hub, hvb] using huv
    exact (h ⟨hua ▸ hu, hvb ▸ hv⟩).elim
  · simpa [localMerge, hub, hvb] using huv

theorem extend_coloring :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localSlack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (localSupport label S).card
  let localMerge {E : Type} [DecidableEq E] (a b x : E) : E := if x = b then a else x
  ∀ (U : Finset (Finset E)),
    ∀ D : Finset (Finset E), ∀ label : E → E, ∀ c : E → Bool,
    localSlack label U → (∀ t ∈ U, t.card = 3) →
    (∀ t ∈ D, ∃ e ∈ t, ∃ f ∈ t, label e = label f ∧ c e ≠ c f) →
    ∃ c' : E → Bool, ∀ t ∈ D ∪ U, ∃ e ∈ t, ∃ f ∈ t, c' e ≠ c' f := by
  intro localSupport localSlack localMerge U
  induction U using Finset.induction_on with
  | empty =>
    intro D label c _ _ done
    refine ⟨c, fun t ht => ?_⟩
    obtain ⟨e, he, f, hf, _, h⟩ := done t (by simpa using ht)
    exact ⟨e, he, f, hf, h⟩
  | @insert t U ht ih =>
    intro D label c slack size done
    obtain ⟨e, he, f, hf, hef, hpair⟩ :=
      find_pair ht (size t (mem_insert_self t U)) slack
    let newLabel := localMerge (label e) (label f) ∘ label
    let newColor (x : E) :=
      if label x = label f ∧ c e = c f then !c x else c x
    have newSlack : localSlack newLabel U := by
      intro S hS hn
      have hold := slack S (hS.trans (subset_insert _ _)) hn
      change S.card < (localSupport (localMerge (label e) (label f) ∘ label) S).card
      have heq : localSupport (localMerge (label e) (label f) ∘ label) S =
          (localSupport label S).image (localMerge (label e) (label f)) := merge_support (label e) (label f) label S
      rw [heq]
      by_cases heq : (localSupport label S).card = S.card + 1
      · rw [card_merge_eq (hpair S hS heq)]
        exact hold
      · have hm : (localSupport label S).card ≤
            ((localSupport label S).image (localMerge (label e) (label f))).card + 1 :=
          card_merge_ge (label e) (label f) (localSupport label S)
        omega
    have newDone (u : Finset E) (hu : u ∈ insert t D) :
        ∃ x ∈ u, ∃ y ∈ u, newLabel x = newLabel y ∧ newColor x ≠ newColor y := by
      rcases mem_insert.mp hu with rfl | hu
      · refine ⟨e, he, f, hf, ?_, ?_⟩
        · simp [newLabel, localMerge, hef]
        · simp only [newColor, hef, false_and, if_false, true_and]
          cases c e <;> cases c f <;> decide
      · obtain ⟨x, hx, y, hy, hxy, hcolor⟩ := done u hu
        refine ⟨x, hx, y, hy, by simp [newLabel, hxy], ?_⟩
        by_cases hflip : label y = label f ∧ c e = c f <;>
          simpa [newColor, hxy, hflip] using hcolor
    obtain ⟨c', hc'⟩ := ih (insert t D) newLabel newColor newSlack
      (fun u hu => size u (mem_insert_of_mem hu)) newDone
    refine ⟨c', fun u hu => hc' u ?_⟩
    simpa only [mem_union, mem_insert, or_left_comm, or_assoc, or_comm] using hu


theorem colorable_of_dense_core :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localSlack {E : Type} [DecidableEq E] (label : E → E) (U : Finset (Finset E)) : Prop :=
    ∀ S ⊆ U, S.Nonempty → S.card < (localSupport label S).card
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {A D : Finset (Finset E)} (a : E)
      (size : ∀ t ∈ A, t.card = 3) (hDA : D ⊆ A)
      (hD : (localSupport id D).card ≤ D.card)
      (largest : ∀ B ⊆ A, (localSupport id B).card ≤ B.card → B.card ≤ D.card)
      (colored : localColorable D),
    localColorable A := by
  intro localSupport localSlack localColorable A D
  intro a size hDA hD largest
  intro colored
  obtain ⟨c, hc⟩ := colored
  let label (x : E) := if x ∈ localSupport id D then a else x
  have fixes (x) (hx : x ∉ localSupport id D) : label x = x := by simp [label, hx]
  have hdone (t : Finset E) (ht : t ∈ D) :
      ∃ x ∈ t, ∃ y ∈ t, label x = label y ∧ c x ≠ c y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hc t ht
    have hin (z) (hz : z ∈ t) : z ∈ localSupport id D :=
      mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨z, hz, rfl⟩⟩
    exact ⟨x, hx, y, hy, by simp [label, hin x hx, hin y hy], hxy⟩
  have hslack : localSlack label (A \ D) := by
    intro S hS hne
    by_contra! hbound
    have hdisj : Disjoint D S := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hS hy)).2 hx
    have hsum : (D ∪ S).card = D.card + S.card := card_union_of_disjoint hdisj
    have hsub : D ∪ S ⊆ A := union_subset hDA (hS.trans sdiff_subset)
    have hpos := card_pos.mpr hne
    have hmap : localSupport id S \ localSupport id D ⊆ localSupport label S := by
      intro x hx
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
      obtain ⟨t, ht, hx⟩ := mem_biUnion.mp hin
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hx
      change y = x at hxy
      subst x
      exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨y, hy, fixes y hout⟩⟩
    have hunion := card_sdiff_add_card (localSupport id S) (localSupport id D)
    have hmap' := card_le_card hmap
    have hdense : (localSupport id (D ∪ S)).card ≤ (D ∪ S).card := by
      have heq : localSupport id (D ∪ S) = localSupport id D ∪ localSupport id S :=
        support_union id D S
      rw [heq, union_comm (localSupport id D), ← hunion, hsum]
      omega
    have hmax := largest (D ∪ S) hsub hdense
    omega
  obtain ⟨c', hc'⟩ := extend_coloring (A \ D) D label c hslack
    (fun t ht => size t (mem_sdiff.mp ht).1) hdone
  exact ⟨c', by simpa only [union_sdiff_of_subset hDA] using hc'⟩

theorem exists_minimal_dense_obstruction :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ (A : Finset (Finset E))
      (size : ∀ t ∈ A, t.card = 3) (uncolored : ¬ localColorable A),
    ∃ D ⊆ A, D.Nonempty ∧ ¬ localColorable D ∧ (localSupport id D).card ≤ D.card ∧
      ∀ B ⊂ D, localColorable B := by
  intro localSupport localColorable A size uncolored
  classical
  let bad := A.powerset.filter (fun B => ¬ localColorable B)
  have hA : A ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, uncolored⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image bad Finset.card ⟨A, hA⟩
  obtain ⟨hDA, hDun⟩ := mem_filter.mp hD
  have hDA := mem_powerset.mp hDA
  have hDne : D.Nonempty := by
    by_contra! emp
    exact hDun ⟨fun _ => false, by simp [emp]⟩
  have minimal (B : Finset (Finset E)) (hB : B ⊂ D) : localColorable B := by
    by_contra hc
    have hel : B ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (hB.subset.trans hDA), hc⟩
    exact ((card_lt_card hB).not_ge (hmin B hel))
  let dense := D.powerset.filter fun B => (localSupport id B).card ≤ B.card
  have hempty : ∅ ∈ dense := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset D), by simp [localSupport]⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image dense Finset.card ⟨∅, hempty⟩
  obtain ⟨hCD, hCdense⟩ := mem_filter.mp hC
  have hCD := mem_powerset.mp hCD
  have hEq : C = D := by
    by_contra hne
    have hproper : C ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hCD, hne⟩
    obtain ⟨t, ht⟩ := hDne
    have htcard := size t (hDA ht)
    obtain ⟨a, _⟩ := card_pos.mp (by omega : 0 < t.card)
    apply hDun
    exact colorable_of_dense_core a (fun t ht => size t (hDA ht)) hCD hCdense
      (fun B hBD hBd => hmax B (mem_filter.mpr ⟨mem_powerset.mpr hBD, hBd⟩))
      (minimal C hproper)
  exact ⟨D, hDA, hDne, hDun, hEq ▸ hCdense, minimal⟩

lemma member_support_id :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {D : Finset (Finset E)} {t : Finset E} (ht : t ∈ D),
    t ⊆ localSupport id D := by
  intro localSupport D t ht
  intro x hx
  exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨x, hx, rfl⟩⟩

theorem regular_of_dense_and_cap_three :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  ∀ {D : Finset (Finset E)}
      (size : ∀ t ∈ D, t.card = 3) (dense : (localSupport id D).card ≤ D.card)
      (cap : ∀ e, (D.filter fun t => e ∈ t).card ≤ 3),
    ∀ e ∈ localSupport id D, (D.filter fun t => e ∈ t).card = 3 := by
  intro localSupport D size dense cap
  let S := localSupport id D
  let deg (e : E) := (D.filter fun t => e ∈ t).card
  have hsum : (∑ e ∈ S, deg e) = 3 * D.card := by
    calc
      (∑ e ∈ S, deg e) = ∑ e ∈ S, ∑ t ∈ D, if e ∈ t then 1 else 0 := by
        apply sum_congr rfl
        intro e _
        exact (sum_boole (R := ℕ) (fun t => e ∈ t) D).symm
      _ = ∑ t ∈ D, ∑ e ∈ S, if e ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ D, 3 := by
        apply sum_congr rfl
        intro t ht
        rw [← card_eq_sum_ite (member_support_id ht), size t ht]
      _ = 3 * D.card := by simp [Nat.mul_comm]
  intro e he
  by_contra hne
  have hlt : deg e < 3 := lt_of_le_of_ne (cap e) hne
  have hstrict : (∑ e ∈ S, deg e) < ∑ _e ∈ S, 3 :=
    sum_lt_sum (fun x _ => cap x) ⟨e, he, hlt⟩
  have hc : (∑ _e ∈ S, 3) = 3 * S.card := by simp [Nat.mul_comm]
  rw [hsum, hc] at hstrict
  change S.card ≤ D.card at dense
  omega

end Erdos151Slack

end

/- CapThree -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Peeling


theorem colorable_of_cap_three :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localBlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ localSupport id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      localColorable D
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hblocking : localBlockingSetForTriangleFreeConfigurations (Sym2 (Fin n)))
      (cap : ∀ e, ((localTriangleEdges G).filter fun t => e ∈ t).card ≤ 3),
    localColorable (localTriangleEdges G) := by
  intro localTriangleEdges localSupport localColorable localBlockingSetForTriangleFreeConfigurations n
  intro G hG hblocking cap
  by_contra uncolored
  obtain ⟨D, hDG, hne, hno, hd, _⟩ := Erdos151Slack.exists_minimal_dense_obstruction
    (localTriangleEdges G) (fun _ ht => triangleEdges_card G ht) uncolored
  have htri {t : Finset (Sym2 (Fin n))} (ht : t ∈ D) := triangleEdges_card G (hDG ht)
  have hcap (e : Sym2 (Fin n)) : (D.filter fun t => e ∈ t).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ hDG)).trans (cap e)
  have hreg := Erdos151Slack.regular_of_dense_and_cap_three (fun _ h => htri h) hd hcap
  apply hno (hblocking D hne (fun _ ht => htri ht) hreg ?_ ?_)
  · intro x hx y hy hxy e heX heY f hfX hfY
    exact triangle_edges_linear (hDG hx) (hDG hy) hxy heX heY hfX hfY
  · intro x hx y hy z hz hxy _ _ e heX heY f hfX hfZ g hgY hgZ hef heg _
    exact triangle_edges_no_berge_three hG (hDG hx) (hDG hy) (hDG hz) hxy
      heX heY hfX hfZ hgY hgZ hef heg

end Erdos151Peeling

end

/- DegreeEightCore -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

variable {V : Type} [Fintype V]


theorem link_degree :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localCodegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
      (u : G.neighborSet v),
    (localLink G v).degree u = localCodegree G v u.val := by
  intro localLink localCodegree G _ v
  intro u
  change (localLink G v).degree u = (univ.filter fun z => G.Adj v z ∧ G.Adj u.val z).card
  rw [← (localLink G v).card_neighborFinset_eq_degree]
  symm
  apply card_bij (fun x hx => (⟨x, (mem_filter.mp hx).2.1⟩ : G.neighborSet v))
  · intro x hx
    exact ((localLink G v).mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.2
  · intro x _ y _ h
    exact congrArg Subtype.val h
  · intro x hx
    exact ⟨x.val, mem_filter.mpr ⟨mem_univ _,x.property,
      ((localLink G v).mem_neighborFinset _ _).mp hx⟩,Subtype.ext rfl⟩

omit [Fintype V] in
theorem link_triangle_free :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4) (v : V),
    (localLink G v).CliqueFree 3 := by
  intro localLink G hG v
  classical
  intro t ht
  let f : G.neighborSet v ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hc : G.IsNClique 3 (t.map f) := by
    refine ⟨?_, by simpa using ht.2⟩
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact ht.1 ha hb (fun e => hxy (congrArg f e))
  have h : ∀ a ∈ t.map f, G.Adj v a := by
    intro a ha
    obtain ⟨a,_,rfl⟩ := mem_map.mp ha
    exact a.property
  exact hG _ (hc.insert h)

end Erdos151DegreeEight

end

/- FullCoreSmall -/
section

open Finset SimpleGraph Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

end Erdos151Order64

end

/- DegreeSevenLinks -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

variable {V : Type} [Fintype V] (L : SimpleGraph V) [DecidableRel L.Adj]

private theorem extension_of_maxdeg_two (hdeg : ∀ v, L.degree v ≤ 2)
    (col : V → V → Bool) (hcol : ∀ a b, col a b = col b a) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = col x y ∧ d y = col x y) := by
  classical
  let E := {e : Sym2 V // e ∈ L.edgeFinset}
  let P (e : E) := e.val.toFinset
  have hp (e : E) : (P e).card = 2 := L.card_toFinset_mem_edgeFinset e
  have hall (S : Finset E) : S.card ≤ (S.biUnion P).card := by
    let T := S.biUnion P
    have colBound (x : V) : (S.filter (fun e => x ∈ P e)).card ≤ 2 := by
      have h : (S.filter (fun e => x ∈ P e)).card ≤ (L.incidenceFinset x).card := by
        apply card_le_card_of_injOn (fun e : E => e.val)
        · intro e he
          have hm : e ∈ S.filter (fun e => x ∈ P e) := he
          rw [L.incidenceFinset_eq_filter]
          exact mem_filter.mpr ⟨e.property,Sym2.mem_toFinset.mp (mem_filter.mp hm).2⟩
        · exact Subtype.val_injective.injOn
      rw [L.card_incidenceFinset_eq_degree] at h
      exact h.trans (hdeg x)
    have count : 2 * S.card = ∑ e ∈ S, ∑ x ∈ T, (if x ∈ P e then 1 else 0 : ℕ) := by
      calc
        _ = ∑ _ ∈ S, 2 := by simp [Nat.mul_comm]
        _ = _ := by
          apply sum_congr rfl
          intro e he
          rw [sum_boole]
          have eq : T.filter (fun x => x ∈ P e) = P e := by
            ext x
            exact ⟨fun h => (mem_filter.mp h).2, fun h =>
              mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,h⟩,h⟩⟩
          rw [eq,hp e]
          rfl
    rw [sum_comm] at count
    have h : 2 * S.card ≤ 2 * T.card := by
      calc
        _ = ∑ x ∈ T, (S.filter (fun e => x ∈ P e)).card := by
          simpa only [sum_boole,Nat.cast_id] using count
        _ ≤ ∑ _ ∈ T, 2 := sum_le_sum (fun x _ => colBound x)
        _ = _ := by simp [Nat.mul_comm]
    change S.card ≤ T.card
    omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hall
  let C : Sym2 V → Bool := Sym2.lift ⟨col,hcol⟩
  let d (x : V) : Bool := if h : ∃ e, f e = x then !(C (Classical.choose h).val) else false
  have assigned (e : E) : d (f e) = !(C e.val) := by
    have h : ∃ p, f p = f e := ⟨e,rfl⟩
    have he := hf (Classical.choose_spec h)
    simp only [d,dif_pos h,he]
  refine ⟨d, ?_⟩
  intro x y hxy bad
  let e : E := ⟨s(x,y),L.mem_edgeFinset.mpr hxy⟩
  have hm : f e = x ∨ f e = y := by
    simpa only [P,e,Sym2.toFinset_mk_eq,mem_insert,mem_singleton] using hmem e
  have he : C e.val = col x y := rfl
  have invalid (b : Bool) : (!b) ≠ b := by cases b <;> decide
  rcases hm with hx | hy
  · exact invalid _ ((assigned e).symm.trans ((congrArg d hx).trans (bad.1.trans he.symm)))
  · exact invalid _ ((assigned e).symm.trans ((congrArg d hy).trans (bad.2.trans he.symm)))

theorem extension_at_most_seven :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ (hV : Fintype.card V ≤ 7) (hL : L.CliqueFree 3)
      (col : V → V → Bool) (hcol : ∀ a b, col a b = col b a),
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = col x y ∧ d y = col x y) := by
  intro localNearBipartite hV hL col hcol
  classical
  by_cases hbig : ∃ v, 4 ≤ L.degree v
  · obtain ⟨v,hv⟩ := hbig
    have q : ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 2 := by
      rw [card_compl,card_insert_of_notMem (L.notMem_neighborFinset_self _),
        L.card_neighborFinset_eq_degree]
      omega
    exact extension_of_near (near_of_two_nonneighbors L hL v q) col hcol
  push Not at hbig
  by_cases h3 : ∃ v, L.degree v = 3
  · obtain ⟨v,hv⟩ := h3
    let A := L.neighborFinset v
    let B := (insert v A)ᶜ
    have bn : B.card ≤ 3 := by
      change ((insert v (L.neighborFinset v))ᶜ : Finset V).card ≤ 3
      rw [card_compl,card_insert_of_notMem (L.notMem_neighborFinset_self _),
        L.card_neighborFinset_eq_degree,hv]
      omega
    by_cases small : B.card ≤ 2
    · exact extension_of_near (near_of_two_nonneighbors L hL v small) col hcol
    have near : localNearBipartite L := by
      by_contra hbad
      have size : B.card = 3 := by omega
      obtain ⟨b,c,d,he,hbc,hcd,hbd⟩ := complement_path L hL hbad v size
      let P := A.filter (L.Adj c)
      have bP : b ∉ P := by
        intro h
        have hb : b ∈ B := by change B = _ at he; rw [he]; simp
        exact (mem_compl.mp hb) (mem_insert_of_mem (mem_filter.mp h).1)
      have dP : d ∉ P := by
        intro h
        have hd : d ∈ B := by change B = _ at he; rw [he]; simp
        exact (mem_compl.mp hd) (mem_insert_of_mem (mem_filter.mp h).1)
      have sub : insert b (insert d P) ⊆ L.neighborFinset c := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (L.mem_neighborFinset _ _).mpr hbc.symm
        rcases mem_insert.mp hx with rfl | hx
        · exact (L.mem_neighborFinset _ _).mpr hcd
        · exact (L.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hle := card_le_card sub
      rw [card_insert_of_notMem (by simp [hbd,bP]),card_insert_of_notMem dP,
        L.card_neighborFinset_eq_degree] at hle
      have hlt := hbig c
      have hp : P.card ≤ 1 := by omega
      exact hbad (near_of_small_path_center L hL v b c d he hbc hcd hp)
    exact extension_of_near near col hcol
  have h2 (v : V) : L.degree v ≤ 2 := by
    have h := hbig v
    have hn : L.degree v ≠ 3 := fun e => h3 ⟨v,e⟩
    omega
  exact extension_of_maxdeg_two L h2 col hcol


end Erdos151DegreeEight

end

/- MinimalCore -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151DegreeEight


theorem good_iff_triangleColors :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localGoodEdgeColor {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool) : Prop :=
    ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b : Bool, col s(x,y) = b → col s(x,z) = b → col s(y,z) ≠ b
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (col : Sym2 (Fin n) → Bool),
    localGoodEdgeColor G col ↔
    ∀ t ∈ localTriangleEdges G, ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f := by
  intro localTriangleEdges localGoodEdgeColor n G col
  classical
  constructor
  · intro h t ht
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := mem_triangleEdges_iff.mp ht
    by_cases same : col s(x,z) = col s(x,y)
    · exact ⟨s(y,z),by simp,s(x,y),by simp,h x y z hxy hxz hyz _ rfl same⟩
    · exact ⟨s(x,z),by simp,s(x,y),by simp,same⟩
  · intro h x y z hxy hxz hyz b e1 e2 e3
    let t : Finset (Sym2 (Fin n)) := {s(x,y),s(x,z),s(y,z)}
    have ht : t ∈ localTriangleEdges G :=
      mem_filter.mpr ⟨mem_univ _,x,y,z,hxy,hxz,hyz,rfl⟩
    have eq {p : Sym2 (Fin n)} (hp : p ∈ t) : col p = b := by
      simp only [t,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    obtain ⟨a,ha,b',hb',hne⟩ := h t ht
    exact hne ((eq ha).trans (eq hb').symm)

theorem unc_color_minimal :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (h : ¬ localColorable (localTriangleEdges G)),
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧ ¬ localColorable (localTriangleEdges C) ∧
      ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D) := by
  intro localTriangleEdges localColorable n G h
  classical
  let Q := univ.filter (fun C : SimpleGraph (Fin n) => C ≤ G ∧ ¬ localColorable (localTriangleEdges C))
  have hg : G ∈ Q := mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image Q (fun C => C.edgeFinset.card) ⟨G,hg⟩
  obtain ⟨hCG,hCno⟩ := (mem_filter.mp hC).2
  refine ⟨C,hCG,hCno,fun D hDC => ?_⟩
  by_contra hn
  have hdQ : D ∈ Q := mem_filter.mpr ⟨mem_univ _,hDC.le.trans hCG,hn⟩
  exact (card_lt_card (SimpleGraph.edgeFinset_strict_mono hDC)).not_ge (hmin D hdQ)

theorem extend_at_center :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
      (h : localColorable (localTriangleEdges (G.deleteIncidenceSet v)))
      (hext : ∀ col : G.neighborSet v → G.neighborSet v → Bool, (∀ x y, col x y = col y x) →
        ∃ d : G.neighborSet v → Bool, ∀ x y, (localLink G v).Adj x y →
          ¬ (d x = col x y ∧ d y = col x y)),
    localColorable (localTriangleEdges G) := by
  intro localTriangleEdges localColorable localLink n G
  intro v h hext
  classical
  obtain ⟨col,hcol⟩ := h
  have hg := (good_iff_triangleColors _ _).mpr hcol
  let linkCol (x y : G.neighborSet v) := col s(x.val,y.val)
  obtain ⟨d,hd⟩ := hext linkCol (fun x y => congrArg col (Sym2.eq_swap (a := x.val) (b := y.val)))
  let spoke (a : Fin n) := if h : G.Adj v a then d ⟨a,h⟩ else false
  let pair (x y : Fin n) :=
    if x = v then spoke y else if y = v then spoke x else col s(x,y)
  have pairSym (x y : Fin n) : pair x y = pair y x := by
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [pair,hx,hy]
    · simp [pair,hx,hy]
    · simp [pair,hx,hy]
    · simp [pair,hx,hy,Sym2.eq_swap]
  let next : Sym2 (Fin n) → Bool := Sym2.lift ⟨pair,pairSym⟩
  have center {x y : Fin n} (hx : G.Adj v x) (hy : G.Adj v y) (hxy : G.Adj x y)
      (b : Bool) (h1 : next s(v,x) = b) (h2 : next s(v,y) = b) (h3 : next s(x,y) = b) :
      False := by
    let X : G.neighborSet v := ⟨x,hx⟩
    let Y : G.neighborSet v := ⟨y,hy⟩
    change pair v x = b at h1
    change pair v y = b at h2
    change pair x y = b at h3
    have h₁ : d X = b := by simpa [pair,spoke,hx,X] using h1
    have h₂ : d Y = b := by simpa [pair,spoke,hy,Y] using h2
    have h₃ : linkCol X Y = b := by simpa [pair,hx.ne.symm,hy.ne.symm,linkCol,X,Y] using h3
    exact hd X Y hxy ⟨h₁.trans h₃.symm,h₂.trans h₃.symm⟩
  refine ⟨next, (good_iff_triangleColors _ _).mp ?_⟩
  intro x y z hxy hxz hyz b e1 e2 e3
  by_cases hx : x = v
  · subst x
    exact center hxy hxz hyz b e1 e2 e3
  by_cases hy : y = v
  · subst y
    rw [Sym2.eq_swap (a := x) (b := v)] at e1
    exact center hxy.symm hyz hxz b e1 e3 e2
  by_cases hz : z = v
  · subst z
    rw [Sym2.eq_swap (a := x) (b := v)] at e2
    rw [Sym2.eq_swap (a := y) (b := v)] at e3
    exact center hxz.symm hyz.symm hxy b e2 e3 e1
  apply hg x y z (deleteIncidenceSet_adj.mpr ⟨hxy,hx,hy⟩)
    (deleteIncidenceSet_adj.mpr ⟨hxz,hx,hz⟩) (deleteIncidenceSet_adj.mpr ⟨hyz,hy,hz⟩) b
  · change pair x y = b at e1
    simpa [pair,hx,hy] using e1
  · change pair x z = b at e2
    simpa [pair,hx,hz] using e2
  · change pair y z = b at e3
    simpa [pair,hy,hz] using e3

theorem critical_link_conditions :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (hC4 : C.CliqueFree 4) (hbad : ¬ localColorable (localTriangleEdges C))
      (hdel : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (v : Fin n) (hv : 0 < C.degree v),
    8 ≤ C.degree v ∧ ¬ localNearBipartite (localLink C v) := by
  intro localNearBipartite localTriangleEdges localColorable localLink n
  intro C hC4 hbad hdel v
  intro hv
  classical
  have smaller : C.deleteIncidenceSet v < C := by
    apply lt_of_le_of_ne (fun _ _ h => (deleteIncidenceSet_adj.mp h).1)
    intro eq
    obtain ⟨u,hu⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    have hs : (C.deleteIncidenceSet v).Adj v u := by rwa [eq]
    exact (deleteIncidenceSet_adj.mp hs).2.1 rfl
  have cannot : ¬ (∀ col : C.neighborSet v → C.neighborSet v → Bool,
        (∀ x y, col x y = col y x) → ∃ d : C.neighborSet v → Bool,
          ∀ x y, (localLink C v).Adj x y → ¬ (d x = col x y ∧ d y = col x y)) :=
    fun h => hbad (extend_at_center v (hdel _ smaller) h)
  constructor
  · by_contra! h
    have hV : Fintype.card (C.neighborSet v) ≤ 7 := by
      rw [C.card_neighborSet_eq_degree]
      omega
    exact cannot (extension_at_most_seven _ hV (link_triangle_free hC4 v))
  · exact fun h => cannot (extension_of_near h)


private theorem triangleEdges_le_count :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj],
    (localTriangleEdges G).card ≤ (G.cliqueFinset 3).card := by
  intro localTriangleEdges n G _
  classical
  let f (t : Finset (Fin n)) := t.sym2.filter (fun e => ¬e.IsDiag)
  refine (card_le_card (t := (G.cliqueFinset 3).image f) ?_).trans card_image_le
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := mem_triangleEdges_iff.mp ht
  refine mem_image.mpr ⟨{a,b,c},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩),?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [f,mem_filter,mk_mem_sym2_iff,mem_insert,mem_singleton,Sym2.eq_iff,Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hn rfl).elim | tauto
    · intro h
      rcases h with (⟨hx,hy⟩ | ⟨hx,hy⟩) | (⟨hx,hy⟩ | ⟨hx,hy⟩) | (⟨hx,hy⟩ | ⟨hx,hy⟩)
      all_goals subst x; subst y
      all_goals first | exact ⟨by tauto,hab.ne⟩ | exact ⟨by tauto,hab.ne.symm⟩ |
        exact ⟨by tauto,hac.ne⟩ | exact ⟨by tauto,hac.ne.symm⟩ |
        exact ⟨by tauto,hbc.ne⟩ | exact ⟨by tauto,hbc.ne.symm⟩

private theorem no_private_edge :
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {E : Type} [DecidableEq E] {D : Finset (Finset E)}
      (size : ∀ t ∈ D, t.card = 3) (bad : ¬ localColorable D)
      (minimal : ∀ B ⊂ D, localColorable B)
      {e : E} (he : e ∈ localSupport id D),
    2 ≤ (D.filter (fun t => e ∈ t)).card := by
  intro localSupport localColorable E _ D
  intro size bad minimal e he
  classical
  by_contra! h
  obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
  have het' : e ∈ t := by simpa using het
  have tf : t ∈ D.filter (fun t => e ∈ t) := mem_filter.mpr ⟨ht,het'⟩
  have small : (D.filter (fun t => e ∈ t)).card ≤ 1 := by omega
  have only (u : Finset E) (hu : u ∈ D) (heu : e ∈ u) : u = t :=
    card_le_one.mp small u (mem_filter.mpr ⟨hu,heu⟩) t tf
  have ss : D.erase t ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨erase_subset _ _, ?_⟩
    intro q
    exact (notMem_erase t D) (q.symm ▸ ht)
  obtain ⟨c,hc⟩ := minimal _ ss
  have hnon : (t.erase e).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem het',size t ht]
    decide
  obtain ⟨f,hf⟩ := hnon
  let C (x : E) := if x = e then !(c f) else c x
  apply bad
  refine ⟨C,fun u hu => ?_⟩
  by_cases eq : u = t
  · subst u
    exact ⟨e,het',f,mem_of_mem_erase hf,by
      simp [C,ne_of_mem_erase hf]⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hc _ (mem_erase.mpr ⟨eq,hu⟩)
  have hx' : x ≠ e := fun h => eq (only _ hu (h ▸ hx))
  have hy' : y ≠ e := fun h => eq (only _ hu (h ▸ hy))
  exact ⟨x,hx,y,hy,by simpa [C,hx',hy'] using hxy⟩

theorem dense_of_minimal :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) [DecidableRel C.Adj]
      (hbad : ¬ localColorable (localTriangleEdges C))
      (hdel : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D)),
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card ∧ ∀ a b, C.Adj a b →
      2 ≤ ((localTriangleEdges C).filter (fun t => s(a,b) ∈ t)).card := by
  intro localTriangleEdges localSupport localColorable n C
  intro _ hbad hdel
  classical
  obtain ⟨D,hDC,_,hDno,hdens,hminimal⟩ := exists_minimal_dense_obstruction (localTriangleEdges C)
    (fun _ ht => triangleEdges_card C ht) hbad
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => C.Adj a b ∧ s(a,b) ∈ localSupport id D
    symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
    loopless := ⟨fun _ h => C.irrefl h.1⟩ }
  have mono : F ≤ C := fun _ _ h => h.1
  have hDF : D ⊆ localTriangleEdges F := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := mem_triangleEdges_iff.mp (hDC ht)
    have m {e : Sym2 (Fin n)} (h : e ∈ t) : e ∈ localSupport id D := member_support_id ht h
    exact mem_triangleEdges_iff.mpr ⟨a,b,c,
      ⟨hab,m (by rw [eq]; simp)⟩, ⟨hac,m (by rw [eq]; simp)⟩,
      ⟨hbc,m (by rw [eq]; simp)⟩,eq⟩
  have heq : F = C := by
    by_contra! hn
    obtain ⟨c,hc⟩ := hdel F (lt_of_le_of_ne mono hn)
    exact hDno ⟨c,fun t ht => hc _ (hDF ht)⟩
  have edge_subset : C.edgeFinset ⊆ localSupport id D := by
    intro e he
    have he' := C.mem_edgeFinset.mp he
    rw [← heq] at he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h : F.Adj a b := he'
      exact h.2
  refine ⟨(card_le_card edge_subset).trans (hdens.trans
    ((card_le_card hDC).trans (triangleEdges_le_count C))), ?_⟩
  intro a b hab
  have he : s(a,b) ∈ localSupport id D := edge_subset (C.mem_edgeFinset.mpr hab)
  have lower := no_private_edge (fun t ht => triangleEdges_card C (hDC ht)) hDno hminimal he
  exact lower.trans (card_le_card (filter_subset_filter _ hDC))

theorem trianglePages_le_codegree :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localCodegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (a b : Fin n),
    (((localTriangleEdges G).filter (fun t => s(a,b) ∈ t)).card) ≤ localCodegree G a b := by
  intro localTriangleEdges localCodegree n G _
  intro a b
  classical
  let S := univ.filter (fun x => G.Adj a x ∧ G.Adj b x)
  let f (x : Fin n) : Finset (Sym2 (Fin n)) := {s(a,b),s(a,x),s(b,x)}
  have hsub : (localTriangleEdges G).filter (fun t => s(a,b) ∈ t) ⊆ S.image f := by
    intro t ht
    obtain ⟨htG,hab⟩ := mem_filter.mp ht
    obtain ⟨x,_,hax,hbx,eq⟩ := reindex_at_edge htG hab
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hax,hbx⟩,eq.symm⟩
  exact (card_le_card hsub).trans card_image_le

end Erdos151DegreeEight

end

/- FreeSets -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151FreeSets

variable {V : Type} [DecidableEq V]


omit [DecidableEq V] in
theorem free_mono :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {G : SimpleGraph V} {S T : Finset V}
      (h : localFree G T) (hST : S ⊆ T),
    localFree G S := by
  intro localFree G S T h
  intro hST
  exact 
    fun K hK hKS => h K hK (hKS.trans hST)

private theorem clique_three_of_adj {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsNClique 3 ({a, b, c} : Finset V) :=
  is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩

private theorem triangle_maximal {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {T : Finset V} (hT : G.IsNClique 3 T) : G.IsBigMaximalClique T := by
  refine ⟨⟨hT.1, ?_⟩, by rw [hT.card_eq]; decide⟩
  intro U hU hTU
  by_contra! h
  have hlt : T.card < U.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTU, by
    intro hEq
    subst U
    exact h (fun _ hx => hx)⟩)
  obtain ⟨W, hWU, hW⟩ := exists_subset_card_eq (show 4 ≤ U.card by rw [hT.card_eq] at hlt; omega)
  exact hG W ⟨hU.subset (by exact_mod_cast hWU), hW⟩

private theorem lone_edge_maximal :
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  ∀ {G : SimpleGraph V} {a b : V} (h : localLone G a b),
    G.IsBigMaximalClique ({a,b} : Finset V) := by
  intro localLone G a b h
  obtain ⟨hadj, hn⟩ := h
  have hpair : G.IsNClique 2 ({a,b} : Finset V) := by
    exact ⟨by simpa using (isClique_pair.mpr (fun _ => hadj)), by simp [hadj.ne]⟩
  refine ⟨⟨hpair.1, ?_⟩, hpair.2.ge⟩
  intro U hU hsub c hc
  by_contra! hnot
  have ca : c ≠ a := fun e => hnot (by simp [e])
  have cb : c ≠ b := fun e => hnot (by simp [e])
  exact hn c ⟨hU (hsub (by simp)) hc ca.symm, hU (hsub (by simp)) hc cb.symm⟩


theorem free_iff_pattern :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4) (S : Finset V),
    localFree G S ↔
      (∀ a ∈ S, ∀ b ∈ S, ¬ localLone G a b) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False) := by
  intro localFree localLone G hG S
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro a ha b hb hl
      exact hf _ (lone_edge_maximal hl) (by simp [insert_subset_iff, singleton_subset_iff, ha, hb])
    · intro a ha b hb c hc hab hac hbc
      exact hf _ (triangle_maximal hG (clique_three_of_adj hab hac hbc))
        (by simp [insert_subset_iff, singleton_subset_iff, ha, hb, hc])
  · intro ⟨pairs, triples⟩ t ht hsub
    have small : t.card ≤ 3 := by
      by_contra! hlarge
      obtain ⟨w, hw, hc⟩ := exists_subset_card_eq hlarge
      exact hG w ⟨ht.1.1.subset (by exact_mod_cast hw), hc⟩
    rcases (show t.card = 2 ∨ t.card = 3 by have := ht.2; omega) with he | he
    · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
      have hadj : G.Adj a b := ht.1.1 (by simp) (by simp) hab
      apply pairs a (hsub (by simp)) b (hsub (by simp))
      refine ⟨hadj, ?_⟩
      intro c hc
      have hc' : G.IsNClique 3 ({a,b,c} : Finset V) := clique_three_of_adj hadj hc.1 hc.2
      have incl : ({a,b} : Finset V) ⊆ {a,b,c} := by simp
      have contained := ht.1.2 hc'.1 incl
      have size := card_le_card contained
      rw [hc'.card_eq, he] at size
      omega
    · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp ⟨ht.1.1, he⟩
      exact triples a (hsub (by simp)) b (hsub (by simp)) c (hsub (by simp)) hab hac hbc


theorem free_insert_iff :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4)
      (v : V) (U : Finset V),
    localFree G (insert v U) ↔ localFree G U ∧ (∀ x ∈ U, ¬ localLone G v x) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → ¬ G.Adj x y) := by
  intro localFree localLone G hG v
  intro U
  constructor
  · intro h
    have p := (free_iff_pattern hG _).mp h
    refine ⟨free_mono h (subset_insert _ _), ?_, ?_⟩
    · exact fun x hx => p.1 v (mem_insert_self _ _) x (mem_insert_of_mem hx)
    · exact fun x hx y hy => p.2 v (mem_insert_self _ _) x (mem_insert_of_mem hx)
        y (mem_insert_of_mem hy)
  · intro ⟨outside, lone, closed⟩
    have p := (free_iff_pattern hG _).mp outside
    refine (free_iff_pattern hG _).mpr ⟨?_, ?_⟩
    · intro a ha b hb h
      rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
      all_goals
        try subst a
        try subst b
      · exact G.irrefl h.1
      · exact lone b hb h
      · exact lone a ha ⟨h.1.symm, fun z hz => h.2 z ⟨hz.2, hz.1⟩⟩
      · exact p.1 a ha b hb h
    · intro a ha b hb c hc hab hac hbc
      rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb <;>
        rcases mem_insert.mp hc with ec | hc
      all_goals
        try subst a
        try subst b
        try subst c
      all_goals first
        | exact G.irrefl hab
        | exact G.irrefl hac
        | exact G.irrefl hbc
        | exact closed b hb c hc hab hac hbc
        | exact closed a ha c hc hab.symm hbc hac
        | exact closed a ha b hb hac.symm hbc.symm hab
        | exact p.2 a ha b hb c hc hab hac hbc


end Erdos151FreeSets

end

/- R3FullBudgets -/
section

open Finset SimpleGraph
open scoped Classical


set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_cost_upper_loss13 :
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12),
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  (∑ x ∈ X, ((S.filter (G.Adj x)).card +
    (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 := by
  have helper {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12) :
      let S := G.neighborFinset v
      let X := (insert v S)ᶜ
      (∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
        (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 := by
    classical
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    let T := C.neighborFinset v
    let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
    change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264
    have hbcomm (a b : Fin n) : B a b ↔ B b a := by
      constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
    have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
        (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
    rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
    let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
    change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264
    have hs : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
    have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
    have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
    have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
    have hmax (u : Fin n) (hu : u ∈ S) :
        (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
      let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
      have hsub : insert v U ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
        · rcases mem_union.mp hx with hx | hx <;>
            exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hvS : v ∉ S := by simp [S]
      have hvU : v ∉ U := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hvX (mem_filter.mp h).1
        · exact hvS (mem_filter.mp h).1
      have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
      have h := card_le_card hsub
      rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
          G.card_neighborFinset_eq_degree] at h
      have := hdeg u
      omega
    have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 22 := by
      have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
        fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      have := card_le_card hsub
      have := hmax u hu
      have := hdeg u
      dsimp [f]
      omega
    have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 12 then 2 else 0) ≤ 15 := by
      have hvu := (C.mem_neighborFinset _ _).mp hu
      have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
        apply Finset.disjoint_left.mpr
        intro x hxu hx
        obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
        exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
      have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
        · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
      have hcount' := card_le_card hsub'
      rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
      have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
      have := hcore u hpos
      have := hdeg u
      have := hmax u (hTS hu)
      dsimp [f]
      split_ifs <;> omega
    rw [←sum_sdiff hTS]
    have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
    have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
    have twocount : (∑ u ∈ T, if G.degree u < 12 then 2 else 0) =
        2 * (T.filter fun u => G.degree u < 12).card := by
      rw [←Finset.sum_filter]
      simp [Nat.mul_comm]
    rw [sum_add_distrib,twocount] at h1
    have htc := card_le_card hTS
    simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
    change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 12).card ≤ 264
    omega

  exact @helper

end

/- AllFull63 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151Order64

theorem link_sum_eq :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localCodegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n),
    2 * (localLink C v).edgeFinset.card =
      ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
  intro localLink localCodegree n C v
  classical
  rw [← (localLink C v).sum_degrees_eq_twice_card_edges]
  apply sum_bij (fun u _ => u.val)
  · intro u _
    exact (C.mem_neighborFinset _ _).mpr u.property
  · intro x _ y _ h
    exact Subtype.ext h
  · intro u hu
    exact ⟨⟨u,(C.mem_neighborFinset _ _).mp hu⟩, mem_univ _,rfl⟩
  · intro u _
    rw [link_degree]
    simp only [localCodegree]
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]

end Erdos151Order64

end

/- RamseySparse -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

end Erdos151Sparse

end

/- SparseW -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151Sparse

theorem neighborhood_free :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}
      (hG : G.CliqueFree 4) (v : Fin n),
    localFree G (G.neighborFinset v) := by
  intro localFree n G hG v
  classical
  apply (free_iff_pattern hG _).mpr
  refine ⟨?_,?_⟩
  · intro x hx y hy h
    exact h.2 v ⟨((G.mem_neighborFinset _ _).mp hx).symm,
      ((G.mem_neighborFinset _ _).mp hy).symm⟩
  · intro x hx y hy z hz hxy hxz hyz
    have h3 : G.IsNClique 3 ({x,y,z} : Finset (Fin n)) :=
      is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩
    have ext : ∀ a ∈ ({x,y,z} : Finset (Fin n)), G.Adj v a := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mp hx
      · exact (G.mem_neighborFinset _ _).mp hy
      · exact (G.mem_neighborFinset _ _).mp hz
    exact hG _ (h3.insert ext)

end Erdos151Sparse

end

/- Order64Count -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open scoped Classical

namespace Erdos151Order64


end Erdos151Order64

end

/- CoreSlack -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open scoped Classical

namespace Erdos151Order64

end Erdos151Order64

end

/- R3CompatibleBudgets -/
section

open Finset SimpleGraph
open scoped Classical


set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)),
  ∀ v : Fin n,
       (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
         2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
        (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
          2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
      classical
      intro v
      let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
      have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.card_filter]
      rw [← hP]
      let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
      have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
        intro ⟨a, b⟩ hp
        simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
        refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
        exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
      have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
          (P.filter (fun p => f p = t)).card = 2 := by
        intro t ht
        obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
        have hcl := C.mem_cliqueFinset_iff.mp ht3
        have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
        obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
        have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
        have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
          intro h; have : a ∈ t.erase v := by rw [heq]; simp
          exact (mem_erase.mp this).1 h.symm)
        have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
          intro h; have : b ∈ t.erase v := by rw [heq]; simp
          exact (mem_erase.mp this).1 h.symm)
        have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
        have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
            have hx : x ∈ ({a, b} : Finset (Fin n)) := by
              have hx1 : x ∈ t := by rw [← hfeq]; simp
              have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
              rwa [heq] at hx2
            have hy : y ∈ ({a, b} : Finset (Fin n)) := by
              have hy1 : y ∈ t := by rw [← hfeq]; simp
              have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
              rwa [heq] at hy2
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (C.irrefl hxy).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (C.irrefl hxy).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
            · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
              rw [ht_eq]; ext z; simp [or_comm]
        rw [hset, card_pair]
        intro h
        exact hab (Prod.mk.inj h).1
      have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
      rw [hcnt, Finset.sum_congr rfl hfib]
      simp [mul_comm]

  exact @helper

end

/- CompatibleSlack64 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open Erdos151Peeling Erdos151Slack Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

theorem lone_equiv :
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n),
    localLone G a b ↔ G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b := by
  intro localLone n G a b
  constructor
  · intro h
    exact ⟨h.1,fun ⟨z,hza,hzb⟩ => h.2 z ⟨hza.symm,hzb.symm⟩⟩
  · intro h
    exact ⟨h.1,fun z ⟨haz,hbz⟩ => h.2 ⟨z,haz.symm,hbz.symm⟩⟩

end Erdos151Order64

end

/- ExchangeFibers -/
section

open Finset SimpleGraph Erdos151FreeSets
open scoped Classical

namespace Erdos151ExchangeFibers

variable {V : Type} [DecidableEq V]


private theorem free_insert_union :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {G : SimpleGraph V} {T : Finset V} {x y : V}
      (hx : localFree G (insert x T)) (hy : localFree G (insert y T))
      (hpair : ∀ K, G.IsBigMaximalClique K → x ∈ K → y ∈ K → ¬ K ⊆ insert x (insert y T)),
    localFree G (insert x (insert y T)) := by
  intro localFree G T x y
  intro hx hy hpair
  intro K hK hKS
  by_cases hxm : x ∈ K
  · by_cases hym : y ∈ K
    · exact hpair K hK hxm hym hKS
    · apply hx K hK
      intro z hz
      rcases mem_insert.mp (hKS hz) with he | hz'
      · exact mem_insert.mpr (Or.inl he)
      · rcases mem_insert.mp hz' with he | hzT
        · exact (hym (he ▸ hz)).elim
        · exact mem_insert_of_mem hzT
  · apply hy K hK
    intro z hz
    exact (mem_insert.mp (hKS hz)).resolve_left (fun he => hxm (he ▸ hz))

private theorem free_join_nonadj :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {G : SimpleGraph V} {T : Finset V} {x y : V}
      (hx : localFree G (insert x T)) (hy : localFree G (insert y T)) (hne : x ≠ y)
      (hno : ¬ G.Adj x y),
    localFree G (insert x (insert y T)) := by
  intro localFree G T x y
  intro hx hy hne hno
  exact 
    free_insert_union hx hy (fun _K hK hxK hyK _ => hno (hK.1.1 hxK hyK hne))


theorem exchange_neighbor :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  ∀ {G : SimpleGraph V} {S : Finset V} {a x : V}
      (hS : localFree G S) (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card)
      (ha : a ∈ S) (hx : localCanExchange G S a x),
    G.Adj a x := by
  intro localFree localCanExchange G S a
  intro x hS hmax ha hx
  by_contra hno
  have he : insert a (S.erase a) = S := insert_erase ha
  have fa : localFree G (insert a (S.erase a)) := by simpa [he] using hS
  have f := free_join_nonadj hx.2 fa (fun e => hx.1 (e.symm ▸ ha)) (fun h => hno h.symm)
  rw [he] at f
  have h := hmax _ f
  rw [card_insert_of_notMem hx.1] at h
  omega


theorem exchange_pair :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  ∀ {G : SimpleGraph V} {S : Finset V} {a x y : V}
      (hS : localFree G S) (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card)
      (ha : a ∈ S) (hx : localCanExchange G S a x) (hy : localCanExchange G S a y)
      (hne : x ≠ y),
    G.Adj x y ∧ ∃ z ∈ S.erase a, G.Adj x z ∧ G.Adj y z := by
  intro localFree localCanExchange G S a
  intro x y hS hmax ha
  intro hx hy hne
  have card_larger : S.card < (insert x (insert y (S.erase a))).card := by
    have hnx : x ∉ insert y (S.erase a) := by
      intro h
      exact (mem_insert.mp h).elim hne (fun hw => hx.1 (mem_of_mem_erase hw))
    have hny : y ∉ S.erase a := fun h => hy.1 (mem_of_mem_erase h)
    rw [card_insert_of_notMem hnx, card_insert_of_notMem hny]
    have h := card_erase_add_one ha
    omega
  have notFree : ¬ localFree G (insert x (insert y (S.erase a))) :=
    fun h => (not_le_of_gt card_larger) (hmax _ h)
  have adj : G.Adj x y := Classical.byContradiction (fun h =>
    notFree (free_join_nonadj hx.2 hy.2 hne h))
  refine ⟨adj, ?_⟩
  by_contra! no
  apply notFree
  apply free_insert_union hx.2 hy.2
  intro t ht hxt hyt hsub
  have hsmall : t ⊆ {x,y} := by
    intro z hz
    rcases mem_insert.mp (hsub hz) with rfl | h
    · simp
    rcases mem_insert.mp h with rfl | h
    · simp
    have hzx : z ≠ x := fun eq => hx.1 (eq ▸ mem_of_mem_erase h)
    have hzy : z ≠ y := fun eq => hy.1 (eq ▸ mem_of_mem_erase h)
    exact (no z h (ht.1.1 hxt hz hzx.symm) (ht.1.1 hyt hz hzy.symm)).elim
  have hxa := exchange_neighbor hS hmax ha hx
  have hya := exchange_neighbor hS hmax ha hy
  have triangle : G.IsNClique 3 ({x,y,a} : Finset V) :=
    is3Clique_triple_iff.mpr ⟨adj,hxa.symm,hya.symm⟩
  have hext : t ⊆ ({x,y,a} : Finset V) := hsmall.trans (by simp)
  have sub := ht.1.2 triangle.1 hext
  have key : a ∈ ({x,y} : Finset V) := hsmall (sub (by simp))
  rcases mem_insert.mp key with e | e
  · exact hx.1 (e ▸ ha)
  · exact hy.1 ((mem_singleton.mp e) ▸ ha)


theorem exchange_fiber_card :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  ∀ {G : SimpleGraph V} {S : Finset V} {a : V}
      (hG : G.CliqueFree 4) (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (ha : a ∈ S)
      (B : Finset V) (hB : ∀ x ∈ B, localCanExchange G S a x),
    B.card ≤ 2 := by
  intro localFree localCanExchange G S a
  intro hG hS hmax ha B
  intro hB
  by_contra! h
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
  have hcl : G.IsClique (T : Set V) := by
    intro x hx y hy hne
    exact (exchange_pair hS hmax ha (hB x (hT hx)) (hB y (hT hy)) hne).1
  have hn : ∀ x ∈ T, G.Adj a x := fun x hx => exchange_neighbor hS hmax ha (hB x (hT hx))
  have K : G.IsNClique 3 T := ⟨hcl,hc⟩
  exact hG _ (K.insert hn)

end Erdos151ExchangeFibers

end

/- PivotCharges -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151ExchangeFibers
open scoped Classical

namespace Erdos151PivotCharges

variable {V : Type} [DecidableEq V]

theorem sharpened_pivot_count (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (loneOnly : V → Prop) [DecidablePred loneOnly]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → (S.filter (can x)).Nonempty)
    (capacity : ∀ a ∈ S, (X.filter (fun x => can x a)).card ≤ 2)
    (twice : ∀ a ∈ S, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → can x a → can y a →
      cost x ≤ 3 → cost x = 3 ∧ 2 ≤ (S.filter (can x)).card)
    (low_pair : ∀ x ∈ X, cost x = 2 → ¬ loneOnly x → 2 ≤ (S.filter (can x)).card)
    (one_pivot : ∀ x ∈ X, loneOnly x → (S.filter (can x)).card = 1) :
    4 * X.card ≤ S.card + (X.filter loneOnly).card + ∑ x ∈ X, cost x := by
  classical
  let pivots (x : V) := (S.filter (can x)).card
  let w (x : V) : ℕ :=
    if cost x = 2 then (if loneOnly x then 4 else 2)
    else if cost x = 3 then (if 2 ≤ pivots x then 1 else 2)
    else 0
  have row (x : V) (hx : x ∈ X) :
      2 * (4 - cost x) ≤ ∑ a ∈ S, (if can x a then w x else 0) := by
    rw [← sum_filter]
    change _ ≤ ∑ _ ∈ S.filter (can x), w x
    rw [sum_const, nsmul_eq_mul]
    change 2 * (4 - cost x) ≤ pivots x * w x
    have hl := low x hx
    by_cases ht : cost x ≤ 3
    · have hp : 1 ≤ pivots x := card_pos.mpr (cover x hx ht)
      by_cases e : cost x = 2
      · by_cases lonely : loneOnly x
        · simp [w, e, lonely, show pivots x = 1 from one_pivot x hx lonely]
        · have pp : 2 ≤ pivots x := low_pair x hx e lonely
          simp [w, e, lonely]
          omega
      · have e' : cost x = 3 := by omega
        by_cases two : 2 ≤ pivots x
        · simp [w, e', two]
        · simp [w, e', two]
          omega
    · have hp : 4 - cost x = 0 := by omega
      simp [hp]
  have col (a : V) (ha : a ∈ S) :
      (∑ x ∈ X, (if can x a then w x else 0)) ≤
        2 + 2 * (X.filter (fun x => loneOnly x ∧ can x a)).card := by
    let F := X.filter (fun x => can x a ∧ cost x ≤ 3)
    have hsub : F ⊆ X.filter (fun x => can x a) := by
      intro x hx
      have h := mem_filter.mp hx
      exact mem_filter.mpr ⟨h.1,h.2.1⟩
    rw [← sum_filter, ← sum_subset hsub]
    · by_cases one : F.card ≤ 1
      · calc
          _ ≤ ∑ x ∈ F, (2 + (if loneOnly x then 2 else 0)) := by
            apply sum_le_sum
            intro x _
            dsimp [w]
            split_ifs <;> omega
          _ ≤ _ := by
            rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have cap : (F.filter loneOnly).card ≤ (X.filter (fun x => loneOnly x ∧ can x a)).card := by
              apply card_le_card
              intro x hx
              have h := mem_filter.mp hx
              have hh := mem_filter.mp h.1
              exact mem_filter.mpr ⟨hh.1,h.2,hh.2.1⟩
            change F.card * 2 + (F.filter loneOnly).card * 2 ≤
              2 + 2 * (X.filter (fun x => loneOnly x ∧ can x a)).card
            omega
      · have count := (card_le_card hsub).trans (capacity a ha)
        have wt (x : V) (hx : x ∈ F) : w x = 1 := by
          have other : (F.erase x).Nonempty := card_pos.mp (by
            have h := card_erase_add_one hx
            omega)
          obtain ⟨y, hy⟩ := other
          have hy' := mem_of_mem_erase hy
          have hx' := mem_filter.mp hx
          have hy'' := mem_filter.mp hy'
          obtain ⟨e, p⟩ := twice a ha x hx'.1 y hy''.1 (ne_of_mem_erase hy).symm
            hx'.2.1 hy''.2.1 hx'.2.2
          have p' : 2 ≤ pivots x := p
          simp [w, e, p']
        calc
          _ = ∑ _ ∈ F, 1 := sum_congr rfl wt
          _ ≤ _ := by simp; omega
    · intro x hx hnx
      have h := mem_filter.mp hx
      have hco : ¬ cost x ≤ 3 := fun hc => hnx (mem_filter.mpr ⟨h.1,h.2,hc⟩)
      have h2 : cost x ≠ 2 := by omega
      have h3 : cost x ≠ 3 := by omega
      simp [w,h2,h3]
  have reverse :
      (∑ a ∈ S, (X.filter (fun x => loneOnly x ∧ can x a)).card) = (X.filter loneOnly).card := by
    calc
      _ = ∑ a ∈ S, ∑ x ∈ X, (if loneOnly x ∧ can x a then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro a _
        exact (sum_boole (R := ℕ) (fun x => loneOnly x ∧ can x a) X).symm
      _ = ∑ x ∈ X, ∑ a ∈ S, (if loneOnly x ∧ can x a then 1 else 0 : ℕ) := sum_comm
      _ = ∑ x ∈ X, (if loneOnly x then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        by_cases h : loneOnly x
        · simp only [h, true_and, if_true]
          exact (sum_boole (R := ℕ) (can x) S).trans (one_pivot x hx h)
        · simp [h]
      _ = _ := sum_boole _ _
  have total : (∑ x ∈ X, 2 * (4 - cost x)) ≤ 2 * S.card + 2 * (X.filter loneOnly).card := by
    calc
      _ ≤ ∑ x ∈ X, ∑ a ∈ S, (if can x a then w x else 0) := sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ X, (if can x a then w x else 0) := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * (X.filter (fun x => loneOnly x ∧ can x a)).card) :=
        sum_le_sum col
      _ = _ := by rw [sum_add_distrib, ← mul_sum, reverse]; simp [Nat.mul_comm]
  have h : 2 * (4 * X.card) ≤
      (∑ x ∈ X, 2 * (4 - cost x)) + 2 * (∑ x ∈ X, cost x) := by
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, 8 := by rw [sum_const, nsmul_eq_mul]; change 2 * (4 * X.card) = X.card * 8; omega
      _ ≤ _ := sum_le_sum (fun x _ => by omega)
  omega


end Erdos151PivotCharges

end

/- PivotGraph -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151ExchangeFibers Erdos151PivotCharges
open scoped Classical

namespace Erdos151PivotGraph

variable {V : Type} [DecidableEq V]


omit [DecidableEq V] in
@[simp]
private theorem mem_adjacentIn :
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x y : V},
    y ∈ localAdjacentIn G S x ↔ y ∈ S ∧ G.Adj x y := by
  intro localAdjacentIn G S x y
  exact 
    mem_filter

omit [DecidableEq V] in
@[simp]
private theorem mem_loneIn :
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x y : V},
    y ∈ localLoneIn G S x ↔ y ∈ S ∧ localLone G x y := by
  intro localLone localLoneIn G S x
  intro y
  exact 
    mem_filter

omit [DecidableEq V] in
private theorem lone_subset :
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V},
    localLoneIn G S x ⊆ localAdjacentIn G S x := by
  intro localLone localAdjacentIn localLoneIn G S
  intro x
  exact 
    fun _ h => mem_adjacentIn.mpr ⟨(mem_loneIn.mp h).1,(mem_loneIn.mp h).2.1⟩

private theorem not_insert :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V}
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (hx : x ∉ S),
    ¬ localFree G (insert x S) := by
  intro localFree G S x hmax
  intro hx
  intro h
  have h := hmax _ h
  rw [card_insert_of_notMem hx] at h
  omega

private theorem has_blocking_edge :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V}
      (hG : G.CliqueFree 4) (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (hx : x ∉ S)
      (hL : (localLoneIn G S x).card = 0),
    ∃ a ∈ localAdjacentIn G S x, ∃ b ∈ localAdjacentIn G S x, G.Adj a b := by
  intro localFree localLone localAdjacentIn localLoneIn G
  intro S x hG hS hmax
  intro hx hL
  by_contra! h
  apply not_insert hmax hx
  refine (free_insert_iff hG x S).mpr ⟨hS, ?_, ?_⟩
  · intro a ha hLone
    have hm : a ∈ localLoneIn G S x := mem_loneIn.mpr ⟨ha,hLone⟩
    rw [card_eq_zero.mp hL] at hm
    exact notMem_empty a hm
  · exact fun a ha b hb hxa hxb => h a (mem_adjacentIn.mpr ⟨ha,hxa⟩) b
      (mem_adjacentIn.mpr ⟨hb,hxb⟩)

private theorem can_of_hits :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x a : V}
      (hG : G.CliqueFree 4) (hS : localFree G S) (hx : x ∉ S)
      (hL : ∀ b ∈ localLoneIn G S x, b = a)
      (hE : ∀ b ∈ localAdjacentIn G S x, ∀ c ∈ localAdjacentIn G S x, G.Adj b c → b = a ∨ c = a),
    localCanExchange G S a x := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro G S x a hG
  intro hS hx hL hE
  refine ⟨hx, (free_insert_iff hG x (S.erase a)).mpr
    ⟨free_mono hS (erase_subset _ _), ?_, ?_⟩⟩
  · intro b hb hl
    exact (ne_of_mem_erase hb) (hL _ (mem_loneIn.mpr ⟨mem_of_mem_erase hb,hl⟩))
  · intro b hb c hc hxb hxc hbc
    exact (hE b (mem_adjacentIn.mpr ⟨mem_of_mem_erase hb,hxb⟩)
      c (mem_adjacentIn.mpr ⟨mem_of_mem_erase hc,hxc⟩) hbc).elim
      (ne_of_mem_erase hb) (ne_of_mem_erase hc)

private theorem card_two_subset {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hn : a ≠ b) (hc : A.card ≤ 2) : A = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    exact hz.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  · simpa [hn] using hc

private theorem card_three_subset {A : Finset V} {a b c : V}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcard : A.card ≤ 3) : A = {a,b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · simpa [hab,hac,hbc] using hcard

private theorem nonadj_of_pair {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {x y a z : V} (hxy : G.Adj x y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ¬ G.Adj a z := by
  intro haz
  have tri : G.IsNClique 3 ({x,y,a} : Finset V) := is3Clique_triple_iff.mpr ⟨hxy,hxa,hya⟩
  have h : ∀ t ∈ ({x,y,a} : Finset V), G.Adj z t := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hxz.symm
    · exact hyz.symm
    · exact haz.symm
  exact hG _ (tri.insert h)

private theorem can_of_nonadj_retained :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x a b c : V}
      (hG : G.CliqueFree 4) (hS : localFree G S) (hx : x ∉ S)
      (hL : (localLoneIn G S x).card = 0)
      (hN : localAdjacentIn G S x = {a,b,c}) (hno : ¬ G.Adj a b),
    localCanExchange G S c x := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro G S x a b
  intro c hG hS hx hL
  intro hN hno
  apply can_of_hits hG hS hx
  · intro w hw
    change w ∈ localLoneIn G S x at hw
    rw [card_eq_zero.mp hL] at hw
    exact (notMem_empty w hw).elim
  · intro u hu w hw hadj
    change u ∈ localAdjacentIn G S x at hu
    change w ∈ localAdjacentIn G S x at hw
    rw [hN] at hu hw
    simp only [mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (G.irrefl hadj).elim
      | exact (hno hadj).elim
      | exact (hno hadj.symm).elim

theorem two_pivots_of_shared_low :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4)
      {S : Finset V} (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card)
      {a x y : V} (ha : a ∈ S) (hxy : x ≠ y)
      (hx : localCanExchange G S a x) (hy : localCanExchange G S a y) (hcost : localCost G S x ≤ 3),
    localCost G S x = 3 ∧
      2 ≤ (S.filter (fun s => localCanExchange G S s x)).card := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localCost G hG S hS
  intro hmax a x y ha
  intro hxy hx hy hcost
  obtain ⟨hxy',z,hz,hxz,hyz⟩ := exchange_pair hS hmax ha hx hy hxy
  have hza := ne_of_mem_erase hz
  have hxa := (exchange_neighbor hS hmax ha hx).symm
  have hya := (exchange_neighbor hS hmax ha hy).symm
  have haz := nonadj_of_pair hG hxy' hxa hya hxz hyz
  have aN : a ∈ localAdjacentIn G S x := mem_adjacentIn.mpr ⟨ha,hxa⟩
  have zN : z ∈ localAdjacentIn G S x := mem_adjacentIn.mpr ⟨mem_of_mem_erase hz,hxz⟩
  have hLa : ¬ localLone G x a := fun h => h.2 y ⟨hxy',hya.symm⟩
  have hLz : ¬ localLone G x z := fun h => h.2 y ⟨hxy',hyz.symm⟩
  have hj : (localAdjacentIn G S x).card ≥ 3 := by
    by_contra! short
    have hN := card_two_subset aN zN hza.symm (by omega)
    apply not_insert hmax hx.1
    refine (free_insert_iff hG x S).mpr ⟨hS, ?_, ?_⟩
    · intro b hb hL
      have hp : b ∈ localAdjacentIn G S x := mem_adjacentIn.mpr ⟨hb,hL.1⟩
      rw [hN] at hp
      rcases mem_insert.mp hp with e | e
      · subst b
        exact hLa hL
      · have e' := mem_singleton.mp e
        subst b
        exact hLz hL
    · intro b hb c hc hxb hxc hbc
      have hp : b ∈ localAdjacentIn G S x := mem_adjacentIn.mpr ⟨hb,hxb⟩
      have hq : c ∈ localAdjacentIn G S x := mem_adjacentIn.mpr ⟨hc,hxc⟩
      rw [hN] at hp hq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      all_goals first | exact G.irrefl hbc | exact haz hbc | exact haz hbc.symm
  have hc : (localAdjacentIn G S x).card = 3 := by unfold localCost at hcost; omega
  have hL : (localLoneIn G S x).card = 0 := by unfold localCost at hcost; omega
  have hw : ((localAdjacentIn G S x).erase a |>.erase z).Nonempty := by
    apply card_pos.mp
    have h₁ := card_erase_add_one aN
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hza,zN⟩ : z ∈ (localAdjacentIn G S x).erase a)
    omega
  obtain ⟨w,hw⟩ := hw
  have hwa := ne_of_mem_erase (mem_of_mem_erase hw)
  have hwz := ne_of_mem_erase hw
  have hwN := mem_of_mem_erase (mem_of_mem_erase hw)
  have e := card_three_subset aN zN hwN hza.symm hwa.symm hwz.symm hc.le
  have p := can_of_nonadj_retained hG hS hx.1 hL e haz
  exact ⟨by simp [localCost,hc,hL], one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ha,hx⟩,w,mem_filter.mpr ⟨(mem_adjacentIn.mp hwN).1,p⟩,hwa.symm⟩⟩

private theorem can_of_one_lone :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x a : V}
      (hG : G.CliqueFree 4) (hS : localFree G S) (hx : x ∉ S)
      (ha : a ∈ localLoneIn G S x) (hl : (localLoneIn G S x).card ≤ 1)
      (hn : (localAdjacentIn G S x).card ≤ 2),
    localCanExchange G S a x := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro G S x a hG
  intro hS hx ha hl hn
  have haN : a ∈ localAdjacentIn G S x := lone_subset ha
  apply can_of_hits hG hS hx (fun b hb => card_le_one.mp hl b hb a ha)
  intro b hb c hc hbc
  by_contra! miss
  have card := card_erase_add_one haN
  have t := card_le_one.mp (show ((localAdjacentIn G S x).erase a).card ≤ 1 by omega)
  exact hbc.ne (t _ (mem_erase.mpr ⟨miss.1,hb⟩) _ (mem_erase.mpr ⟨miss.2,hc⟩))

private theorem can_of_two_neighbors :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  ∀ {G : SimpleGraph V} {S : Finset V} {x a b : V}
      (hG : G.CliqueFree 4) (hS : localFree G S) (hx : x ∉ S)
      (hL : (localLoneIn G S x).card = 0)
      (hN : localAdjacentIn G S x = {a,b}),
    localCanExchange G S a x := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro G S x a b
  intro hG hS hx hL hN
  apply can_of_hits hG hS hx
  · intro w hw
    change w ∈ localLoneIn G S x at hw
    rw [card_eq_zero.mp hL] at hw
    exact (notMem_empty w hw).elim
  · intro u hu w hw hadj
    change u ∈ localAdjacentIn G S x at hu
    change w ∈ localAdjacentIn G S x at hw
    rw [hN] at hu hw
    simp only [mem_insert, mem_singleton] at hu hw
    rcases hu with e | e
    · exact Or.inl e
    rcases hw with f | f
    · exact Or.inr f
    subst u
    subst w
    exact (G.irrefl hadj).elim

private theorem low_and_covered :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V}
      (hG : G.CliqueFree 4) (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (hx : x ∉ S),
    2 ≤ localCost G S x ∧ (localCost G S x ≤ 3 →
      (S.filter (fun s => localCanExchange G S s x)).Nonempty) := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localCost G S x hG
  intro hS hmax hx
  classical
  let N := localAdjacentIn G S x
  let B := localLoneIn G S x
  change 2 ≤ N.card + B.card ∧ (N.card + B.card ≤ 3 → _)
  have sub : B ⊆ N := lone_subset
  by_cases L : B.Nonempty
  · obtain ⟨a,ha⟩ := L
    have positive : 0 < B.card := card_pos.mpr ⟨a,ha⟩
    have bound := card_le_card sub
    refine ⟨by omega, fun c => ?_⟩
    have hb : B.card ≤ 1 := by omega
    have hn : N.card ≤ 2 := by omega
    have can := can_of_one_lone hG hS hx ha hb hn
    exact ⟨a,mem_filter.mpr ⟨(mem_loneIn.mp ha).1,can⟩⟩
  · have zero : B.card = 0 := Nat.eq_zero_of_not_pos (fun h => L (card_pos.mp h))
    obtain ⟨a,ha,b,hb,hab⟩ := has_blocking_edge hG hS hmax hx zero
    have two : 2 ≤ N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    refine ⟨by omega, fun c => ?_⟩
    by_cases exactTwo : N.card ≤ 2
    · have p := can_of_two_neighbors hG hS hx zero (card_two_subset ha hb hab.ne exactTwo)
      exact ⟨a,mem_filter.mpr ⟨(mem_adjacentIn.mp ha).1,p⟩⟩
    · have remaining : ((N.erase a).erase b).Nonempty := by
        refine card_pos.mp (show 0 < ((N.erase a).erase b).card from ?_)
        have h₁ : (N.erase a).card + 1 = N.card := card_erase_add_one ha
        have h₂ : ((N.erase a).erase b).card + 1 = (N.erase a).card :=
          card_erase_add_one (mem_erase.mpr ⟨hab.ne.symm,hb⟩)
        omega
      have hn : N.card ≤ 3 := by omega
      obtain ⟨z,hz⟩ := remaining
      have hza := ne_of_mem_erase (mem_of_mem_erase hz)
      have hzb := ne_of_mem_erase hz
      have hzN := mem_of_mem_erase (mem_of_mem_erase hz)
      have hxb := (mem_adjacentIn.mp hb).2
      have hxa := (mem_adjacentIn.mp ha).2
      have hxz := (mem_adjacentIn.mp hzN).2
      by_cases haz : G.Adj a z
      · have hbz : ¬ G.Adj b z := by
          intro h
          exact nonadj_of_pair hG hxa hxb hab hxz haz h
        have eq := card_three_subset hb hzN ha hzb.symm hab.ne.symm hza hn
        exact ⟨a,mem_filter.mpr ⟨(mem_adjacentIn.mp ha).1,
          can_of_nonadj_retained hG hS hx zero eq hbz⟩⟩
      · have eq := card_three_subset ha hzN hb hza.symm hab.ne hzb hn
        exact ⟨b,mem_filter.mpr ⟨(mem_adjacentIn.mp hb).1,
          can_of_nonadj_retained hG hS hx zero eq haz⟩⟩

private theorem low_pair :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V}
      (hG : G.CliqueFree 4) (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (hx : x ∉ S)
      (hcost : localCost G S x = 2) (hnot : ¬ localLoneOnly G S x),
    2 ≤ (S.filter (fun s => localCanExchange G S s x)).card := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localCost localLoneOnly G S x
  intro hG hS hmax hx hcost
  intro hnot
  classical
  have sub : (localLoneIn G S x).card ≤ (localAdjacentIn G S x).card :=
    card_le_card (lone_subset (G := G) (S := S) (x := x))
  unfold localCost at hcost
  have zero : (localLoneIn G S x).card = 0 := by
    by_contra! nonzero
    apply hnot
    unfold localLoneOnly
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := has_blocking_edge hG hS hmax hx zero
  have up : (localAdjacentIn G S x).card ≤ 2 := by omega
  have pa := can_of_two_neighbors hG hS hx zero (card_two_subset ha hb hab.ne up)
  have pb := can_of_two_neighbors hG hS hx zero (card_two_subset hb ha hab.ne.symm up)
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨(mem_adjacentIn.mp ha).1,pa⟩,
    b,mem_filter.mpr ⟨(mem_adjacentIn.mp hb).1,pb⟩,hab.ne⟩

private theorem one_pivot :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {G : SimpleGraph V} {S : Finset V} {x : V}
      (hG : G.CliqueFree 4) (hS : localFree G S)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card) (hx : x ∉ S)
      (hl : localLoneOnly G S x),
    (S.filter (fun s => localCanExchange G S s x)).card = 1 := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localLoneOnly G S x hG
  intro hS hmax hx hl
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (localLoneIn G S x).card by rw [hl.2]; decide)
  have p := can_of_one_lone hG hS hx ha (by rw [hl.2]) (by rw [hl.1]; decide)
  have hsub : (S.filter (fun s => localCanExchange G S s x)) ⊆ localAdjacentIn G S x := by
    intro b hb
    obtain ⟨hbS,hbcan⟩ := mem_filter.mp hb
    exact mem_adjacentIn.mpr ⟨hbS,(exchange_neighbor hS hmax hbS hbcan).symm⟩
  have hlo := card_pos.mpr (show (S.filter (fun s => localCanExchange G S s x)).Nonempty from
    ⟨a,mem_filter.mpr ⟨(mem_loneIn.mp ha).1,p⟩⟩)
  have hhi := card_le_card hsub
  have hc := hl.1
  omega


theorem sharpened_graph_count :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4)
      {S X : Finset V} (hS : localFree G S) (hX : Disjoint S X)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card),
    4 * X.card ≤ S.card + (X.filter (localLoneOnly G S)).card + ∑ x ∈ X, localCost G S x := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localCost localLoneOnly G hG S
  intro X hS hX hmax
  classical
  have houtside : ∀ x ∈ X, x ∉ S := fun x hx hs => disjoint_left.mp hX hs hx
  apply sharpened_pivot_count S X (localCost G S) (fun x a => localCanExchange G S a x) (localLoneOnly G S)
  · exact fun x hx => (low_and_covered hG hS hmax (houtside x hx)).1
  · exact fun x hx => (low_and_covered hG hS hmax (houtside x hx)).2
  · intro a ha
    exact exchange_fiber_card hG hS hmax ha _ (fun x hx => (mem_filter.mp hx).2)
  · intro a ha x _ y _ hxy hx hy c
    exact two_pivots_of_shared_low hG hS hmax ha hxy hx hy c
  · exact fun x hx => low_pair hG hS hmax (houtside x hx)
  · exact fun x hx => one_pivot hG hS hmax (houtside x hx)

theorem lone_only_card_le :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localCanExchange {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a x : V) : Prop :=
    x ∉ S ∧ localFree G (insert x (S.erase a))
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {G : SimpleGraph V} (hG : G.CliqueFree 4)
      {S X : Finset V} (hS : localFree G S) (hX : Disjoint S X)
      (hmax : ∀ T : Finset V, localFree G T → T.card ≤ S.card),
    (X.filter (localLoneOnly G S)).card ≤ S.card := by
  intro localFree localLone localCanExchange localAdjacentIn localLoneIn
  intro localCost localLoneOnly G hG S
  intro X hS hX hmax
  classical
  let Y := X.filter (localLoneOnly G S)
  have pick (x : Y) : (S.filter (fun a => localCanExchange G S a x.val)).Nonempty := by
    obtain ⟨hx,hl⟩ := mem_filter.mp x.property
    have hn : x.val ∉ S := fun hs => Finset.disjoint_left.mp hX hs hx
    exact card_pos.mp (by rw [one_pivot hG hS hmax hn hl]; decide)
  let f (x : Y) : S := ⟨(pick x).choose, (mem_filter.mp (pick x).choose_spec).1⟩
  have injective : Function.Injective f := by
    intro x y he
    by_contra hne
    have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have hchoice : (pick x).choose = (pick y).choose := congrArg Subtype.val he
    have hs := (mem_filter.mp (pick x).choose_spec).1
    have hx := (mem_filter.mp (pick x).choose_spec).2
    have hy := (mem_filter.mp (pick y).choose_spec).2
    rw [← hchoice] at hy
    obtain ⟨_,hl⟩ := mem_filter.mp x.property
    have hc : localCost G S x.val = 2 := by simp only [localCost,hl.1,hl.2]
    have hle : localCost G S x.val ≤ 3 := by rw [hc]; decide
    have p : localCost G S x.val = 3 := (two_pivots_of_shared_low hG hS hmax hs hxy hx hy hle).1
    omega
  exact card_le_card_of_injective injective


end Erdos151PivotGraph

end

/- FullProfiles64 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151PivotGraph Erdos151Sparse
open scoped Classical

namespace Erdos151Order64

theorem full_profile_with_lone_only :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {n : ℕ}
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hmax : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (v : Fin n) (hfull : G.degree v = 12),
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
    let k := (X.filter (localLoneOnly G S)).card
    k ≤ 12 ∧
      4 * (n - 13) + 2 * (localLink C v).edgeFinset.card + 7 * C.degree v + 2 * r ≤ 276 + k := by
  intro localLink localFree localLone localAdjacentIn localLoneIn
  intro localCost localLoneOnly n G C
  intro hG hCG hmax hcore htri
  intro hfree v hfull
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let r := (T.filter (fun u => G.degree u < 12)).card
  let k := (X.filter (localLoneOnly G S)).card
  change k ≤ 12 ∧ 4 * (n - 13) + 2 * (localLink C v).edgeFinset.card + 7 * C.degree v + 2 * r ≤ 276 + k
  have hS := neighborhood_free hG v
  have sc : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hfull
  have xc : X.card = n - 13 := by
    change (insert v S)ᶜ.card = n - 13
    rw [card_compl,card_insert_of_notMem (G.notMem_neighborFinset_self _),sc,Fintype.card_fin]
  have hdis : Disjoint S X := Finset.disjoint_left.mpr
    (fun _ hs hx => mem_compl.mp hx (mem_insert_of_mem hs))
  have maximum (U : Finset (Fin n)) (hU : localFree G U) : U.card ≤ S.card :=
    sc.symm ▸ hfree U hU
  have hk : k ≤ S.card := lone_only_card_le hG hS hdis maximum
  rw [sc] at hk
  have lower := sharpened_graph_count hG hS hdis maximum
  change 4 * X.card ≤ S.card + k + ∑ x ∈ X, localCost G S x at lower
  rw [xc,sc] at lower
  have cod (x : Fin n) : localCost G S x = ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
    unfold localCost localAdjacentIn localLoneIn
    apply congrArg₂ (· + ·)
    · apply congrArg Finset.card
      ext z
      simp only [mem_filter]
    · apply congrArg Finset.card
      ext z
      simp only [mem_filter]
      exact and_congr_right (fun _ => lone_equiv G x z)
  have up := Erdos151.Pack_FullNeighborhood_cost_upper_loss13 G C hCG hmax hcore htri v hfull
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * r ≤ 264 at up
  simp only [cod] at lower
  have sub : T ⊆ S := fun u hu =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hint : 2 * (localLink C v).edgeFinset.card ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    rw [link_sum_eq]
    refine (sum_le_sum (s := T) (fun u _ => card_le_card (fun z hz => ?_))).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    exact mem_filter.mpr ⟨sub (mem_filter.mp hz).1,hCG (mem_filter.mp hz).2⟩
  exact ⟨hk,by omega⟩

end Erdos151Order64

end

/- SmallCycleLinks -/
section

open Finset SimpleGraph Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

private theorem path_parity_coloring {V : Type} {L : SimpleGraph V}
    {a b : V} (q : L.Walk a b) (hq : q.IsPath) :
    ∃ col : V → Bool, (∀ x y, s(x,y) ∈ q.edges → col x ≠ col y) ∧
      (Odd q.length → col a ≠ col b) := by
  classical
  let index (x : V) := if h : x ∈ q.support then
    (Walk.mem_support_iff_exists_getVert.mp h).choose else 0
  have atIndex (i : ℕ) (hi : i ≤ q.length) : index (q.getVert i) = i := by
    have hs := q.getVert_mem_support i
    let h := Walk.mem_support_iff_exists_getVert.mp hs
    simp only [index,dif_pos hs]
    exact hq.getVert_injOn h.choose_spec.2 hi h.choose_spec.1
  let col (x : V) : Bool := decide (index x % 2 = 0)
  have alternates (i : ℕ) (hi : i < q.length) : col (q.getVert i) ≠ col (q.getVert (i + 1)) := by
    change decide (index (q.getVert i) % 2 = 0) ≠ decide (index (q.getVert (i+1)) % 2 = 0)
    rw [atIndex i hi.le, atIndex (i+1) (by omega)]
    intro h
    have he : i % 2 = 0 ↔ (i+1) % 2 = 0 := by
      simpa using congrArg (fun t : Bool => t = true) h
    omega
  refine ⟨col, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i,hi,eq⟩ := (q.mk_mem_edges_iff_exists).mp hxy
    have p := (Sym2.mk_eq_mk_iff (p := (q.getVert i,q.getVert (i+1))) (q := (x,y))).mp eq
    change (q.getVert i,q.getVert (i+1)) = (x,y) ∨
      (q.getVert i,q.getVert (i+1)) = (y,x) at p
    rcases p with e | e
    · have e₁ : q.getVert i = x := congrArg Prod.fst e
      have e₂ : q.getVert (i+1) = y := congrArg Prod.snd e
      simpa only [e₁,e₂] using alternates i hi
    · have e₁ : q.getVert i = y := congrArg Prod.fst e
      have e₂ : q.getVert (i+1) = x := congrArg Prod.snd e
      simpa only [e₁,e₂] using (alternates i hi).symm
  · intro odd
    have h₀ := atIndex 0 (Nat.zero_le _)
    have h₁ := atIndex q.length le_rfl
    rw [Walk.getVert_zero] at h₀
    rw [Walk.getVert_length] at h₁
    change decide (index a % 2 = 0) ≠ decide (index b % 2 = 0)
    rw [h₀,h₁]
    have hodd : q.length % 2 = 1 := Nat.odd_iff.mp odd
    simp [hodd]

private structure ComponentCycle {V : Type} {L : SimpleGraph V}
    (c : L.ConnectedComponent) where
  a : V
  b : V
  edge : L.Adj a b
  path : L.Walk b a
  cycle : (Walk.cons edge path).IsCycle
  covers : (Walk.cons edge path).toSubgraph.verts = c.supp

private theorem component_chart {V : Type} [Fintype V] (L : SimpleGraph V)
    (hcyc : L.IsCycles) (hne : ∀ v, (L.neighborSet v).Nonempty)
    (c : L.ConnectedComponent) : Nonempty (ComponentCycle c) := by
  obtain ⟨a,ha⟩ := c.nonempty_supp
  obtain ⟨p,hp,hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha (hne a)
  cases p with
  | nil => exact (hp.not_nil (by simp)).elim
  | cons e q => exact ⟨⟨_,_,e,q,hp,hs⟩⟩

private theorem chart_path_support {V : Type} {L : SimpleGraph V} {c : L.ConnectedComponent}
    (D : ComponentCycle c) (v : V) : v ∈ D.path.support ↔ v ∈ c.supp := by
  rw [← D.covers, Walk.mem_verts_toSubgraph, Walk.support_cons, List.mem_cons]
  exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ D.path.end_mem_support) id⟩

private theorem chart_size_ge_four {V : Type} {L : SimpleGraph V} {c : L.ConnectedComponent}
    (hL : L.CliqueFree 3) (D : ComponentCycle c) : 4 ≤ D.path.length + 1 := by
  have three := D.cycle.three_le_length
  rw [Walk.length_cons] at three
  by_contra! small
  have len : D.path.length = 2 := by omega
  have h₁ := D.path.adj_getVert_succ (i := 0) (by omega)
  have h₂ := D.path.adj_getVert_succ (i := 1) (by omega)
  have last : D.path.getVert 2 = D.a := by rw [← len,Walk.getVert_length]
  simp only [Walk.getVert_zero, Nat.zero_add] at h₁
  change L.Adj (D.path.getVert 1) (D.path.getVert 2) at h₂
  rw [last] at h₂
  exact triangle_false hL D.edge h₁ h₂.symm

theorem two_regular_near_on_at_most_nine :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V] [Nonempty V]
      (L : SimpleGraph V) [DecidableRel L.Adj] (hV : Fintype.card V ≤ 9)
      (hL : L.CliqueFree 3) (hdeg : ∀ v, L.degree v = 2),
    localNearBipartite L := by
  intro localNearBipartite V _ _ L
  intro _ hV hL hdeg
  classical
  have hcyc : L.IsCycles := fun {v} _ => by
    calc
      _ = (↑(L.neighborFinset v) : Set V).ncard := by rw [L.coe_neighborFinset]
      _ = (L.neighborFinset v).card := Set.ncard_coe_finset _
      _ = _ := (L.card_neighborFinset_eq_degree v).trans (hdeg v)
  have hne (v : V) : (L.neighborSet v).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [L.card_neighborFinset_eq_degree,hdeg]; decide :
      0 < (L.neighborFinset v).card)
    exact ⟨x,(L.mem_neighborFinset _ _).mp hx⟩
  let chart (c : L.ConnectedComponent) := Classical.choice (component_chart L hcyc hne c)
  let P (c : L.ConnectedComponent) := (chart c).path.support.toFinset
  have path (c : L.ConnectedComponent) : (chart c).path.IsPath :=
    ((Walk.cons_isCycle_iff _ _).mp (chart c).cycle).1
  have size (c : L.ConnectedComponent) :
      (P c).card = (chart c).path.length + 1 := by
    show (chart c).path.support.toFinset.card = _
    rw [List.toFinset_card_of_nodup (path c).support_nodup,Walk.length_support]
  have memP (c : L.ConnectedComponent) (v : V) : v ∈ P c ↔ v ∈ c.supp :=
    List.mem_toFinset.trans (chart_path_support (chart c) v)
  have single (c d : L.ConnectedComponent) (hc : Odd (P c).card) (hd : Odd (P d).card) :
      c = d := by
    by_contra different
    have dis : Disjoint (P c) (P d) := by
      refine disjoint_left.mpr fun v hvC hvD => different ?_
      exact ConnectedComponent.eq_of_common_vertex ((memP c _).mp hvC) ((memP d _).mp hvD)
    have total := (card_le_univ (s := P c ∪ P d)).trans hV
    rw [card_union_of_disjoint dis] at total
    have lowC := chart_size_ge_four hL (chart c)
    have lowD := chart_size_ge_four hL (chart d)
    rw [← size] at lowC lowD
    have oc := Nat.odd_iff.mp hc
    have od := Nat.odd_iff.mp hd
    omega
  let col (c : L.ConnectedComponent) :=
    (path_parity_coloring (chart c).path (path c)).choose
  have properties (c : L.ConnectedComponent) :=
    (path_parity_coloring (chart c).path (path c)).choose_spec
  let side (x : V) := col (L.connectedComponentMk x) x
  have obstruction (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
      let c := L.connectedComponentMk x
      Odd (P c).card ∧ ((x = (chart c).a ∧ y = (chart c).b) ∨
        (x = (chart c).b ∧ y = (chart c).a)) := by
    let c := L.connectedComponentMk x
    let D := chart c
    change Odd (P c).card ∧
      ((x = D.a ∧ y = D.b) ∨ (x = D.b ∧ y = D.a))
    have same := ConnectedComponent.sound hxy.reachable
    change col c x = col (L.connectedComponentMk y) y at hs
    rw [← same] at hs
    have hx : x ∈ (Walk.cons D.edge D.path).toSubgraph.verts := by
      rw [D.covers]
      exact ConnectedComponent.connectedComponentMk_mem
    have onCycle := (D.cycle.adj_toSubgraph_iff_of_isCycles hcyc hx y).mpr hxy
    have he := Walk.adj_toSubgraph_iff_mem_edges.mp onCycle
    rw [Walk.edges_cons,List.mem_cons] at he
    rcases he with he | he
    · have pair := (Sym2.mk_eq_mk_iff (p := (x,y)) (q := (D.a,D.b))).mp he
      change (x,y) = (D.a,D.b) ∨ (x,y) = (D.b,D.a) at pair
      have hd : (x = D.a ∧ y = D.b) ∨ (x = D.b ∧ y = D.a) :=
        pair.imp (fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
          (fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)
      refine ⟨?_,hd⟩
      rw [size]
      change Odd (D.path.length + 1)
      by_contra! h
      have odd : Odd D.path.length := by rw [Nat.odd_iff] at h ⊢; omega
      have contra := (properties c).2 odd
      rcases hd with ⟨ex,ey⟩ | ⟨ex,ey⟩
      · exact contra.symm ((congrArg (col c) ex).symm.trans (hs.trans (congrArg (col c) ey)))
      · exact contra ((congrArg (col c) ex).symm.trans (hs.trans (congrArg (col c) ey)))
    · exact ((properties c).1 x y he hs).elim
  by_cases ex : ∃ c : L.ConnectedComponent, Odd (P c).card
  · obtain ⟨c,hc⟩ := ex
    refine ⟨side,(chart c).a,(chart c).b,?_⟩
    intro x y hxy hs
    obtain ⟨odd, pair⟩ := obstruction x y hxy hs
    rwa [single _ c odd hc] at pair
  · let a : V := Classical.choice (inferInstance : Nonempty V)
    refine ⟨side,a,a,?_⟩
    intro x y hxy hs
    exact (ex ⟨_,(obstruction x y hxy hs).1⟩).elim


end Erdos151Order64

end

/- HighFull64 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

theorem high_full_has_only_full_core_neighbors :
  let localNearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {n : ℕ} (hn : 64 ≤ n)
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hmax : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (v : Fin n) (full : G.degree v = 12) (high : 9 ≤ C.degree v)
      (nonnear : ¬ localNearBipartite (localLink C v)),
    C.degree v = 9 ∧ (localLink C v).edgeFinset.card = 10 ∧
      ∀ u, C.Adj v u → G.degree u = 12 := by
  intro localNearBipartite localLink localFree localLone localAdjacentIn
  intro localLoneIn localLoneOnly n hn G
  intro C hG hCG hmax hcore
  intro htri hfree v full high
  intro nonnear
  classical
  let L := localLink C v
  let m := L.edgeFinset.card
  let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
  let k := (((insert v (G.neighborFinset v))ᶜ).filter
    (localLoneOnly G (G.neighborFinset v))).card
  have profile := full_profile_with_lone_only G C hG hCG hmax hcore htri hfree v full
  change k ≤ 12 ∧ 4 * (n - 13) + 2 * m + 7 * C.degree v + 2 * r ≤ 276 + k at profile
  have lc : Fintype.card (C.neighborSet v) = C.degree v := C.card_neighborSet_eq_degree v
  have degreeMin (u : C.neighborSet v) : 2 ≤ L.degree u := by
    change 2 ≤ (localLink C v).degree u
    rw [link_degree]
    obtain ⟨a,b,hab,ha,ha',hb,hb'⟩ := htri _ _ u.property
    change 2 ≤ (univ.filter (fun w => C.Adj v w ∧ C.Adj u.val w)).card
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm,ha'.symm⟩,
      b,mem_filter.mpr ⟨mem_univ _,hb.symm,hb'.symm⟩,hab⟩
  have degreeSum := L.sum_degrees_eq_twice_card_edges
  change (∑ x : C.neighborSet v, L.degree x) = 2 * m at degreeSum
  have lower : 2 * C.degree v ≤ ∑ x : C.neighborSet v, L.degree x := by
    simpa only [sum_const,Nat.nsmul_eq_mul,card_univ,lc,Nat.mul_comm] using
      (sum_le_sum (s := univ) (fun x _ => degreeMin x))
  have hm : C.degree v ≤ m := by omega
  have hv : C.degree v = 9 := by have := profile.1; have := profile.2; omega
  have ht : m ≤ 10 := by have := profile.1; have := profile.2; omega
  have eq : m = 10 := by
    by_contra ne
    have hm9 : m = 9 := by omega
    have all2 : ∀ x : C.neighborSet v, L.degree x = 2 := by
      intro x
      by_contra nex
      have approx : ∑ y : C.neighborSet v, (2 + if y = x then 1 else 0) ≤
          ∑ y : C.neighborSet v, L.degree y := by
        apply sum_le_sum
        intro y _
        by_cases e : y = x
        · subst y
          change 2 + (if x = x then 1 else 0) ≤ L.degree x
          rw [if_pos rfl]
          have := degreeMin x
          omega
        · simpa [e] using degreeMin y
      simp [sum_add_distrib,lc,hv] at approx
      omega
    have size : Fintype.card (C.neighborSet v) ≤ 9 := by omega
    have pos : (C.neighborFinset v).Nonempty := card_pos.mp (by
      rw [C.card_neighborFinset_eq_degree,hv]
      decide)
    obtain ⟨w,hw⟩ := pos
    let _ : Nonempty (C.neighborSet v) :=
      ⟨⟨w,(C.mem_neighborFinset _ _).mp hw⟩⟩
    exact nonnear (two_regular_near_on_at_most_nine L size (link_triangle_free (hG.anti hCG) v) all2)
  have r0 : r = 0 := by have := profile.1; have := profile.2; omega
  refine ⟨hv,eq,fun u hu => le_antisymm (hmax u) ?_⟩
  by_contra! less
  have mem : u ∈ (C.neighborFinset v).filter (fun u => G.degree u < 12) :=
    mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hu,less⟩
  have positive : 0 < r := card_pos.mpr ⟨u,mem⟩
  omega


end Erdos151Order64

end

/- PairFour -/
section

open Finset SimpleGraph
open scoped Classical
namespace DegreeEight
variable {V : Type}


end DegreeEight


namespace DegreeEight
theorem triangleEdgeColorable_iff :
  let localMono {V : Type} (G : SimpleGraph V) (col : Sym2 V → Bool) (x y z : V) (k : Bool) : Prop :=
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      col s(x,y) = k ∧ col s(x,z) = k ∧ col s(y,z) = k
  let localProper {V : Type} (G : SimpleGraph V) (col : Sym2 V → Bool) : Prop :=
    ∀ ⦃x y z : V⦄ ⦃k : Bool⦄, ¬ localMono G col x y z k
  let localTriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    localTriangleEdgeColorable G ↔ ∃ col, localProper G col := by
  intro localMono localProper localTriangleEdgeColorable n G
  constructor
  · rintro ⟨col,hcol⟩
    refine ⟨col, ?_⟩
    intro a b c k m
    have ht : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr ⟨m.1,m.2.1,m.2.2.1⟩
    have all (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
        (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) :
        col s(u,v) = k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | contradiction | exact m.2.2.2.1 | exact m.2.2.2.2.1 | exact m.2.2.2.2.2 |
          (rw [Sym2.eq_swap]; first | exact m.2.2.2.1 | exact m.2.2.2.2.1 | exact m.2.2.2.2.2)
    have hct := hcol _ ht
    cases k
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.1
      exact Bool.false_ne_true ((all u v hu hv hne).symm.trans hk)
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.2
      exact Bool.false_ne_true (hk.symm.trans (all u v hu hv hne))
  · rintro ⟨col,hcol⟩
    refine ⟨col, fun t ht => ?_⟩
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp ht
    have ha : a ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hb : b ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hc : c ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have witness (k : Bool) : ∃ u ∈ ({a,b,c} : Finset (Fin n)),
        ∃ v ∈ ({a,b,c} : Finset (Fin n)), u ≠ v ∧ col s(u,v) = k := by
      by_contra hnone
      have same (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
          (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) : col s(u,v) = !k :=
        Bool.eq_not_of_ne (fun he => hnone ⟨u,hu,v,hv,hne,he⟩)
      exact hcol ⟨hab,hac,hbc,same a b ha hb hab.ne,same a c ha hc hac.ne,same b c hb hc hbc.ne⟩
    exact ⟨witness true,witness false⟩

theorem link_degree_eq_filter {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  let L := C.induce (C.neighborSet v)
  rw [← L.card_neighborFinset_eq_degree u]
  symm
  apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp
    (mem_filter.mp hx).1⟩ : C.neighborSet v))
  · intro x hx
    exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
  · intro x _ y _ h
    exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
      (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

theorem link_degree_symm {n : ℕ} (C : SimpleGraph (Fin n)) {u v : Fin n}
    (h : C.Adj v u) :
    (C.induce (C.neighborSet v)).degree ⟨u,h⟩ =
      (C.induce (C.neighborSet u)).degree ⟨v,h.symm⟩ := by
  rw [link_degree_eq_filter, link_degree_eq_filter]
  congr 1
  ext x
  simp [and_comm]

end DegreeEight

section EightLinkStructureSource

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight


theorem triangle_false {V : Type} (L : SimpleGraph V) (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  apply hL {a,b,c}
  rw [is3Clique_triple_iff]
  exact ⟨hab, hac, hbc⟩


theorem nearBipartite_of_two_nonneighbors :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
      (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2),
    localNearBipartiteEightLink L := by
  intro localNearBipartiteEightLink V _ L hL
  intro v hsmall
  classical
  let T := (insert v (L.neighborFinset v))ᶜ
  let side (z : V) : Bool := decide (L.Adj v z)
  have internal (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
      x ∈ T ∧ y ∈ T := by
    have he : L.Adj v x ↔ L.Adj v y := by
      simpa [side] using congrArg (fun b : Bool => b = true) hs
    have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
    have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
    have hxv : x ≠ v := fun h => hny (h ▸ hxy)
    have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
    simpa [T, mem_compl, mem_insert, mem_neighborFinset, not_or] using
      And.intro (And.intro hxv hnx) (And.intro hyv hny)
  by_cases hex : ∃ a ∈ T, ∃ b ∈ T, L.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hex
    have heq : ({a,b} : Finset V) = T := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨ha,hb⟩
      · calc T.card ≤ 2 := hsmall
             _ = ({a,b} : Finset V).card := by simp [hab.ne]
    refine ⟨side,a,b,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    rw [← heq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (L.irrefl hxy).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (L.irrefl hxy).elim
  · refine ⟨side,v,v,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    exact False.elim (hex ⟨x,hx,y,hy,hxy⟩)

theorem max_degree_four :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V] (hV : Fintype.card V = 8)
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ localNearBipartiteEightLink L)
      (v : V),
    L.degree v ≤ 4 := by
  intro localNearBipartiteEightLink V _ hV L
  intro hL hbad v
  classical
  by_contra! hd
  apply hbad
  apply nearBipartite_of_two_nonneighbors L hL v
  rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree, hV]
  omega


theorem nearBipartite_of_adjacent_degree_four :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (x y : V) (hxy : L.Adj x y) (hx : L.degree x = 4) (hy : L.degree y = 4),
    localNearBipartiteEightLink L := by
  intro localNearBipartiteEightLink V _ hV L
  intro hL x y hxy hx
  intro hy
  classical
  have hdis : Disjoint (L.neighborFinset x) (L.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact triangle_false L hL hxy ((L.mem_neighborFinset y z).mp hzy)
      ((L.mem_neighborFinset x z).mp hzx)
  have hcover : L.neighborFinset x ∪ L.neighborFinset y = univ := by
    apply Finset.eq_univ_of_card
    rw [card_union_of_disjoint hdis, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hx,hy,hV]
  have cover (z : V) : L.Adj x z ∨ L.Adj y z := by
    have hz : z ∈ L.neighborFinset x ∪ L.neighborFinset y := by rw [hcover]; exact mem_univ z
    simpa only [mem_union, mem_neighborFinset] using hz
  refine ⟨fun z => decide (L.Adj x z), x,x, ?_⟩
  intro a b hab hs
  have he : L.Adj x a ↔ L.Adj x b := by
    simpa using congrArg (fun q : Bool => q = true) hs
  by_cases hxa : L.Adj x a
  · exact (triangle_false L hL hxa hab (he.mp hxa)).elim
  · have hxb : ¬ L.Adj x b := fun h => hxa (he.mpr h)
    exact (triangle_false L hL ((cover a).resolve_left hxa) hab
      ((cover b).resolve_left hxb)).elim

theorem not_adjacent_degree_four :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (hbad : ¬ localNearBipartiteEightLink L) (x y : V)
      (hx : L.degree x = 4) (hy : L.degree y = 4),
    ¬ L.Adj x y := by
  intro localNearBipartiteEightLink V _ hV L
  intro hL hbad x y hx
  intro hy
  exact 
    fun hxy => hbad (nearBipartite_of_adjacent_degree_four hV L hL x y hxy hx hy)

theorem nearBipartite_of_outside_edge_cover :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b : V)
      (hcover : ∀ x y, x ∈ (insert v (L.neighborFinset v))ᶜ →
        y ∈ (insert v (L.neighborFinset v))ᶜ → L.Adj x y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)),
    localNearBipartiteEightLink L := by
  intro localNearBipartiteEightLink V _ L hL
  intro v a b hcover
  classical
  refine ⟨fun z => decide (L.Adj v z), a, b, ?_⟩
  intro x y hxy hs
  have he : L.Adj v x ↔ L.Adj v y := by
    simpa using congrArg (fun b : Bool => b = true) hs
  have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
  apply hcover x y _ _ hxy
  · simpa using And.intro hxv hnx
  · simpa using And.intro hyv hny


theorem degree_four_complement_path :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (hbad : ¬ localNearBipartiteEightLink L) (v : V) (hv : L.degree v = 4),
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (insert v (L.neighborFinset v))ᶜ = {a,b,c} ∧
      L.Adj a b ∧ L.Adj a c ∧ ¬ L.Adj b c := by
  intro localNearBipartiteEightLink V _ hV L
  intro hL hbad v hv
  classical
  have hcard : (insert v (L.neighborFinset v))ᶜ.card = 3 := by
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hV, hv]
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ := card_eq_three.mp hcard
  have near (p q : V)
      (hpq : ∀ x y, x ∈ ({a,b,c} : Finset V) → y ∈ ({a,b,c} : Finset V) →
        L.Adj x y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) : False := by
    apply hbad
    apply nearBipartite_of_outside_edge_cover L hL v p q
    simpa only [hT] using hpq
  by_cases eab : L.Adj a b <;> by_cases eac : L.Adj a c <;> by_cases ebc : L.Adj b c
  · exact (triangle_false L hL eab ebc eac).elim
  · exact ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩
  · refine ⟨b,a,c,hab.symm,hbc,hac,?_,eab.symm,ebc,eac⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a b
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eac hxy).elim |
      exact (eac hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · refine ⟨c,a,b,hac.symm,hbc.symm,hab,?_,eac.symm,ebc.symm,eab⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near b c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near a a
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact (ebc hxy).elim | exact (ebc hxy.symm).elim


theorem nearBipartite_of_small_side :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (v : V) (p : V → Bool)
      (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y)
      (b : Bool) (hb : ((L.neighborFinset v).filter (fun z => p z = b)).card ≤ 1),
    localNearBipartiteEightLink L := by
  intro localNearBipartiteEightLink V _ L v
  intro p hp b hb
  classical
  letI : Nonempty V := ⟨v⟩
  obtain ⟨a,ha⟩ := card_le_one_iff_subset_singleton.mp hb
  let side (z : V) := if z = v then b else p z
  refine ⟨side,v,a,?_⟩
  intro x y hxy hs
  by_cases hx : x = v
  · subst x
    have hyv : y ≠ v := hxy.ne.symm
    have hpy : p y = b := by simpa [side,hyv] using hs.symm
    have hya : y = a := mem_singleton.mp (ha (mem_filter.mpr
      ⟨(L.mem_neighborFinset v y).mpr hxy,hpy⟩))
    exact Or.inl ⟨rfl,hya⟩
  · by_cases hy : y = v
    · subst y
      have hpx : p x = b := by simpa [side,hx] using hs
      have hxa : x = a := mem_singleton.mp (ha (mem_filter.mpr
        ⟨(L.mem_neighborFinset v x).mpr hxy.symm,hpx⟩))
      exact Or.inr ⟨hxa,rfl⟩
    · exact (hp x y hx hy hxy (by simpa [side,hx,hy] using hs)).elim

theorem balanced_of_not_near :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hbad : ¬ localNearBipartiteEightLink L) (v : V)
      (hv : L.degree v = 4) (p : V → Bool)
      (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y),
    ∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2 := by
  intro localNearBipartiteEightLink V _ L hbad
  intro v hv p hp
  classical
  have hlo (b : Bool) : 2 ≤ ((L.neighborFinset v).filter (fun z => p z = b)).card := by
    by_contra! h
    exact hbad (nearBipartite_of_small_side L v p hp b (by omega))
  have hsum : ((L.neighborFinset v).filter (fun z => p z = false)).card +
      ((L.neighborFinset v).filter (fun z => p z = true)).card = 4 := by
    have h := card_filter_add_card_filter_not (s := L.neighborFinset v) (fun z => p z = false)
    simpa [Bool.not_eq_false,card_neighborFinset_eq_degree,hv] using h
  intro b
  cases b <;> have hfalse := hlo false <;> have htrue := hlo true <;> omega


theorem path_complement_coloring {V : Type} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : (insert v (L.neighborFinset v))ᶜ = {a,b,c})
    (eab : L.Adj a b) (eac : L.Adj a c) (ebc : ¬ L.Adj b c) :
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ x, L.Adj v x → L.Adj a x → p x = false) ∧
      (∀ x, L.Adj v x → p x = false → ∀ z, z ≠ v → L.Adj x z → z = a) := by
  classical
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ≠ v ∧ ¬ L.Adj v z := by
    have h : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using h
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have casesT (z : V) (hzv : z ≠ v) (hzn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz : z ∈ (insert v (L.neighborFinset v))ᶜ := by
      simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using And.intro hzv hzn
    rw [hT] at hz
    simpa only [mem_insert,mem_singleton] using hz
  let p (z : V) : Bool := decide (z = a ∨ (L.Adj v z ∧ ¬ L.Adj a z))
  have cross (x z : V) (hx : L.Adj v x) (hzv : z ≠ v) (hzn : ¬ L.Adj v z)
      (hxz : L.Adj x z) : p x ≠ p z := by
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · simp [p,hxa,hxz.symm]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eab hxz.symm h
      simp [p,hx,hax,hab.symm,ob.2]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eac hxz.symm h
      simp [p,hx,hax,hac.symm,oc.2]
  refine ⟨p,?_,?_,?_⟩
  · intro x y hxv hyv hxy
    by_cases hx : L.Adj v x
    · by_cases hy : L.Adj v y
      · exact (triangle_false L hL hx hxy hy).elim
      · exact cross x y hx hyv hy hxy
    · by_cases hy : L.Adj v y
      · exact Ne.symm (cross y x hy hxv hx hxy.symm)
      · rcases casesT x hxv hx with rfl | rfl | rfl <;>
          rcases casesT y hyv hy with rfl | rfl | rfl
        all_goals first | exact (L.irrefl hxy).elim | exact (ebc hxy).elim |
          exact (ebc hxy.symm).elim | simp [p,oa.2,ob.2,oc.2,hab.symm,hac.symm]
  · intro x hx hax
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    simp [p,hxa,hax]
  · intro x hx hpx z hzv hxz
    have hax : L.Adj a x := by
      by_contra hn
      have : p x = true := by simp [p,hx,hn]
      rw [this] at hpx
      contradiction
    have hzn : ¬ L.Adj v z := fun h => triangle_false L hL hx hxz h
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · rfl
    · exact (triangle_false L hL eab hxz.symm hax).elim
    · exact (triangle_false L hL eac hxz.symm hax).elim

theorem degree_four_profile :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
      (hbad : ¬ localNearBipartiteEightLink L) (v : V) (hv : L.degree v = 4),
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w) := by
  intro localNearBipartiteEightLink V _ hV L
  intro hL hbad v hv
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,-,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  obtain ⟨leaf,hleafN⟩ := card_pos.mp (show 0 < ((L.neighborFinset v).filter (fun z => p z = false)).card by rw [hbal]; omega)
  obtain ⟨hleafN,hleafFalse⟩ := mem_filter.mp hleafN
  have hleafAdj := (L.mem_neighborFinset v leaf).mp hleafN
  have hav : a ≠ v := by
    have ha : a ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; simp
    intro h
    exact mem_compl.mp ha (mem_insert.mpr (Or.inl h))
  exact ⟨p,hp,hbal,leaf,a,hleafAdj,hav,hleaf leaf hleafAdj hleafFalse⟩

end DegreeEight

end EightLinkStructureSource


section Pair4CertSource


open Finset SimpleGraph

namespace Pair4Cert


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem boundaryChoice :
  let localBalanced (p : Fin 4 → Bool) : Prop :=
    ∀ c : Bool, (univ.filter fun i => p i = c).card = 2
  let localToggleAt (p : Fin 4 → Bool) (leaf : Fin 4) (toggle : Bool) (j : Fin 4) : Bool :=
    if toggle && (j == leaf) then !(p j) else p j
  ∀ (p q : Fin 4 → Bool) (leaf : Fin 4),
     localBalanced p → localBalanced q →
     ∃ toggle flip : Bool, ∀ j : Fin 4,
       ¬ (localToggleAt p leaf toggle j = p leaf ∧ (flip ^^ q j) = p leaf) := by
  intro localBalanced localToggleAt
  unfold localBalanced
  decide +kernel

private theorem xor_ne (t x y : Bool) (h : x ≠ y) : (t ^^ x) ≠ (t ^^ y) := by
  cases t <;> cases x <;> cases y <;> simp_all

private theorem balanced_xor :
  let localBalanced (p : Fin 4 → Bool) : Prop :=
    ∀ c : Bool, (univ.filter fun i => p i = c).card = 2
  ∀ (p : Fin 4 → Bool) (t : Bool) (h : localBalanced p),
    localBalanced (fun i => t ^^ p i) := by
  intro localBalanced p t h
  intro c
  cases t <;> cases c
  · simpa using h false
  · simpa using h true
  · simpa using h true
  · simpa using h false


theorem extends_pair4 :
  let localBalanced (p : Fin 4 → Bool) : Prop :=
    ∀ c : Bool, (univ.filter fun i => p i = c).card = 2
  let localToggleAt (p : Fin 4 → Bool) (leaf : Fin 4) (toggle : Bool) (j : Fin 4) : Bool :=
    if toggle && (j == leaf) then !(p j) else p j
  ∀ {V W : Type} [DecidableEq V]
      (L : SimpleGraph V) (R : SimpleGraph W)
      (cL : V → V → Bool) (cR : W → W → Bool)
      (symL : ∀ x y, cL x y = cL y x)
      (f : Fin 4 ↪ V) (g : Fin 4 ↪ W) (p : V → Bool) (q : W → Bool)
      (properL : ∀ x y, L.Adj x y → p x ≠ p y)
      (properR : ∀ x y, R.Adj x y → q x ≠ q y)
      (balanceL : localBalanced (p ∘ f)) (balanceR : localBalanced (q ∘ g))
      (leaf : ∃ i : Fin 4, ∃ w : V, ∀ x, L.Adj (f i) x → x = w),
    ∃ (dL : V → Bool) (dR : W → Bool) (common : Bool),
      (∀ x y, L.Adj x y → ¬ (dL x = cL x y ∧ dL y = cL x y)) ∧
      (∀ x y, R.Adj x y → ¬ (dR x = cR x y ∧ dR y = cR x y)) ∧
      (∀ i, ¬ (dL (f i) = common ∧ dR (g i) = common)) := by
  intro localBalanced localToggleAt V W _
  intro L R cL cR symL
  intro f g p q properL
  intro properR balanceL balanceR leaf
  obtain ⟨i,w,hleaf⟩ := leaf
  let s : Bool := p w == cL (f i) w
  let left (x : V) := s ^^ p x
  have hleft : ∀ x y, L.Adj x y → left x ≠ left y :=
    fun x y h => xor_ne s _ _ (properL x y h)
  have freedom : left w ≠ cL (f i) w := by
    change ((p w == cL (f i) w) ^^ p w) ≠ cL (f i) w
    cases p w <;> cases cL (f i) w <;> decide
  have leftBal : localBalanced (left ∘ f) := balanced_xor _ s balanceL
  obtain ⟨t,b,choose⟩ := boundaryChoice (left ∘ f) (q ∘ g) i leftBal balanceR
  let dL (x : V) := if t && decide (x = f i) then !(left x) else left x
  let dR (y : W) := b ^^ q y
  refine ⟨dL,dR,left (f i),?_,?_,?_⟩
  · intro x y hxy hbad
    by_cases hx : x = f i
    · subst x
      have hy : y = w := hleaf y hxy
      have hn : y ≠ f i := hxy.ne.symm
      have he : left y = cL (f i) y := by simpa [dL,hn] using hbad.2
      exact freedom (hy ▸ he)
    · by_cases hy : y = f i
      · subst y
        have hw : x = w := hleaf x hxy.symm
        have he : left x = cL (f i) x := by simpa [dL,hx,symL x (f i)] using hbad.1
        exact freedom (hw ▸ he)
      · apply hleft x y hxy
        exact (by simpa [dL,hx] using hbad.1 :
          left x = cL x y).trans (by simpa [dL,hy] using hbad.2 :
          left y = cL x y).symm
  · intro x y hxy hbad
    exact xor_ne b _ _ (properR x y hxy) (hbad.1.trans hbad.2.symm)
  · intro j
    simpa [localToggleAt,dL,dR,Function.comp_apply,f.injective.eq_iff,beq_iff_eq] using choose j

end Pair4Cert

end Pair4CertSource


section Pair4BridgeSource

open Finset SimpleGraph

namespace Pair4Cert


theorem ambient_pair4 :
  let localBalanced (p : Fin 4 → Bool) : Prop :=
    ∀ c : Bool, (univ.filter fun i => p i = c).card = 2
  let localClearTriangles {V : Type} (G : SimpleGraph V) (c : V → V → Bool) : Prop :=
    ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
      ¬ (c a b = k ∧ c a d = k ∧ c b d = k)
  let localFan {V : Type} (G : SimpleGraph V) (x y : V) :=
    {z : V // G.Adj x z ∧ z ≠ y}
  ∀ {V : Type}
      (G : SimpleGraph V) (x y : V) (hxy : G.Adj x y)
      (f : Fin 4 ↪ V) (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
      (p : localFan G x y → Bool) (q : localFan G y x → Bool)
      (properL : ∀ a b : localFan G x y, G.Adj a.val b.val → p a ≠ p b)
      (properR : ∀ a b : localFan G y x, G.Adj a.val b.val → q a ≠ q b)
      (balanceL : localBalanced fun i => p ⟨f i,
        ((boundary (f i)).mpr ⟨i,rfl⟩).1, ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩)
      (balanceR : localBalanced fun i => q ⟨f i,
        ((boundary (f i)).mpr ⟨i,rfl⟩).2, ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩)
      (leaf : ∃ i : Fin 4, ∃ w : localFan G x y,
        ∀ z : localFan G x y, G.Adj (f i) z.val → z = w)
      (c : V → V → Bool) (cs : ∀ a b, c a b = c b a)
      (old : ∀ a b d : V, a ≠ x → b ≠ x → d ≠ x →
        a ≠ y → b ≠ y → d ≠ y →
        G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
          ¬ (c a b = k ∧ c a d = k ∧ c b d = k)),
    ∃ d : V → V → Bool, (∀ a b, d a b = d b a) ∧ localClearTriangles G d := by
  intro localBalanced localClearTriangles localFan V G
  intro x y hxy f boundary
  intro p q properL properR balanceL
  intro balanceR leaf c cs old
  classical
  let L := G.induce {z : V | G.Adj x z ∧ z ≠ y}
  let R := G.induce {z : V | G.Adj y z ∧ z ≠ x}
  let fl : Fin 4 ↪ localFan G x y :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).1,
        ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  let fr : Fin 4 ↪ localFan G y x :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).2,
        ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  obtain ⟨l,r,b,hl,hr,hb⟩ := extends_pair4 L R
    (fun a b => c a.val b.val) (fun a b => c a.val b.val) (fun a b => cs a.val b.val)
    fl fr p q properL properR balanceL balanceR leaf
  let ll (a : V) := if h : G.Adj x a ∧ a ≠ y then l ⟨a,h⟩ else false
  let rr (a : V) := if h : G.Adj y a ∧ a ≠ x then r ⟨a,h⟩ else false
  let d (a z : V) := if (a = x ∧ z = y) ∨ (a = y ∧ z = x) then b
    else if a = x then ll z else if z = x then ll a
    else if a = y then rr z else if z = y then rr a else c a z
  have dxy : d x y = b := by simp [d]
  have symm : ∀ a z, d a z = d z a := by
    intro a z
    by_cases h₁ : a = x <;> by_cases h₂ : a = y <;>
      by_cases h₃ : z = x <;> by_cases h₄ : z = y <;>
      simp [d,h₁,h₂,h₃,h₄,cs a z]
  have ll_eq {z : V} (hz : G.Adj x z) (hzy : z ≠ y) : d x z = l ⟨z,hz,hzy⟩ := by
    simp [d,ll,hzy, hxy.ne, hz.ne.symm, hz]
  have rr_eq {z : V} (hz : G.Adj y z) (hzx : z ≠ x) : d y z = r ⟨z,hz,hzx⟩ := by
    simp [d,rr,hzx,hxy.ne.symm,hz.ne.symm,hz]
  have outside {a z : V} (ax : a ≠ x) (ay : a ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
      d a z = c a z := by simp [d,ax,ay,zx,zy]
  have mixedBoth {z : V} (hxz : G.Adj x z) (hyz : G.Adj y z) (k : Bool) :
      ¬ (d x y = k ∧ d x z = k ∧ d y z = k) := by
    obtain ⟨i,rfl⟩ := (boundary z).mp ⟨hxz,hyz⟩
    rw [dxy,ll_eq hxz hyz.ne.symm,rr_eq hyz hxz.ne.symm]
    rintro ⟨rfl,hl',hr'⟩
    exact hb i ⟨hl',hr'⟩
  have mixedX {a z : V} (ha : G.Adj x a) (hz : G.Adj x z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d x a = k ∧ d x z = k ∧ d a z = k) := by
    by_cases he : a = y
    · subst a
      exact mixedBoth hz haz k
    by_cases hf : z = y
    · subst z
      intro h
      exact mixedBoth ha haz.symm k ⟨h.2.1,h.1,(symm y a).trans h.2.2⟩
    rw [ll_eq ha he,ll_eq hz hf,outside ha.ne.symm he hz.ne.symm hf]
    intro h
    exact hl ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  have mixedY {a z : V} (ha : G.Adj y a) (hz : G.Adj y z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d y a = k ∧ d y z = k ∧ d a z = k) := by
    by_cases he : a = x
    · subst a
      intro h
      exact mixedBoth haz hz k ⟨(symm x y).trans h.1,h.2.2,h.2.1⟩
    by_cases hf : z = x
    · subst z
      intro h
      exact mixedBoth haz.symm ha k ⟨(symm x y).trans h.2.1,(symm x a).trans h.2.2,h.1⟩
    rw [rr_eq ha he,rr_eq hz hf,outside he ha.ne.symm hf hz.ne.symm]
    intro h
    exact hr ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  refine ⟨d,symm,?_⟩
  intro a z w haz haw hzw k h
  by_cases ha : a = x
  · subst a
    exact mixedX haz haw hzw k h
  by_cases hz : z = x
  · subst z
    exact mixedX haz.symm hzw haw k ⟨(symm x a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw : w = x
  · subst w
    exact mixedX haw.symm hzw.symm haz k ⟨(symm x a).trans h.2.1,(symm x z).trans h.2.2,h.1⟩
  by_cases ha' : a = y
  · subst a
    exact mixedY haz haw hzw k h
  by_cases hz' : z = y
  · subst z
    exact mixedY haz.symm hzw haw k ⟨(symm y a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw' : w = y
  · subst w
    exact mixedY haw.symm hzw.symm haz k ⟨(symm y a).trans h.2.1,(symm y z).trans h.2.2,h.1⟩
  rw [outside ha ha' hz hz',outside ha ha' hw hw',outside hz hz' hw hw'] at h
  exact old a z w ha hz hw ha' hz' hw' haz haw hzw k h

end Pair4Cert

end Pair4BridgeSource


section Pair4CoreSource


open Finset SimpleGraph
open scoped Classical

namespace Pair4Cert


theorem no_q4_of_profiles :
  let localTriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  let localBalanced (p : Fin 4 → Bool) : Prop :=
    ∀ c : Bool, (univ.filter fun i => p i = c).card = 2
  let localFan {V : Type} (G : SimpleGraph V) (x y : V) :=
    {z : V // G.Adj x z ∧ z ≠ y}
  let localFourProfile {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
    classical
    exact ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter fun x => p x = b).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w)
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y)
      (common : ((G.neighborFinset x).filter (G.Adj y)).card = 4)
      (px : localFourProfile (G.induce (G.neighborSet x)) ⟨y,hxy⟩)
      (py : localFourProfile (G.induce (G.neighborSet y)) ⟨x,hxy.symm⟩)
      (hbad : ¬ localTriangleEdgeColorable G)
      (hdel : localTriangleEdgeColorable (G.deleteEdges {s(x,y)})),
    False := by
  intro localTriangleEdgeColorable localBalanced localFan localFourProfile n
  intro G x y hxy common
  intro px py hbad hdel
  classical
  let K := (G.neighborFinset x).filter (G.Adj y)
  have Kcard : Fintype.card K = 4 := by
    rw [Fintype.card_coe]
    exact common
  let e := Fintype.equivFinOfCardEq Kcard
  let f : Fin 4 ↪ Fin n := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have fK (i : Fin 4) : f i ∈ K := (e.symm i).property
  have fmem (i : Fin 4) : G.Adj x (f i) ∧ G.Adj y (f i) := by
    have h := mem_filter.mp (fK i)
    exact ⟨(G.mem_neighborFinset _ _).mp h.1,h.2⟩
  have boundary (z : Fin n) : G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f := by
    constructor
    · intro h
      have hz : z ∈ K := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1,h.2⟩
      refine ⟨e ⟨z,hz⟩, ?_⟩
      change (e.symm (e ⟨z,hz⟩)).val = z
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i,rfl⟩
      exact fmem i
  obtain ⟨p,pok,pbal,a,w,ha,hw,hleaf⟩ := px
  obtain ⟨q,qok,qbal,_,_,_,_,_⟩ := py
  let P (a : localFan G x y) := p ⟨a.val,a.property.1⟩
  let Q (a : localFan G y x) := q ⟨a.val,a.property.1⟩
  have properL (a b : localFan G x y) (hab : G.Adj a.val b.val) : P a ≠ P b :=
    pok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have properR (a b : localFan G y x) (hab : G.Adj a.val b.val) : Q a ≠ Q b :=
    qok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have cardTransfer (x y : Fin n) (hxy : G.Adj x y) (p : G.neighborSet x → Bool)
      (fmem : ∀ i, G.Adj x (f i) ∧ G.Adj y (f i))
      (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
      (k : Bool) :
      ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card =
        (((G.induce (G.neighborSet x)).neighborFinset ⟨y,hxy⟩).filter
          fun z => p z = k).card := by
    refine card_bij (fun i _ => ⟨f i,(fmem i).1⟩) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mpr
        (fmem i).2, (mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact f.injective (congrArg (fun z : G.neighborSet x => z.val) hij)
    · intro z hz
      have hyz := ((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mp
        (mem_filter.mp hz).1
      obtain ⟨i,hi⟩ := (boundary z.val).mp ⟨z.property,hyz⟩
      have hz' : (⟨f i,(fmem i).1⟩ : G.neighborSet x) = z := Subtype.ext hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hz']; exact (mem_filter.mp hz).2⟩,hz'⟩
  have balanceL : localBalanced fun i => P ⟨f i, (fmem i).1,(fmem i).2.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card = 2
    exact (cardTransfer x y hxy p fmem boundary k).trans (pbal k)
  have balanceR : localBalanced fun i => Q ⟨f i, (fmem i).2,(fmem i).1.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => q ⟨f i,(fmem i).2⟩ = k).card = 2
    exact (cardTransfer y x hxy.symm q (fun i => (fmem i).symm)
      (fun _ => and_comm.trans (boundary _)) k).trans (qbal k)
  have leaf : ∃ i : Fin 4, ∃ w : localFan G x y,
      ∀ z : localFan G x y, G.Adj (f i) z.val → z = w := by
    obtain ⟨i,hi⟩ := (boundary a.val).mp ⟨a.property,ha⟩
    refine ⟨i,⟨w.val,w.property,fun h => hw (Subtype.ext h)⟩,?_⟩
    intro z hz
    apply Subtype.ext
    have fixed := hleaf ⟨z.val,z.property.1⟩
      (fun h => z.property.2 (congrArg Subtype.val h))
      (by rw [hi] at hz; exact hz)
    exact congrArg (fun z : G.neighborSet x => z.val) fixed
  obtain ⟨c,hcolor⟩ := (DegreeEight.triangleEdgeColorable_iff _).mp hdel
  let colors (a b : Fin n) := c s(a,b)
  have symmetric : ∀ a b, colors a b = colors b a := fun a b => by simp [colors,Sym2.eq_swap]
  have old (a b d : Fin n) (ax : a ≠ x) (bx : b ≠ x) (dx : d ≠ x)
      (ay : a ≠ y) (byy : b ≠ y) (dy : d ≠ y)
      (ab : G.Adj a b) (ad : G.Adj a d) (bd : G.Adj b d) (k : Bool) :
      ¬ (colors a b = k ∧ colors a d = k ∧ colors b d = k) := by
    have lift {u v : Fin n} (uX : u ≠ x) (uY : u ≠ y) (uv : G.Adj u v) :
        (G.deleteEdges {s(x,y)}).Adj u v := by
      apply deleteEdges_adj.mpr
      refine ⟨uv, ?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact uX rfl
      · exact uY rfl
    rintro ⟨cab,cad,cbd⟩
    exact hcolor ⟨lift ax ay ab,lift ax ay ad,lift bx byy bd,cab,cad,cbd⟩
  obtain ⟨d,ds,dgood⟩ := ambient_pair4 G x y hxy f boundary P Q properL properR
    balanceL balanceR leaf colors symmetric old
  apply hbad
  apply (DegreeEight.triangleEdgeColorable_iff _).mpr
  refine ⟨Sym2.lift ⟨d,ds⟩, ?_⟩
  intro a b z k m
  exact dgood a b z m.1 m.2.1 m.2.2.1 k ⟨m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2⟩

end Pair4Cert

end Pair4CoreSource

end

/- NineLinkPair -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Order64

private theorem cut_two_pairs :
    ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
      ∃ p : Fin 4 → Bool, p a ≠ p b ∧ p c ≠ p d ∧
        ∀ k : Bool, (univ.filter fun x => p x = k).card = 2 := by
  decide +kernel

private theorem balanced_cut_of_two_edges {V : Type} [Fintype V]
    (L : SimpleGraph V) (hV : Fintype.card V = 4) (he : L.edgeFinset.card = 2) :
    ∃ p : V → Bool, (∀ a b, L.Adj a b → p a ≠ p b) ∧
      ∀ k : Bool, (univ.filter fun x => p x = k).card = 2 := by
  classical
  obtain ⟨e,f,_,hedge⟩ := card_eq_two.mp he
  induction e using Sym2.inductionOn with
  | _ a b =>
  induction f using Sym2.inductionOn with
  | _ c d =>
    have ab : L.Adj a b := L.mem_edgeFinset.mp (show s(a,b) ∈ L.edgeFinset by simp [hedge])
    have cd : L.Adj c d := L.mem_edgeFinset.mp (show s(c,d) ∈ L.edgeFinset by simp [hedge])
    let equiv := Fintype.equivFinOfCardEq hV
    obtain ⟨p,hab,hcd,hcount⟩ := cut_two_pairs (equiv a) (equiv b) (equiv c) (equiv d)
      (fun h => ab.ne (equiv.injective h)) (fun h => cd.ne (equiv.injective h))
    refine ⟨p ∘ equiv, ?_, ?_⟩
    · intro x y h
      have xym : s(x,y) ∈ ({s(a,b),s(c,d)} : Finset (Sym2 V)) := hedge ▸ L.mem_edgeFinset.mpr h
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at xym
      rcases xym with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact hab
      · exact hab.symm
      · exact hcd
      · exact hcd.symm
    · intro k
      rw [← hcount k]
      refine card_bij (fun x _ => equiv x) ?_ (fun _ _ _ _ he => equiv.injective he) ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro y hy
        refine ⟨equiv.symm y, mem_filter.mpr ⟨mem_univ _,?_⟩, equiv.apply_symm_apply y⟩
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (mem_filter.mp hy).2

private theorem sum_adjacent_counts {V : Type} (L : SimpleGraph V) (S T : Finset V) :
    ∑ a ∈ S, (T.filter (L.Adj a)).card = ∑ b ∈ T, (S.filter (L.Adj b)).card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by simp [L.adj_comm a b]

private theorem induce_deg_of_finset {V : Type} [Fintype V]
    (L : SimpleGraph V) (Q : Finset V) (q : (Q : Set V)) :
    (L.induce (Q : Set V)).degree q = (Q.filter (L.Adj q.val)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun u _ => u.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro u hu
    exact mem_filter.mpr ⟨u.property, ((L.induce (Q : Set V)).mem_neighborFinset _ _).mp hu⟩
  · intro y hy
    refine ⟨⟨y,(mem_filter.mp hy).1⟩, ((L.induce (Q : Set V)).mem_neighborFinset _ _).mpr (mem_filter.mp hy).2,rfl⟩

theorem four_page_profile_of_nine_ten :
  let localFourProfile {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
    classical
    exact ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter fun x => p x = b).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hV : Fintype.card V = 9) (hTF : L.CliqueFree 3)
      (v : V) (hv : L.degree v = 4) (ho : ∀ x ≠ v, L.degree x = 2),
    localFourProfile L v := by
  intro localFourProfile V _ L hV
  intro hTF v hv ho
  classical
  let P := L.neighborFinset v
  let Q := (insert v P)ᶜ
  have hvP : v ∉ P := L.notMem_neighborFinset_self v
  have hvQ : v ∉ Q := fun h => mem_compl.mp h (mem_insert_self _ _)
  have dis : Disjoint P Q := Finset.disjoint_left.mpr
    (fun _ hp hq => mem_compl.mp hq (mem_insert_of_mem hp))
  have hP : P.card = 4 := (L.card_neighborFinset_eq_degree v).trans hv
  have hQ : Q.card = 4 := by
    change (insert v P)ᶜ.card = 4
    rw [card_compl,card_insert_of_notMem hvP,hP,hV]
  have hqv (x : V) (hx : x ∈ Q) : x ≠ v ∧ ¬ L.Adj v x := by
    have := mem_compl.mp hx
    exact ⟨fun e => this (mem_insert.mpr (Or.inl e)),
      fun h => this (mem_insert_of_mem ((L.mem_neighborFinset _ _).mpr h))⟩
  have hPart : P ∪ Q = univ.erase v := by
    ext x
    simp only [mem_union,mem_compl,mem_insert,mem_erase,mem_univ,and_true,Q]
    have h : x ∈ P → x ≠ v := fun hx e => hvP (e ▸ hx)
    tauto
  have part (x : V) :
      (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card +
        (if L.Adj x v then 1 else 0) = L.degree x := by
    have d : Disjoint (P.filter (L.Adj x)) (Q.filter (L.Adj x)) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint d,← filter_union,hPart]
    have hErase : (univ.erase v).filter (L.Adj x) = (L.neighborFinset x).erase v := by
      ext y
      simp only [mem_filter,mem_erase,mem_univ,and_true,mem_neighborFinset]
    rw [hErase,← card_neighborFinset_eq_degree]
    by_cases h : L.Adj x v
    · rw [if_pos h]
      exact card_erase_add_one ((L.mem_neighborFinset _ _).mpr h)
    · rw [if_neg h, add_zero,erase_eq_of_notMem (fun hv => h ((L.mem_neighborFinset _ _).mp hv))]
  have P_indep : ∀ x ∈ P, ∀ y ∈ P, ¬ L.Adj x y := by
    intro x hx y hy h
    exact DegreeEight.triangle_false L hTF
      ((L.mem_neighborFinset _ _).mp hx) h ((L.mem_neighborFinset _ _).mp hy)
  have pDegree (x : V) (hx : x ∈ P) : (Q.filter (L.Adj x)).card = 1 := by
    have p0 : (P.filter (L.Adj x)).card = 0 := card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun y hy => P_indep x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have h := part x
    rw [p0,if_pos ((L.mem_neighborFinset _ _).mp hx).symm,ho x (fun e => hvP (e ▸ hx))] at h
    omega
  have qDegree (x : V) (hx : x ∈ Q) :
      (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card = 2 := by
    have h := part x
    rw [if_neg (fun h => (hqv x hx).2 h.symm), add_zero,ho x (hqv x hx).1] at h
    exact h
  have cross : ∑ x ∈ Q, (P.filter (L.Adj x)).card = 4 := by
    rw [sum_adjacent_counts, sum_congr rfl pDegree, sum_const, Nat.nsmul_eq_mul,hP]
  have inner : ∑ x ∈ Q, (Q.filter (L.Adj x)).card = 4 := by
    have h := sum_congr rfl qDegree
    rw [sum_add_distrib,cross,sum_const,Nat.nsmul_eq_mul,hQ] at h
    omega
  let K := L.induce (Q : Set V)
  have hK : K.edgeFinset.card = 2 := by
    have h := K.sum_degrees_eq_twice_card_edges
    have sum := (sum_attach Q (fun x : V => (Q.filter (L.Adj x)).card)).trans inner
    change (∑ x : (Q : Set V), (Q.filter (L.Adj x.val)).card) = 4 at sum
    simp_rw [← induce_deg_of_finset L Q] at sum
    change (∑ x : (Q : Set V), (L.induce (Q : Set V)).degree x) = 4 at sum
    change (∑ x : (Q : Set V), (L.induce (Q : Set V)).degree x) = 2 * K.edgeFinset.card at h
    omega
  obtain ⟨pQ,hProper,hBalanced⟩ := balanced_cut_of_two_edges K
    ((Fintype.card_coe Q).trans hQ) hK
  let f (x : V) (hx : x ∈ P) := (card_eq_one.mp (pDegree x hx)).choose
  have fEq (x : V) (hx : x ∈ P) : Q.filter (L.Adj x) = {f x hx} :=
    (card_eq_one.mp (pDegree x hx)).choose_spec
  have fMem (x : V) (hx : x ∈ P) : f x hx ∈ Q.filter (L.Adj x) := by rw [fEq x hx]; simp
  let color (x : V) := if hx : x ∈ P then !(pQ ⟨f x hx,(mem_filter.mp (fMem x hx)).1⟩)
    else if hq : x ∈ Q then pQ ⟨x,hq⟩ else false
  have works (x y : V) (xv : x ≠ v) (yv : y ≠ v) (exy : L.Adj x y) : color x ≠ color y := by
    have cases (z : V) (hz : z ≠ v) : z ∈ P ∨ z ∈ Q := by
      rw [← mem_union,hPart]
      exact mem_erase.mpr ⟨hz,mem_univ _⟩
    have mix (a b : V) (ha : a ∈ P) (hb : b ∈ Q) (e : L.Adj a b) : color a ≠ color b := by
      have bn : b ∉ P := fun h => Finset.disjoint_left.mp dis h hb
      have hEq : b = f a ha := by
        have hn : b ∈ Q.filter (L.Adj a) := mem_filter.mpr ⟨hb,e⟩
        rw [fEq a ha] at hn
        exact mem_singleton.mp hn
      simp only [color,dif_pos ha,dif_neg bn,dif_pos hb]
      have eq : (⟨f a ha,(mem_filter.mp (fMem a ha)).1⟩ : (Q : Set V)) = ⟨b,hb⟩ :=
        Subtype.ext hEq.symm
      rw [eq]
      cases pQ ⟨b,hb⟩ <;> decide
    rcases cases x xv with xp | xq <;> rcases cases y yv with yp | yq
    · exact (P_indep x xp y yp exy).elim
    · exact mix x y xp yq exy
    · exact (mix y x yp xq exy.symm).symm
    · have noX : x ∉ P := fun h => Finset.disjoint_left.mp dis h xq
      have noY : y ∉ P := fun h => Finset.disjoint_left.mp dis h yq
      simpa only [color,dif_neg noX,dif_neg noY,dif_pos xq,dif_pos yq]
        using hProper ⟨x,xq⟩ ⟨y,yq⟩ exy
  have cardinalQ (b : Bool) : (Q.filter (fun x => color x = b)).card = 2 := by
    rw [← hBalanced b]
    refine card_bij (fun x hx => ⟨x,(mem_filter.mp hx).1⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · intro x hx
      have hq := (mem_filter.mp hx).1
      have nx : x ∉ P := fun h => Finset.disjoint_left.mp dis h hq
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [color,dif_neg nx,dif_pos hq] using (mem_filter.mp hx).2⟩
    · intro x hx
      have nx : x.val ∉ P := fun h => Finset.disjoint_left.mp dis h x.property
      exact ⟨x.val,mem_filter.mpr ⟨x.property,
        by
          have hQx : x.val ∈ Q := x.property
          simpa only [color,dif_neg nx, dif_pos hQx] using (mem_filter.mp hx).2⟩,Subtype.ext rfl⟩
  have balance : ∀ b : Bool, (P.filter (fun x => color x = b)).card = 2 := by
    let side (b : Bool) := (univ.erase v).filter (fun x => color x = b)
    have together (b : Bool) : side b = (P.filter (fun x => color x = b)) ∪ (Q.filter (fun x => color x = b)) := by
      rw [← filter_union, hPart]
    have degree_across (b : Bool) (x : V) (hx : x ∈ side b) :
        ((side (!b)).filter (L.Adj x)).card =
          if x ∈ P then 1 else 2 := by
      have hvx : x ≠ v := (mem_erase.mp (mem_filter.mp hx).1).1
      have sideEq : (side (!b)).filter (L.Adj x) = (L.neighborFinset x).erase v := by
        ext y
        simp only [side,mem_filter,mem_erase,mem_univ,and_true,mem_neighborFinset]
        constructor
        · rintro ⟨⟨hn,_⟩,adj⟩
          exact ⟨hn,adj⟩
        · rintro ⟨hn,adj⟩
          have hne : color y ≠ b := by
            intro he
            exact works x y hvx hn adj ((mem_filter.mp hx).2.trans he.symm)
          exact ⟨⟨hn,Bool.eq_not_of_ne hne⟩,adj⟩
      rw [sideEq]
      by_cases hp : x ∈ P
      · simp only [hp,if_pos]
        have deg := card_erase_add_one ((L.mem_neighborFinset _ _).mpr
          ((L.mem_neighborFinset _ _).mp hp).symm)
        rw [L.card_neighborFinset_eq_degree,ho x hvx] at deg
        omega
      · rw [if_neg hp]
        have hn : v ∉ L.neighborFinset x := fun h => hp ((L.mem_neighborFinset _ _).mpr
          ((L.mem_neighborFinset _ _).mp h).symm)
        rw [erase_eq_of_notMem hn,L.card_neighborFinset_eq_degree,ho x hvx]
    have sum_side (b : Bool) :
        ∑ x ∈ side b, ((side (!b)).filter (L.Adj x)).card =
          (P.filter (fun x => color x = b)).card + 4 := by
      rw [sum_congr rfl (degree_across b), together b, sum_union
        (dis.mono (filter_subset _ _) (filter_subset _ _))]
      have sP : (∑ x ∈ P.filter (fun x => color x = b), if x ∈ P then 1 else 2) =
          (P.filter (fun x => color x = b)).card := by
        rw [sum_congr rfl (fun x hx => if_pos (mem_filter.mp hx).1),sum_const,Nat.nsmul_eq_mul,mul_one]
      have sQ : (∑ x ∈ Q.filter (fun x => color x = b), if x ∈ P then 1 else 2) = 4 := by
        rw [sum_congr rfl (fun x hx => if_neg (fun hp => Finset.disjoint_left.mp dis hp
          (mem_filter.mp hx).1)),sum_const,Nat.nsmul_eq_mul,cardinalQ]
      rw [sP,sQ]
    have eq := sum_adjacent_counts L (side true) (side false)
    have h0 := sum_side false
    have h1 := sum_side true
    change (∑ x ∈ side false, ((side true).filter (L.Adj x)).card) =
      (P.filter (fun x => color x = false)).card + 4 at h0
    change (∑ x ∈ side true, ((side false).filter (L.Adj x)).card) =
      (P.filter (fun x => color x = true)).card + 4 at h1
    rw [h1,h0] at eq
    have total : (P.filter (fun x => color x = true)).card +
        (P.filter (fun x => color x = false)).card = 4 := by
      have disP : Disjoint (P.filter (fun x => color x = true))
          (P.filter (fun x => color x = false)) := Finset.disjoint_left.mpr
        (fun x hx hy => (by decide : true ≠ false) ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
      rw [← card_union_of_disjoint disP, ← filter_or]
      have all : P.filter (fun x => color x = true ∨ color x = false) = P := by
        ext x
        cases color x <;> simp
      rw [all,hP]
    intro b
    cases b <;> omega
  obtain ⟨leaf,hleaf⟩ := card_pos.mp (show 0 < P.card by omega)
  have qw := (mem_filter.mp (fMem leaf hleaf)).1
  refine ⟨color,works,balance,leaf,f leaf hleaf,(L.mem_neighborFinset _ _).mp hleaf,
    (hqv _ qw).1, ?_⟩
  intro z hz h
  have zn : ¬ L.Adj v z := fun e =>
    DegreeEight.triangle_false L hTF ((L.mem_neighborFinset _ _).mp hleaf) h e
  have zq : z ∈ Q := mem_compl.mpr (fun e => (mem_insert.mp e).elim hz
    (fun hp => zn ((L.mem_neighborFinset _ _).mp hp)))
  have hz' := mem_filter.mpr ⟨zq,h⟩
  rw [fEq leaf hleaf] at hz'
  exact mem_singleton.mp hz'


end Erdos151Order64

end

/- FullPair -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64

theorem prior_color_iff :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localTriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)),
    localTriangleEdgeColorable C ↔ localColorable (localTriangleEdges C) := by
  intro localTriangleEdges localColorable localTriangleEdgeColorable n C
  simp only [localTriangleEdgeColorable, DegreeEight.triangleEdgeColorable_iff]
  constructor
  · rintro ⟨col,proper⟩
    exact ⟨col,(Erdos151DegreeEight.good_iff_triangleColors _ _).mp
      (fun x y z xy xz yz k cx cy cz => proper ⟨xy,xz,yz,cx,cy,cz⟩)⟩
  · rintro ⟨col,good⟩
    have prop := (Erdos151DegreeEight.good_iff_triangleColors _ _).mpr good
    exact ⟨col, fun {x y z k} mono => prop x y z mono.1 mono.2.1 mono.2.2.1 k
      mono.2.2.2.1 mono.2.2.2.2.1 mono.2.2.2.2.2⟩

theorem deletion_colorable :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localTriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
    ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (e : Sym2 (Fin n)) (he : e ∈ C.edgeSet),
    localTriangleEdgeColorable (C.deleteEdges {e}) := by
  intro localTriangleEdges localColorable localTriangleEdgeColorable n C
  intro minimal e he
  apply (prior_color_iff _).mpr
  apply minimal
  apply lt_of_le_of_ne (deleteEdges_le _)
  intro eq
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : (C.deleteEdges {s(x,y)}).Adj x y := by rw [eq]; exact he
    exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)

theorem four_page_profile_at_eight :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFourProfile {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
    classical
    exact ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter fun x => p x = b).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w)
  ∀ {n : ℕ}
      (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      {v u : Fin n} (vu : C.Adj v u) (d8 : C.degree v = 8)
      (four : (localLink C v).degree ⟨u,vu⟩ = 4),
    localFourProfile (localLink C v) ⟨u,vu⟩ := by
  intro localTriangleEdges localColorable localLink localFourProfile n
  intro C hC bad minimal v
  intro u vu d8 four
  have near := (Erdos151DegreeEight.critical_link_conditions C hC bad minimal v (by omega)).2
  exact DegreeEight.degree_four_profile ((C.card_neighborSet_eq_degree v).trans d8) _
    (Erdos151DegreeEight.link_triangle_free hC v) near _ four

theorem no_four_page_between_eight_vertices :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ}
      (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      {v u : Fin n} (vu : C.Adj v u) (d8 : C.degree v = 8) (d8u : C.degree u = 8),
    (localLink C v).degree ⟨u,vu⟩ ≠ 4 := by
  intro localTriangleEdges localColorable localLink n C
  intro hC bad minimal v u
  intro vu d8 d8u
  intro four
  have fourU : (localLink C u).degree ⟨v,vu.symm⟩ = 4 :=
    (DegreeEight.link_degree_symm C vu).symm.trans four
  exact Pair4Cert.no_q4_of_profiles C vu ((DegreeEight.link_degree_eq_filter C v ⟨u,vu⟩).symm.trans four)
    (four_page_profile_at_eight C hC bad minimal vu d8 four)
    (four_page_profile_at_eight C hC bad minimal vu.symm d8u fourU)
    (fun h => bad ((prior_color_iff _).mp h)) (deletion_colorable C minimal _ vu)

theorem no_four_page_from_eight_to_full :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n : ℕ} (hn : 64 ≤ n)
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      {v u : Fin n} (vu : C.Adj v u) (d8 : C.degree v = 8) (full : G.degree u = 12),
    (localLink C v).degree ⟨u,vu⟩ ≠ 4 := by
  intro localTriangleEdges localColorable localLink localFree n
  intro hn G C hG hCG
  intro hmax hfree bad minimal v
  intro u vu d8 full
  classical
  by_cases d8u : C.degree u = 8
  · exact no_four_page_between_eight_vertices C (hG.anti hCG) bad minimal vu d8 d8u
  intro four
  have fourU : (localLink C u).degree ⟨v,vu.symm⟩ = 4 :=
    (DegreeEight.link_degree_symm C vu).symm.trans four
  have huPos := (C.degree_pos_iff_exists_adj u).mpr ⟨v,vu.symm⟩
  have crit := Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal
  obtain ⟨_,pages⟩ := Erdos151DegreeEight.dense_of_minimal C bad minimal
  have hp (a b : Fin n) (ab : C.Adj a b) :
      ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
    have h := (pages a b ab).trans (Erdos151DegreeEight.trianglePages_le_codegree C a b)
    change 1 < (univ.filter (fun z => C.Adj a z ∧ C.Adj b z)).card at h
    obtain ⟨w,hw,z,hz,ne⟩ := one_lt_card.mp h
    exact ⟨w,z,ne,(mem_filter.mp hw).2.1.symm,(mem_filter.mp hw).2.2.symm,
      (mem_filter.mp hz).2.1.symm,(mem_filter.mp hz).2.2.symm⟩
  have high : 9 ≤ C.degree u := by have := (crit u huPos).1; omega
  obtain ⟨d9,m10,_⟩ := high_full_has_only_full_core_neighbors hn G C hG hCG hmax
    (fun x hx => (crit x hx).1) hp hfree u full high (crit u huPos).2
  let L := localLink C u
  let x : C.neighborSet u := ⟨v,vu.symm⟩
  have size : Fintype.card (C.neighborSet u) = 9 := (C.card_neighborSet_eq_degree u).trans d9
  have hmin (z : C.neighborSet u) : 2 ≤ L.degree z := by
    change 2 ≤ (localLink C u).degree z
    rw [Erdos151DegreeEight.link_degree]
    obtain ⟨a,b,hab,ha,ha',hb,hb'⟩ := hp _ _ z.property
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm,ha'.symm⟩,
      b,mem_filter.mpr ⟨mem_univ _,hb.symm,hb'.symm⟩,hab⟩
  have hx4 : L.degree x = 4 := fourU
  have degrees := L.sum_degrees_eq_twice_card_edges
  change (∑ z : C.neighborSet u, L.degree z) = 2 * (localLink C u).edgeFinset.card at degrees
  rw [m10] at degrees
  have other (z : C.neighborSet u) (zx : z ≠ x) : L.degree z = 2 := by
    by_contra diff
    have approx : (∑ y : C.neighborSet u, (2 + (if y = x then 2 else 0) + if y = z then 1 else 0)) ≤
        ∑ y : C.neighborSet u, L.degree y := by
      apply sum_le_sum
      intro y _
      by_cases yx : y = x
      · subst y
        simp [zx.symm,hx4]
      · by_cases yz : y = z
        · subst y
          have hz := hmin z
          simp [zx]
          omega
        · simpa [yx,yz] using hmin y
    simp [sum_add_distrib,size] at approx
    omega
  exact Pair4Cert.no_q4_of_profiles C vu ((DegreeEight.link_degree_eq_filter C v ⟨u,vu⟩).symm.trans four)
    (four_page_profile_at_eight C (hG.anti hCG) bad minimal vu d8 four)
    (four_page_profile_of_nine_ten L size (Erdos151DegreeEight.link_triangle_free (hG.anti hCG) u)
      x hx4 other)
    (fun h => bad ((prior_color_iff _).mp h)) (deletion_colorable C minimal _ vu)


end Erdos151Order64

end

/- LinkGeometry -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Order64

theorem independent_degree_sum_le_edges {V : Type} [Fintype V]
    (L : SimpleGraph V) (S : Finset V) (indep : L.IsIndepSet (S : Set V)) :
    ∑ x ∈ S, L.degree x ≤ L.edgeFinset.card := by
  classical
  have disjoint : (S : Set V).PairwiseDisjoint (fun x => L.incidenceFinset x) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro edge xEdge yEdge
    have dx := (L.mem_incidenceFinset x edge).mp xEdge
    have dy := (L.mem_incidenceFinset y edge).mp yEdge
    induction edge using Sym2.inductionOn with
    | _ a b =>
      rw [L.mk'_mem_incidenceSet_iff] at dx dy
      rcases dx.2 with rfl | rfl <;> rcases dy.2 with rfl | rfl
      · exact ne rfl
      · exact indep hx hy ne dx.1
      · exact indep hx hy ne dx.1.symm
      · exact ne rfl
  have inc : S.biUnion (fun x => L.incidenceFinset x) ⊆ L.edgeFinset := by
    intro edge h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact L.mem_edgeFinset.mpr ((L.mem_incidenceFinset x edge).mp hx).1
  simp only [← card_incidenceFinset_eq_degree]
  rw [← card_biUnion disjoint]
  exact card_le_card inc

theorem at_most_two_degree_four_below_twelve :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hV : Fintype.card V = 8) (hTF : L.CliqueFree 3)
      (near : ¬ localNearBipartiteEightLink L) (edges : L.edgeFinset.card < 12),
    (univ.filter (fun x => L.degree x = 4)).card ≤ 2 := by
  intro localNearBipartiteEightLink V _ L hV
  intro hTF near edges
  classical
  let S := univ.filter fun x => L.degree x = 4
  have ind : L.IsIndepSet (S : Set V) := fun x hx y hy _ =>
    DegreeEight.not_adjacent_degree_four hV L hTF near x y
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have eq : (∑ x ∈ S, L.degree x) = S.card * 4 := by
    rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2),sum_const,Nat.nsmul_eq_mul]
  have h := independent_degree_sum_le_edges L S ind
  rw [eq] at h
  change S.card ≤ 2
  omega

theorem common_neighbors_of_two_degree_four :
  let localNearBipartiteEightLink {V : Type} (L : SimpleGraph V) : Prop :=
    ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  ∀ {V : Type} [Fintype V]
      (L : SimpleGraph V) (hV : Fintype.card V = 8) (hTF : L.CliqueFree 3)
      (near : ¬ localNearBipartiteEightLink L)
      {u v : V} (uv : u ≠ v) (du : L.degree u = 4) (dv : L.degree v = 4),
    let P := L.neighborFinset u ∩ L.neighborFinset v
    P.card = 2 ∧ ∀ z ∈ P, L.neighborFinset z = {u,v} := by
  intro localNearBipartiteEightLink V _ L hV
  intro hTF near u v uv
  intro du dv
  classical
  let U := L.neighborFinset u
  let V' := L.neighborFinset v
  let A := U ∪ V'
  let P := U ∩ V'
  let R := Aᶜ \ {u,v}
  have uvN := DegreeEight.not_adjacent_degree_four hV L hTF near u v du dv
  have uA : u ∉ A := by
    intro h
    exact (mem_union.mp h).elim (L.notMem_neighborFinset_self _) (fun h => uvN ((L.mem_neighborFinset _ _).mp h).symm)
  have vA : v ∉ A := by
    intro h
    exact (mem_union.mp h).elim (fun h => uvN ((L.mem_neighborFinset _ _).mp h)) (L.notMem_neighborFinset_self _)
  have hU : U.card = 4 := (L.card_neighborFinset_eq_degree u).trans du
  have hV' : V'.card = 4 := (L.card_neighborFinset_eq_degree v).trans dv
  have hA : A.card + P.card = 8 := by
    simpa [A,P,hU,hV'] using card_union_add_card_inter U V'
  have rest : R.card + 2 = P.card := by
    have sub : ({u,v} : Finset V) ⊆ Aᶜ :=
      insert_subset_iff.mpr ⟨mem_compl.mpr uA,singleton_subset_iff.mpr (mem_compl.mpr vA)⟩
    have h := card_sdiff_add_card_eq_card sub
    rw [card_pair uv, card_compl,hV] at h
    change R.card + 2 = 8 - A.card at h
    omega
  have top : P.card ≤ 4 := (card_le_card inter_subset_left).trans hU.le
  have sameSide {x y : V} (same : decide (x ∈ A) = decide (y ∈ A)) : x ∈ A ↔ y ∈ A := by
    exact decide_eq_decide.mp same
  have innerA {x y : V} (hx : x ∈ A) (hy : y ∈ A) (adj : L.Adj x y) :
      (x ∈ U \ V' ∧ y ∈ V' \ U) ∨ (x ∈ V' \ U ∧ y ∈ U \ V') := by
    have noUU : ¬ (x ∈ U ∧ y ∈ U) := fun h => DegreeEight.triangle_false L hTF
      ((L.mem_neighborFinset _ _).mp h.1) adj ((L.mem_neighborFinset _ _).mp h.2)
    have noVV : ¬ (x ∈ V' ∧ y ∈ V') := fun h => DegreeEight.triangle_false L hTF
      ((L.mem_neighborFinset _ _).mp h.1) adj ((L.mem_neighborFinset _ _).mp h.2)
    simp only [A,mem_union] at hx hy
    simp only [mem_sdiff]
    tauto
  have innerB {x y : V} (hx : x ∉ A) (hy : y ∉ A) (adj : L.Adj x y) : x ∈ R ∧ y ∈ R := by
    have away {a b : V} (hb : b ∉ A) (adj : L.Adj a b) : a ∉ ({u,v} : Finset V) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact hb (mem_union_left _ ((L.mem_neighborFinset _ _).mpr adj))
      · exact hb (mem_union_right _ ((L.mem_neighborFinset _ _).mpr adj))
    exact ⟨mem_sdiff.mpr ⟨mem_compl.mpr hx,away hy adj⟩,
      mem_sdiff.mpr ⟨mem_compl.mpr hy,away hx adj.symm⟩⟩
  have hP : P.card = 2 := by
    by_contra unequal
    apply near
    have a : (U \ V').card + P.card = 4 := (card_sdiff_add_card_inter U V').trans hU
    have b : (V' \ U).card + P.card = 4 := by
      rw [show P = V' ∩ U from inter_comm U V']
      exact (card_sdiff_add_card_inter V' U).trans hV'
    by_cases three : P.card = 3
    · have ua : (U \ V').card = 1 := by omega
      have vb : (V' \ U).card = 1 := by omega
      obtain ⟨p,hp⟩ := card_eq_one.mp ua
      obtain ⟨q,hq⟩ := card_eq_one.mp vb
      refine ⟨fun z => decide (z ∈ A),p,q,?_⟩
      intro x y adj same
      have same := sameSide same
      by_cases hx : x ∈ A
      · obtain hh | hh := innerA hx (same.mp hx) adj
        · exact Or.inl ⟨mem_singleton.mp (hp ▸ hh.1),mem_singleton.mp (hq ▸ hh.2)⟩
        · exact Or.inr ⟨mem_singleton.mp (hq ▸ hh.1),mem_singleton.mp (hp ▸ hh.2)⟩
      · have hh := innerB hx (fun hy => hx (same.mpr hy)) adj
        exact (adj.ne (card_le_one_iff.mp (show R.card ≤ 1 by omega) hh.1 hh.2)).elim
    · have four : P.card = 4 := by omega
      have utc : U = V' := by
        have h1 : P ⊆ U := inter_subset_left
        have h2 : P ⊆ V' := inter_subset_right
        have e1 := eq_of_subset_of_card_le h1 (by omega : U.card ≤ P.card)
        have e2 := eq_of_subset_of_card_le h2 (by omega : V'.card ≤ P.card)
        exact e1.symm.trans e2
      have two : R.card = 2 := by omega
      obtain ⟨p,q,pq,rEq⟩ := card_eq_two.mp two
      refine ⟨fun z => decide (z ∈ A),p,q,?_⟩
      intro x y adj same
      have same := sameSide same
      by_cases hx : x ∈ A
      · have hh := innerA hx (same.mp hx) adj
        simp [utc] at hh
      · obtain ⟨xr,yr⟩ := innerB hx (fun hy => hx (same.mpr hy)) adj
        rw [rEq] at xr yr
        simp only [mem_insert,mem_singleton] at xr yr
        rcases xr with rfl | rfl <;> rcases yr with rfl | rfl
        all_goals first | exact (adj.ne rfl).elim | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  refine ⟨hP,?_⟩
  intro z hz
  ext x
  have pz := mem_inter.mp hz
  constructor
  · intro hx
    by_contra no
    have xA : x ∈ A := by
      by_contra xn
      have hR : R = ∅ := card_eq_zero.mp (by omega)
      have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_compl.mpr xn,no⟩
      rw [hR] at hxR
      exact notMem_empty x hxR
    have hadj := (L.mem_neighborFinset _ _).mp hx
    have hxP := mem_union.mp xA
    exact hxP.elim
      (fun h => DegreeEight.triangle_false L hTF ((L.mem_neighborFinset _ _).mp pz.1)
        hadj ((L.mem_neighborFinset _ _).mp h))
      (fun h => DegreeEight.triangle_false L hTF ((L.mem_neighborFinset _ _).mp pz.2)
        hadj ((L.mem_neighborFinset _ _).mp h))
  · intro hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (L.mem_neighborFinset _ _).mpr ((L.mem_neighborFinset _ _).mp pz.1).symm
    · exact (L.mem_neighborFinset _ _).mpr ((L.mem_neighborFinset _ _).mp pz.2).symm


end Erdos151Order64

end

/- SaturatedFull64 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151PivotGraph Erdos151Sparse
open scoped Classical

namespace Erdos151Order64

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem full_cost_upper_with_noncore_saturation :
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12),
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  (∑ x ∈ X, ((S.filter (G.Adj x)).card +
    (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card + (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) + (∑ u ∈ T, (C.degree u - 8)) ≤ 264 := by
  have helper {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
      (hdeg : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (hd : G.degree v = 12) :
      let S := G.neighborFinset v
      let X := (insert v S)ᶜ
      let T := C.neighborFinset v
      (∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
        (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card + (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) + (∑ u ∈ T, (C.degree u - 8)) ≤ 264 := by
    classical
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    let T := C.neighborFinset v
    let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
    change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card + (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) + (∑ u ∈ T, (C.degree u - 8)) ≤ 264
    have hbcomm (a b : Fin n) : B a b ↔ B b a := by
      constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
    have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
        (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
    rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
    let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
    change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card + (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) + (∑ u ∈ T, (C.degree u - 8)) ≤ 264
    have hs : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
    have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
    have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
    have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
    have hmax (u : Fin n) (hu : u ∈ S) :
        (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
      let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
      have hsub : insert v U ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
        · rcases mem_union.mp hx with hx | hx <;>
            exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
      have hvS : v ∉ S := by simp [S]
      have hvU : v ∉ U := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hvX (mem_filter.mp h).1
        · exact hvS (mem_filter.mp h).1
      have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
      have h := card_le_card hsub
      rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
          G.card_neighborFinset_eq_degree] at h
      have := hdeg u
      omega
    have h20 (u : Fin n) (hu : u ∈ S) :
        f u + ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u)) ≤ 22 := by
      have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
        fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      have := card_le_card hsub
      have := hmax u hu
      have := hdeg u
      dsimp [f]
      omega
    have h13 (u : Fin n) (hu : u ∈ T) :
        f u + (if G.degree u < 12 then 2 else 0) + (C.degree u - 8) ≤ 15 := by
      have hvu := (C.mem_neighborFinset _ _).mp hu
      have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
        apply Finset.disjoint_left.mpr
        intro x hxu hx
        obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
        exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
      have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
        intro x hx
        rcases mem_union.mp hx with h | h
        · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
        · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
      have hcount' := card_le_card hsub'
      rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
      have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
      have := hcore u hpos
      have := hdeg u
      have := hmax u (hTS hu)
      dsimp [f]
      split_ifs <;> omega
    rw [←sum_sdiff hTS]
    have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
    have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
    have twocount : (∑ u ∈ T, if G.degree u < 12 then 2 else 0) =
        2 * (T.filter fun u => G.degree u < 12).card := by
      rw [←Finset.sum_filter]
      simp [Nat.mul_comm]
    rw [sum_add_distrib,sum_add_distrib,twocount] at h1
    rw [sum_add_distrib] at h2
    have htc := card_le_card hTS
    simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
    change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 12).card + (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) + (∑ u ∈ T, (C.degree u - 8)) ≤ 264
    omega

  exact @helper

theorem full_profile_retains_noncore_loss :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localAdjacentIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (G.Adj x)
  let localLoneIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
    S.filter (localLone G x)
  let localCost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
    (localAdjacentIn G S x).card + (localLoneIn G S x).card
  let localLoneOnly {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
    (localAdjacentIn G S x).card = 1 ∧ (localLoneIn G S x).card = 1
  ∀ {n : ℕ}
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hmax : ∀ u, G.degree u ≤ 12)
      (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (v : Fin n) (hfull : G.degree v = 12),
    let S := G.neighborFinset v
      let X := (insert v S)ᶜ
      let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
      let k := (X.filter (localLoneOnly G S)).card
      let p := (∑ u ∈ S \ C.neighborFinset v, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) +
      ∑ u ∈ C.neighborFinset v, (C.degree u - 8)
    k ≤ 12 ∧
        4 * (n - 13) + 2 * (localLink C v).edgeFinset.card + 7 * C.degree v + 2 * r + p ≤ 276 + k := by
  intro localLink localFree localLone localAdjacentIn localLoneIn
  intro localCost localLoneOnly n G C
  intro hG hCG hmax hcore htri
  intro hfree v hfull
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let r := (T.filter (fun u => G.degree u < 12)).card
  let k := (X.filter (localLoneOnly G S)).card
  let p := (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) +
    ∑ u ∈ T, (C.degree u - 8)
  change k ≤ 12 ∧ 4 * (n - 13) + 2 * (localLink C v).edgeFinset.card + 7 * C.degree v + 2 * r + p ≤ 276 + k
  have hS := neighborhood_free hG v
  have sc : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hfull
  have xc : X.card = n - 13 := by
    change (insert v S)ᶜ.card = n - 13
    rw [card_compl,card_insert_of_notMem (G.notMem_neighborFinset_self _),sc,Fintype.card_fin]
  have hdis : Disjoint S X := Finset.disjoint_left.mpr
    (fun _ hs hx => mem_compl.mp hx (mem_insert_of_mem hs))
  have maximum (U : Finset (Fin n)) (hU : localFree G U) : U.card ≤ S.card :=
    sc.symm ▸ hfree U hU
  have hk : k ≤ S.card := lone_only_card_le hG hS hdis maximum
  rw [sc] at hk
  have lower := sharpened_graph_count hG hS hdis maximum
  change 4 * X.card ≤ S.card + k + ∑ x ∈ X, localCost G S x at lower
  rw [xc,sc] at lower
  have cod (x : Fin n) : localCost G S x = ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
    unfold localCost localAdjacentIn localLoneIn
    apply congrArg₂ (· + ·)
    · apply congrArg Finset.card
      ext z
      simp only [mem_filter]
    · apply congrArg Finset.card
      ext z
      simp only [mem_filter]
      exact and_congr_right (fun _ => lone_equiv G x z)
  have up := full_cost_upper_with_noncore_saturation G C hCG hmax hcore htri v hfull
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * r +
      (∑ u ∈ S \ T, ((S.filter (G.Adj u)).card + 2 * (12 - G.degree u))) +
      (∑ u ∈ T, (C.degree u - 8)) ≤ 264 at up
  have up' :
      (∑ x ∈ X, ((S.filter (G.Adj x)).card +
        (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * r + p ≤ 264 := by
    simpa only [p, ← Nat.add_assoc] using up
  simp only [cod] at lower
  have sub : T ⊆ S := fun u hu =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hint : 2 * (localLink C v).edgeFinset.card ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    rw [link_sum_eq]
    refine (sum_le_sum (s := T) (fun u _ => card_le_card (fun z hz => ?_))).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    exact mem_filter.mpr ⟨sub (mem_filter.mp hz).1,hCG (mem_filter.mp hz).2⟩
  exact ⟨hk,by omega⟩

end Erdos151Order64

end

/- RankChargeArithmetic -/
section

namespace Erdos151Order64

theorem equality_without_high_pages (m r I p : ℕ)
    (budget : 2 * (m + r) + p ≤ 28)
    (mHi : m ≤ 12) (inc : I ≤ 3 * r + 2)
    (deg4Expense : I ≤ 3 * r + p) (tight : 2 * m + I = 24 + 3 * r) :
    m = 12 ∨ (m = 11 ∧ I = 3 * r + 2 ∧ 2 ≤ p ∧ r ≤ 2) := by
  omega

end Erdos151Order64

end

/- FullLinkAccounting -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64


theorem link_min_degree_two :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
      (v : Fin n) (u : C.neighborSet v),
    2 ≤ (localLink C v).degree u := by
  intro localLink n C htri v
  intro u
  classical
  rw [Erdos151DegreeEight.link_degree]
  obtain ⟨a,b,hab,ha,ha',hb,hb'⟩ := htri _ _ u.property
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha.symm,ha'.symm⟩,
    b,mem_filter.mpr ⟨mem_univ _,hb.symm,hb'.symm⟩,hab⟩

theorem neighbors_filter_card_le_of_subtype {n : ℕ} (C : SimpleGraph (Fin n))
    (v : Fin n) (p : Fin n → Prop) [DecidablePred p] :
    ((C.neighborFinset v).filter p).card =
      ((univ : Finset (C.neighborSet v)).filter (fun x => p x.val)).card := by
  classical
  refine card_bij (fun x hx => ⟨x,(C.mem_neighborFinset _ _).mp (mem_filter.mp hx).1⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  intro x hx
  exact ⟨x.val,mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr x.property,(mem_filter.mp hx).2⟩,
    Subtype.ext rfl⟩

theorem neighbor_not_full_iff :
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n))
      (hmax : ∀ u, G.degree u ≤ 12) {v u : Fin n} (adj : C.Adj v u),
    u ∉ localFullVertices G C ↔ G.degree u < 12 := by
  intro localFullVertices n G C hmax
  intro v u adj
  have hp : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,adj.symm⟩
  simp only [localFullVertices,mem_filter,mem_univ,true_and,hp]
  exact ⟨fun ne => lt_of_le_of_ne (hmax u) ne,fun h => h.ne⟩

theorem full_link_budget_order64 :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n : ℕ} (large : 64 ≤ n)
      (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (v : Fin n) (full : G.degree v = 12) (d8 : C.degree v = 8),
    let L := localLink C v
    let T := (C.neighborFinset v).filter (fun u => G.degree u < 12)
    let m := L.edgeFinset.card
    let r := T.card
    let I := ∑ u ∈ T, ((C.neighborFinset v).filter (C.Adj u)).card
    let p := ∑ u ∈ C.neighborFinset v, (C.degree u - 8)
    8 ≤ m ∧ m ≤ 12 ∧ 2 * (m + r) + p ≤ 28 ∧
    I ≤ 3 * r + 2 ∧ I ≤ 3 * r + p ∧
    (m = 12 → ∀ w, L.degree w = 3) ∧
    (m = 8 → I = 2 * r) := by
  intro localTriangleEdges localColorable localLink localFree n
  intro large G C hG hCG
  intro hmax hfree bad minimal v
  intro full d8
  classical
  dsimp only
  let L := localLink C v
  let N := C.neighborFinset v
  let T := N.filter (fun u => G.degree u < 12)
  let m := L.edgeFinset.card
  let r := T.card
  let I := ∑ u ∈ T, (N.filter (C.Adj u)).card
  let p := ∑ u ∈ N, (C.degree u - 8)
  let pts := (univ : Finset (C.neighborSet v)).filter (fun u => L.degree u = 4)
  let ptsNF := T.filter (fun u => (N.filter (C.Adj u)).card = 4)
  change 8 ≤ m ∧ m ≤ 12 ∧ 2 * (m + r) + p ≤ 28 ∧ I ≤ 3 * r + 2 ∧
    I ≤ 3 * r + p ∧ (m = 12 → ∀ w, L.degree w = 3) ∧ (m = 8 → I = 2 * r)
  have crit := Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal
  obtain ⟨_,pages⟩ := Erdos151DegreeEight.dense_of_minimal C bad minimal
  have htri (a b : Fin n) (ab : C.Adj a b) :
      ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
    have h := (pages a b ab).trans (Erdos151DegreeEight.trianglePages_le_codegree C a b)
    change 1 < (univ.filter (fun z => C.Adj a z ∧ C.Adj b z)).card at h
    obtain ⟨w,hw,z,hz,ne⟩ := one_lt_card.mp h
    exact ⟨w,z,ne,(mem_filter.mp hw).2.1.symm,(mem_filter.mp hw).2.2.symm,
      (mem_filter.mp hz).2.1.symm,(mem_filter.mp hz).2.2.symm⟩
  have sz : Fintype.card (C.neighborSet v) = 8 := (C.card_neighborSet_eq_degree v).trans d8
  have tf := Erdos151DegreeEight.link_triangle_free (hG.anti hCG) v
  have hn := (crit v (by omega)).2
  obtain ⟨mUpper,regular⟩ := Erdos151DegreeEight.link_profile L sz tf hn
  have bound := (full_profile_retains_noncore_loss G C hG hCG hmax
    (fun u hu => (crit u hu).1) htri hfree v full).2
  change m ≤ 12 at mUpper
  have hB : 2 * (m + r) + p ≤ 28 := by
    have hk := (full_profile_retains_noncore_loss G C hG hCG hmax
      (fun u hu => (crit u hu).1) htri hfree v full).1
    change _ ≤ _ at hk
    let extra := ∑ z ∈ G.neighborFinset v \ N,
      (((G.neighborFinset v).filter (G.Adj z)).card + 2 * (12 - G.degree z))
    change 4 * (n - 13) + 2*m + 7*C.degree v + 2*r + (extra + p) ≤ _ at bound
    omega
  have Lmin := link_min_degree_two C htri v
  have total := L.sum_degrees_eq_twice_card_edges
  change (∑ u : C.neighborSet v, L.degree u) = 2 * m at total
  have mlower : 8 ≤ m := by
    have q := sum_le_sum (s := univ) (fun w _ => Lmin w)
    rw [sum_const,Nat.nsmul_eq_mul,card_univ,sz,total] at q
    omega
  have degree4 (u : Fin n) (hu : u ∈ N)
      (hd : (N.filter (C.Adj u)).card = 4) :
      G.degree u < 12 ∧ 9 ≤ C.degree u := by
    have vu := (C.mem_neighborFinset _ _).mp hu
    have d4 : L.degree ⟨u,vu⟩ = 4 := (DegreeEight.link_degree_eq_filter C v ⟨u,vu⟩).trans hd
    have nofull : G.degree u ≠ 12 := fun hu =>
      no_four_page_from_eight_to_full large G C hG hCG hmax hfree bad minimal vu d8 hu d4
    have no8 : C.degree u ≠ 8 := fun hu =>
      no_four_page_between_eight_vertices C (hG.anti hCG) bad minimal vu d8 hu d4
    have pos := (C.degree_pos_iff_exists_adj u).mpr ⟨v,vu.symm⟩
    exact ⟨lt_of_le_of_ne (hmax u) nofull,by have := (crit u pos).1; omega⟩
  have pts_eq : ptsNF.card = pts.card := by
    let q (u : Fin n) := (N.filter (C.Adj u)).card = 4
    have NF : ptsNF = N.filter q := by
      ext x
      simp only [ptsNF,T,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(degree4 x h.1 h.2).1⟩,h.2⟩⟩
    rw [NF]
    have he := neighbors_filter_card_le_of_subtype C v q
    have em : ((univ : Finset (C.neighborSet v)).filter (fun x => q x.val)) = pts := by
      ext x
      simp only [pts,mem_filter,mem_univ,true_and,q]
      rw [DegreeEight.link_degree_eq_filter C v x]
    rwa [em] at he
  have pts_price : ptsNF.card ≤ p := by
    have sub : ptsNF ⊆ N := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
    calc
      _ = ∑ u ∈ ptsNF, 1 := by simp
      _ ≤ ∑ u ∈ ptsNF, (C.degree u - 8) := by
        apply sum_le_sum
        intro u hu
        have hh := (degree4 u (sub hu) (mem_filter.mp hu).2).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have pts_r : ptsNF.card ≤ r := card_le_card (filter_subset _ _)
  have isCubic (h12 : m = 12) : ∀ w, L.degree w = 3 := by
    rcases regular h12 with h | ⟨H,_,hcard,_,hm,_⟩
    · exact h
    · have eq : pts = H := by
        ext x
        simp [pts,hm x]
      have pc : ptsNF.card = 2 := pts_eq.trans ((congrArg card eq).trans hcard)
      omega
  have pts_le : ptsNF.card ≤ 2 := by
    by_cases yes : m = 12
    · have h : pts = ∅ := by
        ext x
        simp [pts,isCubic yes x]
      rw [pts_eq,h,card_empty]
      omega
    · rw [pts_eq]
      exact at_most_two_degree_four_below_twelve L sz tf hn (show m < 12 by omega)
  have bigI : I ≤ 3 * r + ptsNF.card := by
    have per (u : Fin n) (hu : u ∈ T) :
        (N.filter (C.Adj u)).card ≤ 3 + if (N.filter (C.Adj u)).card = 4 then 1 else 0 := by
      let x : C.neighborSet v := ⟨u,(C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1⟩
      have := DegreeEight.max_degree_four sz L tf hn x
      change (localLink C v).degree x ≤ 4 at this
      rw [DegreeEight.link_degree_eq_filter] at this
      change (N.filter (C.Adj u)).card ≤ 4 at this
      split_ifs <;> omega
    have sum := sum_le_sum per
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one] at sum
    exact sum.trans_eq (by change T.card * 3 + ptsNF.card = 3 * r + ptsNF.card; omega)
  have narrow (hm8 : m = 8) : I = 2 * r := by
    have all (w : C.neighborSet v) : L.degree w = 2 := by
      by_contra ne
      have smaller : ∑ u : C.neighborSet v, (2 + if u = w then 1 else 0) ≤
          ∑ u : C.neighborSet v, L.degree u := by
        apply sum_le_sum
        intro u _
        by_cases yes : u = w
        · subst u
          have lo := Lmin w
          change 2 ≤ L.degree w at lo
          simp
          omega
        · simpa [yes] using Lmin u
      simp [sum_add_distrib,sz,total,hm8] at smaller
    have h (u : Fin n) (hu : u ∈ T) : (N.filter (C.Adj u)).card = 2 := by
      let w : C.neighborSet v := ⟨u,(C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1⟩
      exact (DegreeEight.link_degree_eq_filter C v w).symm.trans (all w)
    rw [show I = ∑ u ∈ T, (N.filter (C.Adj u)).card by rfl, sum_congr rfl h,
      sum_const,Nat.nsmul_eq_mul]
    omega
  exact ⟨mlower,mUpper,hB,by omega,by omega,isCubic,narrow⟩


end Erdos151Order64

end

/- Nonfull64 -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open Erdos151Peeling Erdos151Slack Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

end Erdos151Order64

end

/- Threshold13Mixed -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151Order64

end Erdos151Order64

end

/- R3Ranks -/
section

open Finset SimpleGraph
open scoped Classical


set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_card_plus_deficit :
  ∀ {T : Type} (D : Finset T) (f : T → ℕ) (k : ℕ)
      (h : ∀ t ∈ D, f t = k ∨ f t = k+1),
  (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  have helper {T : Type} (D : Finset T) (f : T → ℕ) (k : ℕ)
      (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
      (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
    classical
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have hm := h i (mem_insert_self _ _)
      have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
      have hsum := ih hh
      have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
      rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_sum_incidence :
  ∀ {V T : Type} (A : Finset V) (D : Finset T)
      (r : V → T → Prop) [∀ v t, Decidable (r v t)],
  (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card := by
  have helper {V T : Type} (A : Finset V) (D : Finset T)
      (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
      (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_selected_edge_identity :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, C.degree a) + (h_Clique151Rank_crossEdges C A).card = 2*(h_Clique151Rank_selected C A).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, C.degree a) + (h_Clique151Rank_crossEdges C A).card = 2*(h_Clique151Rank_selected C A).card := by
    classical
    have hv (a : Fin n) (ha : a ∈ A) :
        C.degree a = ((h_Clique151Rank_selected C A).filter (fun e => a ∈ e)).card := by
      rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
      apply congrArg Finset.card
      ext e
      simp only [h_Clique151Rank_selected,mem_filter]
      constructor
      · intro ⟨he, hae⟩
        exact ⟨⟨he, a, ha, hae⟩, hae⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    rw [sum_congr rfl hv, Erdos151.Pack_Clique151Rank_sum_incidence A (h_Clique151Rank_selected C A) (fun a e => a ∈ e)]
    apply Erdos151.Pack_Clique151Rank_card_plus_deficit (h_Clique151Rank_selected C A) (fun e => (h_Clique151Rank_endsIn A e).card) 1
    intro e he
    obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
    have pos : 0 < (h_Clique151Rank_endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
    have sub : h_Clique151Rank_endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
    have hb := card_le_card sub
    rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
    omega

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_ends_of_edge :
  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  ∀ {n : ℕ} (A : Finset (Fin n)) {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b),
  (h_Clique151Rank_endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  have helper {n : ℕ} (A : Finset (Fin n)) {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
      (h_Clique151Rank_endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
    classical
    by_cases hb : b ∈ A
    · have heq : h_Clique151Rank_endsIn A s(a,b) = {a,b} := by
        ext v
        simp only [h_Clique151Rank_endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
        exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
      simp [heq,hb,hab]
    · have heq : h_Clique151Rank_endsIn A s(a,b) = {a} := by
        ext v
        simp only [h_Clique151Rank_endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
        exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
          fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
      simp [heq,hb]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_vertex_cross_card :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A),
  ((C.neighborFinset a).filter (· ∉ A)).card =
    ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
      ((C.neighborFinset a).filter (· ∉ A)).card =
        ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card := by
    classical
    let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
    have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
        (h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e) := by
      ext e
      constructor
      · intro hm
        obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
        obtain ⟨hnb,hba⟩ := mem_filter.mp hb
        have hab := (C.mem_neighborFinset a b).mp hnb
        have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
        have hs : s(a,b) ∈ h_Clique151Rank_selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (h_Clique151Rank_endsIn A s(a,b)).card = 1; rw [Erdos151.Pack_Clique151Rank_ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
      · intro h
        obtain ⟨hcross,hae⟩ := mem_filter.mp h
        obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
        obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
        have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
        have hb : b ∉ A := by intro hbin; change (h_Clique151Rank_endsIn A s(a,b)).card = 1 at hcard; rw [Erdos151.Pack_Clique151Rank_ends_of_edge A ha hab.ne, if_pos hbin] at hcard; omega
        exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
    exact (card_map _).symm.trans (congrArg Finset.card eqs)

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_crossing_sum_identity :
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (h_Clique151Rank_crossEdges C A).card := by
  let h_Clique151Rank_selected {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
    C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)

  let h_Clique151Rank_endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
    A.filter (fun a => a ∈ e)

  let h_Clique151Rank_crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
    (h_Clique151Rank_selected C A).filter (fun e => (h_Clique151Rank_endsIn A e).card = 1)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (h_Clique151Rank_crossEdges C A).card := by
    classical
    calc
      _ = ∑ a ∈ A, ((h_Clique151Rank_crossEdges C A).filter (fun e => a ∈ e)).card :=
        sum_congr rfl (Erdos151.Pack_Clique151Rank_vertex_cross_card C A)
      _ = ∑ e ∈ h_Clique151Rank_crossEdges C A, (h_Clique151Rank_endsIn A e).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
      _ = ∑ _e ∈ h_Clique151Rank_crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
      _ = _ := by simp

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_local_weight_sum :
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))),
  (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) =
    2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
    2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
      (∑ t ∈ T, h_Clique151Rank_triangleWeight A t) =
        2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
        2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
    classical
    simp only [h_Clique151Rank_triangleWeight,sum_add_distrib]
    rw [←sum_filter]
    simp [Nat.mul_comm]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_global_weight_sum :
  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
  (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
    6*(h_Clique151Rank_trHit C A).card := by
  let h_Clique151Rank_trHit {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)

  let h_Clique151Rank_triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

  have helper {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
        6*(h_Clique151Rank_trHit C A).card := by
    classical
    have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
        (h_Clique151Rank_trHit C A).filter (fun t => a ∈ t) := by
      ext t
      simp only [h_Clique151Rank_trHit,mem_filter]
      exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    have dbl : (∑ a ∈ A, ∑ t ∈ (h_Clique151Rank_trHit C A).filter (fun t => a ∈ t), h_Clique151Rank_triangleWeight A t) =
         ∑ t ∈ h_Clique151Rank_trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), h_Clique151Rank_triangleWeight A t :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
        (fun _ t => h_Clique151Rank_triangleWeight A t)
    calc
      _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
      _ = _ := dbl
      _ = ∑ _t ∈ h_Clique151Rank_trHit C A, 6 := by
        apply sum_congr rfl
        intro t ht
        have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
        obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
        have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
        have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
        have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
        rw [commute,hc] at ksum
        have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
        rcases kcases with hk|hk|hk
        · have hi : (A.filter (· ∈ t)).card = 3 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
        · have hi : (A.filter (· ∈ t)).card = 2 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
        · have hi : (A.filter (· ∈ t)).card = 1 := by omega
          simp [h_Clique151Rank_triangleWeight,hk,hi]
      _ = _ := by simp [Nat.mul_comm]

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_triangles_through_edge_card :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (a b : Fin n) (hab : C.Adj a b),
  (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter (fun t => b ∈ t)).card =
    ((C.neighborFinset a).filter (C.Adj b)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (a b : Fin n) (hab : C.Adj a b) :
      (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter (fun t => b ∈ t)).card =
        ((C.neighborFinset a).filter (C.Adj b)).card := by
    classical
    symm
    apply Finset.card_bij (fun z _ => ({a,b,z} : Finset (Fin n)))
    · intro z hz
      obtain ⟨hza, hzb⟩ := mem_filter.mp hz
      have haz := (C.mem_neighborFinset a z).mp hza
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr
        (C.is3Clique_triple_iff.mpr ⟨hab,haz,hzb⟩), by simp⟩, by simp⟩
    · intro x hx y hy hxy
      have hxa := ((C.mem_neighborFinset a x).mp (mem_filter.mp hx).1).ne.symm
      have hxb := (mem_filter.mp hx).2.ne.symm
      have hmem : x ∈ ({a,b,y} : Finset (Fin n)) := hxy ▸ (by simp)
      simpa [hxa,hxb] using hmem
    · intro t ht
      obtain ⟨hta,hbt⟩ := mem_filter.mp ht
      obtain ⟨htC,hat⟩ := mem_filter.mp hta
      have hcl := C.mem_cliqueFinset_iff.mp htC
      have hn : ¬ t ⊆ {a,b} := by
        intro hs
        have hc := card_le_card hs
        rw [hcl.2, card_pair hab.ne] at hc
        omega
      obtain ⟨z,hzt,hz⟩ := not_subset.mp hn
      have hza : z ≠ a := by intro h; apply hz; simp [h]
      have hzb : z ≠ b := by intro h; apply hz; simp [h]
      have haz := hcl.1 hat hzt hza.symm
      have hbz := hcl.1 hbt hzt hzb.symm
      refine ⟨z, mem_filter.mpr ⟨(C.mem_neighborFinset a z).mpr haz,hbz⟩, ?_⟩
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcl.2]
        exact (C.is3Clique_triple_iff.mpr ⟨hab,haz,hbz⟩).2.ge

  exact @helper

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
theorem Erdos151.Pack_Clique151Rank_outside_incidence_identity :
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A),
  (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), (t.filter (· ∉ A)).card) =
    ∑ u ∈ (C.neighborFinset a).filter (· ∉ A),
      ((C.neighborFinset a).filter (C.Adj u)).card := by
  have helper {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), (t.filter (· ∉ A)).card) =
        ∑ u ∈ (C.neighborFinset a).filter (· ∉ A),
          ((C.neighborFinset a).filter (C.Adj u)).card := by
    classical
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let B := (C.neighborFinset a).filter (· ∉ A)
    have heq (t : Finset (Fin n)) (ht : t ∈ T) :
        t.filter (· ∉ A) = B.filter (fun u => u ∈ t) := by
      obtain ⟨htC,hat⟩ := mem_filter.mp ht
      have hcl := (C.mem_cliqueFinset_iff.mp htC).1
      ext u
      simp only [B,mem_filter,C.mem_neighborFinset]
      constructor
      · intro ⟨hut,huA⟩
        exact ⟨⟨hcl hat hut (fun he => huA (he ▸ ha)),huA⟩,hut⟩
      · exact fun h => ⟨h.2,h.1.2⟩
    change (∑ t ∈ T, (t.filter (· ∉ A)).card) = _
    rw [sum_congr rfl (fun t ht => congrArg Finset.card (heq t ht))]
    have hdbl : (∑ u ∈ B, (T.filter (fun t => u ∈ t)).card) =
        ∑ t ∈ T, (B.filter (fun u => u ∈ t)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
    rw [← hdbl]
    apply sum_congr rfl
    intro u hu
    exact Erdos151.Pack_Clique151Rank_triangles_through_edge_card C a u ((C.mem_neighborFinset a u).mp (mem_filter.mp hu).1)

  exact @helper

end

/- RankIncidence -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Order64


theorem mem_internalEdges :
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  ∀ {V : Type} [Fintype V] {C : SimpleGraph V} {B : Finset V} {x y : V},
    s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B := by
  intro localInternalEdges V _ C B
  intro x y
  classical
  simp [localInternalEdges]

theorem edge_card_induce_eq_internal :
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  ∀ {V : Type} [Fintype V]
      (C : SimpleGraph V) (B : Finset V),
    (C.induce (B : Set V)).edgeFinset.card = (localInternalEdges C B).card := by
  intro localInternalEdges V _ C B
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  classical
  let f : (B : Set V) ↪ V := Function.Embedding.subtype _
  refine card_bij (fun e _ => f.sym2Map e) ?_ (fun _ _ _ _ h => f.sym2Map.injective h) ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : C.Adj x.val y.val := (C.induce (B : Set V)).mem_edgeFinset.mp he
      exact mem_internalEdges.mpr ⟨adj,x.property,y.property⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨adj,hx,hy⟩ := mem_internalEdges.mp he
      let x' : (B : Set V) := ⟨x,hx⟩
      let y' : (B : Set V) := ⟨y,hy⟩
      exact ⟨s(x',y'),(C.induce (B : Set V)).mem_edgeFinset.mpr adj,rfl⟩


theorem mem_edgePages_pair :
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  ∀ {V : Type} [Fintype V]
      {C : SimpleGraph V} {v x y : V},
    v ∈ localEdgePages C s(x,y) ↔ C.Adj v x ∧ C.Adj v y := by
  intro localEdgePages V _ C v
  intro x y
  classical
  simp only [localEdgePages,mem_filter,mem_univ,true_and,Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl),h y (Or.inr rfl)⟩
  · rintro ⟨vx,vy⟩ t (rfl | rfl) <;> assumption

theorem edgePages_card_link :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) {x y : Fin n}
      (xy : C.Adj x y),
    (localEdgePages C s(x,y)).card = (localLink C x).degree ⟨y,xy⟩ := by
  intro localLink localEdgePages n C x
  intro y xy
  have mem_edgePages_pair {V : Type} [Fintype V] {C : SimpleGraph V}
      {v x y : V} : v ∈ localEdgePages C s(x,y) ↔ C.Adj v x ∧ C.Adj v y :=
    Erdos151Order64.mem_edgePages_pair
  classical
  rw [Erdos151DegreeEight.link_degree]
  congr 1
  ext z
  change z ∈ localEdgePages C s(x,y) ↔ z ∈ univ.filter (fun v => C.Adj x v ∧ C.Adj y v)
  simp only [mem_edgePages_pair,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

theorem outside_edges_count :
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) (vA : v ∈ A),
    let R := localOutsideNeighbors C A v
    let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
    (T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card =
      (localInternalEdges C R).card := by
  intro localInternalEdges localOutsideNeighbors n C A
  intro v vA
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  classical
  dsimp only
  let R := localOutsideNeighbors C A v
  let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
  symm
  have hR (x : Fin n) : x ∈ R ↔ C.Adj v x ∧ x ∉ A := by
    simp [R,localOutsideNeighbors]
  have outTriple {a b : Fin n} (hx : a ∈ R) (hy : b ∈ R) :
      ({v,a,b} : Finset (Fin n)).filter (· ∉ A) = {a,b} := by
    ext z
    simp only [mem_filter, mem_insert, mem_singleton]
    have xa := (hR a).mp hx |>.2
    have ya := (hR b).mp hy |>.2
    constructor
    · rintro ⟨rfl | rfl | rfl,hn⟩
      · exact (hn vA).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl),xa⟩
      · exact ⟨Or.inr (Or.inr rfl),ya⟩
  have insert_mem {a b : Fin n} (ab : C.Adj a b) (ha : a ∈ R) (hb : b ∈ R) :
      ({v,a,b} : Finset (Fin n)) ∈ T.filter (fun t => (t.filter (· ∉ A)).card = 2) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr
      (is3Clique_triple_iff.mpr ⟨((hR a).mp ha).1,((hR b).mp hb).1,ab⟩),mem_insert_self _ _⟩,?_⟩
    rw [outTriple ha hb,card_pair ab.ne]
  refine card_bij (fun e _ => insert v e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ab,ha,hb⟩ := mem_internalEdges.mp he
      simpa only [Sym2.toFinset_mk_eq] using insert_mem ab ha hb
  · intro a ha b hb eq
    have avo (e : Sym2 (Fin n)) (he : e ∈ localInternalEdges C R) : v ∉ e.toFinset := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨_,hx,hy⟩ := mem_internalEdges.mp he
        simp only [Sym2.mem_toFinset,Sym2.mem_iff]
        exact fun h => h.elim
          (fun eq => ((hR x).mp hx).1.ne eq)
          (fun eq => ((hR y).mp hy).1.ne eq)
    have eraseEq : a.toFinset = b.toFinset := by
      have h := congrArg (fun S : Finset (Fin n) => S.erase v) eq
      simpa only [erase_insert (avo _ ha),erase_insert (avo _ hb)] using h
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, eraseEq]
  · intro t ht
    have tv : v ∈ t := (mem_filter.mp (mem_filter.mp ht).1).2
    have tri := C.mem_cliqueFinset_iff.mp (mem_filter.mp (mem_filter.mp ht).1).1
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (mem_filter.mp ht).2
    have ma : a ∈ t.filter (· ∉ A) := by rw [eq]; simp
    have mb : b ∈ t.filter (· ∉ A) := by rw [eq]; simp
    obtain ⟨at',aa⟩ := mem_filter.mp ma
    obtain ⟨bt',ba⟩ := mem_filter.mp mb
    have va : v ≠ a := fun e => aa (e ▸ vA)
    have vb : v ≠ b := fun e => ba (e ▸ vA)
    refine ⟨s(a,b),mem_internalEdges.mpr ⟨tri.1 at' bt' ab,
      (hR a).mpr ⟨tri.1 tv at' va,aa⟩,(hR b).mpr ⟨tri.1 tv bt' vb,ba⟩⟩,?_⟩
    apply eq_of_subset_of_card_le
    · simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
      exact ⟨tv,at',bt'⟩
    · simp [tri.2,Sym2.toFinset_mk_eq,va,vb,ab]

theorem local_rank_weight_eq :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localRankWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
      (v : Fin n) (vA : v ∈ A),
    let R := localOutsideNeighbors C A v
    let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
    (∑ t ∈ T, localRankWeight A t) =
      2 * (localLink C v).edgeFinset.card +
      (∑ u ∈ R, ((C.neighborFinset v).filter (C.Adj u)).card) +
      2 * (localInternalEdges C R).card := by
  intro localLink localInternalEdges localRankWeight localOutsideNeighbors n
  intro C A v vA
  classical
  dsimp only
  let T := (C.cliqueFinset 3).filter (fun t => v ∈ t)
  have linkEq : (localLink C v).edgeFinset.card = T.card := by
    have h := Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri C v
    change (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) = 2*T.card at h
    have sums : 2 * (localLink C v).edgeFinset.card =
        ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card :=
      link_sum_eq C v
    rw [← sums] at h
    omega
  have hweight := Erdos151.Pack_Clique151Rank_local_weight_sum A T
  change (∑ t ∈ T, localRankWeight A t) = 2*T.card +
    (∑ t ∈ T, (t.filter (· ∉ A)).card) +
    2 * (T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card at hweight
  have htotal := Erdos151.Pack_Clique151Rank_outside_incidence_identity C A v vA
  change (∑ t ∈ T, (t.filter (· ∉ A)).card) =
    ∑ u ∈ localOutsideNeighbors C A v, ((C.neighborFinset v).filter (C.Adj u)).card at htotal
  rw [← linkEq,htotal,outside_edges_count C A v vA] at hweight
  exact hweight


end Erdos151Order64

end

/- CapRank -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64

theorem cap_rank_pointwise :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localRankWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  ∀ {n : ℕ} (large : 64 ≤ n) (G C : SimpleGraph (Fin n))
      (hG : G.CliqueFree 4) (hCG : C ≤ G) (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (a : Fin n) (ha : a ∈ localFullVertices G C),
    let A := localFullVertices G C
    let t := ∑ s ∈ (C.cliqueFinset 3).filter (fun s => a ∈ s), localRankWeight A s
    let budget := 3 * C.degree a + 3 * (localOutsideNeighbors C A a).card +
      2 * (localInternalEdges C (localOutsideNeighbors C A a)).card
    t ≤ budget ∧ (t = budget → C.degree a = 8) := by
  intro localTriangleEdges localColorable localLink localFree localFullVertices
  intro localInternalEdges localRankWeight localOutsideNeighbors n large
  intro G C hG hCG hmax
  intro hfree bad minimal a ha
  classical
  dsimp only
  let A := localFullVertices G C
  let R := localOutsideNeighbors C A a
  let L := localLink C a
  let m := L.edgeFinset.card
  let r := R.card
  let N := C.neighborFinset a
  let I := ∑ u ∈ R, (N.filter (C.Adj u)).card
  let E := localInternalEdges C R
  let t := ∑ s ∈ (C.cliqueFinset 3).filter (fun s => a ∈ s), localRankWeight A s
  have tform : t = 2*m+I+2*E.card := local_rank_weight_eq C A a ha
  change t ≤ 3*C.degree a + 3*r + 2*E.card ∧
    (t = 3*C.degree a + 3*r + 2*E.card → C.degree a = 8)
  obtain ⟨_,apos,afull⟩ := mem_filter.mp ha
  have crit := Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal
  by_cases d8 : C.degree a = 8
  · have REq : R = (C.neighborFinset a).filter (fun u => G.degree u < 12) := by
      ext u
      simp only [R,localOutsideNeighbors,A,mem_filter]
      exact ⟨fun h => ⟨h.1,(neighbor_not_full_iff G C hmax
        ((C.mem_neighborFinset _ _).mp h.1)).mp h.2⟩,fun h =>
        ⟨h.1,(neighbor_not_full_iff G C hmax ((C.mem_neighborFinset _ _).mp h.1)).mpr h.2⟩⟩
    have budget := full_link_budget_order64 large G C hG hCG hmax hfree bad minimal a afull d8
    dsimp only at budget
    rw [← REq] at budget
    obtain ⟨_,mHi,_,iCap,_,cubic,_⟩ := budget
    change m ≤ 12 at mHi
    change I ≤ 3*r+2 at iCap
    have h : 2*m+I ≤ 24+3*r := by
      by_cases eq : m = 12
      · have pl (u : Fin n) (hu : u ∈ R) : (N.filter (C.Adj u)).card = 3 := by
          let z : C.neighborSet a := ⟨u,(C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1⟩
          exact (DegreeEight.link_degree_eq_filter C a z).symm.trans (cubic eq z)
        have iEq : I = 3*r := by
          change (∑ u ∈ R, (N.filter (C.Adj u)).card) = 3*r
          rw [sum_congr rfl pl,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
        omega
      · omega
    exact ⟨by omega,fun _ => d8⟩
  · have high : 9 ≤ C.degree a := by have := (crit a apos).1; omega
    obtain ⟨_,pages⟩ := Erdos151DegreeEight.dense_of_minimal C bad minimal
    have htri (v u : Fin n) (vu : C.Adj v u) :
        ∃ w z, w ≠ z ∧ C.Adj w v ∧ C.Adj w u ∧ C.Adj z v ∧ C.Adj z u := by
      have h := (pages v u vu).trans (Erdos151DegreeEight.trianglePages_le_codegree C v u)
      change 1 < (univ.filter (fun z => C.Adj v z ∧ C.Adj u z)).card at h
      obtain ⟨w,hw,z,hz,ne⟩ := one_lt_card.mp h
      exact ⟨w,z,ne,(mem_filter.mp hw).2.1.symm,(mem_filter.mp hw).2.2.symm,
        (mem_filter.mp hz).2.1.symm,(mem_filter.mp hz).2.2.symm⟩
    obtain ⟨d9,m10,full⟩ := high_full_has_only_full_core_neighbors large G C hG hCG hmax
      (fun u hu => (crit u hu).1) htri hfree a afull high (crit a apos).2
    have r0 : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨un,uf⟩ := mem_filter.mp hu
      have adj := (C.mem_neighborFinset _ _).mp un
      exact ((neighbor_not_full_iff G C hmax adj).mp uf).ne (full u adj)
    have i0 : I = 0 := by simp [I,r0]
    have rZero : r = 0 := by simp [r,r0]
    change m = 10 at m10
    exact ⟨by omega,by intro he; omega⟩

private theorem count_internal_edges_in_triangle :
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (A t : Finset (Fin n)) (cl : C.IsNClique 3 t),
    ((localInternalEdges C Aᶜ).filter (fun e => ∀ u ∈ e, u ∈ t)).card =
      (t.filter (· ∉ A)).card.choose 2 := by
  intro localInternalEdges n C A t
  intro cl
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  classical
  let R := t.filter (· ∉ A)
  have eq : (localInternalEdges C Aᶜ).filter (fun e => ∀ u ∈ e, u ∈ t) = localInternalEdges C R := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [R,mem_filter,mem_internalEdges,Sym2.mem_iff,mem_compl]
      constructor
      · rintro ⟨⟨adj,xn,yn⟩,hall⟩
        exact ⟨adj,⟨hall x (Or.inl rfl),xn⟩,⟨hall y (Or.inr rfl),yn⟩⟩
      · rintro ⟨adj,⟨hx,xn⟩,⟨hy,yn⟩⟩
        refine ⟨⟨adj,xn,yn⟩,?_⟩
        rintro z (rfl | rfl) <;> assumption
  have top : C.induce (R : Set (Fin n)) = ⊤ := by
    ext a b
    simp only [top_adj]
    exact ⟨fun h => h.ne,
      fun h => cl.1 (mem_filter.mp a.property).1 (mem_filter.mp b.property).1
        (fun he => h (Subtype.ext he))⟩
  have eTop : (C.induce (R : Set (Fin n))).edgeFinset = (⊤ : SimpleGraph (R : Set (Fin n))).edgeFinset := by
    ext e
    simp only [mem_edgeFinset,top]
  rw [eq,← edge_card_induce_eq_internal,eTop,card_edgeFinset_top_eq_card_choose_two]
  exact congrArg (fun n : ℕ => n.choose 2) (Fintype.card_coe R)

theorem pages_and_outside_triangles_count :
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)),
    let K := localInternalEdges C Aᶜ
    let whollyOutside := (C.cliqueFinset 3).filter (fun t => Disjoint t A)
    (∑ e ∈ K, (localEdgePages C e).card) =
      (∑ a ∈ A, (localInternalEdges C (localOutsideNeighbors C A a)).card) + 3 * whollyOutside.card := by
  intro localInternalEdges localOutsideNeighbors localEdgePages n C
  intro A
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  have mem_edgePages_pair {V : Type} [Fintype V] {C : SimpleGraph V}
      {v x y : V} : v ∈ localEdgePages C s(x,y) ↔ C.Adj v x ∧ C.Adj v y :=
    Erdos151Order64.mem_edgePages_pair
  classical
  dsimp only
  let K := localInternalEdges C Aᶜ
  let T := C.cliqueFinset 3
  let T2 := T.filter (fun t => (t.filter (· ∉ A)).card = 2)
  let T3 := T.filter (fun t => Disjoint t A)
  change (∑ e ∈ K, (localEdgePages C e).card) =
    (∑ a ∈ A, (localInternalEdges C (localOutsideNeighbors C A a)).card) + 3*T3.card
  have eqPages (e : Sym2 (Fin n)) (he : e ∈ K) :
      (localEdgePages C e).card = (T.filter (fun t => ∀ u ∈ e, u ∈ t)).card := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab := (mem_internalEdges.mp he).1
      have left : localEdgePages C s(a,b) = (C.neighborFinset a).filter (C.Adj b) := by
        ext u
        simp only [mem_edgePages_pair,mem_filter,mem_neighborFinset]
        exact ⟨fun ⟨h,h'⟩ => ⟨h.symm,h'.symm⟩,fun ⟨h,h'⟩ => ⟨h.symm,h'.symm⟩⟩
      rw [left,← Erdos151.Pack_Clique151Rank_triangles_through_edge_card C a b ab]
      congr 1
      ext t
      simp only [T,mem_filter,Sym2.mem_iff]
      constructor
      · rintro ⟨⟨ht,ha⟩,hb⟩
        refine ⟨ht,?_⟩
        rintro u (rfl | rfl) <;> assumption
      · rintro ⟨ht,h⟩
        exact ⟨⟨ht,h a (Or.inl rfl)⟩,h b (Or.inr rfl)⟩
  have dsum :
      (∑ e ∈ K, (localEdgePages C e).card) =
        ∑ t ∈ T, (t.filter (· ∉ A)).card.choose 2 := by
    rw [sum_congr rfl eqPages]
    have dq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K) (t := T)
      (fun (e : Sym2 (Fin n)) (t : Finset (Fin n)) => ∀ u ∈ e, u ∈ t)
    change (∑ e ∈ K, (T.filter (fun t => ∀ u ∈ e, u ∈ t)).card) =
      ∑ t ∈ T, (K.filter (fun e => ∀ u ∈ e, u ∈ t)).card at dq
    rw [dq]
    exact sum_congr rfl (fun t ht => count_internal_edges_in_triangle C A t
      (C.mem_cliqueFinset_iff.mp ht))
  have part (t : Finset (Fin n)) (ht : t ∈ T) :
      (t.filter (· ∉ A)).card = 3 ↔ Disjoint t A := by
    have sz := (C.mem_cliqueFinset_iff.mp ht).2
    constructor
    · intro tc
      have eq : t.filter (· ∉ A) = t :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      exact Finset.disjoint_left.mpr fun w hw wa => by
        have h : w ∈ t.filter (· ∉ A) := eq.symm ▸ hw
        exact (mem_filter.mp h).2 wa
    · intro dj
      have eq : t.filter (· ∉ A) = t := by
        ext w
        simp only [mem_filter]
        exact ⟨fun h => h.1,fun h => ⟨h,fun ha => Finset.disjoint_left.mp dj h ha⟩⟩
      rwa [eq]
  have byType : (∑ t ∈ T, (t.filter (· ∉ A)).card.choose 2) = T2.card + 3*T3.card := by
    have per (t : Finset (Fin n)) (ht : t ∈ T) :
        (t.filter (· ∉ A)).card.choose 2 =
          (if (t.filter (· ∉ A)).card = 2 then 1 else 0) +
          if Disjoint t A then 3 else 0 := by
      have sz := (C.mem_cliqueFinset_iff.mp ht).2
      have small := card_le_card (filter_subset (· ∉ A) t)
      rw [sz] at small
      by_cases h : Disjoint t A
      · rw [if_pos h,(part t ht).mpr h]
        decide
      · have not3 := fun he => h ((part t ht).mp he)
        rw [if_neg h]
        interval_cases (t.filter (· ∉ A)).card <;> first | decide | contradiction
    rw [sum_congr rfl per,sum_add_distrib,←card_filter,←sum_filter,sum_const,Nat.nsmul_eq_mul]
    simp [T2,T3,Nat.mul_comm]
  have oneFull : (∑ a ∈ A, (localInternalEdges C (localOutsideNeighbors C A a)).card) = T2.card := by
    have xEq (a : Fin n) (ha : a ∈ A) :
        (localInternalEdges C (localOutsideNeighbors C A a)).card = (T2.filter (fun t => a ∈ t)).card := by
      rw [← outside_edges_count C A a ha]
      congr 1
      ext t
      simp [T2,T,and_assoc,and_comm]
    rw [sum_congr rfl xEq]
    have dq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := T2)
      (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
    change (∑ a ∈ A, (T2.filter (fun t => a ∈ t)).card) =
      ∑ t ∈ T2, (A.filter (fun a => a ∈ t)).card at dq
    rw [dq]
    have single (t : Finset (Fin n)) (ht : t ∈ T2) : (A.filter (fun a => a ∈ t)).card = 1 := by
      obtain ⟨htT,hout⟩ := mem_filter.mp ht
      have sz := (C.mem_cliqueFinset_iff.mp htT).2
      have sum := card_filter_add_card_filter_not (s := t) (fun a => a ∈ A)
      have swap : t.filter (fun a => a ∈ A) = A.filter (fun a => a ∈ t) := by
        ext x
        simp [and_comm]
      rw [swap,sz,hout] at sum
      omega
    rw [sum_congr rfl single,sum_const,Nat.nsmul_eq_mul,mul_one]
  rw [dsum,byType,oneFull]

theorem full_rank_saturation_of_page_cap :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localRankWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  ∀ {n : ℕ} (large : 64 ≤ n) (G C : SimpleGraph (Fin n))
      (hG : G.CliqueFree 4) (hCG : C ≤ G) (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (cap : ∀ e ∈ localInternalEdges C (localFullVertices G C)ᶜ, (localEdgePages C e).card ≤ 3),
    let A := localFullVertices G C
    C.edgeFinset.card = (C.cliqueFinset 3).card ∧
    (∀ e ∈ localInternalEdges C Aᶜ, (localEdgePages C e).card = 3) ∧
    ∀ a ∈ A, C.degree a = 8 ∧
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), localRankWeight A t) =
      24 + 3*(localOutsideNeighbors C A a).card + 2*(localInternalEdges C (localOutsideNeighbors C A a)).card := by
  intro localTriangleEdges localColorable localFree localFullVertices localInternalEdges
  intro localRankWeight localOutsideNeighbors localEdgePages n large
  intro G C hG hCG hmax
  intro hfree bad minimal cap
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  classical
  dsimp only
  let A := localFullVertices G C
  let K := localInternalEdges C Aᶜ
  let J := C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
  let hit := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
  let miss := (C.cliqueFinset 3).filter (fun t => Disjoint t A)
  let lhs (a : Fin n) := ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), localRankWeight A t
  let rhs (a : Fin n) := 3 * C.degree a + 3 * (localOutsideNeighbors C A a).card +
    2 * (localInternalEdges C (localOutsideNeighbors C A a)).card
  obtain ⟨density,_⟩ := Erdos151DegreeEight.dense_of_minimal C bad minimal
  have part : J.card + K.card = C.edgeFinset.card := by
    have alt : K = C.edgeFinset.filter (fun e => ¬ ∃ a ∈ A, a ∈ e) := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [K,mem_internalEdges,mem_compl,mem_filter,Sym2.mem_iff,mem_edgeFinset]
        constructor
        · rintro ⟨ab,na,nb⟩
          exact ⟨ab,fun ⟨x,hx,h⟩ => h.elim (fun e => na (e ▸ hx)) (fun e => nb (e ▸ hx))⟩
        · rintro ⟨ab,hn⟩
          exact ⟨ab,fun h => hn ⟨a,h,Or.inl rfl⟩,fun h => hn ⟨b,h,Or.inr rfl⟩⟩
    rw [alt]
    exact card_filter_add_card_filter_not (s := C.edgeFinset) _
  have tPart : miss.card + hit.card = (C.cliqueFinset 3).card :=
    card_filter_add_card_filter_not _
  have ls : ∑ a ∈ A, lhs a = 6*hit.card := Erdos151.Pack_Clique151Rank_global_weight_sum C A
  have wsum := pages_and_outside_triangles_count C A
  change (∑ e ∈ K, (localEdgePages C e).card) =
    (∑ a ∈ A, (localInternalEdges C (localOutsideNeighbors C A a)).card) + 3*miss.card at wsum
  let b := ∑ a ∈ A, (localInternalEdges C (localOutsideNeighbors C A a)).card
  change (∑ e ∈ K, (localEdgePages C e).card) = b + 3*miss.card at wsum
  have rs : ∑ a ∈ A, rhs a = 6*J.card + 2*b := by
    have sel := Erdos151.Pack_Clique151Rank_selected_edge_identity C A
    rw [← Erdos151.Pack_Clique151Rank_crossing_sum_identity C A] at sel
    change (∑ a ∈ A, C.degree a) + (∑ a ∈ A, (localOutsideNeighbors C A a).card) = 2*J.card at sel
    dsimp only [rhs]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
    change _ + _ + 2*b = 6*J.card + 2*b
    omega
  have point (a : Fin n) (ha : a ∈ A) : lhs a ≤ rhs a :=
    (cap_rank_pointwise large G C hG hCG hmax hfree bad minimal a ha).1
  have ple := sum_le_sum point
  rw [ls,rs] at ple
  have kle := sum_le_sum (s := K) (fun e he => cap e he)
  rw [sum_const,Nat.nsmul_eq_mul,wsum] at kle
  have deq : C.edgeFinset.card = (C.cliqueFinset 3).card := by omega
  have strictB (e : Sym2 (Fin n)) (he : e ∈ K) : (localEdgePages C e).card = 3 := by
    by_contra neq
    have small := sum_lt_sum (s := K) (fun e he => cap e he)
      ⟨e,he,lt_of_le_of_ne (cap e he) neq⟩
    rw [sum_const,Nat.nsmul_eq_mul,wsum] at small
    omega
  have strictA (a : Fin n) (ha : a ∈ A) : lhs a = rhs a := by
    by_contra neq
    have small := sum_lt_sum point ⟨a,ha,lt_of_le_of_ne (point a ha) neq⟩
    rw [ls,rs] at small
    omega
  refine ⟨deq,strictB,?_⟩
  intro a ha
  have ad8 := (cap_rank_pointwise large G C hG hCG hmax hfree bad minimal a ha).2 (strictA a ha)
  exact ⟨ad8,by simpa [lhs,rhs,ad8] using strictA a ha⟩


end Erdos151Order64

end

/- FullShape -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64


theorem bookDegree_comm :
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n),
    localBookDegree C u v = localBookDegree C v u := by
  intro localEdgePages localBookDegree n C u
  intro v
  simp only [localBookDegree]; rw [Sym2.eq_swap]

theorem bookDegree_eq_local :
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) {u v : Fin n}
      (uv : C.Adj u v),
    localBookDegree C u v = ((C.neighborFinset u).filter (C.Adj v)).card := by
  intro localEdgePages localBookDegree n C u
  intro v uv
  exact 
    (edgePages_card_link C uv).trans (DegreeEight.link_degree_eq_filter C u ⟨v,uv⟩)

theorem full_link_shape_at_saturation :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localRankWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
    2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  ∀ {n : ℕ} (large : 64 ≤ n) (G C : SimpleGraph (Fin n))
      (hG : G.CliqueFree 4) (hCG : C ≤ G) (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (a : Fin n) (ha : a ∈ localFullVertices G C) (d8 : C.degree a = 8)
      (equal : (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), localRankWeight (localFullVertices G C) t) =
        24 + 3*(localOutsideNeighbors C (localFullVertices G C) a).card +
          2*(localInternalEdges C (localOutsideNeighbors C (localFullVertices G C) a)).card),
    (∀ u, C.Adj a u → localBookDegree C a u = 3) ∨
      ∃ u v, u ≠ v ∧ localOutsideNeighbors C (localFullVertices G C) a = {u,v} ∧
        localBookDegree C a u = 4 ∧ localBookDegree C a v = 4 ∧
        C.degree u = 9 ∧ C.degree v = 9 := by
  intro localTriangleEdges localColorable localLink localFree localFullVertices
  intro localInternalEdges localRankWeight localOutsideNeighbors localEdgePages localBookDegree
  intro n large G C hG
  intro hCG hmax hfree bad minimal
  intro a ha d8 equal
  have bookDegree_eq_local {m : ℕ} (C : SimpleGraph (Fin m)) {u v : Fin m}
      (uv : C.Adj u v) :
      localBookDegree C u v = ((C.neighborFinset u).filter (C.Adj v)).card :=
    Erdos151Order64.bookDegree_eq_local C uv
  classical
  let A := localFullVertices G C
  let N := C.neighborFinset a
  let R := localOutsideNeighbors C A a
  let L := localLink C a
  let m := L.edgeFinset.card
  let r := R.card
  let I := ∑ u ∈ R, (N.filter (C.Adj u)).card
  let p := ∑ u ∈ N, (C.degree u - 8)
  let e := (localInternalEdges C R).card
  have fw := (mem_filter.mp ha).2.2
  have REq : R = N.filter (fun u => G.degree u < 12) := by
    ext u
    simp only [R,localOutsideNeighbors,A,N,mem_filter]
    exact ⟨fun h => ⟨h.1,(neighbor_not_full_iff G C hmax ((C.mem_neighborFinset _ _).mp h.1)).mp h.2⟩,
      fun h => ⟨h.1,(neighbor_not_full_iff G C hmax ((C.mem_neighborFinset _ _).mp h.1)).mpr h.2⟩⟩
  have data := full_link_budget_order64 large G C hG hCG hmax hfree bad minimal a fw d8
  dsimp only at data
  rw [← REq] at data
  obtain ⟨_,hm,cap,inc,incP,cubic,_⟩ := data
  change m ≤ 12 at hm
  change 2*(m+r)+p ≤ 28 at cap
  change I ≤ 3*r+2 at inc
  change I ≤ 3*r+p at incP
  have sum := local_rank_weight_eq C A a ha
  change (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), localRankWeight A t) = 2*m+I+2*e at sum
  rw [equal] at sum
  change 24+3*r+2*e = 2*m+I+2*e at sum
  obtain hm12 | ⟨hm11,iexact,p2,r2⟩ :=
    equality_without_high_pages m r I p cap hm inc incP (by omega)
  · exact Or.inl fun u au => (edgePages_card_link C au).trans (cubic hm12 ⟨u,au⟩)
  · have sz : Fintype.card (C.neighborSet a) = 8 :=
      (C.card_neighborSet_eq_degree a).trans d8
    have tf := Erdos151DegreeEight.link_triangle_free (hG.anti hCG) a
    have hn := (Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal a
      (by omega)).2
    have ub (v : Fin n) (hv : v ∈ R) : (N.filter (C.Adj v)).card ≤ 4 := by
      let w : C.neighborSet a := ⟨v,(C.mem_neighborFinset _ _).mp (mem_filter.mp hv).1⟩
      exact (DegreeEight.link_degree_eq_filter C a w).symm.le.trans
        (DegreeEight.max_degree_four sz L tf hn w)
    have i4 : I ≤ 4*r := by
      dsimp only [I,r]
      simpa [Nat.mul_comm] using sum_le_sum ub
    have exactR : r = 2 := by omega
    obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp exactR
    have ur : u ∈ R := by rw [eq]; simp
    have vr : v ∈ R := by rw [eq]; simp
    have au := (C.mem_neighborFinset _ _).mp (mem_filter.mp ur).1
    have av := (C.mem_neighborFinset _ _).mp (mem_filter.mp vr).1
    have ubU := ub u ur
    have ubV := ub v vr
    have ii := iexact
    change (∑ x ∈ R, (N.filter (C.Adj x)).card) = 3*r+2 at ii
    rw [eq,sum_pair uv] at ii
    have fourU : localBookDegree C a u = 4 := by
      rw [bookDegree_eq_local C au]
      change (N.filter (C.Adj u)).card = 4
      omega
    have fourV : localBookDegree C a v = 4 := by
      rw [bookDegree_eq_local C av]
      change (N.filter (C.Adj v)).card = 4
      omega
    have min9 (w : Fin n) (aw : C.Adj a w) (four : localBookDegree C a w = 4) :
        9 ≤ C.degree w := by
      have pos := (C.degree_pos_iff_exists_adj w).mpr ⟨a,aw.symm⟩
      have lo := (Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal w pos).1
      by_contra! no
      exact no_four_page_between_eight_vertices C (hG.anti hCG) bad minimal aw d8 (by omega)
        ((edgePages_card_link C aw).symm.trans four)
    have minU := min9 u au fourU
    have minV := min9 v av fourV
    have sub : ({u,v} : Finset (Fin n)) ⊆ N := by
      rw [← eq]
      exact filter_subset _ _
    have price := sum_le_sum_of_subset_of_nonneg (f := fun x => C.degree x - 8) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair uv] at price
    change _ ≤ p at price
    have eqS : R = {u,v} := eq
    exact Or.inr ⟨u,v,uv,eqS,fourU,fourV,by omega,by omega⟩


end Erdos151Order64

end

/- OddGroup -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Order64

private theorem no_triangle {V : Type} {L : SimpleGraph V} (h : L.CliqueFree 3)
    {a b c : V} (ab : L.Adj a b) (ac : L.Adj a c) (bc : L.Adj b c) : False := by
  classical
  exact h {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

theorem adjacency_double_count {V : Type} (L : SimpleGraph V) (P Q : Finset V) :
    ∑ p ∈ P, (Q.filter (L.Adj p)).card = ∑ q ∈ Q, (P.filter (L.Adj q)).card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by simp [L.adj_comm p q]

private theorem partition_at_vertex {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) :
    let P := L.neighborFinset v
    let Q := (insert v P)ᶜ
    (∀ x, (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card +
      (if L.Adj x v then 1 else 0) = L.degree x) ∧
    L.degree v + Q.card + 1 = Fintype.card V ∧
    (∀ f : V → ℕ, (∑ x ∈ P, f x) + (∑ x ∈ Q, f x) + f v = ∑ x : V, f x) := by
  classical
  dsimp only
  let P := L.neighborFinset v
  let Q := (insert v P)ᶜ
  have hvP : v ∉ P := L.notMem_neighborFinset_self v
  have dPQ : Disjoint P Q := Finset.disjoint_left.mpr
    (fun _ hp hq => mem_compl.mp hq (mem_insert_of_mem hp))
  have dPart : P ∪ Q = univ.erase v := by
    ext x
    simp only [Q,mem_union,mem_compl,mem_insert,mem_erase,mem_univ,and_true]
    have h : x ∈ P → x ≠ v := fun hp hx => hvP (hx ▸ hp)
    tauto
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have dis : Disjoint (P.filter (L.Adj x)) (Q.filter (L.Adj x)) :=
      dPQ.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint dis,← filter_union,dPart]
    have he : (univ.erase v).filter (L.Adj x) = (L.neighborFinset x).erase v := by
      ext y
      simp only [mem_filter,mem_erase,mem_univ,and_true,mem_neighborFinset]
    rw [he,← card_neighborFinset_eq_degree]
    by_cases h : L.Adj x v
    · rw [if_pos h]
      exact card_erase_add_one ((L.mem_neighborFinset _ _).mpr h)
    · rw [if_neg h, add_zero,erase_eq_of_notMem (fun hv => h ((L.mem_neighborFinset _ _).mp hv))]
  · have hc := card_compl_add_card (insert v P)
    rw [card_insert_of_notMem hvP] at hc
    change Q.card + (P.card+1) = Fintype.card V at hc
    have hp := L.card_neighborFinset_eq_degree v
    change P.card = L.degree v at hp
    change L.degree v + Q.card + 1 = Fintype.card V
    omega
  · intro f
    rw [← sum_union dPQ,dPart, sum_erase_add _ _ (mem_univ _)]

private theorem card_eq_two_of_adj_in_small {V : Type} {L : SimpleGraph V}
    {Q : Finset V} (hQ : Q.card ≤ 2) {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (ab : L.Adj a b) :
    Q = {a,b} := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  · simpa [ab.ne] using hQ

theorem triangle_free_seven_dense_two_colors {V : Type} [Fintype V]
    (L : SimpleGraph V) (hV : Fintype.card V = 7) (hTF : L.CliqueFree 3)
    (many : 11 ≤ L.edgeFinset.card) : ∃ c : V → Bool, ∀ a b, L.Adj a b → c a ≠ c b := by
  classical
  obtain ⟨v,hv⟩ : ∃ v, 4 ≤ L.degree v := by
    by_contra! none
    have h := sum_le_sum (s := univ) (fun x _ => Nat.le_of_lt_succ (none x))
    rw [L.sum_degrees_eq_twice_card_edges,sum_const,Nat.nsmul_eq_mul,card_univ,hV] at h
    omega
  let P := L.neighborFinset v
  let Q := (insert v P)ᶜ
  obtain ⟨part,count,deg⟩ := partition_at_vertex L v
  change L.degree v + Q.card + 1 = Fintype.card V at count
  rw [hV] at count
  have noPP (a b : V) (ha : a ∈ P) (hb : b ∈ P) (ab : L.Adj a b) : False :=
    no_triangle hTF ((L.mem_neighborFinset _ _).mp ha) ((L.mem_neighborFinset _ _).mp hb) ab
  have noQV (a : V) (ha : a ∈ Q) : ¬ L.Adj a v := fun h =>
    mem_compl.mp ha (mem_insert_of_mem ((L.mem_neighborFinset _ _).mpr h.symm))
  have pRow (a : V) (ha : a ∈ P) : L.degree a = (Q.filter (L.Adj a)).card + 1 := by
    have z : (P.filter (L.Adj a)).card = 0 := card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun b h => noPP a b ha (mem_filter.mp h).1 (mem_filter.mp h).2)
    have h := part a
    change (P.filter (L.Adj a)).card + (Q.filter (L.Adj a)).card +
      (if L.Adj a v then 1 else 0) = L.degree a at h
    rw [z,zero_add,if_pos ((L.mem_neighborFinset _ _).mp ha).symm] at h
    exact h.symm
  have noQQ (a b : V) (ha : a ∈ Q) (hb : b ∈ Q) (ab : L.Adj a b) : False := by
    have q : Q = {a,b} := card_eq_two_of_adj_in_small (by omega) ha hb ab
    have qcard : Q.card = 2 := by rw [q,card_pair ab.ne]
    have hp : P.card = 4 := by rw [L.card_neighborFinset_eq_degree]; omega
    have dis : Disjoint (P.filter (L.Adj a)) (P.filter (L.Adj b)) :=
      Finset.disjoint_left.mpr fun x hx hy => no_triangle hTF ab (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have joined := card_le_card (s := (P.filter (L.Adj a)) ∪ (P.filter (L.Adj b)))
      (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis,hp] at joined
    have main := deg (fun x => L.degree x)
    change (∑ x ∈ P, L.degree x) + (∑ x ∈ Q, L.degree x) + L.degree v = ∑ x, L.degree x at main
    have dp : ∑ x ∈ P, L.degree x = (P.filter (L.Adj a)).card + (P.filter (L.Adj b)).card + 4 := by
      rw [sum_congr rfl pRow,sum_add_distrib,adjacency_double_count L P Q,q,sum_pair ab.ne,
        sum_const,Nat.nsmul_eq_mul,mul_one,hp]
    have dpt (x y : V) (xy : L.Adj x y) (hQ : Q = {x,y}) (hx : x ∈ Q) :
        L.degree x = (P.filter (L.Adj x)).card + 1 := by
      have h := part x
      change (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card +
        (if L.Adj x v then 1 else 0) = L.degree x at h
      have only : Q.filter (L.Adj x) = {y} := by
        rw [hQ]
        ext z
        simp only [mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨rfl | rfl,adj⟩
          · exact (L.irrefl adj).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl,xy⟩
      rw [only,card_singleton,if_neg (noQV x hx),add_zero] at h
      exact h.symm
    have dak := dpt a b ab q ha
    have dbk := dpt b a ab.symm (q.trans (pair_comm a b)) hb
    rw [dp,q,sum_pair ab.ne,L.sum_degrees_eq_twice_card_edges] at main
    omega
  refine ⟨fun x => decide (x ∈ P), ?_⟩
  intro a b ab h
  have equiv : a ∈ P ↔ b ∈ P := decide_eq_decide.mp h
  by_cases ha : a ∈ P
  · exact noPP a b ha (equiv.mp ha) ab
  · have hb : b ∉ P := fun t => ha (equiv.mpr t)
    have aq : a ∈ Q := mem_compl.mpr fun m => (mem_insert.mp m).elim
      (fun e => hb ((L.mem_neighborFinset _ _).mpr (e ▸ ab))) ha
    have bq : b ∈ Q := mem_compl.mpr fun m => (mem_insert.mp m).elim
      (fun e => ha ((L.mem_neighborFinset _ _).mpr (e ▸ ab.symm))) hb
    exact noQQ a b aq bq ab

theorem triangle_free_nine_not_four_regular {V : Type} [Fintype V]
    (L : SimpleGraph V) (hV : Fintype.card V = 9) (hTF : L.CliqueFree 3)
    (regular : ∀ x, L.degree x = 4) : False := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let P := L.neighborFinset v
  let Q := (insert v P)ᶜ
  obtain ⟨part,count,_⟩ := partition_at_vertex L v
  change L.degree v + Q.card + 1 = Fintype.card V at count
  have qcard : Q.card = 4 := by rw [regular,hV] at count; omega
  have pcard : P.card = 4 := L.card_neighborFinset_eq_degree v |>.trans (regular v)
  have rowP (x : V) (hx : x ∈ P) : (Q.filter (L.Adj x)).card = 3 := by
    have zero : (P.filter (L.Adj x)).card = 0 := card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun y hy => no_triangle hTF
        ((L.mem_neighborFinset _ _).mp hx) ((L.mem_neighborFinset _ _).mp (mem_filter.mp hy).1) (mem_filter.mp hy).2)
    have h := part x
    change (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card +
      (if L.Adj x v then 1 else 0) = L.degree x at h
    rw [zero, if_pos ((L.mem_neighborFinset _ _).mp hx).symm,regular] at h
    omega
  have rowQ (x : V) (hx : x ∈ Q) : (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card = 4 := by
    have h := part x
    change (P.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card +
      (if L.Adj x v then 1 else 0) = L.degree x at h
    have no : ¬ L.Adj x v := fun adj =>
      mem_compl.mp hx (mem_insert_of_mem ((L.mem_neighborFinset _ _).mpr adj.symm))
    rwa [if_neg no,add_zero,regular] at h
  have cross : ∑ x ∈ Q, (P.filter (L.Adj x)).card = 12 := by
    rw [← adjacency_double_count L P Q,sum_congr rfl rowP,sum_const,Nat.nsmul_eq_mul,pcard]
  have inner : ∑ x ∈ Q, (Q.filter (L.Adj x)).card = 4 := by
    have h := sum_congr rfl rowQ
    rw [sum_add_distrib,cross,sum_const,Nat.nsmul_eq_mul,qcard] at h
    omega
  obtain ⟨x,hx,ex⟩ : ∃ x ∈ Q, 0 < (Q.filter (L.Adj x)).card := by
    by_contra! h
    have z : ∑ x ∈ Q, (Q.filter (L.Adj x)).card = 0 :=
      sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (h x hx)
    omega
  obtain ⟨y,hy0⟩ := card_pos.mp ex
  obtain ⟨hy,xy⟩ := mem_filter.mp hy0
  have dis : Disjoint (P.filter (L.Adj x)) (P.filter (L.Adj y)) :=
    Finset.disjoint_left.mpr fun z hz hz' => no_triangle hTF xy (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have lle := card_le_card (s := (P.filter (L.Adj x)) ∪ (P.filter (L.Adj y)))
    (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis,pcard] at lle
  let f (w : V) := (Q.filter (L.Adj w)).card
  have big : 4 ≤ f x + f y := by
    have ax := rowQ x hx
    have ay := rowQ y hy
    dsimp [f]
    omega
  have noThird (z : V) (hz : z ∈ Q) (zx : z ≠ x) (zy : z ≠ y) : f z = 0 := by
    have sub : ({z,x,y} : Finset V) ⊆ Q :=
      insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [zx,zy]),sum_pair xy.ne] at h
    change ∑ w ∈ Q, f w = 4 at inner
    omega
  have cap {a b : V} (aQ : a ∈ Q) (no : ∀ z ∈ Q, z ≠ a → z ≠ b → f z = 0) : f a ≤ 1 := by
    letI : Nonempty V := ⟨a⟩
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨b,?_⟩
    intro z hz
    obtain ⟨zQ,az⟩ := mem_filter.mp hz
    by_cases zb : z = b
    · exact mem_singleton.mpr zb
    · have z0 := no z zQ az.ne.symm zb
      have has : a ∈ Q.filter (L.Adj z) := mem_filter.mpr ⟨aQ,az.symm⟩
      exact (card_pos.mpr ⟨_,has⟩).ne' z0 |>.elim
  have cx := cap (b := y) hx noThird
  have cy := cap (b := x) hy (fun z hz zy zx => noThird z hz zx zy)
  omega


theorem regular_two_small_square {V : Type} [Fintype V] (D : SimpleGraph V)
    (small : Fintype.card V ≤ 4) (tf : D.CliqueFree 3)
    (regular : ∀ x, D.degree x = 2) (a : V) :
    ∃ b c d, D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d a ∧ a ≠ c ∧ b ≠ d := by
  classical
  have other (u w : V) (uw : D.Adj u w) : ∃ z, z ≠ w ∧ D.Adj u z := by
    have nw := (D.mem_neighborFinset _ _).mpr uw
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((D.neighborFinset u).erase w).card by
      have h := card_erase_add_one nw
      rw [D.card_neighborFinset_eq_degree,regular] at h
      omega)
    exact ⟨z,ne_of_mem_erase hz,(D.mem_neighborFinset _ _).mp (mem_of_mem_erase hz)⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D.neighborFinset a).card by
    rw [D.card_neighborFinset_eq_degree,regular]; decide)
  have ab := (D.mem_neighborFinset _ _).mp hb
  obtain ⟨c,ca,bc⟩ := other b a ab.symm
  obtain ⟨d,db,ad⟩ := other a b ab
  have noAC : ¬ D.Adj a c := fun ac => no_triangle tf ab ac bc
  by_cases cd : D.Adj c d
  · exact ⟨b,c,d,ab,bc,cd,ad.symm,ca.symm,db.symm⟩
  · obtain ⟨e,eb,ce⟩ := other c b bc.symm
    have ea : e ≠ a := fun h => noAC ((h ▸ ce).symm)
    have cdn : c ≠ d := fun h => noAC (h.symm ▸ ad)
    have ed : e ≠ d := fun h => cd (h ▸ ce)
    have n5 : ({a,b,c,d,e} : Finset V).card = 5 := by
      simp [ab.ne,ca.symm,ad.ne,ea.symm,bc.ne,db.symm,eb.symm,cdn,ce.ne,ed.symm]
    have up := card_le_univ ({a,b,c,d,e} : Finset V)
    omega

private theorem two_regular_five_indep_le_two {V : Type} [Fintype V]
    (D : SimpleGraph V) (sz : Fintype.card V = 5) (deg : ∀ x, D.degree x = 2)
    (U : Finset V) (ind : D.IsIndepSet (U : Set V)) : U.card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨S,sub,s3⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
  have two : Sᶜ.card = 2 := by rw [card_compl,sz,s3]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  have Ns (x : V) (hx : x ∈ S) : D.neighborFinset x = Sᶜ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      refine mem_compl.mpr fun hyS => ?_
      have ed := (D.mem_neighborFinset _ _).mp hy
      exact ind (sub hx) (sub hyS) ed.ne ed
    · rw [D.card_neighborFinset_eq_degree,deg,two]
  have sub' : S ⊆ D.neighborFinset z := by
    intro x hx
    apply (D.mem_neighborFinset _ _).mpr
    exact ((D.mem_neighborFinset _ _).mp ((Ns x hx).symm ▸ hz)).symm
  have h := card_le_card sub'
  rw [s3,D.card_neighborFinset_eq_degree,deg] at h
  omega

private theorem even_card_of_regular_two_colors {V : Type} [Fintype V]
    (D : SimpleGraph V) (deg : ∀ x, D.degree x = 2)
    (color : V → Bool) (proper : ∀ a b, D.Adj a b → color a ≠ color b) :
    Even (Fintype.card V) := by
  classical
  let A (b : Bool) := (univ : Finset V).filter (fun u => color u = b)
  have num (b : Bool) (u : V) (hu : u ∈ A b) : ((A (!b)).filter (D.Adj u)).card = 2 := by
    have eq : (A (!b)).filter (D.Adj u) = D.neighborFinset u := by
      ext w
      simp only [A,mem_filter,mem_univ,true_and,mem_neighborFinset]
      exact ⟨fun h => h.2,fun h => ⟨Bool.eq_not_of_ne
        (fun e => proper u w h ((mem_filter.mp hu).2.trans e.symm)),h⟩⟩
    rw [eq,D.card_neighborFinset_eq_degree,deg]
  have ds := adjacency_double_count D (A true) (A false)
  change (∑ p ∈ A true, ((A (!true)).filter (D.Adj p)).card) =
    ∑ q ∈ A false, ((A (!false)).filter (D.Adj q)).card at ds
  rw [sum_congr rfl (num true),sum_congr rfl (num false),sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at ds
  have total : (A true).card + (A false).card = Fintype.card V := by
    simpa [A,Bool.not_eq_true,card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (fun a => color a = true))
  exact ⟨(A true).card,by omega⟩

theorem induce_degree_as_count {V : Type} [Fintype V] (L : SimpleGraph V)
    (S : Finset V) (u : (S : Set V)) :
    (L.induce (S : Set V)).degree u = (S.filter (L.Adj u.val)).card := by
  classical
  let K := L.induce (S : Set V)
  change K.degree u = _
  rw [← K.card_neighborFinset_eq_degree]
  refine card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(K.mem_neighborFinset _ _).mp hx⟩
  · intro x hx
    exact ⟨⟨x,(mem_filter.mp hx).1⟩,(K.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2,rfl⟩


theorem impossible_odd_degree_four_group {V : Type} [Fintype V] (L : SimpleGraph V)
    (hV : Fintype.card V = 9) (hTF : L.CliqueFree 3)
    (S : Finset V) (five : 5 ≤ S.card) (odd : Odd S.card)
    (degs : ∀ x, L.degree x = if x ∈ S then 4 else 3)
    (D : SimpleGraph (S : Set V)) (hD : D ≤ L.induce (S : Set V))
    (regular : ∀ x, D.degree x = 2) : False := by
  classical
  have up : S.card ≤ 9 := (card_le_univ S).trans_eq (by simpa using hV)
  have forms : S.card = 5 ∨ S.card = 7 ∨ S.card = 9 := by
    obtain ⟨k,hk⟩ := odd
    omega
  rcases forms with h5 | h7 | h9
  · have max2 (u : V) : (S.filter (L.Adj u)).card ≤ 2 := by
      let F := (univ : Finset (S : Set V)).filter (fun z => L.Adj u z.val)
      have same : F.card = (S.filter (L.Adj u)).card := by
        refine card_bij (fun z _ => z.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro z hz
          exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
        · intro z hz
          exact ⟨⟨z,(mem_filter.mp hz).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,rfl⟩
      rw [← same]
      apply two_regular_five_indep_le_two D ((Fintype.card_coe S).trans h5) regular F
      intro a ha b hb _ hab
      exact no_triangle hTF (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hD hab)
    have total := sum_le_sum (s := (univ : Finset V)) (fun u _ => max2 u)
    rw [sum_const,Nat.nsmul_eq_mul,card_univ,hV] at total
    have ds := adjacency_double_count L S univ
    have eq : ∑ x ∈ S, (univ.filter (L.Adj x)).card = 20 := by
      have h (x : V) (hx : x ∈ S) : (univ.filter (L.Adj x)).card = 4 := by
        have he : univ.filter (L.Adj x) = L.neighborFinset x := by ext; simp
        rw [he,L.card_neighborFinset_eq_degree,degs,if_pos hx]
      rw [sum_congr rfl h,sum_const,Nat.nsmul_eq_mul,h5]
    omega
  · let Q := Sᶜ
    have qCard : Q.card = 2 := by simp [Q,card_compl,hV,h7]
    have sumS : ∑ u ∈ S, L.degree u = 28 := by
      rw [sum_congr rfl (fun u hu => (degs u).trans (if_pos hu)),sum_const,Nat.nsmul_eq_mul,h7]
    have ds := adjacency_double_count L S Q
    have sumQ : ∑ u ∈ Q, (S.filter (L.Adj u)).card ≤ 6 := by
      have per (x : V) (hx : x ∈ Q) : (S.filter (L.Adj x)).card ≤ 3 := by
        have sub : S.filter (L.Adj x) ⊆ L.neighborFinset x := fun _ h =>
          (L.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
        have h := card_le_card sub
        rwa [L.card_neighborFinset_eq_degree,degs,if_neg (mem_compl.mp hx)] at h
      have h := sum_le_sum per
      rwa [sum_const,Nat.nsmul_eq_mul,qCard] at h
    have split (x : V) : (S.filter (L.Adj x)).card + (Q.filter (L.Adj x)).card = L.degree x := by
      have dis : Disjoint (S.filter (L.Adj x)) (Q.filter (L.Adj x)) :=
        Finset.disjoint_left.mpr (fun z hs hq => mem_compl.mp (mem_filter.mp hq).1 (mem_filter.mp hs).1)
      rw [← card_union_of_disjoint dis,← filter_union,show S ∪ Q = univ by exact union_compl _]
      have h : univ.filter (L.Adj x) = L.neighborFinset x := by ext; simp
      rw [h,L.card_neighborFinset_eq_degree]
    have hs := sum_congr (s₁ := S) rfl (fun x _ => split x)
    rw [sum_add_distrib,sumS,ds] at hs
    let K := L.induce (S : Set V)
    have hei : ∑ x : (S : Set V), K.degree x = ∑ x ∈ S, (S.filter (L.Adj x)).card := by
      simp only [K,induce_degree_as_count]
      exact sum_attach S (fun x => (S.filter (L.Adj x)).card)
    have hlo : 11 ≤ K.edgeFinset.card := by
      rw [K.sum_degrees_eq_twice_card_edges] at hei
      omega
    have ktf : K.CliqueFree 3 := CliqueFree.comap ⟨SimpleGraph.Copy.induce L (S : Set V)⟩ hTF
    obtain ⟨col,proper⟩ := triangle_free_seven_dense_two_colors K
      ((Fintype.card_coe S).trans h7) ktf hlo
    obtain ⟨k,hk⟩ := even_card_of_regular_two_colors D regular col (fun a b e => proper a b (hD e))
    have hsize : Fintype.card (S : Set V) = 7 := (Fintype.card_coe S).trans h7
    omega
  · have all : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,hV,h9])
    exact triangle_free_nine_not_four_regular L hV hTF (fun x => by simp [degs,all])


end Erdos151Order64

end

/- BoundaryRank -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Order64

private theorem both_signs {E : Type} (t : Finset E) (z : E → ℚ)
    (hsum : ∑ e ∈ t, z e = 0) (hnz : ∃ e ∈ t, z e ≠ 0) :
    (∃ e ∈ t, 0 < z e) ∧ ∃ e ∈ t, z e < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ t, -z j = 0 := by simp [hsum]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp hsum i hi)


theorem restricted_row_rank {E T : Type} (row : T → Finset E) (constraints U : Finset T)
    (S : Finset E)
    (bad : ¬ ∃ color : E → Bool, ∀ t ∈ constraints,
      (∃ i ∈ row t, color i = true) ∧ ∃ j ∈ row t, color j = false)
    (minimal : ∀ e ∈ S, ∃ color : E → Bool, ∀ t ∈ constraints, e ∉ row t →
      (∃ i ∈ row t, color i = true) ∧ ∃ j ∈ row t, color j = false)
    (determines : ∀ z : E → ℚ, (∀ i ∉ S, z i = 0) →
      (∀ t ∈ U, ∑ i ∈ row t, z i = 0) →
      ∀ t ∈ constraints, ∑ i ∈ row t, z i = 0) : S.card ≤ U.card := by
  classical
  let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
  let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, weight f i
      map_add' := by
        intro f g
        ext t
        change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h]
      map_smul' := by
        intro r f
        ext t
        change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
    obtain ⟨c, hc⟩ := minimal e e.property
    let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
    have rows := determines (weight z) (fun i hi => by simp [weight,hi])
      (fun t ht => congrFun hz ⟨t,ht⟩)
    apply bad
    refine ⟨c', fun t ht => ?_⟩
    by_cases h0 : ∀ i ∈ row t, weight z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t ht (fun h => he' (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := both_signs (row t) (weight z) (rows t ht) h0
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj


@[simp]
theorem mem_trianglePairs :
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {V : Type} {t : Finset V} {a b : V},
    s(a,b) ∈ localTrianglePairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
  intro localTrianglePairs V t a b
  classical
  simp [localTrianglePairs,and_assoc]

private theorem trianglePairs_triple :
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {V : Type} [DecidableEq V] {v a b : V} (hva : v ≠ a) (hvb : v ≠ b)
      (hab : a ≠ b),
    localTrianglePairs ({v,a,b} : Finset V) = {s(v,a),s(v,b),s(a,b)} := by
  intro localTrianglePairs V _ v a
  intro b hva hvb hab
  have mem_trianglePairs {V : Type} {t : Finset V} {a b : V} :
      s(a,b) ∈ localTrianglePairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b :=
    Erdos151Order64.mem_trianglePairs
  classical
  ext edge
  induction edge using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_trianglePairs,mem_insert,mem_singleton,Sym2.eq_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, hn⟩
      all_goals first | exact (hn rfl).elim | tauto
    · intro h
      rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
        (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      all_goals first | exact ⟨by tauto,by tauto,hva⟩ | exact ⟨by tauto,by tauto,hva.symm⟩ |
        exact ⟨by tauto,by tauto,hvb⟩ | exact ⟨by tauto,by tauto,hvb.symm⟩ |
        exact ⟨by tauto,by tauto,hab⟩ | exact ⟨by tauto,by tauto,hab.symm⟩

theorem trianglePair_sum :
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {V : Type} [DecidableEq V] (z : Sym2 V → ℚ) {v a b : V}
      (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b),
    ∑ e ∈ localTrianglePairs ({v,a,b} : Finset V), z e = z s(v,a) + z s(v,b) + z s(a,b) := by
  intro localTrianglePairs V _ z v
  intro a b hva hvb hab
  classical
  have pairEq : localTrianglePairs ({v,a,b} : Finset V) = {s(v,a),s(v,b),s(a,b)} :=
    trianglePairs_triple hva hvb hab
  rw [pairEq]
  rw [sum_insert (by simp [hva,hvb,hab]),
    sum_insert (by simp [hva,hvb]),
    sum_singleton,add_assoc]

end Erdos151Order64

end

/- WheelRank -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151Order64

theorem triangle_rows_colorable_iff :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)),
    (∃ color : Sym2 (Fin n) → Bool, ∀ t ∈ C.cliqueFinset 3,
      (∃ i ∈ localTrianglePairs t, color i = true) ∧ ∃ j ∈ localTrianglePairs t, color j = false) ↔
        localColorable (localTriangleEdges C) := by
  intro localTriangleEdges localColorable localTrianglePairs n C
  have mem_trianglePairs {V : Type} {t : Finset V} {a b : V} :
      s(a,b) ∈ localTrianglePairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b :=
    Erdos151Order64.mem_trianglePairs
  classical
  have triples {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      localTrianglePairs ({a,b,c} : Finset (Fin n)) =
        {s(a,b),s(a,c),s(b,c)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_trianglePairs,mem_insert,mem_singleton,Sym2.eq_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, hn⟩
        all_goals first | exact (hn rfl).elim | tauto
      · rintro ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
          (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩))
        all_goals first | exact ⟨by tauto,by tauto,ab⟩ | exact ⟨by tauto,by tauto,ab.symm⟩ |
          exact ⟨by tauto,by tauto,ac⟩ | exact ⟨by tauto,by tauto,ac.symm⟩ |
          exact ⟨by tauto,by tauto,bc⟩ | exact ⟨by tauto,by tauto,bc.symm⟩
  constructor
  · rintro ⟨color,hcolor⟩
    refine ⟨color,?_⟩
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := mem_triangleEdges_iff.mp ht
    have h := hcolor {a,b,c} (C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩))
    rw [triples ab.ne ac.ne bc.ne] at h
    obtain ⟨⟨i,hi,ic⟩,⟨j,hj,jc⟩⟩ := h
    exact ⟨i,hi,j,hj,by rw [ic,jc]; decide⟩
  · rintro ⟨color,hcolor⟩
    refine ⟨color,?_⟩
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (C.mem_cliqueFinset_iff.mp ht)
    obtain ⟨i,hi,j,hj,ne⟩ := hcolor _ (mem_triangleEdges_iff.mpr ⟨a,b,c,ab,ac,bc,rfl⟩)
    rw [triples ab.ne ac.ne bc.ne]
    cases ci : color i <;> cases cj : color j
    · exact (ne (ci.trans cj.symm)).elim
    · exact ⟨⟨j,hj,cj⟩,⟨i,hi,ci⟩⟩
    · exact ⟨⟨i,hi,ci⟩,⟨j,hj,cj⟩⟩
    · exact (ne (ci.trans cj.symm)).elim

theorem row_coloring_after_edge_deletion :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (e : Sym2 (Fin n)) (he : e ∈ C.edgeFinset),
    ∃ color : Sym2 (Fin n) → Bool, ∀ t ∈ C.cliqueFinset 3, e ∉ localTrianglePairs t →
      (∃ i ∈ localTrianglePairs t, color i = true) ∧ ∃ j ∈ localTrianglePairs t, color j = false := by
  intro localTriangleEdges localColorable localTrianglePairs n C
  intro minimal e he
  have mem_trianglePairs {V : Type} {t : Finset V} {a b : V} :
      s(a,b) ∈ localTrianglePairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b :=
    Erdos151Order64.mem_trianglePairs
  classical
  have smaller : C.deleteEdges {e} < C := by
    apply lt_of_le_of_ne (deleteEdges_le _)
    intro eq
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h : (C.deleteEdges {s(x,y)}).Adj x y := by rw [eq]; exact C.mem_edgeFinset.mp he
      exact (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  obtain ⟨color,hcolor⟩ := (triangle_rows_colorable_iff _).mpr (minimal _ smaller)
  refine ⟨color,?_⟩
  intro t ht hn
  have cl : (C.deleteEdges {e}).IsNClique 3 t := by
    refine ⟨?_,(C.mem_cliqueFinset_iff.mp ht).2⟩
    intro a ha b hb ne
    refine deleteEdges_adj.mpr ⟨(C.mem_cliqueFinset_iff.mp ht).1 ha hb ne,?_⟩
    intro eab
    exact hn ((Set.mem_singleton_iff.mp eab) ▸ mem_trianglePairs.mpr ⟨ha,hb,ne⟩)
  apply hcolor
  simpa only [SimpleGraph.mem_cliqueFinset_iff] using cl


theorem strict_rank_of_suspended_square :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localTrianglePairs {V : Type} (t : Finset V) : Finset (Sym2 V) :=
    t.sym2.filter fun e => ¬ e.IsDiag
  ∀ {n : ℕ} (C : SimpleGraph (Fin n))
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      {x y a b c d : Fin n} (xy : x ≠ y)
      (xa : C.Adj x a) (xb : C.Adj x b) (xc : C.Adj x c) (xd : C.Adj x d)
      (ya : C.Adj y a) (yb : C.Adj y b) (yc : C.Adj y c) (yd : C.Adj y d)
      (ab : C.Adj a b) (bc : C.Adj b c) (cd : C.Adj c d) (da : C.Adj d a)
      (ac : a ≠ c) (bd : b ≠ d),
    C.edgeFinset.card < (C.cliqueFinset 3).card := by
  intro localTriangleEdges localColorable localTrianglePairs n C
  intro bad minimal x y a
  intro b c d xy xa
  intro xb xc xd ya yb
  intro yc yd ab bc cd
  intro da ac bd
  classical
  let T := C.cliqueFinset 3
  let A := C.edgeFinset
  let lost : Finset (Fin n) := {x,a,b}
  have tri {v p q : Fin n} (vp : C.Adj v p) (vq : C.Adj v q) (pq : C.Adj p q) :
      ({v,p,q} : Finset (Fin n)) ∈ T :=
    C.mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vp,vq,pq⟩)
  have lostT : lost ∈ T := tri xa xb ab
  have nonx {p q : Fin n} (yp : C.Adj y p) (yq : C.Adj y q) :
      ({y,p,q} : Finset (Fin n)) ≠ lost := by
    intro eq
    have hy : y ∈ lost := eq ▸ mem_insert_self _ _
    simp [lost,xy.symm,ya.ne,yb.ne] at hy
  have neXBC : ({x,b,c} : Finset (Fin n)) ≠ lost := by
    intro eq
    have h : c ∈ lost := eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp [lost,xc.ne.symm,ac.symm,bc.ne.symm] at h
  have neXCD : ({x,c,d} : Finset (Fin n)) ≠ lost := by
    intro eq
    have h : c ∈ lost := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    simp [lost,xc.ne.symm,ac.symm,bc.ne.symm] at h
  have neXDA : ({x,d,a} : Finset (Fin n)) ≠ lost := by
    intro eq
    have h : d ∈ lost := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    simp [lost,xd.ne.symm,da.ne,bd.symm] at h
  have limited (z : Sym2 (Fin n) → ℚ) (_support : ∀ i ∉ A, z i = 0)
      (ker : ∀ t ∈ T.erase lost, ∑ i ∈ localTrianglePairs t, z i = 0) :
      ∀ t ∈ T, ∑ i ∈ localTrianglePairs t, z i = 0 := by
    intro t ht
    by_cases heq : t = lost
    · subst t
      have sum0 {v p q : Fin n} (vp : C.Adj v p) (vq : C.Adj v q) (pq : C.Adj p q)
          (neq : ({v,p,q} : Finset (Fin n)) ≠ lost) :
          z s(v,p) + z s(v,q) + z s(p,q) = 0 := by
        rw [← trianglePair_sum z vp.ne vq.ne pq.ne]
        exact ker _ (mem_erase.mpr ⟨neq,tri vp vq pq⟩)
      have rXBC := sum0 xb xc bc neXBC
      have rXCD := sum0 xc xd cd neXCD
      have rXDA := sum0 xd xa da neXDA
      have rYAB := sum0 ya yb ab (nonx ya yb)
      have rYBC := sum0 yb yc bc (nonx yb yc)
      have rYCD := sum0 yc yd cd (nonx yc yd)
      have rYDA := sum0 yd ya da (nonx yd ya)
      change ∑ i ∈ localTrianglePairs ({x,a,b} : Finset (Fin n)), z i = 0
      rw [trianglePair_sum z xa.ne xb.ne ab.ne]
      calc
        _ = (z s(x,d) + z s(x,a) + z s(d,a)) -
            (z s(x,c) + z s(x,d) + z s(c,d)) +
            (z s(x,b) + z s(x,c) + z s(b,c)) +
            (z s(y,a) + z s(y,b) + z s(a,b)) -
            (z s(y,d) + z s(y,a) + z s(d,a)) +
            (z s(y,c) + z s(y,d) + z s(c,d)) -
            (z s(y,b) + z s(y,c) + z s(b,c)) := by abel
        _ = 0 := by rw [rXDA,rXCD,rXBC,rYAB,rYDA,rYCD,rYBC]; norm_num
    · exact ker t (mem_erase.mpr ⟨heq,ht⟩)
  have le := restricted_row_rank localTrianglePairs T (T.erase lost) A
    (fun yes => bad ((triangle_rows_colorable_iff _).mp yes)) (row_coloring_after_edge_deletion C minimal) limited
  have size := card_erase_add_one lostT
  change A.card < T.card
  omega


end Erdos151Order64

end

/- ExceptionalGroup -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64


theorem book_eq_link_degree :
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  ∀ {n : ℕ} (C : SimpleGraph (Fin n)) {a u : Fin n}
      (au : C.Adj a u),
    localBookDegree C a u = (localLink C a).degree ⟨u,au⟩ := by
  intro localLink localEdgePages localBookDegree n C
  intro a u au
  exact 
    edgePages_card_link C au

theorem outside_mem_iff :
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  ∀ {n : ℕ} {C : SimpleGraph (Fin n)} {A : Finset (Fin n)}
      {a u : Fin n},
    u ∈ localOutsideNeighbors C A a ↔ C.Adj a u ∧ u ∉ A := by
  intro localOutsideNeighbors n C A a
  intro u
  simp [localOutsideNeighbors]

theorem group_is_two_regular :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  let localHighGroup {n : ℕ} (G C : SimpleGraph (Fin n)) (u w : Fin n) : Finset (Fin n) :=
    (localFullVertices G C).filter fun a =>
      C.Adj a u ∧ C.Adj a w ∧ localBookDegree C a u = 4 ∧ localBookDegree C a w = 4
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n))
      (hC : C.CliqueFree 4) (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (eight : ∀ a ∈ localFullVertices G C, C.degree a = 8)
      (shape : ∀ a ∈ localFullVertices G C, (∀ z, C.Adj a z → localBookDegree C a z = 3) ∨
        ∃ x y, x ≠ y ∧ localOutsideNeighbors C (localFullVertices G C) a = {x,y} ∧
          localBookDegree C a x = 4 ∧ localBookDegree C a y = 4 ∧ C.degree x = 9 ∧ C.degree y = 9)
      {u w : Fin n} (uw : u ≠ w) (unf : u ∉ localFullVertices G C) (wnf : w ∉ localFullVertices G C),
    ∀ a : (localHighGroup G C u w : Set (Fin n)),
      (C.induce (localHighGroup G C u w : Set (Fin n))).degree a = 2 := by
  intro localTriangleEdges localColorable localLink localFullVertices localOutsideNeighbors
  intro localEdgePages localBookDegree localHighGroup n G
  intro C hC bad minimal eight
  intro shape u w uw unf
  intro wnf
  have outside_mem_iff {m : ℕ} {C : SimpleGraph (Fin m)}
      {A : Finset (Fin m)} {a u : Fin m} :
      u ∈ localOutsideNeighbors C A a ↔ C.Adj a u ∧ u ∉ A :=
    Erdos151Order64.outside_mem_iff
  have bookDegree_comm {m : ℕ} (C : SimpleGraph (Fin m)) (x y : Fin m) :
      localBookDegree C x y = localBookDegree C y x :=
    Erdos151Order64.bookDegree_comm C x y
  have book_eq_link_degree {m : ℕ} (C : SimpleGraph (Fin m)) {u v : Fin m}
      (uv : C.Adj u v) : localBookDegree C u v = (localLink C u).degree ⟨v,uv⟩ :=
    Erdos151Order64.book_eq_link_degree C uv
  classical
  let A := localFullVertices G C
  let S := localHighGroup G C u w
  have pairShape {a : Fin n} (ha : a ∈ A) (au : C.Adj a u) (aw : C.Adj a w)
      (notRegular : ¬ (∀ z, C.Adj a z → localBookDegree C a z = 3)) :
      localOutsideNeighbors C A a = {u,w} ∧ localBookDegree C a u = 4 ∧ localBookDegree C a w = 4 := by
    obtain ⟨x,y,_,eq,bx,by',_,_⟩ := (shape a ha).resolve_left notRegular
    have hu := outside_mem_iff.mpr ⟨au,unf⟩
    have hw := outside_mem_iff.mpr ⟨aw,wnf⟩
    rw [eq] at hu hw
    have setEq : ({x,y} : Finset (Fin n)) = {u,w} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩)
      rw [card_pair uw]
      exact card_insert_le _ _ |>.trans (by simp)
    have bx' (v : Fin n) (hv : v ∈ ({x,y} : Finset _)) : localBookDegree C a v = 4 := by
      rcases mem_insert.mp hv with rfl | hv
      · exact bx
      · rwa [mem_singleton.mp hv]
    exact ⟨eq.trans setEq,bx' _ hu,bx' _ hw⟩
  intro av
  let a := av.val
  have ha : a ∈ S := av.property
  obtain ⟨aA,au,aw,bu,bw⟩ := mem_filter.mp ha
  have sa := pairShape aA au aw (fun h => by have := h u au; omega)
  let L := localLink C a
  let U : C.neighborSet a := ⟨u,au⟩
  let W : C.neighborSet a := ⟨w,aw⟩
  letI : DecidableEq (C.neighborSet a) := fun x y => Classical.propDecidable (x = y)
  let P := L.neighborFinset U ∩ L.neighborFinset W
  have asize : Fintype.card (C.neighborSet a) = 8 :=
    (C.card_neighborSet_eq_degree a).trans (eight a aA)
  have angle := common_neighbors_of_two_degree_four L asize
    (Erdos151DegreeEight.link_triangle_free hC a)
    (Erdos151DegreeEight.critical_link_conditions C hC bad minimal a (by have := eight a aA; omega)).2
    (show U ≠ W from fun e => uw (congrArg Subtype.val e))
    ((book_eq_link_degree C au).symm.trans bu)
    ((book_eq_link_degree C aw).symm.trans bw)
  dsimp only at angle
  have angle' : P.card = 2 ∧ ∀ z ∈ P, L.neighborFinset z = {U,W} := angle
  clear angle
  have links {z : C.neighborSet a} (hz : z ∈ P) : C.Adj z.val u ∧ C.Adj z.val w :=
    ⟨((L.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm,
     ((L.mem_neighborFinset _ _).mp (mem_inter.mp hz).2).symm⟩
  have member {z : C.neighborSet a} (hz : z ∈ P) : z.val ∈ S := by
    have adj := links hz
    have zA : z.val ∈ A := by
      by_contra h
      have hmem := outside_mem_iff.mpr ⟨z.property,h⟩
      rw [sa.1] at hmem
      rcases mem_insert.mp hmem with eq | eq
      · exact adj.1.ne eq
      · exact adj.2.ne (mem_singleton.mp eq)
    have q2 : localBookDegree C z.val a = 2 := by
      rw [bookDegree_comm C z.val a,book_eq_link_degree C z.property]
      change L.degree z = 2
      rw [← L.card_neighborFinset_eq_degree,angle'.2 z hz,card_pair]
      exact fun e => uw (congrArg Subtype.val e)
    have shp := pairShape zA adj.1 adj.2 (fun h => by have := h a z.property.symm; omega)
    exact mem_filter.mpr ⟨zA,adj.1,adj.2,shp.2.1,shp.2.2⟩
  change (C.induce (S : Set (Fin n))).degree av = 2
  rw [induce_degree_as_count]
  change (S.filter (C.Adj a)).card = 2
  rw [← angle'.1]
  apply Eq.symm
  refine card_bij (fun z _ => z.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro z hz
    exact mem_filter.mpr ⟨member hz,z.property⟩
  · intro z hz
    obtain ⟨zs,az⟩ := mem_filter.mp hz
    obtain ⟨_,zu,zw,_,_⟩ := mem_filter.mp zs
    exact ⟨⟨z,az⟩,mem_inter.mpr ⟨(L.mem_neighborFinset _ _).mpr zu.symm,
      (L.mem_neighborFinset _ _).mpr zw.symm⟩,rfl⟩

theorem large_group_of_equal_rank :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  let localHighGroup {n : ℕ} (G C : SimpleGraph (Fin n)) (u w : Fin n) : Finset (Fin n) :=
    (localFullVertices G C).filter fun a =>
      C.Adj a u ∧ C.Adj a w ∧ localBookDegree C a u = 4 ∧ localBookDegree C a w = 4
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n))
      (hC : C.CliqueFree 4) (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (rank : C.edgeFinset.card = (C.cliqueFinset 3).card) {u w : Fin n}
      (uw : u ≠ w) (some : (localHighGroup G C u w).Nonempty)
      (reg : ∀ a : (localHighGroup G C u w : Set (Fin n)),
        (C.induce (localHighGroup G C u w : Set (Fin n))).degree a = 2),
    5 ≤ (localHighGroup G C u w).card := by
  intro localTriangleEdges localColorable localLink localFullVertices localEdgePages
  intro localBookDegree localHighGroup n G C
  intro hC bad minimal rank u
  intro w uw some reg
  classical
  let S := localHighGroup G C u w
  let D := C.induce (S : Set (Fin n))
  have carry (a : (S : Set (Fin n))) : C.Adj a.val u ∧ C.Adj a.val w :=
    ⟨(mem_filter.mp a.property).2.1,(mem_filter.mp a.property).2.2.1⟩
  let L := localLink C u
  let emb : D ↪g L :=
    ⟨⟨fun a => ⟨a.val,(carry a).1.symm⟩,fun _ _ e => Subtype.ext (congrArg (fun x : C.neighborSet u => x.val) e)⟩,Iff.rfl⟩
  have tf : D.CliqueFree 3 := CliqueFree.comap ⟨emb.toCopy⟩ (Erdos151DegreeEight.link_triangle_free hC u)
  by_contra! small
  obtain ⟨a,ha⟩ := some
  change S.card < 5 at small
  have sz : Fintype.card (S : Set (Fin n)) ≤ 4 := (Fintype.card_coe S).le.trans (by omega)
  obtain ⟨b,c,d,ab,bc,cd,da,ac,bd⟩ := regular_two_small_square D sz tf reg ⟨a,ha⟩
  have h := strict_rank_of_suspended_square C bad minimal uw
    (carry ⟨a,ha⟩).1.symm (carry b).1.symm (carry c).1.symm (carry d).1.symm
    (carry ⟨a,ha⟩).2.symm (carry b).2.symm (carry c).2.symm (carry d).2.symm
    ab bc cd da (fun e => ac (Subtype.ext e)) (fun e => bd (Subtype.ext e))
  omega


end Erdos151Order64

end

/- SaturationClose -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64

theorem saturated_core_has_three_pages :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localOutsideNeighbors {n : ℕ} (C : SimpleGraph (Fin n))
      (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
    (C.neighborFinset v).filter (· ∉ A)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  let localHighGroup {n : ℕ} (G C : SimpleGraph (Fin n)) (u w : Fin n) : Finset (Fin n) :=
    (localFullVertices G C).filter fun a =>
      C.Adj a u ∧ C.Adj a w ∧ localBookDegree C a u = 4 ∧ localBookDegree C a w = 4
  ∀ {n : ℕ} (G C : SimpleGraph (Fin n))
      (hC : C.CliqueFree 4) (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (rank : C.edgeFinset.card = (C.cliqueFinset 3).card)
      (eight : ∀ a ∈ localFullVertices G C, C.degree a = 8)
      (outside : ∀ x y, x ∉ localFullVertices G C → y ∉ localFullVertices G C →
        C.Adj x y → localBookDegree C x y = 3)
      (shape : ∀ a ∈ localFullVertices G C, (∀ z, C.Adj a z → localBookDegree C a z = 3) ∨
        ∃ x y, x ≠ y ∧ localOutsideNeighbors C (localFullVertices G C) a = {x,y} ∧
          localBookDegree C a x = 4 ∧ localBookDegree C a y = 4 ∧ C.degree x = 9 ∧ C.degree y = 9),
    ∀ x y, C.Adj x y → localBookDegree C x y = 3 := by
  intro localTriangleEdges localColorable localLink localFullVertices localOutsideNeighbors
  intro localEdgePages localBookDegree localHighGroup n G
  intro C hC bad minimal rank
  intro eight outside shape
  have outside_mem_iff {m : ℕ} {C : SimpleGraph (Fin m)}
      {A : Finset (Fin m)} {a u : Fin m} :
      u ∈ localOutsideNeighbors C A a ↔ C.Adj a u ∧ u ∉ A :=
    Erdos151Order64.outside_mem_iff
  have bookDegree_comm {m : ℕ} (C : SimpleGraph (Fin m)) (x y : Fin m) :
      localBookDegree C x y = localBookDegree C y x :=
    Erdos151Order64.bookDegree_comm C x y
  have book_eq_link_degree {m : ℕ} (C : SimpleGraph (Fin m)) {u v : Fin m}
      (uv : C.Adj u v) : localBookDegree C u v = (localLink C u).degree ⟨v,uv⟩ :=
    Erdos151Order64.book_eq_link_degree C uv
  classical
  let A := localFullVertices G C
  have allFull (a : Fin n) (ha : a ∈ A) : ∀ z, C.Adj a z → localBookDegree C a z = 3 := by
    by_contra notRegular
    obtain ⟨u,w,uw,away,au4,aw4,u9,_⟩ := (shape a ha).resolve_left notRegular
    change localOutsideNeighbors C A a = {u,w} at away
    obtain ⟨au,unf⟩ := (outside_mem_iff (C := C) (A := A) (a := a) (u := u)).mp
      (away.symm ▸ mem_insert_self u {w})
    obtain ⟨aw,wnf⟩ := (outside_mem_iff (C := C) (A := A) (a := a) (u := w)).mp
      (away.symm ▸ mem_insert_of_mem (mem_singleton_self w))
    let S := localHighGroup G C u w
    have aS : a ∈ S := mem_filter.mpr ⟨ha,au,aw,au4,aw4⟩
    have reg {t : Fin n} (ut : u ≠ t) (tnf : t ∉ A) :=
      group_is_two_regular G C hC bad minimal eight shape ut unf tnf
    have sLarge : 5 ≤ S.card :=
      large_group_of_equal_rank G C hC bad minimal rank uw ⟨a,aS⟩ (reg uw wnf)
    have subN (t : Fin n) : localHighGroup G C u t ⊆ C.neighborFinset u := by
      intro b hb
      exact (C.mem_neighborFinset _ _).mpr (mem_filter.mp hb).2.1.symm
    have unique {t : Fin n} (ut : u ≠ t) (tnf : t ∉ A)
        {b : Fin n} (hb : b ∈ localHighGroup G C u t) : t = w := by
      by_contra tw
      let T := localHighGroup G C u t
      have tLarge : 5 ≤ T.card :=
        large_group_of_equal_rank G C hC bad minimal rank ut ⟨b,hb⟩ (reg ut tnf)
      have dis : Disjoint S T := by
        refine Finset.disjoint_left.mpr fun c cs ct => ?_
        obtain ⟨cA,cu,cw,cu4,_⟩ := mem_filter.mp cs
        have ct' := (mem_filter.mp ct).2.2.1
        obtain ⟨x,y,_,eq,_,_,_,_⟩ := (shape c cA).resolve_left (fun good => by
          have := good u cu
          omega)
        have all : ({u,w,t} : Finset _) ⊆ localOutsideNeighbors C A c := by
          refine insert_subset_iff.mpr ⟨outside_mem_iff.mpr ⟨cu,unf⟩,insert_subset_iff.mpr ⟨?_,?_⟩⟩
          · exact outside_mem_iff.mpr ⟨cw,wnf⟩
          · exact singleton_subset_iff.mpr (outside_mem_iff.mpr ⟨ct',tnf⟩)
        have h := card_le_card all
        rw [eq] at h
        have up : ({x,y} : Finset (Fin n)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have lo : ({u,w,t} : Finset (Fin n)).card = 3 := by simp [uw,ut,Ne.symm tw]
        omega
      have h := card_le_card (union_subset (subN w) (subN t))
      rw [card_union_of_disjoint dis,C.card_neighborFinset_eq_degree,u9] at h
      omega
    have linkForm (b : C.neighborSet u) :
        localBookDegree C u b.val = if b.val ∈ S then 4 else 3 := by
      by_cases bS : b.val ∈ S
      · rw [if_pos bS,bookDegree_comm]
        exact (mem_filter.mp bS).2.2.2.1
      · rw [if_neg bS]
        by_cases bA : b.val ∈ A
        · rw [bookDegree_comm C u b.val]
          rcases shape b.val bA with good | ⟨x,y,xy,eq,bx,by',_,_⟩
          · exact good u b.property.symm
          · have uR := outside_mem_iff.mpr ⟨b.property.symm,unf⟩
            rw [eq] at uR
            rcases mem_insert.mp uR with ux | uy
            · subst x
              have hy := outside_mem_iff.mp (eq.symm ▸ mem_insert_of_mem (mem_singleton_self y))
              have member : b.val ∈ localHighGroup G C u y :=
                mem_filter.mpr ⟨bA,b.property.symm,hy.1,bx,by'⟩
              have yw := unique xy hy.2 member
              change b.val ∉ localHighGroup G C u w at bS
              exact (bS (yw ▸ member)).elim
            · have uy := mem_singleton.mp uy
              subst y
              have hx := outside_mem_iff.mp (eq.symm ▸ mem_insert_self x {u})
              have member : b.val ∈ localHighGroup G C u x :=
                mem_filter.mpr ⟨bA,b.property.symm,hx.1,by',bx⟩
              have xw := unique xy.symm hx.2 member
              change b.val ∉ localHighGroup G C u w at bS
              exact (bS (xw ▸ member)).elim
        · exact outside u b.val unf bA b.property
    let L := localLink C u
    letI : DecidableEq (C.neighborSet u) := fun x y => Classical.propDecidable (x = y)
    let Q := (univ : Finset (C.neighborSet u)).filter (fun b => b.val ∈ S)
    have qMember (b : C.neighborSet u) : b ∈ Q ↔ b.val ∈ S := by simp [Q]
    have qCard : Q.card = S.card := by
      refine card_bij (fun b _ => b.val) (fun b hb => (qMember b).mp hb)
        (fun _ _ _ _ h => Subtype.ext h) ?_
      intro b hb
      exact ⟨⟨b,(C.mem_neighborFinset _ _).mp (subN w hb)⟩,(qMember _).mpr hb,rfl⟩
    have lSize : Fintype.card (C.neighborSet u) = 9 := (C.card_neighborSet_eq_degree u).trans u9
    have lForm (b : C.neighborSet u) : L.degree b = if b ∈ Q then 4 else 3 := by
      rw [← book_eq_link_degree C b.property,linkForm]
      by_cases h : b ∈ Q
      · rw [if_pos h,if_pos ((qMember b).mp h)]
      · rw [if_neg h,if_neg (fun h' => h ((qMember b).mpr h'))]
    have first (b : C.neighborSet u) : L.degree b = 3 + if b ∈ Q then 1 else 0 := by
      rw [lForm]
      split <;> decide
    have indicator : ∑ b : C.neighborSet u, (if b ∈ Q then (1 : ℕ) else 0) = Q.card := by
      rw [← sum_filter]
      simp
    have parity : Odd Q.card := by
      have total := L.sum_degrees_eq_twice_card_edges
      rw [sum_congr rfl (fun b _ => first b),sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
        card_univ,lSize,indicator] at total
      exact ⟨L.edgeFinset.card - 14,by omega⟩
    let D := L.induce (Q : Set (C.neighborSet u))
    have isRegular (b : (Q : Set (C.neighborSet u))) : D.degree b = 2 := by
      let p : (S : Set (Fin n)) := ⟨b.val.val,(qMember b.val).mp b.property⟩
      have r := reg uw wnf p
      change (C.induce (S : Set (Fin n))).degree p = 2 at r
      rw [induce_degree_as_count] at r
      change (S.filter (C.Adj p.val)).card = 2 at r
      change (L.induce (Q : Set (C.neighborSet u))).degree b = 2
      refine (induce_degree_as_count L Q b).trans ?_
      rw [← r]
      refine card_bij (fun q _ => q.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro q hq
        exact mem_filter.mpr ⟨(qMember q).mp (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
      · intro q hq
        obtain ⟨qs,adj⟩ := mem_filter.mp hq
        let q' : C.neighborSet u := ⟨q,(C.mem_neighborFinset _ _).mp (subN w qs)⟩
        exact ⟨q',mem_filter.mpr ⟨(qMember q').mpr qs,adj⟩,rfl⟩
    exact impossible_odd_degree_four_group L lSize (Erdos151DegreeEight.link_triangle_free hC u)
      Q (qCard.symm ▸ sLarge) parity lForm D le_rfl isRegular
  intro x y adj
  by_cases xA : x ∈ A
  · exact allFull x xA y adj
  by_cases yA : y ∈ A
  · exact (bookDegree_comm C x y).trans (allFull y yA x adj.symm)
  exact outside x y xA yA adj


end Erdos151Order64

end

/- PairAnchor -/
section

open Finset SimpleGraph Erdos151FreeSets Erdos151Peeling Erdos151Slack
open scoped Classical

namespace Erdos151Order64

private theorem independent_small_selection {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (v : Fin n) (P : Finset (Fin n))
    (pN : P ⊆ G.neighborFinset v) :
    ∃ R ⊆ P, G.IsIndepSet (R : Set (Fin n)) ∧ min 2 ((P.card + 1) / 2) ≤ R.card := by
  classical
  by_cases many : 3 ≤ P.card
  · obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨b,hb⟩ := card_pos.mp (by have := card_erase_add_one ha; omega : 0 < (P.erase a).card)
    have bn := ne_of_mem_erase hb
    have bp := mem_of_mem_erase hb
    obtain ⟨c,hc⟩ := card_pos.mp (by
      have := card_erase_add_one ha
      have := card_erase_add_one hb
      omega : 0 < ((P.erase a).erase b).card)
    have cb := ne_of_mem_erase hc
    have ca := ne_of_mem_erase (mem_of_mem_erase hc)
    have cp := mem_of_mem_erase (mem_of_mem_erase hc)
    have has (x y : Fin n) (xp : x ∈ P) (yp : y ∈ P) (ne : x ≠ y) (no : ¬ G.Adj x y) :
        ∃ R ⊆ P, G.IsIndepSet (R : Set (Fin n)) ∧ min 2 ((P.card + 1) / 2) ≤ R.card := by
      refine ⟨{x,y},insert_subset_iff.mpr ⟨xp,singleton_subset_iff.mpr yp⟩,?_ ,?_⟩
      · intro u hu w hw uw
        change u ∈ ({x,y} : Finset (Fin n)) at hu
        change w ∈ ({x,y} : Finset (Fin n)) at hw
        simp only [mem_insert,mem_singleton] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        all_goals first | exact (uw rfl).elim | exact no | exact fun e => no e.symm
      · rw [card_pair ne]
        exact min_le_left _ _
    by_cases nab : G.Adj a b
    · by_cases nac : G.Adj a c
      · by_cases nbc : G.Adj b c
        · let x : G.neighborSet v := ⟨a,(G.mem_neighborFinset _ _).mp (pN ha)⟩
          let y : G.neighborSet v := ⟨b,(G.mem_neighborFinset _ _).mp (pN bp)⟩
          let z : G.neighborSet v := ⟨c,(G.mem_neighborFinset _ _).mp (pN cp)⟩
          exact (Erdos151DegreeEight.link_triangle_free hG v {x,y,z}
            (is3Clique_triple_iff.mpr ⟨nab,nac,nbc⟩)).elim
        · exact has b c bp cp cb.symm nbc
      · exact has a c ha cp ca.symm nac
    · exact has a b ha bp bn.symm nab
  · by_cases empty : P = ∅
    · subst P
      exact ⟨∅,empty_subset _,by simp,by simp⟩
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
      refine ⟨{a},singleton_subset_iff.mpr ha,?_ ,?_⟩
      · intro x hx y hy ne
        change x ∈ ({a} : Finset (Fin n)) at hx
        change y ∈ ({a} : Finset (Fin n)) at hy
        exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
      · simp only [card_singleton]
        omega


theorem extend_from_retained_private_neighbors :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  ∀ {n : ℕ}
      (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) {x y : Fin n} (xy : G.Adj x y)
      (notLone : ¬ localLone G x y) (S T : Finset (Fin n))
      (hs : ∀ u ∈ S, G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ localLone G x u)
      (ht : ∀ u ∈ T, G.Adj y u ∧ ¬ G.Adj x u ∧ ¬ localLone G y u)
      (sInd : G.IsIndepSet (S : Set (Fin n))) (tInd : G.IsIndepSet (T : Set (Fin n))),
    let U := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ ∪ S ∪ T
    ∀ Z ⊆ U, localFree G Z → localFree G (insert x (insert y Z)) := by
  intro localFree localLone n G hG
  intro x y xy notLone S
  intro T hs ht sInd tInd
  classical
  dsimp only
  let U := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ ∪ S ∪ T
  intro Z sub hz
  have none {u : Fin n} (hu : u ∈ (G.neighborFinset x ∪ G.neighborFinset y)ᶜ) :
      ¬ G.Adj x u ∧ ¬ G.Adj y u := by simpa using hu
  have left {u : Fin n} (hu : u ∈ U) (adj : G.Adj x u) : u ∈ S := by
    rcases mem_union.mp hu with h | h
    · exact (mem_union.mp h).elim (fun h => ((none h).1 adj).elim) id
    · exact ((ht u h).2.1 adj).elim
  have right {u : Fin n} (hu : u ∈ U) (adj : G.Adj y u) : u ∈ T := by
    rcases mem_union.mp hu with h | h
    · rcases mem_union.mp h with h | h
      · exact ((none h).2 adj).elim
      · exact ((hs u h).2.1 adj).elim
    · exact h
  have freeY : localFree G (insert y Z) := (free_insert_iff hG y Z).mpr
    ⟨hz,fun u hu l => (ht u (right (sub hu) l.1)).2.2 l,
      fun u hu w hw yu yw e => tInd (right (sub hu) yu) (right (sub hw) yw) e.ne e⟩
  refine (free_insert_iff hG x _).mpr ⟨freeY,?_ ,?_⟩
  · intro u hu l
    exact (mem_insert.mp hu).elim (fun e => notLone (e ▸ l))
      (fun h => (hs u (left (sub h) l.1)).2.2 l)
  · intro u hu w hw xu xw e
    rcases mem_insert.mp hu with eu | uZ
    · subst u
      rcases mem_insert.mp hw with ew | wZ
      · exact e.ne ew.symm
      · exact (hs w (left (sub wZ) xw)).2.1 e
    · rcases mem_insert.mp hw with ew | wZ
      · subst w
        exact (hs u (left (sub uZ) xu)).2.1 e.symm
      · exact sInd (left (sub uZ) xu) (left (sub wZ) xw) e.ne e


theorem no_high_page_among_nonfull_at_order64 :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localLone {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
    G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  ∀ {n : ℕ} (large : 64 ≤ n) (G C : SimpleGraph (Fin n))
      (hG : G.CliqueFree 4) (hCG : C ≤ G)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (survives : ∀ U : Finset (Fin n), 50 ≤ U.card →
        ∃ Z ⊆ U, localFree G Z ∧ 11 ≤ Z.card)
      {x y : Fin n} (xy : C.Adj x y) (xn : G.degree x ≤ 11) (yn : G.degree y ≤ 11),
    (localEdgePages C s(x,y)).card ≤ 3 := by
  intro localTriangleEdges localColorable localLink localFree localLone
  intro localEdgePages n large G C
  intro hG hCG hfree bad minimal
  intro survives x y xy xn
  intro yn
  have mem_edgePages_pair {V : Type} [Fintype V] {C : SimpleGraph V}
      {v x y : V} : v ∈ localEdgePages C s(x,y) ↔ C.Adj v x ∧ C.Adj v y :=
    Erdos151Order64.mem_edgePages_pair
  classical
  by_contra! four
  let N (u : Fin n) := G.neighborFinset u
  let W := N x ∩ N y
  let c := W.card
  let R (u v : Fin n) := (C.neighborFinset u).filter (fun z => z ≠ v ∧ ¬ G.Adj v z)
  have gx := hCG xy
  have posX := (C.degree_pos_iff_exists_adj x).mpr ⟨y,xy⟩
  have posY := (C.degree_pos_iff_exists_adj y).mpr ⟨x,xy.symm⟩
  have crit := Erdos151DegreeEight.critical_link_conditions C (hG.anti hCG) bad minimal
  have dX := (crit x posX).1
  have dY := (crit y posY).1
  have someBig : 9 ≤ C.degree x ∨ 9 ≤ C.degree y := by
    by_contra! no
    have x8 : C.degree x = 8 := by omega
    have y8 : C.degree y = 8 := by omega
    have ub := DegreeEight.max_degree_four ((C.card_neighborSet_eq_degree x).trans x8)
      (localLink C x) (Erdos151DegreeEight.link_triangle_free (hG.anti hCG) x)
      (crit x posX).2 ⟨y,xy⟩
    have rel : (localEdgePages C s(x,y)).card = (localLink C x).degree ⟨y,xy⟩ :=
      edgePages_card_link C xy
    have ge : 4 ≤ (localLink C x).degree ⟨y,xy⟩ := by rw [← rel]; omega
    exact no_four_page_between_eight_vertices C (hG.anti hCG) bad minimal xy x8 y8
      (le_antisymm ub ge)
  have p4 : 4 ≤ (localEdgePages C s(x,y)).card := by omega
  have c4 : 4 ≤ c := p4.trans (card_le_card (fun w hw => by
    have ad := mem_edgePages_pair.mp hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hCG ad.1).symm,
      (G.mem_neighborFinset _ _).mpr (hCG ad.2).symm⟩))
  have size (a b : Fin n) :
      let Q := N a ∩ N b
      C.degree a ≤ (R a b).card + Q.card + 1 := by
    dsimp only
    have sub : C.neighborFinset a ⊆ insert b (R a b ∪ (N a ∩ N b)) := by
      intro z hz
      by_cases eq : z = b
      · exact mem_insert.mpr (Or.inl eq)
      · by_cases adj : G.Adj b z
        · exact mem_insert_of_mem (mem_union_right _
            (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hz)),
              (G.mem_neighborFinset _ _).mpr adj⟩))
        · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hz,eq,adj⟩))
    have h := card_le_card sub
    rw [C.card_neighborFinset_eq_degree] at h
    exact h.trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
  have rx := size x y
  have ry := size y x
  change C.degree x ≤ (R x y).card + c + 1 at rx
  rw [inter_comm] at ry
  change C.degree y ≤ (R y x).card + c + 1 at ry
  have rsub (a b : Fin n) : R a b ⊆ G.neighborFinset a := fun _ hu =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1))
  obtain ⟨S,sR,sInd,sc⟩ := independent_small_selection hG x (R x y) (rsub _ _)
  obtain ⟨T,tR,tInd,tc⟩ := independent_small_selection hG y (R y x) (rsub _ _)
  have choiceCount : 8 ≤ c + S.card + T.card := by
    by_cases many : 8 ≤ c
    · omega
    · interval_cases c <;> omega
  obtain ⟨_,page⟩ := Erdos151DegreeEight.dense_of_minimal C bad minimal
  have supported {a b : Fin n} (ab : C.Adj a b) : ¬ localLone G a b := by
    intro l
    have h := (page a b ab).trans (Erdos151DegreeEight.trianglePages_le_codegree C a b)
    change 1 < (univ.filter (fun z => C.Adj a z ∧ C.Adj b z)).card at h
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (univ.filter (fun z => C.Adj a z ∧ C.Adj b z)).card)
    exact l.2 z ⟨hCG (mem_filter.mp hz).2.1,hCG (mem_filter.mp hz).2.2⟩
  have hs (u : Fin n) (hu : u ∈ S) : G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ localLone G x u := by
    have ⟨h,_,no⟩ := mem_filter.mp (sR hu)
    have adj := (C.mem_neighborFinset _ _).mp h
    exact ⟨hCG adj,no,supported adj⟩
  have ht (u : Fin n) (hu : u ∈ T) : G.Adj y u ∧ ¬ G.Adj x u ∧ ¬ localLone G y u := by
    have ⟨h,_,no⟩ := mem_filter.mp (tR hu)
    have adj := (C.mem_neighborFinset _ _).mp h
    exact ⟨hCG adj,no,supported adj⟩
  let Z0 := (N x ∪ N y)ᶜ
  let U := Z0 ∪ S ∪ T
  have disS : Disjoint Z0 S := Finset.disjoint_left.mpr (fun w wZ wS =>
    mem_compl.mp wZ (mem_union_left _ ((G.mem_neighborFinset _ _).mpr (hs w wS).1)))
  have disT : Disjoint (Z0 ∪ S) T := Finset.disjoint_left.mpr (fun w hw wt =>
    (mem_union.mp hw).elim
      (fun wZ => mem_compl.mp wZ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr (ht w wt).1)))
      (fun ws => (hs w ws).2.1 (ht w wt).1))
  have cum := card_union_add_card_inter (N x) (N y)
  change (N x ∪ N y).card + c = (N x).card + (N y).card at cum
  have dx : (N x).card = G.degree x := G.card_neighborFinset_eq_degree x
  have dy : (N y).card = G.degree y := G.card_neighborFinset_eq_degree y
  rw [dx,dy] at cum
  have upper : (N x ∪ N y).card ≤ n := by omega
  have fifty : 50 ≤ U.card := by
    change 50 ≤ (Z0 ∪ S ∪ T).card
    rw [card_union_of_disjoint disT,card_union_of_disjoint disS,
      show Z0.card = n-(N x ∪ N y).card by
        change (N x ∪ N y)ᶜ.card = n-(N x ∪ N y).card
        rw [card_compl,Fintype.card_fin]]
    omega
  obtain ⟨Z,sub,hz,z11⟩ := survives U fifty
  have free := extend_from_retained_private_neighbors G hG gx (supported xy) S T hs ht sInd tInd Z sub hz
  have nx : x ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_compl.mp h (mem_union_right _ ((G.mem_neighborFinset _ _).mpr gx.symm))
      · exact G.irrefl (hs x h).1
    · exact (mem_filter.mp (tR h)).2.1 rfl
  have ny : y ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_compl.mp h (mem_union_left _ ((G.mem_neighborFinset _ _).mpr gx))
      · exact (mem_filter.mp (sR h)).2.1 rfl
    · exact G.irrefl (ht y h).1
  have count := hfree _ free
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim gx.ne (fun h => nx (sub h))),
    card_insert_of_notMem (fun h => ny (sub h))] at count
  omega


end Erdos151Order64

end

/- InducedTransfer -/
section

open Finset SimpleGraph Erdos151FreeSets
open scoped Classical

namespace Erdos151Order64

theorem free_set_of_transversal_bound :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n k : ℕ} (G : SimpleGraph (Fin n))
      (kn : k ≤ n) (h : cliqueTransversalNumber G ≤ n-k),
    ∃ S : Finset (Fin n), localFree G S ∧ k ≤ S.card := by
  intro localFree n k G kn
  intro h
  classical
  let sizes : Set ℕ := {i | ∃ T, G.IsCliqueTransversal T ∧ T.card = i}
  have hne : sizes.Nonempty := by
    refine ⟨n,univ,?_,card_fin _⟩
    intro t ht
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by have := ht.2; omega)
    exact ⟨a,ha,mem_univ _⟩
  obtain ⟨T,hT,tCard⟩ := Nat.sInf_mem hne
  refine ⟨Tᶜ,?_,?_⟩
  · intro t ht sub
    obtain ⟨x,hxt,hxT⟩ := hT t ht
    exact mem_compl.mp (sub hxt) hxT
  · change T.card = cliqueTransversalNumber G at tCard
    rw [card_compl,Fintype.card_fin,tCard]
    omega

theorem free_set_transfers_comap :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {m n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (e : Fin m ↪ Fin n) {S : Finset (Fin m)} (hS : localFree (G.comap e) S),
    localFree G (S.map e) := by
  intro localFree m n G hG
  intro e S hS
  classical
  have hK := CliqueFree.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩ hG
  have pattern := (free_iff_pattern hK S).mp hS
  refine (free_iff_pattern hG _).mpr ⟨?_,?_⟩
  · intro a ha b hb lone
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact pattern.1 x hx y hy ⟨lone.1,fun z hz => lone.2 (e z) hz⟩
  · intro a ha b hb c hc ab ac bc
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hc
    exact pattern.2 x hx y hy z hz ab ac bc

theorem order50_free_sets_in_order64 :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (h50 : ∀ K : SimpleGraph (Fin 50), K.CliqueFree 4 → cliqueTransversalNumber K ≤ 39),
    ∀ U : Finset (Fin n), 50 ≤ U.card → ∃ Z ⊆ U, localFree G Z ∧ 11 ≤ Z.card := by
  intro localFree n G hG h50
  classical
  intro U large
  obtain ⟨W,hWU,w50⟩ := exists_subset_card_eq large
  let f : Fin 50 ≃ (W : Set (Fin n)) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe W).trans w50)).symm
  let e : Fin 50 ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  let K := G.comap e
  have hK : K.CliqueFree 4 := CliqueFree.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩ hG
  obtain ⟨S,hS,small⟩ := free_set_of_transversal_bound K (by decide : 11 ≤ 50) (h50 K hK)
  refine ⟨S.map e,?_ ,free_set_transfers_comap G hG e hS,by simpa using small⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact hWU (f y).property


end Erdos151Order64

end

/- Transfer -/
section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151DegreeEight

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩
theorem bound_of_triangleColors :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (col : Sym2 (Fin n) → Bool)
      (hc : ∀ t ∈ localTriangleEdges G,
        ∃ e ∈ t, ∃ f ∈ t, col e ≠ col f),
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro localTriangleEdges n G col hc
  apply transversal_of_edge_coloring G (fun x y => col s(x,y))
    (fun x y => congrArg col (Sym2.eq_swap (a := x) (b := y)))
  intro x y z hxy hxz hyz b h
  exact (good_iff_triangleColors G col).mpr hc x y z hxy hxz hyz b h.1 h.2.1 h.2.2

end Erdos151DegreeEight

end

/- Order64Finish -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets Erdos151DegreeEight
open scoped Classical

namespace Erdos151Order64

theorem free_cap_of_failure :
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ {n : ℕ} (G : SimpleGraph (Fin n))
      (hH : Erdos151.H n = 13) (fails : n - Erdos151.H n < cliqueTransversalNumber G),
    ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12 := by
  intro localFree n G hH fails
  classical
  intro U hU
  have hit : G.IsCliqueTransversal Uᶜ := by
    intro t ht
    obtain ⟨x,hxt,hxu⟩ := not_subset.mp (hU t ht)
    exact ⟨x,hxt,mem_compl.mpr hxu⟩
  have ht : cliqueTransversalNumber G ≤ Uᶜ.card := Nat.sInf_le ⟨Uᶜ,hit,rfl⟩
  rw [card_compl,Fintype.card_fin] at ht
  rw [hH] at fails
  omega

theorem no_failed_core_at_order64 :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localBlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ localSupport id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      localColorable D
  let localLink {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)
  let localCodegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
    (univ.filter fun z => G.Adj a z ∧ G.Adj b z).card
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let localFullVertices {n : ℕ} (G C : SimpleGraph (Fin n)) : Finset (Fin n) :=
    univ.filter (fun v => 0 < C.degree v ∧ G.degree v = 12)
  let localInternalEdges {V : Type} [Fintype V] (C : SimpleGraph V) (B : Finset V) :
      Finset (Sym2 V) :=
    C.edgeFinset ∩ B.sym2
  let localEdgePages {V : Type} [Fintype V] (C : SimpleGraph V) (e : Sym2 V) : Finset V :=
    univ.filter fun v => ∀ x ∈ e, C.Adj v x
  let localBookDegree {n : ℕ} (C : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (localEdgePages C s(u,v)).card
  ∀ {n : ℕ} (large : 64 ≤ n) (G C : SimpleGraph (Fin n))
      (hG : G.CliqueFree 4) (hCG : C ≤ G) (hmax : ∀ u, G.degree u ≤ 12)
      (hfree : ∀ U : Finset (Fin n), localFree G U → U.card ≤ 12)
      (bad : ¬ localColorable (localTriangleEdges C))
      (minimal : ∀ D : SimpleGraph (Fin n), D < C → localColorable (localTriangleEdges D))
      (survives : ∀ U : Finset (Fin n), 50 ≤ U.card → ∃ Z ⊆ U, localFree G Z ∧ 11 ≤ Z.card)
      (blocking : localBlockingSetForTriangleFreeConfigurations (Sym2 (Fin n))),
    False := by
  intro localTriangleEdges localSupport localColorable localBlockingSetForTriangleFreeConfigurations localLink
  intro localCodegree localFree localFullVertices localInternalEdges localEdgePages
  intro localBookDegree n large G C
  intro hG hCG hmax hfree bad
  intro minimal survives blocking
  have mem_internalEdges {V : Type} [Fintype V] {C : SimpleGraph V}
      {B : Finset V} {x y : V} :
      s(x,y) ∈ localInternalEdges C B ↔ C.Adj x y ∧ x ∈ B ∧ y ∈ B :=
    Erdos151Order64.mem_internalEdges
  have book_eq_link_degree {m : ℕ} (C : SimpleGraph (Fin m)) {u v : Fin m}
      (uv : C.Adj u v) : localBookDegree C u v = (localLink C u).degree ⟨v,uv⟩ :=
    Erdos151Order64.book_eq_link_degree C uv
  classical
  let A := localFullVertices G C
  have cap : ∀ e ∈ localInternalEdges C Aᶜ, (localEdgePages C e).card ≤ 3 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨xy,xn,yn⟩ := mem_internalEdges.mp he
      have lowX := (neighbor_not_full_iff G C hmax xy.symm).mp (mem_compl.mp xn)
      have lowY := (neighbor_not_full_iff G C hmax xy).mp (mem_compl.mp yn)
      exact no_high_page_among_nonfull_at_order64 large G C hG hCG hfree bad minimal survives xy
        (by omega) (by omega)
  obtain ⟨eq,out,sat⟩ := full_rank_saturation_of_page_cap large G C hG hCG hmax hfree bad minimal cap
  have three := saturated_core_has_three_pages G C (hG.anti hCG) bad minimal eq
    (fun a ha => (sat a ha).1)
    (fun x y hx hy xy => out _ (mem_internalEdges.mpr ⟨xy,mem_compl.mpr hx,mem_compl.mpr hy⟩))
    (fun a ha => full_link_shape_at_saturation large G C hG hCG hmax hfree bad minimal a ha (sat a ha).1 (sat a ha).2)
  apply bad
  apply colorable_of_cap_three C (hG.anti hCG) blocking
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_cases xy : C.Adj x y
    · have eqcd : localCodegree C x y = localBookDegree C x y :=
        (link_degree C x ⟨y,xy⟩).symm.trans (book_eq_link_degree C xy).symm
      exact (trianglePages_le_codegree C x y).trans (eqcd.trans (three x y xy)).le
    · have empty : (localTriangleEdges C).filter (fun t => s(x,y) ∈ t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨inC, inT⟩ := mem_filter.mp ht
        obtain ⟨_,hxy,_,_,_⟩ := reindex_at_edge inC inT
        exact xy hxy
      change ((localTriangleEdges C).filter (fun t => s(x,y) ∈ t)).card ≤ 3
      rw [empty,card_empty]
      decide

theorem threshold13_comparison_from_order50 :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localBlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ localSupport id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      localColorable D
  ∀ (blocking : ∀ n, localBlockingSetForTriangleFreeConfigurations (Sym2 (Fin n)))
      (h50 : ∀ K : SimpleGraph (Fin 50), K.CliqueFree 4 → cliqueTransversalNumber K ≤ 39)
      {n : ℕ} (hn : 64 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
      (hH : Erdos151.H n = 13),
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro localTriangleEdges localSupport localColorable localBlockingSetForTriangleFreeConfigurations blocking
  intro h50 n hn G hG
  intro hH
  classical
  by_contra! fails
  have uncolored : ¬ localColorable (localTriangleEdges G) := by
    rintro ⟨col,proper⟩
    exact (not_le.mpr fails) (Erdos151DegreeEight.bound_of_triangleColors G col proper)
  obtain ⟨C,hCG,bad,minimal⟩ := unc_color_minimal G uncolored
  have hfree := free_cap_of_failure G hH fails
  have hmax (v : Fin n) : G.degree v ≤ 12 := by
    have h := hfree (G.neighborFinset v) (Erdos151Sparse.neighborhood_free hG v)
    rwa [G.card_neighborFinset_eq_degree] at h
  exact no_failed_core_at_order64 hn G C hG hCG hmax hfree bad minimal
    (order50_free_sets_in_order64 G hG h50) (blocking n)


end Erdos151Order64

end

/- FrontierGlue -/
section

open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets Erdos151DegreeEight
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1


def H1 : Prop :=
  let localSupport {E : Type} [DecidableEq E] (label : E → E) (B : Finset (Finset E)) : Finset E :=
    B.biUnion fun t => t.image label
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localBlockingSetForTriangleFreeConfigurations (E : Type) [DecidableEq E] : Prop :=
    ∀ D : Finset (Finset E), D.Nonempty →
      (∀ t ∈ D, t.card = 3) →
      (∀ e ∈ localSupport id D, (D.filter fun t => e ∈ t).card = 3) →
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
      (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
        ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
      localColorable D
  ∀ n : ℕ, localBlockingSetForTriangleFreeConfigurations (Sym2 (Fin n))


def H2 : Prop := 11 ≤ Erdos151.H 50


def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (n < 64 ∨ Erdos151.H n ≠ 13) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (¬ ∃ (F : SimpleGraph (Fin n)) (r : Fin n → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem comparison_at_order50 :
  let localTriangleEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
      Finset (Finset (Sym2 (Fin n))) :=
    univ.filter fun t =>
      ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {s(x, y), s(x, z), s(y, z)}
  let localColorable {E : Type} [DecidableEq E] (A : Finset (Finset E)) : Prop :=
    ∃ c : E → Bool, ∀ t ∈ A, ∃ e ∈ t, ∃ f ∈ t, c e ≠ c f
  let localFree {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
    ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  ∀ (residual : H3) (G : SimpleGraph (Fin 50)) (hG : G.CliqueFree 4),
    cliqueTransversalNumber G ≤ 50 - Erdos151.H 50 := by
  intro localTriangleEdges localColorable localFree residual G
  intro hG
  classical
  by_cases large : ∃ v, Erdos151.H 50 ≤ G.degree v
  · obtain ⟨v,hv⟩ := large
    let N := G.neighborFinset v
    have hf : localFree G N := Erdos151Sparse.neighborhood_free hG v
    have hit : G.IsCliqueTransversal Nᶜ := by
      intro K hK
      obtain ⟨x,hx,hnx⟩ := not_subset.mp (hf K hK)
      exact ⟨x,hx,mem_compl.mpr hnx⟩
    refine (Nat.sInf_le (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
      from ⟨Nᶜ,hit,rfl⟩)).trans ?_
    rw [card_compl,Fintype.card_fin,G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_left hv 50
  by_cases swap : ∃ (F : SimpleGraph (Fin 50)) (r : Fin 50 → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin 50), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin 50)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q
  · obtain ⟨F,r,hF,lone,exchange⟩ := swap
    exact OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.swap_bound
      OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.rank_minimal G F hG hF lone r exchange
  by_cases hc : localColorable (localTriangleEdges G)
  · obtain ⟨col,proper⟩ := hc
    exact Erdos151DegreeEight.bound_of_triangleColors G col proper
  obtain ⟨C,hCG,bad,minimal⟩ := unc_color_minimal G hc
  let S := (univ : Finset (Fin 50)).filter (fun v => 0 < C.degree v)
  have someT : (localTriangleEdges C).Nonempty := by
    by_contra! empty
    exact bad ⟨fun _ => false,fun t ht => (notMem_empty t (empty ▸ ht)).elim⟩
  have crit := critical_link_conditions C (hG.anti hCG) bad minimal
  have active (v : Fin 50) : v ∈ S ↔ 0 < C.degree v := by simp [S]
  have someS : S.Nonempty := by
    obtain ⟨t,ht⟩ := someT
    obtain ⟨x,y,z,xy,_,_,_⟩ := (mem_filter.mp ht).2
    exact ⟨x,(active x).mpr ((C.degree_pos_iff_exists_adj x).mpr ⟨y,xy⟩)⟩
  have minimum (v : Fin 50) (hv : v ∈ S) : 7 ≤ (S.filter (G.Adj v)).card := by
    have sub : C.neighborFinset v ⊆ S.filter (G.Adj v) := by
      intro w hw
      have vw := (C.mem_neighborFinset _ _).mp hw
      exact mem_filter.mpr ⟨(active w).mpr ((C.degree_pos_iff_exists_adj w).mpr ⟨v,vw.symm⟩),hCG vw⟩
    have bound := card_le_card sub
    rw [C.card_neighborFinset_eq_degree] at bound
    exact (show 7 ≤ 8 by decide).trans ((crit v ((active v).mp hv)).1.trans bound)
  have small (v : Fin 50) : (univ.filter (G.Adj v)).card < Erdos151.H 50 := by
    have eq : univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
    rw [eq,G.card_neighborFinset_eq_degree]
    exact lt_of_not_ge (fun h => large ⟨v,h⟩)
  exact residual 50 G hG (Or.inl (by decide)) small ⟨S,someS,minimum⟩ swap

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.H2 := by
  intro blocking ramsey residual n G hG hdeg hcore hswap
  by_cases hn : 64 ≤ n
  · by_cases th : Erdos151.H n = 13
    · apply Erdos151Order64.threshold13_comparison_from_order50 blocking ?_ hn G hG th
      intro K hK
      exact (comparison_at_order50 residual K hK).trans (by
        change 11 ≤ Erdos151.H 50 at ramsey
        omega)
    · exact residual n G hG (Or.inr th) hdeg hcore hswap
  · exact residual n G hG (Or.inl (Nat.lt_of_not_ge hn)) hdeg hcore hswap


end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1

end
