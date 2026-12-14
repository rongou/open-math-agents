import OMAStatements.S_oeis_a302930
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

namespace MineMask

/-- The indicator of an occupied grid point. -/
def val (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ := if p ∈ S then 1 else 0

/-- The occupancy indicator at a specified offset from a point. -/
def q1 (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (dx dy : ℤ) : ℕ :=
  val S (p.1 + dx, p.2 + dy)

/-- Occupied cardinal neighbors counted from a given point. -/
def axis (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  q1 S p 1 0 + q1 S p (-1) 0 + q1 S p 0 1 + q1 S p 0 (-1)

/-- Occupied diagonal neighbors counted from a given point. -/
def diag (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  q1 S p 1 1 + q1 S p 1 (-1) + q1 S p (-1) 1 + q1 S p (-1) (-1)

end MineMask

namespace MineExpand
abbrev Pt := ℤ × ℤ
def left (p : Pt) : Pt := (p.1-1,p.2)
def down (p : Pt) : Pt := (p.1,p.2-1)
def grow (S : Finset Pt) (f : Pt → Pt) : Finset Pt := S ∪ S.image f
def B (S : Finset Pt) := grow (grow S (fun p => (p.1+1,p.2))) (fun p => (p.1,p.2+1))
def N (S : Finset Pt) := grow (grow (B S) left) down

theorem mem_B {S : Finset Pt} {p : Pt} (hp : p ∈ S) :
    p ∈ B S ∧ (p.1+1,p.2) ∈ B S ∧ (p.1,p.2+1) ∈ B S ∧ (p.1+1,p.2+1) ∈ B S := by
  classical
  have h0 : p ∈ grow S (fun p => (p.1+1,p.2)) := Finset.mem_union_left _ hp
  have h1 : (p.1+1,p.2) ∈ grow S (fun p => (p.1+1,p.2)) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  exact ⟨Finset.mem_union_left _ h0, Finset.mem_union_left _ h1,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h0),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)⟩

theorem grow_bound (S : Finset Pt) (f : Pt → Pt) (a b : Pt → ℤ)
    (ha : ∀ p, a (f p) = a p) (hb : ∀ p, b (f p) < b p) :
    S.card + (S.image a).card ≤ (grow S f).card := by
  classical
  let T := grow S f \ S
  have subset : S.image a ⊆ T.image a := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    let row := S.filter (fun q => a q = a p)
    have hr : row.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    let vals := row.image b
    have hv : vals.Nonempty := hr.image b
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp (vals.min'_mem hv)
    obtain ⟨hqS,hqa⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨f q,Finset.mem_sdiff.mpr ⟨?_,?_⟩,(ha q).trans hqa⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqS)
    · intro hh
      have hr' : f q ∈ row := Finset.mem_filter.mpr ⟨hh,(ha q).trans hqa⟩
      have hle := vals.min'_le (b (f q)) (Finset.mem_image_of_mem b hr')
      have := hb q
      omega
  have hs : S ⊆ grow S f := Finset.subset_union_left
  have hc := (Finset.card_le_card subset).trans Finset.card_image_le
  have hd := Finset.card_sdiff_add_card_eq_card hs
  dsimp [T] at hc
  omega

theorem proj_extra (S T : Finset Pt) (a : Pt → ℤ) (hne : S.Nonempty)
    (hs : S ⊆ T) (step : ∀ p ∈ S, ∃ q ∈ T, a q < a p) :
    (S.image a).card + 1 ≤ (T.image a).card := by
  classical
  let vals := S.image a
  have hv : vals.Nonempty := hne.image a
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (vals.min'_mem hv)
  obtain ⟨q,hq,hlt⟩ := step p hp
  have hn : a q ∉ vals := by
    intro hh
    have := vals.min'_le _ hh
    omega
  have hi : insert (a q) vals ⊆ T.image a := Finset.insert_subset
    (Finset.mem_image_of_mem _ hq) (Finset.image_subset_image hs)
  simpa [Finset.card_insert_of_notMem hn, vals] using Finset.card_le_card hi

theorem expansion (S : Finset Pt) (hne : S.Nonempty) :
    (B S).card + ((B S).image Prod.fst).card + ((B S).image Prod.snd).card + 1 ≤ (N S).card := by
  classical
  have hB : (B S).Nonempty := hne.mono fun _ h => (mem_B h).1
  have h := grow_bound (B S) left Prod.snd Prod.fst (fun _ => rfl) (by intro p; dsimp [left]; omega)
  have v := grow_bound (grow (B S) left) down Prod.fst Prod.snd (fun _ => rfl)
    (by intro p; dsimp [down]; omega)
  have extra := proj_extra (B S) (grow (B S) left) Prod.fst hB Finset.subset_union_left
    (by intro p hp; exact ⟨left p,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp),
                           by dsimp [left]; omega⟩)
  unfold N
  omega

theorem proj_B (S : Finset Pt) (hne : S.Nonempty) :
    (S.image Prod.fst).card+1 ≤ ((B S).image Prod.fst).card ∧
    (S.image Prod.snd).card+1 ≤ ((B S).image Prod.snd).card := by
  classical
  have lift (a : Pt → ℤ) (f : Pt → Pt) (hf : ∀ p ∈ S, f p ∈ B S)
      (ha : ∀ p, a p < a (f p)) : (S.image a).card+1 ≤ ((B S).image a).card := by
    let vals := S.image a
    have hv : vals.Nonempty := hne.image a
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (vals.max'_mem hv)
    have hn : a (f p) ∉ vals := by
      intro hh
      have := vals.le_max' _ hh
      have := ha p
      omega
    have hi : insert (a (f p)) vals ⊆ (B S).image a := Finset.insert_subset
      (Finset.mem_image_of_mem _ (hf p hp)) (Finset.image_subset_image fun _ h => (mem_B h).1)
    simpa [Finset.card_insert_of_notMem hn,vals] using Finset.card_le_card hi
  exact ⟨lift Prod.fst (fun p => (p.1+1,p.2)) (fun _ hp => (mem_B hp).2.1) (by simp),
    lift Prod.snd (fun p => (p.1,p.2+1)) (fun _ hp => (mem_B hp).2.2.1) (by simp)⟩

end MineExpand

namespace A302930

private abbrev w9 := ℤ × ℤ

private def q3 : w9 := (1, 0)
private def q6 : w9 := (-1, 0)
private def w3 : w9 := (0, 1)
private def q4 : w9 := (0, -1)

/-- The number of occupied cardinal neighbors of a point. -/
def straightDegree (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  (if p + (1, 0) ∈ S then 1 else 0) + (if p + (-1, 0) ∈ S then 1 else 0) +
  (if p + (0, 1) ∈ S then 1 else 0) + (if p + (0, -1) ∈ S then 1 else 0)

private def w8 (S : Finset w9) (p : w9) : Prop :=
  p + q3 ∈ S ∨ p + q6 ∈ S

/-- In each occupied fiber, the point maximizing `order` has no occupied successor. -/
private lemma q2 (S T : Finset w9) (projection order : w9 → ℤ)
    (step : w9) (hprojection : ∀ p, projection (p + step) = projection p)
    (hincrease : ∀ p, order p < order (p + step))
    (hclosed : ∀ p ∈ T, p + step ∈ S → p + step ∈ T) :
    (T.image projection).card ≤ (T.filter fun p => p + step ∉ S).card := by
  have hsubset : T.image projection ⊆ (T.filter fun p => p + step ∉ S).image projection := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp hy
    have hfiber : (T.filter fun q => projection q = y).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hp, hpy⟩⟩
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ order hfiber
    obtain ⟨hqT, hqy⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqT, ?_⟩, hqy⟩
    intro hnext
    have hnextFiber : q + step ∈ T.filter fun r => projection r = y :=
      Finset.mem_filter.mpr ⟨hclosed q hqT hnext, (hprojection q).trans hqy⟩
    exact (not_lt_of_ge (hmax (q + step) hnextFiber)) (hincrease q)
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

/-- A set with no point lying at a right-angle turn satisfies the projection bound.
Each occupied row of w8 points and each occupied column of other points supplies
two missing cardinal neighbors. -/
theorem straight_area_bound (S : Finset (ℤ × ℤ))
    (hcorner : ∀ p ∈ S, (p + (1, 0) ∈ S ∨ p + (-1, 0) ∈ S) →
      ¬ (p + (0, 1) ∈ S ∨ p + (0, -1) ∈ S)) :
    2 * S.card ≤ (∑ p ∈ S, (2 - straightDegree S p)) *
      max (S.image Prod.fst).card (S.image Prod.snd).card := by
  classical
  let horizontalPoints := S.filter (w8 S)
  let verticalPoints := S.filter fun p => ¬ w8 S p
  let rightEnds := horizontalPoints.filter fun p => p + q3 ∉ S
  let leftEnds := horizontalPoints.filter fun p => p + q6 ∉ S
  let upEnds := verticalPoints.filter fun p => p + w3 ∉ S
  let downEnds := verticalPoints.filter fun p => p + q4 ∉ S
  let rows := (horizontalPoints.image Prod.snd).card
  let columns := (verticalPoints.image Prod.fst).card
  let width := max (S.image Prod.fst).card (S.image Prod.snd).card
  have hrightLeft (p : w9) : (p + q3) + q6 = p := by
    simp [add_assoc, show q3 + q6 = 0 by decide]
  have hleftRight (p : w9) : (p + q6) + q3 = p := by
    simp [add_assoc, show q6 + q3 = 0 by decide]
  have hupDown (p : w9) : (p + w3) + q4 = p := by
    simp [add_assoc, show w3 + q4 = 0 by decide]
  have hdownUp (p : w9) : (p + q4) + w3 = p := by
    simp [add_assoc, show q4 + w3 = 0 by decide]
  have hright : rows ≤ rightEnds.card := by
    apply q2 S horizontalPoints Prod.snd Prod.fst q3
    · intro p
      simp [q3]
    · intro p
      simp [q3]
    · intro p hp hnext
      refine Finset.mem_filter.mpr ⟨hnext, Or.inr (?_ : (p + q3) + q6 ∈ S)⟩
      rw [hrightLeft]
      exact Finset.mem_of_mem_filter p hp
  have hleft : rows ≤ leftEnds.card := by
    apply q2 S horizontalPoints Prod.snd (fun p => -p.1) q6
    · intro p
      simp [q6]
    · intro p
      simp [q6]
    · intro p hp hnext
      refine Finset.mem_filter.mpr ⟨hnext, Or.inl (?_ : (p + q6) + q3 ∈ S)⟩
      rw [hleftRight]
      exact Finset.mem_of_mem_filter p hp
  have hup : columns ≤ upEnds.card := by
    apply q2 S verticalPoints Prod.fst Prod.snd w3
    · intro p
      simp [w3]
    · intro p
      simp [w3]
    · intro p hp hnext
      refine Finset.mem_filter.mpr ⟨hnext, fun hh => hcorner (p + w3) hnext hh (Or.inr ?_)⟩
      change (p + w3) + q4 ∈ S
      rw [hupDown]
      exact Finset.mem_of_mem_filter p hp
  have hdown : columns ≤ downEnds.card := by
    apply q2 S verticalPoints Prod.fst (fun p => -p.2) q4
    · intro p
      simp [q4]
    · intro p
      simp [q4]
    · intro p hp hnext
      refine Finset.mem_filter.mpr ⟨hnext, fun hh => hcorner (p + q4) hnext hh (Or.inl ?_)⟩
      change (p + q4) + w3 ∈ S
      rw [hdownUp]
      exact Finset.mem_of_mem_filter p hp
  have hhorizontalCard : horizontalPoints.card ≤ rows * width := by
    have hsubset : horizontalPoints ⊆ (S.image Prod.fst) ×ˢ (horizontalPoints.image Prod.snd) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter p hp),
        Finset.mem_image_of_mem _ hp⟩
    calc
      horizontalPoints.card ≤ (S.image Prod.fst).card * rows := by
        simpa [rows] using Finset.card_le_card hsubset
      _ ≤ rows * width := by
        rw [mul_comm rows width]
        exact Nat.mul_le_mul_right rows (le_max_left _ _)
  have hverticalCard : verticalPoints.card ≤ columns * width := by
    have hsubset : verticalPoints ⊆ (verticalPoints.image Prod.fst) ×ˢ (S.image Prod.snd) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
        Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter p hp)⟩
    calc
      verticalPoints.card ≤ columns * (S.image Prod.snd).card := by
        simpa [columns] using Finset.card_le_card hsubset
      _ ≤ columns * width := Nat.mul_le_mul_left columns (le_max_right _ _)
  have hpartition : horizontalPoints.card + verticalPoints.card = S.card :=
    Finset.card_filter_add_card_filter_not (w8 S)
  have hEndsSubset (T : Finset w9) (hT : T ⊆ S) (d : w9) :
      T.filter (fun p => p + d ∉ S) ⊆ S := (Finset.filter_subset _ _).trans hT
  have hsum : (∑ p ∈ S, (2 - straightDegree S p)) =
      rightEnds.card + leftEnds.card + upEnds.card + downEnds.card := by
    have hH : horizontalPoints ⊆ S := Finset.filter_subset _ _
    have hV : verticalPoints ⊆ S := Finset.filter_subset _ _
    rw [Finset.card_eq_sum_ite (hEndsSubset _ hH q3),
      Finset.card_eq_sum_ite (hEndsSubset _ hH q6),
      Finset.card_eq_sum_ite (hEndsSubset _ hV w3),
      Finset.card_eq_sum_ite (hEndsSubset _ hV q4)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hlocal : w8 S p → ¬ (p + w3 ∈ S ∨ p + q4 ∈ S) := hcorner p hp
    change 2 - ((if p + q3 ∈ S then 1 else 0) +
      (if p + q6 ∈ S then 1 else 0) + (if p + w3 ∈ S then 1 else 0) +
      (if p + q4 ∈ S then 1 else 0)) = _
    by_cases hr : p + q3 ∈ S <;> by_cases hl : p + q6 ∈ S <;>
      by_cases hu : p + w3 ∈ S <;> by_cases hd : p + q4 ∈ S <;>
      simp_all [rightEnds, leftEnds, upEnds, downEnds, horizontalPoints, verticalPoints,
        w8]
  have hbudget : 2 * (rows + columns) ≤ ∑ p ∈ S, (2 - straightDegree S p) := by
    rw [hsum]
    omega
  calc
    2 * S.card ≤ 2 * (rows * width + columns * width) := by omega
    _ = (2 * (rows + columns)) * width := by simp only [Nat.mul_assoc, Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right width hbudget

end A302930

namespace A302930

open OMA.S_oeis_a302930 (nbhd sixes)
open MineExpand (Pt N grow left down)

/-- A point belongs to the eight-neighborhood precisely when it lies in the corresponding
three-by-three square and differs from its center. -/
theorem mem_nbhd_iff {p q : ℤ × ℤ} : q ∈ nbhd p ↔
    p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 ∧ q ≠ p := by
  simp [nbhd, and_assoc, and_left_comm, and_comm]

private lemma mine_count_of_mem_sixes {M : Finset Pt} {p : Pt} (hp : p ∈ sixes M) :
    ((nbhd p).filter (· ∈ M)).card = 6 := (Finset.mem_filter.mp hp).2

private lemma w6 {M : Finset Pt} {p : Pt} (hp : p ∈ sixes M) :
    p ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2

private lemma card_nbhd (p : Pt) : (nbhd p).card = 8 := by
  have hx : (Finset.Icc (p.1 - 1) (p.1 + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  have hy : (Finset.Icc (p.2 - 1) (p.2 + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  have hp : p ∈ Finset.Icc (p.1 - 1) (p.1 + 1) ×ˢ Finset.Icc (p.2 - 1) (p.2 + 1) := by
    simp
  rw [nbhd, Finset.card_erase_of_mem hp, Finset.card_product, hx, hy]

private lemma nonmines_card (M : Finset Pt) {p : Pt} (hp : p ∈ sixes M) :
    ((nbhd p).filter (· ∉ M)).card = 2 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := nbhd p) (· ∈ M)
  rw [card_nbhd, mine_count_of_mem_sixes hp] at hpart
  exact Nat.add_left_cancel (show 6 + ((nbhd p).filter (· ∉ M)).card = 6 + 2 from hpart)

/-- A six-cell has only two neighbors available to other six-cells. -/
theorem six_neighbor_count_le (M : Finset (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ sixes M) :
    ((nbhd p).filter (· ∈ sixes M)).card ≤ 2 := by
  rw [← nonmines_card M hp]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqn, hqs⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqn, w6 hqs⟩

private noncomputable def otherNeighbors (M : Finset Pt) (p : Pt) : Finset Pt :=
  (nbhd p).filter fun q => q ∉ M ∧ q ∉ sixes M

private lemma other_neighbors_card (M : Finset Pt) {p : Pt} (hp : p ∈ sixes M) :
    (otherNeighbors M p).card = 2 - ((nbhd p).filter (· ∈ sixes M)).card := by
  let nonmines := (nbhd p).filter (· ∉ M)
  have hsixes : nonmines.filter (· ∈ sixes M) = (nbhd p).filter (· ∈ sixes M) := by
    ext q
    simp only [nonmines, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hs⟩ => ⟨h, hs⟩,
      fun ⟨h, hs⟩ => ⟨⟨h, w6 hs⟩, hs⟩⟩
  have hothers : nonmines.filter (· ∉ sixes M) = otherNeighbors M p := by
    ext q
    simp [nonmines, otherNeighbors, and_assoc]
  have hpart := Finset.card_filter_add_card_filter_not (s := nonmines) (· ∈ sixes M)
  rw [hsixes, hothers, nonmines_card M hp] at hpart
  omega

private lemma q8 {T : Finset Pt} {f : Pt → Pt} {q : Pt}
    (hq : q ∈ grow T f) : ∃ p ∈ T, q = p ∨ q = f p := by
  rcases Finset.mem_union.mp hq with hstay | hstep
  · exact ⟨q, hstay, Or.inl rfl⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hstep
    exact ⟨p, hp, Or.inr rfl⟩

private lemma source_of_mem_N {S : Finset Pt} {q : Pt} (hq : q ∈ N S) :
    ∃ p ∈ S, p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := by
  obtain ⟨a, ha, hqa⟩ := q8 hq
  obtain ⟨b, hb, hab⟩ := q8 ha
  obtain ⟨c, hc, hbc⟩ := q8 hb
  obtain ⟨p, hp, hcp⟩ := q8 hc
  have hdown : q.1 = a.1 ∧ a.2 - 1 ≤ q.2 ∧ q.2 ≤ a.2 := by
    rcases hqa with rfl | rfl <;> simp [down]
  have hleft : a.2 = b.2 ∧ b.1 - 1 ≤ a.1 ∧ a.1 ≤ b.1 := by
    rcases hab with rfl | rfl <;> simp [left]
  have hup : b.1 = c.1 ∧ c.2 ≤ b.2 ∧ b.2 ≤ c.2 + 1 := by
    rcases hbc with rfl | rfl <;> simp
  have hright : c.2 = p.2 ∧ p.1 ≤ c.1 ∧ c.1 ≤ p.1 + 1 := by
    rcases hcp with rfl | rfl <;> simp
  rcases hdown with ⟨hqa₁, hqa₂, hqa₃⟩
  rcases hleft with ⟨hab₁, hab₂, hab₃⟩
  rcases hup with ⟨hbc₁, hbc₂, hbc₃⟩
  rcases hright with ⟨hcp₁, hcp₂, hcp₃⟩
  exact ⟨p, hp, by omega, by omega, by omega, by omega⟩

/-- Each point in the closed neighborhood of the six-cells is a mine, a six-cell, or
one of the remaining non-mine neighbors of a six-cell. -/
theorem outer_bound (M : Finset (ℤ × ℤ)) :
    (N (sixes M)).card ≤ M.card + (sixes M).card +
      ∑ p ∈ sixes M, (2 - ((nbhd p).filter (· ∈ sixes M)).card) := by
  let S := sixes M
  have hsubset : N S ⊆ (M ∪ S) ∪ S.biUnion (otherNeighbors M) := by
    intro q hq
    by_cases hqM : q ∈ M
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hqM)
    by_cases hqS : q ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hqS)
    obtain ⟨p, hp, h₁, h₂, h₃, h₄⟩ := source_of_mem_N hq
    have hne : q ≠ p := by
      intro heq
      exact hqS (heq.symm ▸ hp)
    have hqNbhd := mem_nbhd_iff.mpr ⟨h₁, h₂, h₃, h₄, hne⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨hqNbhd, hqM, hqS⟩⟩)
  calc
    (N S).card ≤ ((M ∪ S) ∪ S.biUnion (otherNeighbors M)).card := Finset.card_le_card hsubset
    _ ≤ (M ∪ S).card + (S.biUnion (otherNeighbors M)).card := Finset.card_union_le _ _
    _ ≤ M.card + S.card + ∑ p ∈ S, (otherNeighbors M p).card :=
      Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun _ hp => other_neighbors_card M hp

end A302930

namespace MineMask

open OMA.S_oeis_a302930 (nbhd)

private abbrev q7 := ℤ × ℤ

private def offsets : Finset q7 :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)}

private def translate (p : q7) : q7 ↪ q7 :=
  ⟨(p + ·), fun _ _ => add_left_cancel⟩

private lemma q5 (p q : q7) : p + q = (p.1 + q.1, p.2 + q.2) := rfl

private lemma mem_offsets_iff {d : q7} : d ∈ offsets ↔
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ d ≠ 0 := by
  constructor
  · simp only [offsets, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · rcases d with ⟨x, y⟩
    rintro ⟨hx₁, hx₂, hy₁, hy₂, hne⟩
    have hx : x = -1 ∨ x = 0 ∨ x = 1 := by
      simp only at hx₁ hx₂
      omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by
      simp only at hy₁ hy₂
      omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | decide

private lemma nbhd_eq_offset_map (p : q7) : nbhd p = offsets.map (translate p) := by
  ext q
  rw [A302930.mem_nbhd_iff, Finset.mem_map]
  constructor
  · rintro ⟨hx₁, hx₂, hy₁, hy₂, hne⟩
    refine ⟨q - p, ?_, ?_⟩
    · apply mem_offsets_iff.mpr
      change -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 ∧ -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1 ∧
        q - p ≠ 0
      exact ⟨by omega, by omega, by omega, by omega, fun h => hne (sub_eq_zero.mp h)⟩
    · change p + (q - p) = q
      rw [add_comm, sub_add_cancel]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hx₁, hx₂, hy₁, hy₂, hne⟩ := mem_offsets_iff.mp hd
    change p.1 - 1 ≤ p.1 + d.1 ∧ p.1 + d.1 ≤ p.1 + 1 ∧
      p.2 - 1 ≤ p.2 + d.2 ∧ p.2 + d.2 ≤ p.2 + 1 ∧ p + d ≠ p
    exact ⟨by omega, by omega, by omega, by omega,
      fun h => hne (add_left_cancel (h.trans (add_zero p).symm))⟩

/-- The full neighborhood count is the sum of the cardinal and diagonal counts. -/
theorem neighbor_split (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    ((nbhd p).filter (· ∈ S)).card = axis S p + diag S p := by
  calc
    ((nbhd p).filter (· ∈ S)).card = ∑ q ∈ nbhd p, val S q :=
      (Finset.sum_boole (· ∈ S) (nbhd p)).symm
    _ = ∑ d ∈ offsets, val S (p + d) := by
      rw [nbhd_eq_offset_map, Finset.sum_map]
      rfl
    _ = axis S p + diag S p := by
      norm_num [offsets, Finset.sum_insert, axis, diag, q1, Prod.mk.injEq,
        q5, Nat.add_assoc]

/-- In the absence of diagonal neighbors, the full degree budget controls the area via
the larger coordinate projection. -/
theorem no_diagonal_area_bound (S : Finset (ℤ × ℤ)) (hdiag : (∑ p ∈ S, diag S p) = 0) :
    2 * S.card ≤ (∑ p ∈ S, (2 - ((nbhd p).filter (· ∈ S)).card)) *
      max (S.image Prod.fst).card (S.image Prod.snd).card := by
  have hzero (p : q7) (hp : p ∈ S) : diag S p = 0 := by
    have hle := Finset.single_le_sum (f := diag S) (fun q _ => Nat.zero_le (diag S q)) hp
    omega
  have hnone (p : q7) (hp : p ∈ S) :
      (p.1 + 1, p.2 + 1) ∉ S ∧ (p.1 + 1, p.2 + (-1)) ∉ S ∧
      (p.1 + (-1), p.2 + 1) ∉ S ∧ (p.1 + (-1), p.2 + (-1)) ∉ S := by
    have h := hzero p hp
    unfold diag at h
    exact ⟨by simpa [q1, val] using (show q1 S p 1 1 = 0 by omega),
      by simpa [q1, val] using (show q1 S p 1 (-1) = 0 by omega),
      by simpa [q1, val] using (show q1 S p (-1) 1 = 0 by omega),
      by simpa [q1, val] using (show q1 S p (-1) (-1) = 0 by omega)⟩
  have hcorner (p : q7) (_ : p ∈ S)
      (hh : p + (1, 0) ∈ S ∨ p + (-1, 0) ∈ S) :
      ¬ (p + (0, 1) ∈ S ∨ p + (0, -1) ∈ S) := by
    rcases hh with hr | hl
    · have hs := hnone (p + (1, 0)) hr
      rintro (hu | hd)
      · exact (show p + (0, 1) ∉ S by simpa [q5, add_assoc] using hs.2.2.1) hu
      · exact (show p + (0, -1) ∉ S by simpa [q5, add_assoc] using hs.2.2.2) hd
    · have hs := hnone (p + (-1, 0)) hl
      rintro (hu | hd)
      · exact (show p + (0, 1) ∉ S by simpa [q5, add_assoc] using hs.1) hu
      · exact (show p + (0, -1) ∉ S by simpa [q5, add_assoc] using hs.2.1) hd
  have hdegree (p : q7) (hp : p ∈ S) :
      ((nbhd p).filter (· ∈ S)).card = A302930.straightDegree S p := by
    rw [neighbor_split, hzero p hp, Nat.add_zero]
    simp [axis, q1, val, A302930.straightDegree, q5]
  have hsum : (∑ p ∈ S, (2 - ((nbhd p).filter (· ∈ S)).card)) =
      ∑ p ∈ S, (2 - A302930.straightDegree S p) :=
    Finset.sum_congr rfl fun p hp => by rw [hdegree p hp]
  rw [hsum]
  exact A302930.straight_area_bound S hcorner

end MineMask

namespace MineTiles
open MineExpand MineMask

theorem shift_sum (S : Finset Pt) (x y : ℤ)
    (inside : ∀ p ∈ S, (p.1+x,p.2+y) ∈ B S) (f : Pt → ℕ) :
    (∑ q ∈ B S, val S (q.1-x,q.2-y) * f (q.1-x,q.2-y)) = ∑ p ∈ S, f p := by
  classical
  let tr : Pt → Pt := fun p => (p.1+x,p.2+y)
  have sub : S.image tr ⊆ B S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact inside p hp
  let g : Pt → ℕ := fun q => val S (q.1-x,q.2-y) * f (q.1-x,q.2-y)
  change (∑ q ∈ B S, g q) = _
  rw [← Finset.sum_subset (f := g) sub (by
    intro q _ hn
    have h : (q.1-x,q.2-y) ∉ S := by
      intro hh
      apply hn
      exact Finset.mem_image.mpr ⟨_,hh,by simp [tr]⟩
    simp [g,val,h])]
  rw [Finset.sum_image (by
    intro a _ b _ hab
    exact Prod.ext (by simpa [tr] using congrArg Prod.fst hab)
      (by simpa [tr] using congrArg Prod.snd hab))]
  apply Finset.sum_congr rfl
  intro p hp
  simp [g,tr,val,hp]

theorem q9 (S : Finset Pt) (x y u v : ℤ)
    (inside : ∀ p ∈ S, (p.1+x,p.2+y) ∈ B S) :
    (∑ q ∈ B S, val S (q.1-x,q.2-y) * val S (q.1-u,q.2-v)) =
      ∑ p ∈ S, q1 S p (x-u) (y-v) := by
  have h := shift_sum S x y inside (fun p => q1 S p (x-u) (y-v))
  have cancel (a b c : ℤ) : a-b+(b-c)=a-c := by omega
  simpa only [q1,cancel] using h

theorem one_sum (S : Finset Pt) (x y : ℤ)
    (inside : ∀ p ∈ S, (p.1+x,p.2+y) ∈ B S) :
    (∑ q ∈ B S, val S (q.1-x,q.2-y)) = S.card := by
  simpa using shift_sum S x y inside (fun _ => 1)

theorem mask_bound (a b c d : ℕ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) :
    2*(a+b+c+d) ≤ 2+a*b+a*c+a*d+b*a+b*c+b*d+c*a+c*b+c*d+d*a+d*b+d*c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide

theorem tile_bound (S : Finset Pt) :
    8*S.card ≤ 2*(B S).card + 2*(∑ p ∈ S, axis S p) + ∑ p ∈ S, diag S p := by
  classical
  have b0 : ∀ p ∈ S, (p.1+0,p.2+0) ∈ B S := by
    intro p hp
    simpa only [add_zero,Prod.mk.eta] using (mem_B hp).1
  have b1 : ∀ p ∈ S, (p.1+1,p.2+0) ∈ B S := by
    intro p hp
    simpa only [add_zero,Prod.mk.eta] using (mem_B hp).2.1
  have b2 : ∀ p ∈ S, (p.1+0,p.2+1) ∈ B S := by
    intro p hp
    simpa only [add_zero,Prod.mk.eta] using (mem_B hp).2.2.1
  have b3 : ∀ p ∈ S, (p.1+1,p.2+1) ∈ B S := by
    intro p hp
    simpa only [add_zero,Prod.mk.eta] using (mem_B hp).2.2.2
  have bit (q : Pt) : val S q = 0 ∨ val S q = 1 := by by_cases h : q ∈ S <;> simp [val,h]
  have bound := Finset.sum_le_sum (s := B S) (fun q _ => mask_bound (val S (q.1-0,q.2-0)) (val S (q.1-1,q.2-0)) (val S (q.1-0,q.2-1)) (val S (q.1-1,q.2-1)) (bit _) (bit _) (bit _) (bit _))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at bound
  rw [one_sum S 0 0 b0, one_sum S 1 0 b1, one_sum S 0 1 b2, one_sum S 1 1 b3] at bound
  rw [q9 S 0 0 1 0 b0] at bound
  rw [q9 S 0 0 0 1 b0] at bound
  rw [q9 S 0 0 1 1 b0] at bound
  rw [q9 S 1 0 0 0 b1] at bound
  rw [q9 S 1 0 0 1 b1] at bound
  rw [q9 S 1 0 1 1 b1] at bound
  rw [q9 S 0 1 0 0 b2] at bound
  rw [q9 S 0 1 1 0 b2] at bound
  rw [q9 S 0 1 1 1 b2] at bound
  rw [q9 S 1 1 0 0 b3] at bound
  rw [q9 S 1 1 1 0 b3] at bound
  rw [q9 S 1 1 0 1 b3] at bound
  norm_num only [Int.reduceSub, Nat.cast_id] at bound
  simp only [axis,diag,Finset.sum_add_distrib]
  omega

end MineTiles

namespace MineGeometry

theorem square_sum (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
  have h := sq_nonneg ((x : ℤ)-(y : ℤ))
  have bound : 4*(x : ℤ)*(y : ℤ) ≤ ((x : ℤ)+(y : ℤ))^2 := by nlinarith only [h]
  exact_mod_cast bound

theorem narrow_rectangle {s H x y : ℕ} (hx : 0<x) (occ : 2*s+H ≤ x*y)
    (length : 2*s ≤ H*(x-1)) : 2*s ≤ (x-1)*y := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
  simp only [Nat.succ_sub_one] at length ⊢
  have m := Nat.mul_le_mul_right q occ
  have h : (q+1)*(2*s) ≤ (q+1)*(q*y) := by nlinarith only [m,length]
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem finish_area {n s H x y A D P : ℕ}
    (hx : 0<x) (hy : 0<y) (box : A≤x*y)
    (tiles : 8*s≤2*A+2*P+D) (slack : H+P+D=2*s)
    (edges : A+x+y+1≤n+s+H)
    (straight : D=0 → 2*s≤H*(max x y-1)) :
    s+2≤n ∧ 8*s≤(n-s-2)^2 := by
  have occ : 2*s+H≤x*y := by omega
  have base : s+x+y+1≤n := by omega
  refine ⟨by omega,?_⟩
  by_cases hd : D=0
  · have len := straight hd
    by_cases hxy : y≤x
    · rw [max_eq_left hxy] at len
      have b := narrow_rectangle hx occ len
      have q := square_sum (x-1) y
      have h := Nat.pow_le_pow_left (show (x-1)+y≤n-s-2 by omega) 2
      nlinarith only [b,q,h]
    · rw [max_eq_right (by omega : x≤y)] at len
      rw [Nat.mul_comm x y] at occ
      have b := narrow_rectangle hy occ len
      have q := square_sum (y-1) x
      have h := Nat.pow_le_pow_left (show (y-1)+x≤n-s-2 by omega) 2
      nlinarith only [b,q,h]
  · have q := square_sum x y
    have h := Nat.pow_le_pow_left (show x+y≤n-s-2 by omega) 2
    nlinarith only [occ,q,h,Nat.zero_le H]

end MineGeometry

namespace ArithmeticCertificate

theorem sqrt_le_succ (n : ℕ) : Nat.sqrt (8 * n - 1) ≤ n + 1 := by
  have h : Nat.sqrt (8 * n - 1) < n + 2 := by
    apply Nat.sqrt_lt'.2
    by_cases hn : 1 ≤ n
    · have hcast : (↑(8 * n - 1 : ℕ) : ℤ) = 8 * (n : ℤ) - 1 := by omega
      suffices (↑(8 * n - 1 : ℕ) : ℤ) < ((n : ℤ) + 2)^2 by exact_mod_cast this
      rw [hcast]
      nlinarith [sq_nonneg ((n : ℤ) - 2)]
    · interval_cases n
      decide
  omega

private theorem stripe_iff {n i k : ℕ} (hi : 2 ≤ i) (hni : i ≤ n / 2) :
    k ≤ (n - 2 * i) * (i - 1) / i ↔
      (n : ℤ) ≤ (i : ℤ) * ((n : ℤ) + 2 - (k : ℤ) - 2 * (i : ℤ)) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < i)]
  have hleft : (↑(n - 2 * i : ℕ) : ℤ) = (n : ℤ) - 2 * (i : ℤ) := by omega
  have hright : (↑(i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  have hcast : k * i ≤ (n - 2 * i) * (i - 1) ↔
      (k : ℤ) * (i : ℤ) ≤ (↑(n - 2 * i : ℕ) : ℤ) * (↑(i - 1 : ℕ) : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, hleft, hright]
  constructor <;> intro h <;> nlinarith only [h]

private theorem stripe_upper {n i : ℕ} (hn : 6 ≤ n) (hi : 2 ≤ i) (hni : i ≤ n / 2) :
    (n - 2 * i) * (i - 1) / i ≤ n + 1 - Nat.sqrt (8 * n - 1) := by
  let k := (n - 2 * i) * (i - 1) / i
  change k ≤ _
  have hk := (stripe_iff hi hni).1 (le_refl k)
  have hpos : 0 < (i : ℤ) := by omega
  have hj : 0 ≤ (n : ℤ) + 2 - (k : ℤ) - 2 * (i : ℤ) := by
    by_contra! hj
    have hneg := mul_neg_of_pos_of_neg hpos hj
    omega
  have hkn : k ≤ n + 2 := by omega
  have hsq : 8 * (n : ℤ) ≤ ((n : ℤ) + 2 - (k : ℤ)) ^ 2 := by
    nlinarith only [hk, sq_nonneg ((n : ℤ) + 2 - (k : ℤ) - 4 * (i : ℤ))]
  have hcast : (↑(n + 2 - k : ℕ) : ℤ) = (n : ℤ) + 2 - (k : ℤ) := by omega
  have hcasting : (↑(8 * n - 1 : ℕ) : ℤ) = 8 * (n : ℤ) - 1 := by omega
  have hsqrt : Nat.sqrt (8 * n - 1) < n + 2 - k := by
    apply Nat.sqrt_lt'.2
    have hlt : (↑(8 * n - 1 : ℕ) : ℤ) < (↑(n + 2 - k : ℕ) : ℤ) ^ 2 := by
      rw [hcast, hcasting]
      linarith
    exact_mod_cast hlt
  omega

/-- The optimal stripe term is the closed square-root expression. -/
theorem stripe_sup {n : ℕ} (hn : 6 ≤ n) :
    (Finset.Icc 2 (n / 2)).sup (fun i => (n - 2 * i) * (i - 1) / i) =
      n + 1 - Nat.sqrt (8 * n - 1) := by
  let t := Nat.sqrt (8 * n - 1) + 1
  let i := (t + 2) / 4
  have htlo : 8 * n ≤ t ^ 2 := by
    have h := Nat.lt_succ_sqrt' (8 * n - 1)
    change 8 * n - 1 < t ^ 2 at h
    omega
  have hthi : t ≤ n + 2 := by
    dsimp [t]
    have h := sqrt_le_succ n
    omega
  have ht7 : 7 ≤ t := by
    by_contra! ht7
    have ht36 : t ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left (by omega) _
    norm_num at ht36
    omega
  have hirange : i ∈ Finset.Icc 2 (n / 2) := by
    rw [Finset.mem_Icc]
    dsimp [i]
    omega
  have hcastt : (8 : ℤ) * (n : ℤ) ≤ (t : ℤ) ^ 2 := by exact_mod_cast htlo
  have hrounded : -2 ≤ (t : ℤ) - 4 * (i : ℤ) ∧ (t : ℤ) - 4 * (i : ℤ) ≤ 1 := by
    dsimp [i]
    omega
  have hroundsq : ((t : ℤ) - 4 * (i : ℤ)) ^ 2 ≤ 4 := by
    have hprod := mul_nonneg
      (show 0 ≤ (t : ℤ) - 4 * (i : ℤ) + 2 by omega)
      (show 0 ≤ 2 - ((t : ℤ) - 4 * (i : ℤ)) by omega)
    nlinarith only [hprod]
  have hclose : (8 : ℤ) * (n : ℤ) ≤
      8 * ((i : ℤ) * ((t : ℤ) - 2 * (i : ℤ))) + 4 := by
    nlinarith only [hcastt, hroundsq]
  have hprod : (n : ℤ) ≤ (i : ℤ) * ((t : ℤ) - 2 * (i : ℤ)) := by omega
  have htk : (t : ℤ) = (n : ℤ) + 2 - (↑(n + 1 - Nat.sqrt (8 * n - 1) : ℕ) : ℤ) := by
    dsimp [t]
    have h := sqrt_le_succ n
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact stripe_upper hn (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  · refine le_trans ?_ (Finset.le_sup (f := fun j => (n - 2 * j) * (j - 1) / j) hirange)
    apply (stripe_iff (Finset.mem_Icc.mp hirange).1 (Finset.mem_Icc.mp hirange).2).2
    rwa [← htk]

/-- Convert the expansion argument's quadratic bound into the required integer bound. -/
theorem geometric_bound {n s : ℕ} (hs : 0 < s) (hn : s + 2 ≤ n)
    (hquad : 8 * s ≤ (n - s - 2) ^ 2) :
    (s : ℤ) ≤ (n : ℤ) + 1 - Nat.sqrt (8 * n - 1) := by
  have hcast : (↑(n - s - 2 : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) - 2 := by omega
  have hcast' : (↑(n - s + 2 : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) + 2 := by omega
  have hsub : (↑(8 * n - 1 : ℕ) : ℤ) = 8 * (n : ℤ) - 1 := by omega
  have hquad' : 8 * (s : ℤ) ≤ (↑(n - s - 2 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hquad
  have hsqrt : Nat.sqrt (8 * n - 1) < n - s + 2 := by
    apply Nat.sqrt_lt'.2
    suffices (↑(8 * n - 1 : ℕ) : ℤ) < (↑(n - s + 2 : ℕ) : ℤ) ^ 2 by exact_mod_cast this
    rw [hcast] at hquad'
    rw [hcast', hsub]
    nlinarith only [hquad']
  omega

end ArithmeticCertificate

namespace StripeCertificate
open OMA.S_oeis_a302930

-- A rectangle of width `width` with one extra column along its first `extra` rows.
private def w0 (rows width extra : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range width ×ˢ Finset.range rows) ∪ ({width} ×ˢ Finset.range extra)

private theorem w4 {rows width extra x y : ℕ} :
    (x,y) ∈ w0 rows width extra ↔
      (x < width ∧ y < rows) ∨ (x = width ∧ y < extra) := by
  simp [w0, and_comm, eq_comm]

private theorem w7 (rows width extra : ℕ) :
    (w0 rows width extra).card = width * rows + extra := by
  unfold w0
  have hd : Disjoint (Finset.range width ×ˢ Finset.range rows)
      (({width} : Finset ℕ) ×ˢ Finset.range extra) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, Nat.one_mul]

private def q0 (offset : ℤ) (p : ℕ × ℕ) : ℤ × ℤ :=
  ((p.1 : ℤ) + offset, 2 * (p.2 : ℤ) + offset)

private theorem w1 (offset : ℤ) : Function.Injective (q0 offset) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [q0, Prod.mk.injEq] at h ⊢
  omega

private def w2 (i L r : ℕ) : Finset (ℤ × ℤ) :=
  (w0 i L r).image (q0 0)

private def stripeSixes (i L r : ℕ) : Finset (ℤ × ℤ) :=
  (w0 (i-1) (L-2) (r-1)).image (q0 1)

private def w5 (x y : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc x (x+2) ×ˢ Finset.Icc y (y+1)).image (q0 0)

private theorem stripeAdjacent_card (x y : ℕ) : (w5 x y).card = 6 := by
  rw [w5, Finset.card_image_of_injective _ (w1 0),
    Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  have hx : x+2+1-x = 3 := by omega
  have hy : y+1+1-y = 2 := by omega
  rw [hx, hy]

private theorem stripeAdjacent_eq {i L r x y : ℕ}
    (hy : y+1 < i) (hx : x+2 < L ∨ (x+2 = L ∧ y+1 < r)) :
    ((nbhd (q0 1 (x,y))).filter (· ∈ w2 i L r)) = w5 x y := by
  ext p
  simp only [Finset.mem_filter, w5, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hnear, hmine⟩
    obtain ⟨⟨u,v⟩, _, rfl⟩ := Finset.mem_image.mp hmine
    refine ⟨(u,v), ?_, rfl⟩
    simp only [nbhd, q0, Finset.mem_erase, Finset.mem_product,
      Finset.mem_Icc] at hnear
    dsimp
    omega
  · rintro ⟨⟨u,v⟩, ⟨⟨hxu,hux⟩,⟨hyv,hvy⟩⟩, rfl⟩
    constructor
    · simp only [nbhd, q0, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc]
      dsimp at hxu hux hyv hvy
      refine ⟨?_, by omega⟩
      intro he
      have he' := congrArg Prod.snd he
      dsimp at he'
      omega
    · apply Finset.mem_image.mpr
      refine ⟨(u,v), w4.mpr ?_, rfl⟩
      dsimp at hxu hux hyv hvy
      omega

private theorem stripe_point_six {i L r x y : ℕ}
    (hy : y+1 < i) (hx : x+2 < L ∨ (x+2 = L ∧ y+1 < r)) :
    q0 1 (x,y) ∈ sixes (w2 i L r) := by
  have hadj := stripeAdjacent_eq hy hx
  have hm : q0 0 (x,y) ∈ w2 i L r := by
    apply Finset.mem_image.mpr
    exact ⟨(x,y), w4.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩
  have hnm : q0 1 (x,y) ∉ w2 i L r := by
    intro h
    obtain ⟨⟨u,v⟩, _, he⟩ := Finset.mem_image.mp h
    simp only [q0, Prod.mk.injEq] at he
    omega
  simp only [sixes, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨⟨⟨q0 0 (x,y),hm,?_⟩, hnm⟩, ?_⟩
  · simp only [nbhd, q0, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc]
    refine ⟨?_, by omega⟩
    intro he
    have he' := congrArg Prod.snd he
    dsimp at he'
    omega
  · rw [hadj, stripeAdjacent_card]

private theorem stripe_subset {i L r : ℕ} (hL : 2 ≤ L) (hr : r ≤ i) :
    stripeSixes i L r ⊆ sixes (w2 i L r) := by
  intro p hp
  unfold stripeSixes at hp
  obtain ⟨⟨x,y⟩, hindex, rfl⟩ := Finset.mem_image.mp hp
  obtain hp | hp := w4.mp hindex
  · exact stripe_point_six (by omega) (Or.inl (by omega))
  · exact stripe_point_six (by omega) (Or.inr ⟨by omega, by omega⟩)

private theorem stripe_quotient_le (n i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ n/2) :
    (n - 2*i) * (i-1) / i ≤ (n/i-2) * (i-1) + (n%i-1) := by
  have hip : 0 < i := by omega
  have hL : 2 ≤ n/i := by
    apply (Nat.le_div_iff_mul_le hip).2
    omega
  have hn : n - 2*i = n%i + i*(n/i-2) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm i 2]
    have h2i : 2*i ≤ i*(n/i) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left i hL
    have hd := Nat.mod_add_div n i
    omega
  have hr : n%i * (i-1) / i ≤ n%i-1 := by
    by_cases h : n%i = 0
    · simp [h]
    · have hmul : n%i * (i-1) < n%i * i :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hd := (Nat.div_lt_iff_lt_mul hip).2 hmul
      omega
  rw [hn, Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ hip]
  omega

/-- With `i` separated mine rows, the stripe board attains at least the formula's term at `i`. -/
theorem exists_stripe {n i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ n/2) :
    ∃ M : Finset (ℤ × ℤ), M.card = n ∧ (n-2*i)*(i-1)/i ≤ (sixes M).card := by
  have hip : 0 < i := by omega
  have hL : 2 ≤ n/i := by
    apply (Nat.le_div_iff_mul_le hip).2
    omega
  have hr : n%i ≤ i := (Nat.mod_lt n hip).le
  refine ⟨w2 i (n/i) (n%i), ?_, ?_⟩
  · rw [w2, Finset.card_image_of_injective _ (w1 0),
      w7, Nat.mul_comm (n/i), Nat.add_comm]
    exact Nat.mod_add_div n i
  · refine (stripe_quotient_le n i hi hi').trans ?_
    have hc := Finset.card_le_card (stripe_subset hL hr)
    simpa only [stripeSixes, Finset.card_image_of_injective _ (w1 1),
      w7] using hc

private theorem stripe_nbhd_card (p : ℤ × ℤ) : (nbhd p).card = 8 := by
  have hp : p ∈ Finset.Icc (p.1-1) (p.1+1) ×ˢ Finset.Icc (p.2-1) (p.2+1) := by
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  rw [nbhd, Finset.card_erase_of_mem hp, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hx : p.1+1+1-(p.1-1) = 3 := by omega
  have hy : p.2+1+1-(p.2-1) = 3 := by omega
  rw [hx, hy]
  decide

theorem achievableSixes_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ M : Finset (ℤ × ℤ), M.card = n ∧ (sixes M).card = k} := by
  refine ⟨n * 8, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  calc
    (sixes M).card ≤ (M.biUnion nbhd).card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    _ ≤ M.card * 8 :=
      Finset.card_biUnion_le_card_mul M nbhd 8 (fun p _ => (stripe_nbhd_card p).le)
    _ = n * 8 := by rw [hM]

/-- The stripe constructions give the full lower bound by the finite maximum. -/
theorem stripe_lower_bound (n : ℕ) :
    (Finset.Icc 2 (n/2)).sup (fun i => (n-2*i)*(i-1)/i) ≤ a n := by
  apply Finset.sup_le
  intro i hi
  obtain ⟨M, hM, h⟩ := exists_stripe (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  exact h.trans (le_csSup (achievableSixes_bddAbove n) ⟨M, hM, rfl⟩)

end StripeCertificate

namespace MineConclusion
open OMA.S_oeis_a302930 MineExpand MineMask

theorem board_upper (M : Finset Pt) :
    (sixes M).card ≤ M.card+1-Nat.sqrt (8*M.card-1) := by
  classical
  let S := sixes M
  by_cases empty : S = ∅
  · change S.card ≤ _
    simp [empty]
  have hs := Finset.nonempty_iff_ne_empty.mpr empty
  let T := B S
  let x := (T.image Prod.fst).card
  let y := (T.image Prod.snd).card
  let H := ∑ p ∈ S, (2-((nbhd p).filter (·∈S)).card)
  let A := ∑ p ∈ S, axis S p
  let D := ∑ p ∈ S, diag S p
  have slack : H+A+D=2*S.card := by
    dsimp only [H,A,D]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _p ∈ S, 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        have a := A302930.six_neighbor_count_le M hp
        have b := neighbor_split S p
        change ((nbhd p).filter (·∈S)).card ≤ 2 at a
        omega
      _ = _ := by simp [Nat.mul_comm]
  have dim := proj_B S hs
  have dx : (S.image Prod.fst).card+1≤x := dim.1
  have dy : (S.image Prod.snd).card+1≤y := dim.2
  have bbox : T.card≤x*y := by
    have sub : T ⊆ (T.image Prod.fst) ×ˢ (T.image Prod.snd) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    simpa [x,y] using Finset.card_le_card sub
  have edge : T.card+x+y+1≤M.card+S.card+H :=
    (expansion S hs).trans (A302930.outer_bound M)
  have h := MineGeometry.finish_area (by omega : 0<x) (by omega : 0<y) bbox
    (MineTiles.tile_bound S) slack edge (by
      intro noDiag
      have small := no_diagonal_area_bound S noDiag
      have dim_bound : max (S.image Prod.fst).card (S.image Prod.snd).card ≤ max x y-1 := by omega
      exact small.trans (Nat.mul_le_mul_left H dim_bound))
  have up := ArithmeticCertificate.geometric_bound (Finset.card_pos.mpr hs) h.1 h.2
  change S.card ≤ _
  omega

end MineConclusion

theorem OMA.solution : type_of% @OMA.S_oeis_a302930.main := by
  intro n hn
  have lower := StripeCertificate.stripe_lower_bound n
  have formula := ArithmeticCertificate.stripe_sup hn
  have sqrtbound := ArithmeticCertificate.sqrt_le_succ n
  have upper : OMA.S_oeis_a302930.a n ≤ n+1-Nat.sqrt (8*n-1) := by
    obtain ⟨M,hM,_⟩ := StripeCertificate.exists_stripe (n:=n) (i:=2) (by decide) (by omega)
    unfold OMA.S_oeis_a302930.a
    refine csSup_le ⟨OMA.S_oeis_a302930.sixes M |>.card,M,hM,rfl⟩ ?_
    rintro k ⟨m,hm,rfl⟩
    simpa [hm] using MineConclusion.board_upper m
  exact ⟨by omega,by omega⟩
