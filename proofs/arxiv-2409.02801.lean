import OMAStatements.S_arxiv_2409_02801
import Mathlib

namespace W282Spin
open OMA.S_arxiv_2409_02801

def nle (x y : Node) : Bool := x.col < y.col || (x.col == y.col && y.row ≤ x.row)

def nodes' (n i j k : Nat) (p : Partition) : List Node :=
  ((List.range (p.length + 1)).flatMap fun row =>
    [true, false].filterMap fun add =>
      let length := p[row]?.getD 0
      let col := if add then length + 1 else length
      if col != 0 && residue n i (row + 1) col == j &&
          valid (2*n+1) i (change p row add) then some ⟨k, row, col, add⟩
      else none).insertionSort (fun x y => nle x y = true)

theorem msort_eq {α : Type} (le : α → α → Bool) [DecidableRel (fun x y => le x y = true)]
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, (le a b || le b a) = true)
    (l : List α) (anti : ∀ a ∈ l, ∀ b ∈ l, le a b → le b a → a = b) :
    List.mergeSort l le = List.insertionSort (fun x y => le x y = true) l := by
  have : Std.Total (fun x y => le x y = true) := ⟨fun a b => by
    have := total a b; simpa [Bool.or_eq_true] using this⟩
  have : IsTrans α (fun x y => le x y = true) := ⟨fun a b c h1 h2 => trans a b c h1 h2⟩
  apply List.Perm.eq_of_pairwise (le := fun x y => le x y = true)
  · intro a b ha hb h1 h2
    exact anti a ((List.mergeSort_perm l le).mem_iff.1 ha) b
      ((List.perm_insertionSort _ l).mem_iff.1 hb) h1 h2
  · exact List.pairwise_mergeSort trans total l
  · exact List.pairwise_insertionSort _ l
  · exact (List.mergeSort_perm l le).trans (List.perm_insertionSort _ l).symm

theorem hlp {c : Prop} [Decidable c] {x y : Node} (h : (if c then some x else none) = some y) :
    x = y := by
  split_ifs at h
  exact Option.some.inj h

theorem nodes_eq : nodes = nodes' := by
  funext n i j k p
  unfold nodes nodes'
  apply msort_eq
  · intro a b c h1 h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  · intro a ha b hb h1 h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    obtain ⟨r1, -, add1, hadd1, e1⟩ := ha
    obtain ⟨r2, -, add2, hadd2, e2⟩ := hb
    try dsimp only at e1 e2
    have e1' := hlp e1
    have e2' := hlp e2
    subst e1' e2'
    simp only at h1 h2
    have hr : r1 = r2 := by
      rcases hadd1 with rfl | rfl <;> rcases hadd2 with rfl | rfl <;> simp at h1 h2 <;> omega
    subst hr
    rcases hadd1 with rfl | rfl <;> rcases hadd2 with rfl | rfl <;> simp at h1 h2 ⊢

end W282Spin

open OMA.S_arxiv_2409_02801 W282Spin in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) := by
  intro h
  have key := (h 1 (by norm_num) [0, 0] (by simp) (by decide) (by decide)).1 [0, 0, 1, 0]
    (by intro j hj; simp at hj; omega)
  have h1 : (spinWord 1 [0, 0] [0, 0, 1, 0]).isSome = false := by
    unfold spinWord spinStep completeSignature doubleZero
    rw [nodes_eq]
    decide +kernel
  have h2 : (crystalWord 1 [0, 0] [0, 0, 1, 0]).isSome = true := by
    decide +kernel
  rw [h1, h2] at key
  exact Bool.false_ne_true key
