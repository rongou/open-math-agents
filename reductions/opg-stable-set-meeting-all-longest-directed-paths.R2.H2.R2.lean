import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2

import Mathlib.Data.Finset.Max

/-!
# Odd directed closed walks in the Laborde–Payan–Xuong conjecture

Every longest path meets a kernel or a stable outward-dominating set. An odd
directed closed walk is represented by reachability from `(v, false)` to
`(v, true)` after adjoining a bit that flips at every arc.

The kernel construction in the absence of such walks uses a sink strongly
connected class. Its even-reachability class is a kernel within the class.
Remove the class and the vertices with an arc into the kernel, and recurse.
This is the finite case of Richardson's kernel theorem (1953).

The two remaining cases distinguish oriented graphs from digraphs with a
pair of opposite arcs.
-/

-- Credit: @pRizz

namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2_H2_R2

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths
open Relation
open scoped Finset

private theorem kernel_meets_longest {V : Type*} {D : Digraph V} {S : Set V}
    (absorb : ∀ v ∉ S, ∃ w ∈ S, D.Adj v w)
    {n : ℕ} {p : Fin (n + 1) → V} (hp : IsDirectedPath D p)
    (hmax : ∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) :
    ∃ i, p i ∈ S := by
  by_contra h
  obtain ⟨w, hw, hedge⟩ := absorb (p (Fin.last n)) (fun hm => h ⟨_, hm⟩)
  have hfresh : w ∉ Set.range p := fun ⟨i, hi⟩ => h ⟨i, hi ▸ hw⟩
  have hext : IsDirectedPath D (Fin.snoc p w) := by
    refine ⟨Fin.snoc_injective_of_injective hp.1 hfresh, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact hedge
    | cast j =>
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact hp.2 j
  exact Nat.not_succ_le_self n (hmax (n + 1) _ hext)

private theorem source_kernel_meets_longest {V : Type*} {D : Digraph V} {S : Set V}
    (dominate : ∀ v ∉ S, ∃ w ∈ S, D.Adj w v)
    {n : ℕ} {p : Fin (n + 1) → V} (hp : IsDirectedPath D p)
    (hmax : ∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) :
    ∃ i, p i ∈ S := by
  by_contra h
  obtain ⟨w, hw, hedge⟩ := dominate (p 0) (fun hm => h ⟨_, hm⟩)
  have hfresh : w ∉ Set.range p := fun ⟨i, hi⟩ => h ⟨i, hi ▸ hw⟩
  have hext : IsDirectedPath D (Fin.cons w p) := by
    refine ⟨Fin.cons_injective_of_injective hfresh hp.1, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact hedge
    | succ j =>
      simp only [Fin.castSucc_succ, Fin.cons_succ]
      exact hp.2 j
  exact Nat.not_succ_le_self n (hmax (n + 1) _ hext)

private theorem lift_parity {V : Type*} {A : V → V → Prop} {u v : V}
    (h : ReflTransGen A u v) (b : Bool) :
    ∃ c, ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (u, b) (v, c) := by
  induction h with
  | refl => exact ⟨b, .refl⟩
  | tail _ edge ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨!c, hc.tail ⟨edge, rfl⟩⟩

private theorem flip_parity {V : Type*} {A : V → V → Prop} {u v : V} {b c : Bool}
    (h : ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (u, b) (v, c)) :
    ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (u, !b) (v, !c) := by
  apply h.lift (fun p => (p.1, !p.2))
  intro p q hp
  exact ⟨hp.1, congrArg Bool.not hp.2⟩

private theorem even_odd_disjoint {V : Type*} {A : V → V → Prop} {r v : V}
    (noOdd : ¬ ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (r, true))
    (hback : ReflTransGen A v r)
    (heven : ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (v, false))
    (hodd : ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (v, true)) : False := by
  obtain ⟨b, hb⟩ := lift_parity hback false
  cases b
  · exact noOdd (hodd.trans (flip_parity hb))
  · exact noOdd (heven.trans hb)

private theorem forward_even {V : Type*} {A : V → V → Prop} {r v : V}
    (hreach : ReflTransGen A r v)
    (hoddOnly : ¬ ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (v, false)) :
    ∀ w, A v w → ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (w, false) := by
  obtain ⟨b, hb⟩ := lift_parity hreach false
  cases b
  · exact (hoddOnly hb).elim
  · exact fun w he => hb.tail ⟨he, rfl⟩

private theorem even_reachable {V : Type*} {A : V → V → Prop} {r x : V}
    (h : ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (x, false)) :
    ReflTransGen A r x :=
  h.lift Prod.fst (fun _ _ he => he.1)

private theorem sink_class {V : Type*} [Fintype V] [Nonempty V] (A : V → V → Prop) :
    ∃ r : V, ∀ x, ReflTransGen A r x → ReflTransGen A x r := by
  classical
  let reachable (v : V) : Finset V := Finset.univ.filter (ReflTransGen A v)
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_min_image Finset.univ (fun v => #(reachable v)) Finset.univ_nonempty
  refine ⟨r, fun x hx => ?_⟩
  have hsubset : reachable x ⊆ reachable r := by
    intro y hy
    simpa [reachable] using hx.trans (by simpa [reachable] using hy)
  have heq := Finset.eq_of_subset_of_card_le hsubset (hr x (Finset.mem_univ x))
  have hm : r ∈ reachable x := by rw [heq]; simp [reachable, ReflTransGen.refl]
  simpa [reachable] using hm

private theorem sink_kernel {V : Type*} [Fintype V] [Nonempty V] {A : V → V → Prop}
    (noOdd : ∀ v, ¬ ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (v, false) (v, true)) :
    ∃ r : V, ∃ K : Set V, r ∈ K ∧
      (∀ x ∈ K, ReflTransGen A r x) ∧
      (∀ x ∈ K, ∀ y ∈ K, ¬ A x y) ∧
      (∀ x, ReflTransGen A r x → x ∉ K → ∃ y ∈ K, A x y) := by
  obtain ⟨r, hback⟩ := sink_class A
  let K : Set V := {x | ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (r, false) (x, false)}
  refine ⟨r, K, ReflTransGen.refl, fun x hx => even_reachable hx, ?_, ?_⟩
  · intro x hx y hy hedge
    exact even_odd_disjoint (noOdd r) (hback y (even_reachable hy)) hy (hx.tail ⟨hedge, rfl⟩)
  · intro x hx hxK
    rcases (hback x hx).cases_head with hxr | ⟨y, hedge, _⟩
    · exact (hxK (hxr ▸ ReflTransGen.refl)).elim
    · exact ⟨y, forward_even hx hxK y hedge, hedge⟩

private theorem kernel_of_no_odd_walk_aux (n : ℕ)
    (V : Type u) [Fintype V] (hcard : Fintype.card V = n)
    (A : V → V → Prop)
    (noOdd : ∀ v, ¬ ReflTransGen (fun p q : V × Bool => A p.1 q.1 ∧ q.2 = !p.2) (v, false) (v, true)) :
    ∃ S : Set V, (∀ x ∈ S, ∀ y ∈ S, ¬ A x y) ∧ ∀ x ∉ S, ∃ y ∈ S, A x y := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases isEmpty_or_nonempty V with
    | inl hempty =>
      exact ⟨∅, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    | inr hnonempty =>
      obtain ⟨r, K, hrK, hreach, hstable, habsorb⟩ := sink_kernel noOdd
      let U := {x : V // ¬ ReflTransGen A r x ∧ ∀ y ∈ K, ¬ A x y}
      let B : U → U → Prop := fun x y => A x.val y.val
      have hlt : Fintype.card U < n := by
        rw [← hcard]
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        intro hsurj
        obtain ⟨x, hx⟩ := hsurj r
        exact x.property.1 (by rw [hx])
      have noOddB (x : U) : ¬ ReflTransGen (fun p q : U × Bool => B p.1 q.1 ∧ q.2 = !p.2) (x, false) (x, true) := by
        intro h
        apply noOdd x
        apply h.lift (fun p : U × Bool => (p.1.val, p.2))
        intro p q hp
        exact hp
      obtain ⟨T, hT, hTabsorb⟩ := ih _ hlt U rfl B noOddB
      refine ⟨K ∪ Subtype.val '' T, ?_, ?_⟩
      · intro x hx y hy hedge
        rcases hx with hx | ⟨x', hx', rfl⟩ <;> rcases hy with hy | ⟨y', hy', rfl⟩
        · exact hstable x hx y hy hedge
        · exact y'.property.1 ((hreach x hx).tail hedge)
        · exact x'.property.2 y hy hedge
        · exact hT x' hx' y' hy' hedge
      · intro x hx
        have hxK : x ∉ K := fun h => hx (Or.inl h)
        by_cases hrx : ReflTransGen A r x
        · obtain ⟨y, hy, hedge⟩ := habsorb x hrx hxK
          exact ⟨y, Or.inl hy, hedge⟩
        by_cases hab : ∃ y ∈ K, A x y
        · obtain ⟨y, hy, hedge⟩ := hab
          exact ⟨y, Or.inl hy, hedge⟩
        let x' : U := ⟨x, hrx, fun y hy hedge => hab ⟨y, hy, hedge⟩⟩
        obtain ⟨y, hy, hedge⟩ := hTabsorb x' (fun h => hx (Or.inr ⟨x', h, rfl⟩))
        exact ⟨y.val, Or.inr ⟨y, hy, rfl⟩, hedge⟩

/-- Oriented graphs with an odd directed closed walk and neither kind of kernel. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ D.Adj v v) →
    (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) →
    (∃ v, ReflTransGen
      (fun p q : Fin N × Bool => D.Adj p.1 q.1 ∧ q.2 = !p.2) (v, false) (v, true)) →
    (∀ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) →
      (∃ u ∉ S, ∀ w ∈ S, ¬ D.Adj u w) ∧ (∃ v ∉ S, ∀ w ∈ S, ¬ D.Adj w v)) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

/-- Digraphs with opposite arcs, an odd directed closed walk and neither kind of kernel. -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ D.Adj v v) →
    (∃ u v, D.Adj u v ∧ D.Adj v u) →
    (∃ v, ReflTransGen
      (fun p q : Fin N × Bool => D.Adj p.1 q.1 ∧ q.2 = !p.2) (v, false) (v, true)) →
    (∀ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) →
      (∃ u ∉ S, ∀ w ∈ S, ¬ D.Adj u w) ∧ (∃ v ∉ S, ∀ w ∈ S, ¬ D.Adj w v)) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

theorem main : H1 → H2 → OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H2 := by
  intro h1 h2 N D hl _
  classical
  by_contra hsol
  have hblocked (S : Set (Fin N)) (hS : S.Pairwise (fun u v => ¬ D.Adj u v)) :
      (∃ u ∉ S, ∀ w ∈ S, ¬ D.Adj u w) ∧ (∃ v ∉ S, ∀ w ∈ S, ¬ D.Adj w v) := by
    constructor
    · by_contra! habsorb
      exact hsol ⟨S, hS, fun _ _ hp hm => kernel_meets_longest habsorb hp hm⟩
    · by_contra! hdominate
      exact hsol ⟨S, hS, fun _ _ hp hm => source_kernel_meets_longest hdominate hp hm⟩
  have hodd : ∃ v, ReflTransGen
      (fun p q : Fin N × Bool => D.Adj p.1 q.1 ∧ q.2 = !p.2) (v, false) (v, true) := by
    by_contra! hno
    obtain ⟨S, hS, habsorb⟩ := kernel_of_no_odd_walk_aux _ (Fin N) rfl D.Adj hno
    refine hsol ⟨S, ?_, fun _ _ hp hm => kernel_meets_longest habsorb hp hm⟩
    intro u hu v hv _
    exact hS u hu v hv
  by_cases hpair : ∃ u v, D.Adj u v ∧ D.Adj v u
  · exact hsol (h2 N D hl hpair hodd hblocked)
  · exact hsol (h1 N D hl (fun u v h => hpair ⟨u, v, h⟩) hodd hblocked)

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2_H2_R2
