import OMAStatements.S_mo_390097
import Mathlib
open Finset
open OMA.S_mo_390097
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_390097.main := by
  classical
  intro d n lam row col hd hl hinj hshape
  let rs := groupSet (fun i => (row i).1)
  let cs := groupSet col
  let B : Tensor d n := fun x => if x = row then 1 else 0
  let T := young (fun i => (row i).1) col B
  have hr (q : Perm d) (hq : q ∈ rs) (i : Fin d) : row (q i) = row i := Fin.ext ((mem_filter.1 hq).2 i)
  have formula (x : Fin d → Fin n) : T x = ∑ p ∈ cs, (if x ∘ p = row then ((Equiv.Perm.sign p : ℤ) : ℂ) * rs.card else 0) := by
    unfold T young
    apply sum_congr rfl
    intro p hp
    have hh (q : Perm d) (hq : q ∈ rs) : B (x ∘ p ∘ q) = (if x ∘ p = row then 1 else 0) := by
      unfold B
      congr 1
      apply propext
      constructor
      · intro he
        funext i
        obtain ⟨j,rfl⟩ := q.surjective i
        exact (congrFun he j).trans (hr q hq j).symm
      · intro he
        funext i
        exact (congrFun he (q i)).trans (hr q hq i)
    change _ * (∑ q ∈ rs, _) = _
    rw [sum_congr rfl hh]
    split_ifs <;> simp
  have idmem (l : Fin d → ℕ) : (1 : Perm d) ∈ groupSet l := mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩
  refine ⟨T, ?_, ⟨B,rfl⟩, ?_⟩
  · intro hz
    have he := formula row
    rw [sum_eq_single (1 : Perm d)] at he
    · have hpos : 0 < rs.card := card_pos.2 ⟨1,idmem _⟩
      have hz' : (rs.card : ℂ) = 0 := by simpa [hz, Function.comp_def] using he.symm
      exact hpos.ne' (Nat.cast_eq_zero.1 hz')
    · intro p hp hn
      split_ifs with heq
      · exfalso
        apply hn
        apply Equiv.ext
        intro i
        apply hinj
        exact Prod.ext (congrFun heq i) ((mem_filter.1 hp).2 i)
      · rfl
    · simp [idmem,cs]
  · suffices h : T ∈ low cs.card from ⟨h,subset_closure h⟩
    let e := cs.equivFin.symm
    let start : Fin d := ⟨0,hd⟩
    refine ⟨fun k i j => (if i = start then (((Equiv.Perm.sign (e k).1 : ℤ) : ℂ) * rs.card) else 1) * (if j = row ((e k).1.symm i) then 1 else 0), ?_⟩
    intro x
    rw [formula, ← sum_coe_sort cs]
    refine (Equiv.sum_comp e (fun k => if x ∘ (k : Perm d) = row then (((Equiv.Perm.sign (k : Perm d) : ℤ) : ℂ) * rs.card) else 0)).symm.trans ?_
    apply sum_congr rfl
    intro k hk
    simp only [prod_mul_distrib]
    have hc (z : ℂ) : (∏ i : Fin d, if i = start then z else 1) = z := by simp
    rw [hc]
    by_cases he : x ∘ (e k).1 = row
    · have h (i : Fin d) : x i = row ((e k).1.symm i) := by simpa [Function.comp_def] using congrFun he ((e k).1.symm i)
      simp [he,h]
    · have hn : ∃ i, x i ≠ row ((e k).1.symm i) := by
        by_contra! hh
        apply he
        funext j
        simpa [Function.comp_def] using hh ((e k).1 j)
      obtain ⟨i,hi⟩ := hn
      have hzero : (∏ j, (if x j = row ((e k).1.symm j) then (1:ℂ) else 0)) = 0 := prod_eq_zero (mem_univ i) (if_neg hi)
      simp [he,hzero]
