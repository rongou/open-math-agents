import OMAStatements.S_mo_144853
import Mathlib

open OMA.S_mo_144853
namespace ExampleDisk
abbrev D := Fin 7 × Fin 3
private def V : Fin 7 → Fin 3 → Fin 5 := ![![0,1,2], ![1,0,2], ![0,1,3], ![1,0,3], ![0,1,4], ![1,0,4], ![0,0,1]]
private def E : Fin 7 → Fin 3 → Fin 11 := ![![0,4,5], ![1,5,4], ![1,6,7], ![2,7,6], ![2,8,9], ![3,9,8], ![10,3,0]]
private def O (d : D) : D := (![![(6,2),(1,2),(1,1)], ![(2,0),(0,2),(0,1)], ![(1,0),(3,2),(3,1)], ![(4,0),(2,2),(2,1)], ![(3,0),(5,2),(5,1)], ![(6,1),(4,2),(4,1)], ![(6,0),(5,0),(0,0)]] : Fin 7 → Fin 3 → D) d.1 d.2
private def rot (d : D) : D := ((O d).1, (O d).2 + 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def disk : DiskTriangulation 4 where
  numEdges := 11
  numFaces := 7
  eb := 10
  vert := V
  edge := E
  bdry_dart := (6,0)
  opp := O
  bdry_unique := by decide
  bdry_loop := by decide
  no_interior_loops := by decide
  opp_bdry := by decide
  opp_ne_self := by decide
  opp_invol := by decide
  opp_edge := by decide
  opp_orient := by decide
  edge_unique := by decide
  edge_surj := by decide
  no_interior_multiedge := by decide
  vertex_link_single := by
    have h : ∀ a b : D, V a.1 a.2 = V b.1 b.2 → ∃ k : Fin 9, rot^[k.val] a = b := by decide
    have j : ∀ x : Fin 5, ∃ a : D, V a.1 a.2 = x := by decide
    intro x
    refine ⟨j x, ?_⟩
    intro a b ha hb
    obtain ⟨k,hk⟩ := h a b (ha.trans hb.symm)
    exact ⟨k.val,hk⟩
  connected := by
    have h : ∀ x : Fin 5, ∃ t i, V t i = x ∧ V t (i+1) = 0 := by decide
    have j : ∀ x : Fin 5, ∃ t i, V t i = 0 ∧ V t (i+1) = x := by decide
    intro u v
    exact (Relation.ReflTransGen.single (h u)).tail (j v)
  euler_disk := by decide

private lemma smallNext : ∀ t i, 2 ≤ V t i → V t (i+1) < 2 := by decide
end ExampleDisk

open ExampleDisk in
theorem OMA.solution : type_of% @OMA.S_mo_144853.main := by
  intro h
  obtain ⟨f,hf⟩ := h 4 disk
  let g (a : Fin 3) : Fin 5 := f (f.symm (Fin.natAdd 2 a) + 1)
  have bound (a : Fin 3) : (g a).val < 2 := by
    obtain ⟨t,i,ht,hi⟩ := hf (f.symm (Fin.natAdd 2 a))
    simp only [Equiv.apply_symm_apply] at ht
    change V t i = _ at ht
    change V t (i+1) = g a at hi
    rw [← hi]
    apply smallNext
    rw [ht]
    change 2 ≤ 2 + a.val
    omega
  let q (a : Fin 3) : Fin 2 := ⟨(g a).val,bound a⟩
  have inj : Function.Injective q := by
    intro a b hab
    have hv : (g a).val = (g b).val := by
      grind
    have hh : g a = g b := Fin.ext hv
    have he := f.injective hh
    have hj := f.symm.injective (add_right_cancel he)
    apply Fin.ext
    have hx := congrArg Fin.val hj
    change 2 + a.val = 2 + b.val at hx
    omega
  have bad := Fintype.card_le_of_injective q inj
  norm_num at bad
