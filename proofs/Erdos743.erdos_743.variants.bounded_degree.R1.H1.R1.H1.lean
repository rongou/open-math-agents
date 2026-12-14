import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1
import Mathlib

/-! Leaf bounds for a finite tree. The original proof by @ivillar partitions the
vertices by degree. Here two pointwise inequalities are summed directly. -/
open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H1 := by
  intro k G hk hT L B
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have total : ∑ v, G.degree v + 2 = 2 * k := by
    rw [sum_degrees_eq_twice_card_edges]
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have vertices (v : Fin k) :
      (if G.degree v ≠ 2 then 1 else 0) + 2 ≤
      G.degree v + (if G.degree v = 1 then 2 else 0) := by
    have := hT.connected.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  have degrees (v : Fin k) :
      (if G.degree v ≠ 2 then G.degree v else 0) + 6 ≤
      3 * G.degree v + (if G.degree v = 1 then 4 else 0) := by
    have := hT.connected.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  have hv := sum_le_sum (s := univ) (fun v _ => vertices v)
  have hd := sum_le_sum (s := univ) (fun v _ => degrees v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_one, ← mul_sum] at hv hd
  dsimp only [L, B]
  omega
