import OMAStatements.S_mo_415055
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_415055.main := by
  intro r t ht h0
  set s : Finset (Fin (r + 1)) := Finset.univ
  have hs : s.card = r + 1 := by simp [s]
  let P : ℂ[X] := X ^ (r + 1) - Lagrange.nodal s t
  have hmon : (Lagrange.nodal s t).Monic := Lagrange.nodal_monic
  have hdegN : (Lagrange.nodal s t).natDegree = r + 1 := by
    rw [Lagrange.natDegree_nodal, hs]
  have hP : P.degree < s.card := by
    rw [hs]
    have := Polynomial.degree_sub_lt_left (p := X ^ (r + 1)) (q := Lagrange.nodal s t)
      (by rw [degree_X_pow, degree_eq_natDegree hmon.ne_zero, hdegN])
      (pow_ne_zero _ X_ne_zero)
      (by rw [leadingCoeff_X_pow, hmon.leadingCoeff])
    simpa [degree_X_pow] using this
  have key := Lagrange.coeff_eq_sum (s := s) (v := t) (fun a _ b _ h => ht h) hP
  have hcoef : P.coeff (s.card - 1) = ∑ j, t j := by
    have h1 := Lagrange.nodal_eq s t ▸ Polynomial.prod_X_sub_C_coeff_card_pred s t (by rw [hs]; omega)
    rw [hs] at h1
    simp only [P, coeff_sub, coeff_X_pow, hs, h1]
    simp [s]
  have heval : ∀ j ∈ s, P.eval (t j) = t j ^ (r + 1) := by
    intro j hj
    simp [P, Lagrange.eval_nodal_at_node hj]
  rw [hcoef] at key
  rw [key]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [heval j hj]
  have hcard : (s.erase j).card = r := by rw [Finset.card_erase_of_mem hj, hs]; rfl
  have hne : ∀ i ∈ s.erase j, t j - t i ≠ 0 := by
    intro i hi
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hi) (ht h).symm)
  have hprod : ∏ i ∈ s.erase j, (1 - t i / t j)⁻¹ = ∏ i ∈ s.erase j, (t j * (t j - t i)⁻¹) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have := hne i hi
    have := h0 j
    field_simp
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib]
  ring
