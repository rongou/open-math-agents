import OMAStatements.S_mo_95183
import Mathlib

open Polynomial
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95183.main) := by
  intro h
  let π : Representation ℂ (Equiv.Perm (Fin 2)) ℂ := 1
  obtain ⟨p, hp, he⟩ := h 1 π (fun _ => 0) (-1)
  letI : Unique {i : Fin 2 // i ≠ 0} := ⟨⟨⟨1, by decide⟩, by decide⟩, by decide⟩
  let q := X * p.derivative + C 2 * p
  have hq (z : ℂ) (hz : z ≠ 0) : q.eval z = 0 := by
    have hh := he z (fun _ => hz)
    simp [π, Fintype.sum_unique] at hh
    simp [q]
    rw [hh]
    field_simp
    ring
  have hzero : q = 0 := eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => hq z hz)
  have hd : derivative (X^2 * p) = X * q := by
    simp only [q, derivative_mul, derivative_X_sq]
    ring
  rw [hzero, mul_zero] at hd
  have hn := derivative_eq_zero.mp hd
  rw [natDegree_X_pow_mul 2 hp] at hn
  omega

