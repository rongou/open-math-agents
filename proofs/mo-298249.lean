import OMAStatements.S_mo_298249
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open OMA.S_mo_298249
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_298249.main := by
  classical
  intro n hn Γ ho hproper hsym hpos x hx
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f (j : Fin n) : Fin n → ℝ := x ∘ Equiv.addRight j
  have hf (j : Fin n) : f j ∈ Γ := hsym (Equiv.addRight j) x hx
  have hall (s : Finset (Fin n)) (hs : s.Nonempty) : (∑ j ∈ s, f j) ∈ Γ := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => simpa using hf j
    | cons j s hj hs ih =>
      rw [Finset.sum_cons]
      exact Γ.add_mem (hf j) ih
  have heq : (∑ j, f j) = fun _ : Fin n => ∑ j, x j := by
    funext i
    rw [Finset.sum_apply]
    change (∑ j : Fin n, x (i + j)) = ∑ j, x j
    exact Equiv.sum_comp (Equiv.addLeft i) x
  have hc : (fun _ : Fin n => ∑ j, x j) ∈ Γ :=
    heq ▸ hall Finset.univ Finset.univ_nonempty
  by_contra h
  have hz : (0 : Fin n → ℝ) ∈ Γ := by
    by_cases he : (∑ j, x j) = 0
    · change (fun _ : Fin n => (0 : ℝ)) ∈ Γ
      simpa only [he] using hc
    · have hp : 0 < -(∑ j, x j) :=
        neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) he)
      have hm := Γ.add_mem hc (hpos (fun _ => -(∑ j, x j)) (fun _ => hp))
      have he' : (fun _ : Fin n => ∑ j, x j) + (fun _ => -(∑ j, x j)) = 0 := by
        funext i
        simp
      rwa [he'] at hm
  apply hproper
  apply Set.eq_univ_of_forall
  intro y
  have hcont : Continuous (fun t : ℝ => t • y) :=
    continuous_id.smul continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (ho.preimage hcont) 0 (by simpa using hz)
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact (Γ.smul_mem_iff (half_pos hε)).mp (hb ht)
