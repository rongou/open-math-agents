import OMAStatements.S_mo_479322
import Mathlib
open OMA.S_mo_479322

theorem OMA.solution : type_of% @OMA.S_mo_479322.main := by
  classical
  intro A U _ _ _ _ u t H E F ρ a b _ _ ⟨f, c, d⟩
  obtain ⟨s, r, y, o⟩ := c (t 0 0) 1
  let k := s.sup (fun p => p.2.2) + 1
  have z (p : Idx) (i : p ∈ s) : u (f p) (H^k) = 0 := by
    have l := Finset.le_sup (f := fun q : Idx => q.2.2) i
    have m : p ≠ (0, 0, k) := by
      intro j
      have h := congrArg (fun q : Idx => q.2.2) j
      change p.2.2 = k at h
      unfold k at h
      omega
    simpa [m] using d p 0 0 k
  have w (n : ℕ) : ρ (H^n) 0 0 = 1 := by
    rw [map_pow, b]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simpa using ih
  have e := congrArg (fun x => u x (H^k)) o
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, pow_one] at e
  rw [a, w] at e
  have g : (∑ p ∈ s, r p * u (f p) (H^k)) = 0 := Finset.sum_eq_zero (fun p i => by rw [z p i, mul_zero])
  rw [g, zero_add] at e
  simpa using congrArg (PowerSeries.constantCoeff (R := ℂ)) e
