import OMAStatements.S_mo_499446
import Mathlib

open Polynomial OMA.S_mo_499446
open scoped Polynomial

private theorem a {R : Type*} [CommRing R] [Nontrivial R] (m n : ℕ)
    (hn : n ≠ 0) : imageResultant (X ^ m : R[X]) (X ^ n) = X ^ m := by
  have b (k : ℕ) : (X ^ k : R[X]).map (C : R →+* R[X]) = X ^ k := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  unfold imageResultant
  rw [b m, b n, natDegree_X_pow, resultant_X_pow_left _ _ _ le_rfl]
  simp [coeff_X_pow, hn, Ne.symm hn]

theorem OMA.solution : type_of% @OMA.S_mo_499446.main := by
  intro p k c _ d
  let R := ZMod (p ^ k)
  have : Fact (1 < p ^ k) := ⟨one_lt_pow' c.one_lt (by omega)⟩
  constructor
  · refine ⟨(X : R[X]) ^ 3, X ^ 2, X ^ 2, ⟨monic_X_pow _, by simp⟩,
      ⟨monic_X_pow _, by simp⟩, monic_X_pow _, ?_, ?_⟩
    · intro x e
      simp only [IsRoot.def, eval_pow, eval_X] at e ⊢
      linear_combination x * e
    · rw [a 3 2 (by decide)]
      rintro ⟨g, f⟩
      have h := congrArg (fun f : R[X] => f.coeff 2) f
      simp [coeff_X_pow, coeff_X_pow_mul'] at h
  · refine ⟨(X : R[X]), X ^ 2, by simp [nonconstantMonic], ⟨monic_X_pow _, by simp⟩,
      ?_⟩
    intro T g
    rw [show imageResultant (X : R[X]) (X ^ 2) = X by
      simpa only [pow_one] using a (R := R) 1 2 (by decide),
      X_dvd_iff, coeff_zero_eq_eval_zero]
    simpa [IsRoot.def] using g 0 (by simp [IsRoot.def])
