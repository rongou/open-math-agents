import OMAStatements.S_mo_134715
import Mathlib

open OMA.S_mo_134715

namespace OMA.Sol134715

theorem choose2 (r : ℤ) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 2
  simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_X] at h
  linarith

theorem lloyd_eq (n : ℕ) (x : ℤ) :
    2 * lloyd 2 n 2 x = ((n : ℤ) + 1 - 2 * x) ^ 2 - ((n : ℤ) - 1) := by
  have h1 := choose2 ((n : ℤ) - x)
  have h2 := choose2 (x - 1)
  simp [lloyd, Finset.sum_range_succ]
  nlinarith [h1, h2]

end OMA.Sol134715

open OMA.Sol134715

theorem OMA.solution : type_of% @OMA.S_mo_134715.main := by
  intro n
  constructor
  · rintro ⟨x, hx⟩
    have h := lloyd_eq n x
    rw [hx] at h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) ^ 2 = (n : ℤ) - 1 :=
      ⟨((n : ℤ) + 1 - 2 * x).natAbs, by rw [Int.natAbs_sq]; linarith⟩
    refine ⟨k, ?_⟩
    have h3 : ((k ^ 2 + 1) : ℤ) = (n : ℤ) := by push_cast; linarith
    exact_mod_cast h3.symm
  · rintro ⟨l, rfl⟩
    rcases Nat.even_or_odd l with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨2 * (a : ℤ) ^ 2 - a + 1, ?_⟩
      have h := lloyd_eq (l ^ 2 + 1) (2 * (a : ℤ) ^ 2 - a + 1)
      have hl : (l : ℤ) = a + a := mod_cast ha
      push_cast at h
      rw [hl] at h
      nlinarith
    · refine ⟨2 * (a : ℤ) ^ 2 + a + 1, ?_⟩
      have h := lloyd_eq (l ^ 2 + 1) (2 * (a : ℤ) ^ 2 + a + 1)
      have hl : (l : ℤ) = 2 * a + 1 := mod_cast ha
      push_cast at h
      rw [hl] at h
      nlinarith
