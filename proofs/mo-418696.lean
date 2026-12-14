import OMAStatements.S_mo_418696
import Mathlib

namespace OMA.Sol418696

theorem sol {R : Type*} [Ring R] [StarRing R] [Nontrivial R] (s t : R)
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    (∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ s * t - Q * (t * s) = 0) ∧
    ¬ ∃ q : R, (∀ x : R, q * x = x * q) ∧ s * t - q * (t * s) = 0 := by
  have hts : star t * s = 0 := by
    have h := congrArg star hst
    rwa [star_mul, star_star, star_zero] at h
  have r1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have r2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have r3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have r4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  constructor
  · refine ⟨s * t * star s * star t + t * s * star t * star s +
      (1 - t * s * star s * star t - s * t * star t * star s), ?_, ?_, ?_⟩
    · simp only [star_add, star_sub, star_mul, star_star, star_one, mul_assoc]
      abel
    · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, r1, r2, r3, r4,
        hs, ht, hst, hts, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try abel
    · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, r1, r2, r3, r4,
        hs, ht, hst, hts, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try abel
  · rintro ⟨q, hq, h⟩
    have h1 : s * t = q * (t * s) := sub_eq_zero.mp h
    have h2 : star s * (s * t) = star s * (q * (t * s)) := congrArg (fun x => star s * x) h1
    rw [r1, ← mul_assoc, ← hq (star s), mul_assoc, r3, mul_zero] at h2
    rw [h2, mul_zero] at ht
    exact zero_ne_one ht

end OMA.Sol418696

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := OMA.Sol418696.sol
