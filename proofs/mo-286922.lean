import OMAStatements.S_mo_286922
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  classical
  intro n
  refine ⟨fun j => Finset.univ.image (fun i : Fin n => C ((j : ℕ) + 1 : ℂ) * X i), ?_, ?_, ?_, ?_⟩
  · intro i P hP
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hP
    obtain ⟨a, rfl⟩ := hP
    have hc : ((i : ℕ) + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [irreducible_isUnit_mul ((IsUnit.mk0 _ hc).map MvPolynomial.C)]
      exact (MvPolynomial.X_prime).irreducible
    · calc (C ((i : ℕ) + 1 : ℂ) * X a).totalDegree
          ≤ (C ((i : ℕ) + 1 : ℂ) : MvPolynomial (Fin n) ℂ).totalDegree
            + (X a : MvPolynomial (Fin n) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ 2 := by rw [totalDegree_C, totalDegree_X]; norm_num
  · rintro P ⟨h0, h1, -⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨a, rfl⟩ := h0
    obtain ⟨b, hb⟩ := h1
    have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have e0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have h := congrArg (eval (fun _ => (1 : ℂ))) hb
    simp only [map_mul, eval_C, eval_X, e1, e0] at h
    norm_num at h
  · intro i j k hij hik hjk P hP Q hQ
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hP hQ
    obtain ⟨a, rfl⟩ := hP
    refine ⟨C ((k : ℕ) + 1 : ℂ) * X a, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro x hx _
    have hc : ((i : ℕ) + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero _
    simp only [map_mul, eval_C, eval_X] at hx ⊢
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h hc
    · rw [h, mul_zero]
  · refine ⟨X, MvPolynomial.algebraicIndependent_X _ _, fun i => ⟨0, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simp
