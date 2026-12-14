import OMAReductions.R_mo_258124_R1
import Mathlib

-- Source: reductions/mo-258124.R1.lean
namespace OMA.R_mo_258124_R1_H1_R1

open OMA.S_mo_258124

private def Elementary {R : Type} [Ring R] {m : ℕ} (T : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (i j : Fin m) (c : R), i ≠ j ∧ T = 1 + Matrix.single i j c

private def Eliminate (R : Type) [Ring R] : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ X : (Matrix (Fin m) (Fin m) R)ˣ,
    ∃ (d : Fin m → Rˣ) (L : List (Matrix (Fin m) (Fin m) R)),
      (∀ T ∈ L, Elementary T) ∧
      (X : Matrix (Fin m) (Fin m) R) * L.prod = Matrix.diagonal (fun i => (d i : R))

private lemma undo {R : Type} [Ring R] {m : ℕ} (L : List (Matrix (Fin m) (Fin m) R))
    (good : ∀ T ∈ L, Elementary T) :
    ∃ K : List (Matrix (Fin m) (Fin m) R), (∀ T ∈ K, Elementary T) ∧ L.prod * K.prod = 1 := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons T L ih =>
    obtain ⟨K,hK,cancel⟩ := ih (fun U h => good U (List.mem_cons_of_mem _ h))
    obtain ⟨i,j,c,ne,rfl⟩ := good T (List.mem_cons_self ..)
    let U : Matrix (Fin m) (Fin m) R := 1 + Matrix.single i j (-c)
    refine ⟨K ++ [U], ?_, ?_⟩
    · intro A h
      rcases List.mem_append.mp h with h | h
      · exact hK A h
      · rw [List.mem_singleton.mp h]
        exact ⟨i,j,-c,ne,rfl⟩
    · rw [List.prod_cons, List.prod_append, List.prod_singleton, mul_assoc,
        ← mul_assoc L.prod, cancel, one_mul]
      unfold U
      simp [mul_add, add_mul, ne.symm, ← Matrix.single_neg, add_assoc]

def H1 : Prop := ∀ (D : Type) [DivisionRing D], Eliminate D

def H2 : Prop := ∀ (D : Type) [DivisionRing D], Eliminate (Polynomial D)

theorem main : H1 → H2 → OMA.R_mo_258124_R1.H1 := by
  intro base poly D inst n m small size X
  have reduce : Eliminate (CentralPolynomial D n) := by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact base D
    · exact poly D
  obtain ⟨d,L,good,eq⟩ := reduce m size X
  obtain ⟨K,hK,inv⟩ := undo L good
  refine ⟨d,K,?_,?_⟩
  · intro T hT
    obtain ⟨i,j,c,ne,rfl⟩ := hK T hT
    refine ⟨i,j,c,ne,?_⟩
    apply congrArg (fun M : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + M)
    ext a b
    simp only [Matrix.single, Matrix.of_apply, eq_comm]
  · rw [← eq, mul_assoc, inv, mul_one]

end OMA.R_mo_258124_R1_H1_R1
