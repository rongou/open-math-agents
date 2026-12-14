import OMAStatements.S_mo_407935
import Mathlib

open AlgebraicGeometry CategoryTheory MvPolynomial

theorem my_pt (k : Type) [Field k] :
    Nonempty (ProjectiveSpectrum (homogeneousSubmodule (Fin 2) k)) := by
  have hI : (Ideal.span {(X 1 : MvPolynomial (Fin 2) k)}).IsHomogeneous
      (homogeneousSubmodule (Fin 2) k) := by
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, isHomogeneous_X k 1⟩
  refine ⟨⟨⟨_, hI⟩, (Ideal.span_singleton_prime (X_ne_zero 1)).2 X_prime, ?_⟩⟩
  intro hle
  have h0 : (X 0 : MvPolynomial (Fin 2) k) ∈ HomogeneousIdeal.irrelevant
      (homogeneousSubmodule (Fin 2) k) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    have := (isHomogeneous_X k (0 : Fin 2))
    exact (DirectSum.decompose_of_mem_ne (homogeneousSubmodule (Fin 2) k) this (by norm_num))
  have h1 := hle h0
  change (X 0 : MvPolynomial (Fin 2) k) ∈ Ideal.span {X 1} at h1
  rw [Ideal.mem_span_singleton] at h1
  have := congrArg (MvPolynomial.eval ![1, 0]) (show (X 0 : MvPolynomial (Fin 2) k) = X 0 from rfl)
  obtain ⟨c, hc⟩ := h1
  have h2 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → k)) hc
  simp at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407935.main) := by
  intro h
  have hc : ringChar (AlgebraicClosure (ZMod 2)) ≠ 0 := by
    rw [ringChar.eq (AlgebraicClosure (ZMod 2)) 2]; norm_num
  obtain ⟨s, -⟩ := h (AlgebraicClosure (ZMod 2)) (∅ : Scheme) (Scheme.emptyTo _) hc
    ⟨0, Scheme.emptyTo _, inferInstance⟩ inferInstance inferInstance
  obtain ⟨p⟩ := my_pt (AlgebraicClosure (ZMod 2))
  exact PEmpty.elim (s.base p)
