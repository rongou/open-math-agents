import OMAStatements.S_mo_348612
import Mathlib

namespace MO348612

open OMA.S_mo_348612

theorem all6 : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = σ ∨ g = σ * σ ∨ g = Equiv.swap 0 1 ∨
    g = Equiv.swap 1 2 ∨ g = Equiv.swap 2 0 := by decide

theorem c1 : σ⁻¹ * (σ * Equiv.swap (0 : Fin 3) 1) = Equiv.swap 0 1 := by decide
theorem c2 : σ * Equiv.swap (0 : Fin 3) 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
theorem c3 : σ⁻¹ * (σ * Equiv.swap (1 : Fin 3) 2) = Equiv.swap 1 2 := by decide
theorem c4 : σ * Equiv.swap (1 : Fin 3) 2 * σ⁻¹ = Equiv.swap 2 0 := by decide
theorem d1 : σ * Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 * σ := by decide
theorem d2 : σ * Equiv.swap (1 : Fin 3) 2 = Equiv.swap 2 0 * σ := by decide
theorem d3 : σ * Equiv.swap (2 : Fin 3) 0 = Equiv.swap 0 1 * σ := by decide

theorem fwd (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (h : e σ * f = f * e σ) :
    f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ)
      + f.coeff (Equiv.swap 0 1) • t := by
  have key : ∀ g : Equiv.Perm (Fin 3), f.coeff (σ⁻¹ * g) = f.coeff (g * σ⁻¹) := by
    intro g
    have h1 := congrArg (fun F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => F.coeff g) h
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one] at h1
    exact h1
  have h12 : f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 0 1) := by
    have h1 := key (σ * Equiv.swap 0 1)
    rw [c1, c2] at h1
    exact h1.symm
  have h20 : f.coeff (Equiv.swap 2 0) = f.coeff (Equiv.swap 0 1) := by
    have h1 := key (σ * Equiv.swap 1 2)
    rw [c3, c4] at h1
    rw [← h1, h12]
  apply MonoidAlgebra.coeff_injective
  ext g
  rcases all6 g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, h12, h20]

theorem bwd (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    (hf : f ∈ Submodule.span ℂ {e 1, e σ, e (σ * σ), t}) : e σ * f = f * e σ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · simp [MonoidAlgebra.single_mul_single]
    · rfl
    · simp [MonoidAlgebra.single_mul_single, mul_assoc]
    · simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, d1, d2, d3]
      abel
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]

end MO348612

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨fun f => ⟨fun h => ?_, fun hf => MO348612.bwd f hf⟩, ?_⟩
  · rw [MO348612.fwd f h]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h0 := congrArg (fun F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => F.coeff 1) hg
    have h1 := congrArg (fun F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) => F.coeff OMA.S_mo_348612.σ) hg
    have h2 := congrArg (fun F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) =>
      F.coeff (OMA.S_mo_348612.σ * OMA.S_mo_348612.σ)) hg
    have h3 := congrArg (fun F : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) =>
      F.coeff (Equiv.swap 0 1)) hg
    simp +decide [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h0 h1 h2 h3
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
