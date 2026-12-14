import OMAStatements.S_mo_336029
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

-- The inverse of a permutation contributes the same adjacency product.
-- Away from involutions, the pairs cancel in characteristic two.
theorem OMA.solution : type_of% @OMA.S_mo_336029.main := by
  intro n G d A matchings
  classical
  let fixed (σ : Equiv.Perm (Fin n)) := σ⁻¹ = σ
  let w (σ : Equiv.Perm (Fin n)) : ZMod 2 := ∏ i, A (σ i) i
  have hinv (σ : Equiv.Perm (Fin n)) : w σ + w σ⁻¹ = 0 := by
    have eq : w σ = w σ⁻¹ := Fintype.prod_equiv σ _ _ (by intro i; simp [A, G.adj_comm])
    rw [← eq, CharTwo.add_self_eq_zero]
  have cancel : (∑ σ ∈ Finset.univ.filter (fun σ => ¬ fixed σ), w σ) = 0 :=
    Finset.sum_involution (fun σ _ => σ⁻¹) (fun σ _ => hinv σ)
      (fun _ h _ => (Finset.mem_filter.mp h).2) (by simp [fixed, ne_comm]) (fun σ _ => inv_inv σ)
  have sign (σ : Equiv.Perm (Fin n)) : ((↑(Equiv.Perm.sign σ) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
  rw [Matrix.det_apply']
  simp only [sign, one_mul]
  change (∑ σ, w σ) = _
  rw [← Finset.sum_filter_add_sum_filter_not _ fixed, cancel, add_zero]
  have hw (σ : Equiv.Perm (Fin n)) : w σ = if (∀ i, G.Adj (σ i) i) then 1 else 0 := by
    simp only [w, A, Fintype.prod_boole]
    split_ifs <;> rfl
  simp_rw [hw]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp [matchings, fixed]
