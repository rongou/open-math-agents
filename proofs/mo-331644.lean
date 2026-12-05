import OMAStatements.S_mo_331644
import Mathlib

open Equiv

namespace OMA.S_mo_331644

theorem inverseWord_injective (k : ℕ) : Function.Injective (inverseWord (k := k)) := by
  intro σ τ h
  have hred : ∀ ρ : Perm (Fin k), FreeGroup.IsReduced (List.ofFn fun i => (ρ i, false)) := by
    intro ρ
    unfold FreeGroup.IsReduced
    apply List.Pairwise.isChain
    rw [List.pairwise_ofFn]
    intro i j _ _
    rfl
  have h2 := congrArg FreeGroup.toWord h
  simp only [inverseWord, FreeGroup.toWord_mk] at h2
  rw [(hred σ).reduce_eq, (hred τ).reduce_eq] at h2
  have h3 := List.ofFn_injective h2
  apply Equiv.ext
  intro i
  exact congrArg Prod.fst (congrFun h3 i)

theorem laurent_ne_zero (k : ℕ) : laurent k ≠ 0 := by
  classical
  intro h
  have h2 := congrArg (fun f => f.coeff (inverseWord (1 : Perm (Fin k)))) h
  simp only [laurent, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_zero, Finsupp.finset_sum_apply, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single (1 : Perm (Fin k))] at h2
  · simp at h2
  · intro σ _ hσ
    rw [Finsupp.single_apply, if_neg]
    exact fun e => hσ (inverseWord_injective k e)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem alt_zero (n : ℕ) (x : Fin (n*n+1) → Mat n) : alternatingProduct x = 0 := by
  have h1 : alternatingProduct x =
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ (n*n+1) (Mat n)) x := by
    rw [MultilinearMap.alternatization_apply]
    rfl
  rw [h1]
  apply AlternatingMap.map_linearDependent
  intro hli
  have h2 := hli.fintype_card_le_finrank
  have h3 : n * n + 1 ≤ n * n := by simpa [Module.finrank_matrix] using h2
  omega

end OMA.S_mo_331644

theorem OMA.solution : type_of% @OMA.S_mo_331644.main := by
  intro n _
  exact ⟨OMA.S_mo_331644.laurent_ne_zero _, fun X Y _ => OMA.S_mo_331644.alt_zero n _,
    ⟨fun _ => 1, fun _ => 0, fun i => by simp⟩⟩
