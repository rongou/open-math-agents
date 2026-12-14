import OMAStatements.S_mo_486634
import Mathlib
open OMA.S_mo_486634
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486634.main) := by
  intro h
  rcases h { carrier := {p | p.1.trace = 0 ∧ p.2 = Complex.I • p.1}
             zero_mem' := by simp
             add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => by simp_all [smul_add]
             smul_mem' := fun r p ⟨a, b⟩ => by simp_all [smul_comm r Complex.I] }
    (fun p ⟨a, b⟩ => ⟨a, by simp [b, a]⟩) (fun p ⟨a, b⟩ => by simp [b, a, smul_smul])
    (fun g p ⟨a, b⟩ => ⟨by rw [conjM, Matrix.trace_mul_comm, ← Matrix.mul_assoc]; simp [Matrix.adjugate_mul, a], by simp [conjM, b]⟩) with h | h
  · simpa [← Matrix.ext_iff, Fin.forall_fin_two] using congrArg Prod.fst ((Submodule.eq_bot_iff _).1 h ((!![0,1;0,0] : M), Complex.I • (!![0,1;0,0] : M)) ⟨by simp, rfl⟩)
  · simpa [← Matrix.ext_iff, Fin.forall_fin_two] using (h (0, !![0,1;0,0]) ⟨by simp, by simp⟩).2
