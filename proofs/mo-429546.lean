import OMAStatements.S_mo_429546
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429546.main) := by
  intro H
  simpa [Module.finrank_prod, Module.finrank_zero_of_subsingleton] using H ℂ PUnit PUnit ℂ ℂ ℂ (ℂ × ℂ) PUnit ⟨0, 0, .id, fun _ => by simp, fun _ => by simp [eq_comm], fun _ => by simp⟩ ⟨0, .id, 0, fun _ => by simp [eq_comm], fun _ => by simp, fun _ => by simp⟩ 0 0
    ⟨0, .inl ℂ ℂ ℂ, .snd ℂ ℂ ℂ, fun _ => by simp [Prod.ext_iff, eq_comm], .inl_snd, fun _ => by simp⟩ ⟨.id, 0, 0, fun _ => by simp, fun _ => by simp, fun _ => by simp [eq_comm]⟩ (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)
