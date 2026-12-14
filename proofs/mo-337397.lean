import OMAStatements.S_mo_337397
import Mathlib
open OMA.S_mo_337397 Polynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337397.main) := by
  intro h
  obtain ⟨s, hs⟩ := (h _ 1 2 (.of fun _ j => ![2, X] j : Matrix (Fin 1) (Fin 2) ℤ[X]) 1).1 ⟨_, rfl⟩
  rw [Set.range_unique] at hs
  have k (j) := Submodule.mem_span_singleton.1 (hs ▸ Submodule.subset_span ⟨j, rfl⟩ : (fun _ => ![(2 : ℤ[X]), X] j) ∈ Submodule.span ℤ[X] {s default})
  obtain ⟨c, hc⟩ := k 0
  obtain ⟨d, hd⟩ := k 1
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.symm ▸ Submodule.mem_span_singleton_self _ : s default ∈ colSpace _)
  have h1 := congrArg (eval 0) (congrFun hc 0)
  have h2 := congrFun hd 0
  have h3 := congrArg (eval 0) (congrFun he 0)
  simp [Fin.sum_univ_two] at h1 h2 h3
  generalize s 0 0 = p at h1 h2 h3
  obtain ⟨f, rfl⟩ : X ∣ d := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have := congrArg (eval 0) h2
    simp at this
    exact this.resolve_right fun h => by simp [h] at h1
  have := congrArg (eval 0) (mul_left_cancel₀ X_ne_zero (by rw [mul_one, ← mul_assoc]; exact h2) : f * p = 1)
  simp [← h3] at this
  have : (2 : ℤ) ∣ 1 := ⟨eval 0 f * eval 0 (e 0), by rw [← this]; ring⟩
  omega
