import OMAStatements.S_mo_432849
import Mathlib
open OMA.S_mo_432849

-- t = image of π has t ≠ 0 and t² = 0. The kernel of multiplication by t is stable; a stable
-- complement Q would give 1 = a + b with t a = 0, b ∈ Q, and t b ∈ ker ∩ Q = 0, so t = t • 1 = 0.
theorem OMA.solution : type_of% @OMA.S_mo_432849.main := by
  intro R _ _ π hp G _ n hn ρ h
  let t : Resid R π := Ideal.Quotient.mk _ π
  have ht2 : t * t = 0 := by
    change Ideal.Quotient.mk _ π * Ideal.Quotient.mk _ π = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.subset_span rfl
  let f := LinearMap.lsmul (Resid R π) (Fin n → Resid R π) t
  obtain ⟨Q, -, hQ⟩ := h f.ker fun g x (hx : t • x = 0) => show t • ρ g x = 0 by rw [← map_smul, hx, map_zero]
  obtain ⟨a, ha : t • a = 0, b, hb, hab⟩ :=
    Submodule.mem_sup.1 (hQ.sup_eq_top ▸ trivial : (fun _ => 1 : Fin n → Resid R π) ∈ f.ker ⊔ Q)
  have := congrFun (show t • (fun _ => 1 : Fin n → Resid R π) = 0 by
    rw [← hab, smul_add, ha, Submodule.disjoint_def.1 hQ.disjoint _
      (show t • t • b = 0 by rw [smul_smul, ht2, zero_smul]) (Q.smul_mem t hb), add_zero]) ⟨0, hn⟩
  simp [t] at this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
  exact hp.not_isUnit (.of_mul_eq_one c (mul_left_cancel₀ hp.ne_zero (by linear_combination -hc)))
