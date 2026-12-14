-- Upstream: statements/mo-98068.lean (declaration OMA.S_mo_98068.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_98068
import Mathlib

namespace OMA.P98068

theorem main_proof :
    (∀ (R : Type) [CommRing R], OMA.S_mo_98068.IsSemisimpleRing R → IsReduced R) ∧
    (∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [Module.Finite k R],
      OMA.S_mo_98068.IsSemisimpleRing R ↔ IsReduced R) := by
  have h1 : ∀ (R : Type) [CommRing R], OMA.S_mo_98068.IsSemisimpleRing R → IsReduced R := by
    intro R _ h
    unfold OMA.S_mo_98068.IsSemisimpleRing at h
    rw [isReduced_iff_pow_one_lt 2 one_lt_two]
    intro x hx
    obtain ⟨J, hb, ht⟩ := h (Ideal.span {x})
    have h1' : (1 : R) ∈ Ideal.span {x} ⊔ J := ht ▸ Submodule.mem_top
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1'
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hi
    have hxj : x * j ∈ Ideal.span {x} ⊓ J :=
      ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x), J.mul_mem_left x hj⟩
    rw [hb, Ideal.mem_bot] at hxj
    calc x = x * (r * x + j) := by rw [hij, mul_one]
      _ = r * x ^ 2 + x * j := by ring
      _ = 0 := by rw [hx, hxj]; ring
  refine ⟨h1, fun k R _ _ _ _ => ⟨h1 R, fun hr => ?_⟩⟩
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  haveI := IsArtinianRing.isSemisimpleRing_of_isReduced R
  intro I
  obtain ⟨J, hJ⟩ := exists_isCompl I
  exact ⟨J, hJ.inf_eq_bot, hJ.sup_eq_top⟩

end OMA.P98068

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := OMA.P98068.main_proof
