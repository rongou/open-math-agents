import OMAStatements.S_mo_483927
import Mathlib

-- Mathlib's `Complex.ringHom_eq_id_or_conj_of_continuous`, applied to the underlying ring hom.

namespace OMA.Proof_mo_483927

theorem main_proof : ∀ f : ℂ ≃+* ℂ, Continuous f →
    (∀ z, f z = z) ∨ (∀ z, f z = starRingEnd ℂ z) := by
  intro f hf
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := f.toRingHom) hf with h | h
  · left
    intro z
    exact RingHom.congr_fun h z
  · right
    intro z
    exact RingHom.congr_fun h z

end OMA.Proof_mo_483927

theorem OMA.solution : type_of% @OMA.S_mo_483927.main := OMA.Proof_mo_483927.main_proof
