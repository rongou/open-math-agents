import OMAReductions.R_Green100_green_100_variants_operator_norm_R1_H1_R1
import Mathlib

-- Credit: @ivillar

open HNNExtension in
theorem OMA.solution : OMA.R_Green100_green_100_variants_operator_norm_R1_H1_R1.H2 := by
  intro B _ _ φ inj proper
  let e : (⊤ : Subgroup B) ≃* φ.range := Subgroup.topEquiv.trans (MonoidHom.ofInjective inj)
  haveI : Countable (Monoid.Coprod B (Multiplicative ℤ)) := by
    delta Monoid.Coprod Con.Quotient
    infer_instance
  let G := HNNExtension B ⊤ φ.range e
  haveI : Countable G := by
    dsimp only [G, HNNExtension, Con.Quotient]
    infer_instance
  refine ⟨G, inferInstance, inferInstance, of, of_injective e, t, ?_, ?_⟩
  · intro x
    exact (equiv_eq_conj (φ := e) ⟨x, Subgroup.mem_top x⟩).symm
  · obtain ⟨x, hx⟩ := not_forall.mp proper
    have no : x ∉ φ.range := by simpa using hx
    let w : NormalWord.ReducedWord B ⊤ φ.range :=
      ⟨1, [((-1 : ℤˣ), x), (1, 1)], List.isChain_pair.mpr (fun h => (no (by simpa using h)).elim)⟩
    refine ⟨x, fun h => ?_⟩
    have hw : w.prod e = (t : G)⁻¹ * of x * t := by
      simp [NormalWord.ReducedWord.prod, w, mul_assoc]
    have hnil := ReducedWord.toList_eq_nil_of_mem_of_range e w (hw ▸ h)
    exact List.cons_ne_nil _ _ hnil
