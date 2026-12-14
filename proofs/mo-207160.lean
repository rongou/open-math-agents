import OMAStatements.S_mo_207160
import Mathlib

open OMA.S_mo_207160 in
theorem OMA.mulEquiv_isBasedAut_207160 {G : Type} [Group G] (f : G ≃* G) :
    IsBasedAut f.toEquiv := by
  refine ⟨by simp, fun x y z => ?_⟩
  unfold N
  have h : (x * y = z) ↔ (f.toEquiv x * f.toEquiv y = f.toEquiv z) := by
    show _ ↔ f x * f y = f z
    rw [← map_mul]; exact f.injective.eq_iff.symm
  by_cases hc : x * y = z
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

theorem OMA.solution : type_of% @OMA.S_mo_207160.main := by
  intro G _ _ ⟨g, hg⟩
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · let f : G ≃* G := MulEquiv.mk (Equiv.inv G) (by
      intro x y
      simp only [Equiv.toFun_as_coe, Equiv.inv_apply, mul_inv_rev]
      exact hcomm _ _)
    refine ⟨f.toEquiv, OMA.mulEquiv_isBasedAut_207160 f, fun h => hg ?_⟩
    have := congrArg (fun φ : Equiv.Perm G => φ g) h
    simpa [f] using this
  · push Not at hcomm
    obtain ⟨a, b, hab⟩ := hcomm
    let f : G ≃* G := MulAut.conj a
    refine ⟨f.toEquiv, OMA.mulEquiv_isBasedAut_207160 f, fun h => hab ?_⟩
    have := congrArg (fun φ : Equiv.Perm G => φ b) h
    change a * b * a⁻¹ = b at this
    calc a * b = a * b * a⁻¹ * a := by group
      _ = b * a := by rw [this]
