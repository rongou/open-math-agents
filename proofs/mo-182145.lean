import OMAStatements.S_mo_182145
import Mathlib

/-! Proof. The first part is `zpowersHom`: a unit `a` corresponds to the homomorphism
`n ↦ a ^ n`. For the second part take `k = Frac ℚ[X_s : s ⊆ ℂ]` and `G = kˣ`, embedded by the
identity. The units `X_s` are pairwise distinct, so an injective `χ : kˣ →* ℂˣ` would give an
injection `Set ℂ → ℂ`, contradicting Cantor's theorem. -/

open OMA.S_mo_182145 in
theorem OMA.solution : type_of% @OMA.S_mo_182145.main := by
  refine ⟨fun k _ => ⟨zpowersHom kˣ, fun a n => by simp⟩, ?_⟩
  let R := MvPolynomial (Set ℂ) ℚ
  let k := FractionRing R
  refine ⟨k, inferInstance,
    kˣ, inferInstance,
    ⟨MonoidHom.id _, fun _ _ h => h⟩, ?_⟩
  intro χ hχ
  have hne : ∀ s : Set ℂ, algebraMap R k
      (MvPolynomial.X s) ≠ 0 := fun s h =>
    MvPolynomial.X_ne_zero s
      ((IsFractionRing.injective R k)
        (by rw [h, map_zero]))
  let f : Set ℂ → kˣ := fun s => Units.mk0 _ (hne s)
  have hf : Function.Injective f := by
    intro s t h
    have h' := congrArg Units.val h
    simp only [f, Units.val_mk0] at h'
    exact MvPolynomial.X_injective
      ((IsFractionRing.injective R k) h')
  exact Function.cantor_injective (fun s => ((χ (f s) : ℂˣ) : ℂ))
    (Units.val_injective.comp (hχ.comp hf))

