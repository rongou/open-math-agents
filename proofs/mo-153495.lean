import OMAStatements.S_mo_153495
import Mathlib

/-!
Krull's intersection theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`) gives injectivity of
`R → ∏ R ⧸ m ^ n`. Hence an endomorphism inducing the identity on every quotient is the
identity, and an endomorphism of the fraction field agreeing with the identity on `R` is the
identity (`IsLocalization.ringHom_ext`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_153495.main := by
  have hinj : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      Function.Injective
        (fun (r : R) (n : ℕ) => Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) := by
    intro R _ _ _ a b hab
    have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      Ideal.IsPrime.ne_top'
    rw [← sub_eq_zero, ← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
    intro n
    rw [← Ideal.Quotient.eq]
    exact congrFun hab n
  have h2 : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (φ : R →+* R),
      (∀ (n : ℕ) (r : R),
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) (φ r) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) r) →
      φ = RingHom.id R := by
    intro R _ _ _ φ hφ
    ext r
    exact hinj R (funext fun n => hφ n r)
  refine ⟨hinj, h2, ?_⟩
  intro R _ _ _ _ φ ψ hφ hψ
  have hid : φ = RingHom.id R := h2 R φ hφ
  refine IsLocalization.ringHom_ext (nonZeroDivisors R) ?_
  rw [hψ, hid, RingHom.comp_id, RingHom.id_comp]
