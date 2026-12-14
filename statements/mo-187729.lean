import Mathlib

namespace OMA.S_mo_187729

open TensorProduct

/-- The relation submodule defining the module of relative log differentials
`Ω¹_{(K, R)/B}` as a quotient of `Ω¹_{R/B} × (R ⊗[ℤ] Additive Kˣ)`. -/
noncomputable def logRel (B R K : Type) [CommRing B] [CommRing R] [Algebra B R]
    [Field K] [Algebra R K] :
    Submodule R (KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) :=
  Submodule.span R
    { p | ∃ (a : R) (ha : algebraMap R K a ≠ 0),
        p = (KaehlerDifferential.D B R a,
              -(a ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (algebraMap R K a) ha))) }

/-- The canonical `R`-linear map `Ω¹_{R/B} → Ω¹_{(K, R)/B}`. -/
noncomputable def canonicalLogMap (B R K : Type) [CommRing B] [CommRing R] [Algebra B R]
    [Field K] [Algebra R K] :
    KaehlerDifferential B R →ₗ[R]
      (KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) ⧸ logRel B R K :=
  (Submodule.mkQ (logRel B R K)).comp
    (LinearMap.inl R (KaehlerDifferential B R) (R ⊗[ℤ] Additive Kˣ))

/-- Beilinson's log-differential cokernel theorem: for a discrete valuation ring `R`
(such as `𝒪_{K'}` for a finite extension `K'` of a `p`-adic field) with fraction field `K`,
the cokernel of the canonical map `Ω¹_{R/B} → Ω¹_{(K, R)/B}` is isomorphic as an `R`-module
to the residue field `R / 𝔪`. -/
theorem main :
    ∀ (B : Type) [CommRing B]
      (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra B R]
      (K : Type) [Field K] [Algebra R K] [IsFractionRing R K],
    Nonempty
      ((((KaehlerDifferential B R × (R ⊗[ℤ] Additive Kˣ)) ⧸ logRel B R K) ⧸
          LinearMap.range (canonicalLogMap B R K)) ≃ₗ[R]
        IsLocalRing.ResidueField R) := by
  sorry

end OMA.S_mo_187729
