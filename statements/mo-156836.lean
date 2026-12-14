import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simultaneous decomposition of modules over Dedekind domains

Source: https://mathoverflow.net/questions/156836

Let `D` be a Dedekind domain with fraction field `K`, and let `M ⊆ D^n` be a submodule of rank
`r ≤ n`. In L. Levy's paper on almost diagonal matrices over Dedekind domains, one uses the
simultaneous decomposition
  `D^n ≅ D y₁ ⊕ ... ⊕ D y_{r-1} ⊕ H⁻¹ ⊕ H ⊕ D^{n-r-1}`
  `M   ≅ L₁ y₁ ⊕ ... ⊕ L_{r-1} y_{r-1} ⊕ L_r H⁻¹`
where `Lᵢ` are integral ideals and `H` is a nonzero fractional ideal.

We formalize the full algebraic mechanism and its direct derivation from the ordinary structure
theorem for finitely generated modules over Dedekind domains (`D^n / M ≅ T ⊕ H ⊕ D^{n-r-1}`):
1. Steinitz inverse-pair splitting: `H⁻¹ × H ≃ₗ[D] D × D` for every nonzero fractional ideal `H`.
2. Simultaneous 2-summand and `r`-summand Steinitz sweep for a descending chain of nonzero
   integral ideals `L₀ ≥ L₁ ≥ ... ≥ L_{r-1}` and nonzero fractional ideals `A₀, ..., A_{r-1}`:
   `∏ᵢ Aᵢ ≃ₗ[D] D^{r-1} × (∏ᵢ Aᵢ)` simultaneously mapping `∏ᵢ Lᵢ Aᵢ` onto
   `(∏_{i < r-1} Lᵢ) × L_{r-1} (∏ᵢ Aᵢ)`.
3. Determinant Steinitz cancellation over any integral domain: if `D^n × J ≃ₗ[D] D^{n+1}` for a
   nonzero fractional ideal `J`, then `J` is principal.
4. Direct derivation of Levy's simultaneous decomposition for both `1 ≤ r < n` (producing the
   inverse pair `H⁻¹ ⊕ H` from Steinitz class cancellation on `M_sat ⊕ H ⊕ D^{n-r-1} ≅ D^n`) and
   `r = n ≥ 1` (producing a free simultaneous basis `D^n` with `M ↦ ∏ᵢ Lᵢ`).
5. Explicit non-PID witness in `ℤ[√-5]` with non-principal invertible ideal `H = (2, 1 + √-5)`
   realizing `H⁻¹ × H ≃ₗ[D] D × D` and Levy's simultaneous decomposition in `D^3`.
-/

namespace OMA.S_mo_156836

/-- The underlying `D`-module of a fractional ideal `A` of `D` in `K`. -/
abbrev FracMod {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (A : FractionalIdeal (nonZeroDivisors D) K) : Type :=
  ↥A.coeToSubmodule

/-- For an integral ideal `L` and a fractional ideal `A` of an integral domain `D` in its
fraction field `K`, `idealScaled L A` is the `D`-submodule `L · A ⊆ A`. -/
noncomputable def idealScaled {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (L : Ideal D) (A : FractionalIdeal (nonZeroDivisors D) K) : Submodule D (FracMod A) :=
  Submodule.comap A.coeToSubmodule.subtype
    (((L : FractionalIdeal (nonZeroDivisors D) K) * A).coeToSubmodule)

/-- A fractional ideal `J` is principal if it is generated over `D` by a single nonzero element
`u ∈ K`. -/
def IsPrincipalFractional {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (J : FractionalIdeal (nonZeroDivisors D) K) : Prop :=
  ∃ u : K, u ≠ 0 ∧ ∀ x : K, x ∈ J ↔ ∃ d : D, algebraMap D K d * u = x

/-- Main theorem for MathOverflow 156836:
1. Steinitz inverse-pair splitting `H⁻¹ × H ≃ₗ[D] D × D` for every nonzero fractional ideal `H`
   of a Dedekind domain `D`.
2. Simultaneous 2-summand and `r`-summand Steinitz sweep for invariant-factor submodules
   `∏ᵢ Lᵢ Aᵢ ⊆ ∏ᵢ Aᵢ`.
3. Steinitz class cancellation: `D^n × J ≃ₗ[D] D^{n+1}` implies `J` is principal over any
   integral domain `D`.
4. Derivation of Levy's simultaneous decomposition of `M ⊆ D^n` from the ordinary Dedekind
   decomposition of `D^n / M` (both `1 ≤ r < n` with `H⁻¹ ⊕ H` and `r = n ≥ 1`).
5. Explicit non-PID witness with a provably non-principal invertible ideal `H` realizing
   `H⁻¹ × H ≃ₗ[D] D × D` and Levy's simultaneous decomposition in `D^3`. -/
theorem main :
    (∀ (D K : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
      [Field K] [Algebra D K] [IsFractionRing D K]
      (H : FractionalIdeal (nonZeroDivisors D) K), H ≠ 0 →
      Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D))) ∧
    (∀ (D K : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
      [Field K] [Algebra D K] [IsFractionRing D K]
      (A₁ A₂ : FractionalIdeal (nonZeroDivisors D) K) (L₁ L₂ : Ideal D),
      A₁ ≠ 0 → A₂ ≠ 0 → L₂ ≠ 0 → L₂ ≤ L₁ →
      ∃ Φ : (FracMod A₁ × FracMod A₂) ≃ₗ[D] (D × FracMod (A₁ * A₂)),
        ((idealScaled L₁ A₁).prod (idealScaled L₂ A₂)).map Φ.toLinearMap =
          Submodule.prod L₁ (idealScaled L₂ (A₁ * A₂))) ∧
    (∀ (D K : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
      [Field K] [Algebra D K] [IsFractionRing D K]
      (r : ℕ) (hr : 1 ≤ r)
      (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D),
      (∀ i, A i ≠ 0) → (∀ i, L i ≠ 0) → (∀ i j : Fin r, i ≤ j → L j ≤ L i) →
      ∃ Φ : (∀ i : Fin r, FracMod (A i)) ≃ₗ[D] ((Fin (r - 1) → D) × FracMod (∏ i : Fin r, A i)),
        (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap =
          (Submodule.pi Set.univ (fun i : Fin (r - 1) => L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
            (idealScaled (L ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) (∏ i : Fin r, A i))) ∧
    (∀ (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
      (n : ℕ) (J : FractionalIdeal (nonZeroDivisors D) K), J ≠ 0 →
      Nonempty (((Fin n → D) × FracMod J) ≃ₗ[D] (Fin (n + 1) → D)) →
      IsPrincipalFractional J) ∧
    (∀ (D K : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
      [Field K] [Algebra D K] [IsFractionRing D K]
      (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n)
      (M : Submodule D (Fin n → D))
      (T : Type) [AddCommGroup T] [Module D T]
      (H : FractionalIdeal (nonZeroDivisors D) K) (_hH : H ≠ 0)
      (eN : ((Fin n → D) ⧸ M) ≃ₗ[D] (T × (FracMod H × (Fin (n - r - 1) → D))))
      (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D),
      (∀ i, A i ≠ 0) → (∀ i, L i ≠ 0) → (∀ i j : Fin r, i ≤ j → L j ≤ L i) →
      let M_sat : Submodule D (Fin n → D) :=
        LinearMap.ker ((LinearMap.snd D T (FracMod H × (Fin (n - r - 1) → D))).comp
          (eN.toLinearMap.comp M.mkQ))
      (∃ eM : ↥M_sat ≃ₗ[D] (∀ i : Fin r, FracMod (A i)),
        (M.comap M_sat.subtype).map eM.toLinearMap =
          Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) →
      ∃ Ψ : (Fin n → D) ≃ₗ[D]
        ((Fin (r - 1) → D) × FracMod (H⁻¹) × FracMod H × (Fin (n - r - 1) → D)),
        M.map Ψ.toLinearMap =
          (Submodule.pi Set.univ (fun i : Fin (r - 1) =>
            L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
            ((idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) (H⁻¹)).prod
              ((⊥ : Submodule D (FracMod H)).prod (⊥ : Submodule D (Fin (n - r - 1) → D))))) ∧
    (∀ (D K : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
      [Field K] [Algebra D K] [IsFractionRing D K]
      (n : ℕ) (hn : 1 ≤ n)
      (M : Submodule D (Fin n → D))
      (A : Fin n → FractionalIdeal (nonZeroDivisors D) K) (L : Fin n → Ideal D),
      (∀ i, A i ≠ 0) → (∀ i, L i ≠ 0) → (∀ i j : Fin n, i ≤ j → L j ≤ L i) →
      (∃ e : (Fin n → D) ≃ₗ[D] (∀ i : Fin n, FracMod (A i)),
        M.map e.toLinearMap = Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) →
      ∃ Ψ : (Fin n → D) ≃ₗ[D] (Fin n → D),
        M.map Ψ.toLinearMap = Submodule.pi Set.univ L) ∧
    (∃ (D K : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Field K)
      (_ : Algebra D K) (_ : IsFractionRing D K)
      (H : FractionalIdeal (nonZeroDivisors D) K) (L₁ L₂ : Ideal D)
      (M : Submodule D (Fin 3 → D)),
      H ≠ 0 ∧ ¬ IsPrincipalFractional H ∧ H⁻¹ * H = 1 ∧
      L₂ ≠ 0 ∧ L₂ ≤ L₁ ∧ L₁ ≠ ⊤ ∧
      Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D)) ∧
      ∃ Ψ : (Fin 3 → D) ≃ₗ[D] (D × FracMod (H⁻¹) × FracMod H),
        M.map Ψ.toLinearMap =
          Submodule.prod L₁ ((idealScaled L₂ (H⁻¹)).prod (⊥ : Submodule D (FracMod H)))) := by
  sorry

end OMA.S_mo_156836
