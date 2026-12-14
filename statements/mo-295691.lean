import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# L-function of induced Galois representation

Source: https://mathoverflow.net/questions/295691

For a finite-index subgroup `H ≤ G` (such as `Gal(L̄/K) ≤ Gal(L̄/L)`), a finite-dimensional
representation `ρ : H → GL(V)` over a field `k` (such as `ℚ_ℓ`), an inertia subgroup
`I ≤ G`, and a Frobenius element `F ∈ G` normalizing `I` (generating the decomposition
subgroup `D = ⟨I, F⟩`), the local L-factor of the induced representation `Ind_H^G V` at
`𝔭` equals the product of the local L-factors of `V` over all primes `𝔓 | 𝔭` (indexed by
the double cosets / `D`-orbits `𝒪 ∈ D \ G / H`):
`det(1 - T · F | (Ind_H^G V)^I) = ∏_{𝒪 ∈ D \ G / H} det(1 - T^{f_𝒪} · F_𝒪 | V^{I_𝒪})`.

Credit: @yhay81
-/

namespace OMA.S_mo_295691

open Polynomial

/-- The local L-factor `det(1 - T^f · A) ∈ k[T]` of a linear endomorphism `A` of a
finite-dimensional `k`-vector space `U`. -/
noncomputable def localLFactor {k : Type} (U : Type) [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (f : ℕ) (A : U →ₗ[k] U) : Polynomial k :=
  (1 - (X ^ f : Polynomial k) •
    (LinearMap.toMatrix (Module.finBasis k U) (Module.finBasis k U) A).map C).det

/-- The induced representation `Ind_H^G V = { φ : G → V | ∀ g h, φ(gh) = ρ(h⁻¹)(φ g) }`. -/
def IndRep {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) : Submodule k (G → V) where
  carrier := { φ : G → V | ∀ (g : G) (h : H), φ (g * h.1) = ρ h⁻¹ (φ g) }
  add_mem' {φ₁ φ₂} h₁ h₂ g h := by simp [h₁ g h, h₂ g h]
  zero_mem' g h := by simp
  smul_mem' c {φ} hφ g h := by simp [hφ g h]

/-- Left translation action of `g' ∈ G` on `Ind_H^G V`: `(g' • φ)(g) = φ(g'⁻¹ g)`. -/
def indAction {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (g' : G) : IndRep H ρ →ₗ[k] IndRep H ρ where
  toFun φ := ⟨fun g => φ.1 (g'⁻¹ * g), fun g h => by
    have := φ.2 (g'⁻¹ * g) h
    simpa [mul_assoc] using this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `I`-invariant subspace `(Ind_H^G V)^I`. -/
def indInvariants {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (I : Subgroup G) :
    Submodule k (IndRep H ρ) where
  carrier := { φ : IndRep H ρ | ∀ x ∈ I, indAction H ρ x φ = φ }
  add_mem' {φ₁ φ₂} h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  zero_mem' x _ := by simp
  smul_mem' c {φ} hφ x hx := by simp [hφ x hx]

/-- The local inertia invariants `V^{g⁻¹ I g ∩ H}` at a double-coset representative `g ∈ G`. -/
def localInvariants {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (I : Subgroup G) (g : G) : Submodule k V where
  carrier := { v : V | ∀ h : H, g * h.1 * g⁻¹ ∈ I → ρ h v = v }
  add_mem' {v₁ v₂} h₁ h₂ h hh := by simp [h₁ h hh, h₂ h hh]
  zero_mem' h _ := by simp
  smul_mem' c {v} hv h hh := by simp [hv h hh]

/-- Action of a Frobenius element `F` (normalizing `I`) on `(Ind_H^G V)^I`. -/
def frobOnInd {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (I : Subgroup G) (F : G)
    (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I) :
    indInvariants H ρ I →ₗ[k] indInvariants H ρ I where
  toFun φ := ⟨indAction H ρ F φ.1, fun x hx => by
    apply Subtype.ext
    funext g
    have hconj : F⁻¹ * x * F ∈ I := by
      have := (hnorm (F⁻¹ * x * F)).mp
      apply this
      simpa [mul_assoc] using hx
    have hinv := congrArg (fun ψ : IndRep H ρ => ψ.1 (F⁻¹ * g)) (φ.2 (F⁻¹ * x * F) hconj)
    simpa [indAction, mul_assoc] using hinv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Action of a local Frobenius `h₀ ∈ H` (with `F^f * g = x * g * h₀`, `x ∈ I`) on
`V^{g⁻¹ I g ∩ H}`. -/
def localFrob {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (I : Subgroup G) (F : G)
    (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I)
    (g : G) (f : ℕ) (h₀ : H) (x : G) (hx : x ∈ I) (hrel : F ^ f * g = x * g * h₀.1) :
    localInvariants H ρ I g →ₗ[k] localInvariants H ρ I g where
  toFun v := ⟨ρ h₀ v.1, fun h hh => by
    have hFpow : ∀ n : ℕ, ∀ y : G, F ^ n * y * (F ^ n)⁻¹ ∈ I ↔ y ∈ I := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
          intro y
          rw [pow_succ', mul_inv_rev]
          have h1 : F * (F ^ n * y * (F ^ n)⁻¹) * F⁻¹ ∈ I ↔ F ^ n * y * (F ^ n)⁻¹ ∈ I := hnorm _
          simpa [mul_assoc] using h1.trans (ih y)
    have hconj_mem : g * (h₀⁻¹ * h * h₀).1 * g⁻¹ ∈ I := by
      have hxinv : x⁻¹ ∈ I := I.inv_mem hx
      have h3 : g * h₀.1 * g⁻¹ = x⁻¹ * F ^ f := by
        calc g * h₀.1 * g⁻¹ = (x⁻¹ * (x * g * h₀.1)) * g⁻¹ := by group
          _ = (x⁻¹ * (F ^ f * g)) * g⁻¹ := by rw [← hrel]
          _ = x⁻¹ * F ^ f := by group
      have h4 : g * h₀.1⁻¹ * g⁻¹ = (F ^ f)⁻¹ * x := by
        have := congrArg Inv.inv h3
        simpa [mul_assoc] using this
      have hcalc : g * (h₀⁻¹ * h * h₀).1 * g⁻¹ =
          (F ^ f)⁻¹ * (x * (g * h.1 * g⁻¹) * x⁻¹) * F ^ f := by
        calc g * (h₀⁻¹ * h * h₀).1 * g⁻¹
            = (g * h₀.1⁻¹ * g⁻¹) * (g * h.1 * g⁻¹) * (g * h₀.1 * g⁻¹) := by
                simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
          _ = ((F ^ f)⁻¹ * x) * (g * h.1 * g⁻¹) * (x⁻¹ * F ^ f) := by rw [h3, h4]
          _ = (F ^ f)⁻¹ * (x * (g * h.1 * g⁻¹) * x⁻¹) * F ^ f := by group
      rw [hcalc]
      have hmid : x * (g * h.1 * g⁻¹) * x⁻¹ ∈ I := I.mul_mem (I.mul_mem hx hh) hxinv
      have hback := (hFpow f ((F ^ f)⁻¹ * (x * (g * h.1 * g⁻¹) * x⁻¹) * F ^ f)).mp
      apply hback
      simpa [mul_assoc] using hmid
    have hv := v.2 (h₀⁻¹ * h * h₀) hconj_mem
    have hact : ρ h (ρ h₀ v.1) = ρ h₀ (ρ (h₀⁻¹ * h * h₀) v.1) := by
      simp [map_mul]
    rw [hact, hv]⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

/-- The local L-factor of an induced representation `Ind_H^G V` at `𝔭` equals the product
of the local L-factors of `V` over all `D`-orbits `𝒪 ∈ D \ G / H` (primes `𝔓 | 𝔭`),
where `D = ⟨I, F⟩`. -/
theorem main :
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (H : Subgroup G) [Fintype (G ⧸ H)]
      (ρ : H →* (V ≃ₗ[k] V)) (I : Subgroup G) (F : G)
      (hnorm : ∀ x : G, F * x * F⁻¹ ∈ I ↔ x ∈ I)
      [FiniteDimensional k (indInvariants H ρ I)]
      [Fintype (MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H))],
      ∃ (rep : MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H) → G)
        (deg : MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H) → ℕ)
        (h₀ : MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H) → H)
        (x : MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H) → G)
        (hx : ∀ 𝒪, x 𝒪 ∈ I)
        (hrel : ∀ 𝒪, F ^ deg 𝒪 * rep 𝒪 = x 𝒪 * rep 𝒪 * (h₀ 𝒪).1),
        (∀ 𝒪, Quotient.mk'' (rep 𝒪 : G ⧸ H) = 𝒪) ∧
        (∀ 𝒪, 0 < deg 𝒪 ∧ ∀ r, 0 < r → r < deg 𝒪 → ∀ y ∈ I, (rep 𝒪)⁻¹ * y⁻¹ * F ^ r * rep 𝒪 ∉ H) ∧
        localLFactor (indInvariants H ρ I) 1 (frobOnInd H ρ I F hnorm) =
          ∏ 𝒪, localLFactor (localInvariants H ρ I (rep 𝒪)) (deg 𝒪)
            (localFrob H ρ I F hnorm (rep 𝒪) (deg 𝒪) (h₀ 𝒪) (x 𝒪) (hx 𝒪) (hrel 𝒪)) := by
  sorry

end OMA.S_mo_295691
