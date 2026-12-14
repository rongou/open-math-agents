import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Dual of Hopf-Galois Extensions: Cleft Coextensions, Crossed Coproducts, and Normal Basis

We formalize the dual theorem to the equivalence of cocycle crossed products, cleft
Hopf-Galois extensions, and Hopf-Galois extensions with the normal basis property
(Dăscălescu–Militaru–Raianu 1996, Caenepeel–Wang–Wang 2003).

For a commutative ring `R`, a Hopf algebra `H` over `R`, a right `H`-module coalgebra `D`,
and a quotient coalgebra `π : D →ₗc[R] C` with `ker π = D H⁺`, we prove the mutual
equivalence of:
1. `D` is isomorphic (as a right `H`-module coalgebra over `C`) to a cocycle crossed
   coproduct coalgebra `C^ψ ⋊ H` for a normalized weak left `H`-coaction `β : C → H ⊗ C`
   and a normalized convolution-invertible co-2-cocycle `ψ : C → H ⊗ H`, with coproduct
   `Δ(c ⊗ h) = ∑ c₍₁₎ ⊗ c₍₂₎⁽⁻¹⁾ ψ(c₍₃₎)⁽¹⁾ h₍₁₎ ⊗ c₍₂₎⁽⁰⁾ ⊗ ψ(c₍₃₎)⁽²⁾ h₍₂₎`;
2. `π : D → C` is a cleft `H`-coextension, i.e., there exists a right `H`-linear
   convolution-invertible cleaving map `γ : D →ₗ[R] H` (a unit in `WithConv (D →ₗ[R] H)`);
3. `π : D → C` is a Hopf-Galois `H`-coextension (the canonical map
   `can : D ⊗ H → D □_C D`, `d ⊗ h ↦ ∑ d₍₁₎ ⊗ (d₍₂₎ · h)` is bijective) with the
   coalgebra normal basis property (`D ≃ C ⊗ H` as left `C`-comodules and right `H`-modules).

We also exhibit a concrete witness using Mathlib's `MonoidAlgebra` Hopf algebra `ℤ[ℤˣ]`
acting on `ℤ[ℤˣ × ℤˣ]`.
-/

namespace OMA.S_mo_158395

open scoped TensorProduct

section General

variable {R C D H : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]
  [Ring H] [HopfAlgebra R H]

/-- A right `H`-module coalgebra structure on `D`, given by an `R`-linear action
`act : D ⊗[R] H →ₗ[R] D` that is unital, associative, and compatible with `comul` and `counit`. -/
def IsRightHModCoalg (act : D ⊗[R] H →ₗ[R] D) : Prop :=
  (∀ d : D, act (d ⊗ₜ[R] (1 : H)) = d) ∧
  (∀ (d : D) (h k : H), act (act (d ⊗ₜ[R] h) ⊗ₜ[R] k) = act (d ⊗ₜ[R] (h * k))) ∧
  (Coalgebra.comul (R := R) ∘ₗ act =
    TensorProduct.map act act ∘ₗ
      (TensorProduct.tensorTensorTensorComm R D D H H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))) ∧
  (∀ (d : D) (h : H),
    Coalgebra.counit (R := R) (act (d ⊗ₜ[R] h)) =
      Coalgebra.counit (R := R) d * Coalgebra.counit (R := R) h)

/-- The canonical coideal `D H⁺ = span_R { d · h - ε(h) d | d ∈ D, h ∈ H }`. -/
def dHPlus (act : D ⊗[R] H →ₗ[R] D) : Submodule R D :=
  Submodule.span R {x : D | ∃ (d : D) (h : H),
    x = act (d ⊗ₜ[R] h) - Coalgebra.counit (R := R) h • d}

/-- `π : D →ₗc[R] C` realizes `C` as the quotient coalgebra `D / D H⁺`. -/
def IsQuotientCoalg (act : D ⊗[R] H →ₗ[R] D) (π : D →ₗc[R] C) : Prop :=
  Function.Surjective π ∧ LinearMap.ker π.toLinearMap = dHPlus act

/-- The cotensor product `D □_C D ⊆ D ⊗[R] D` with respect to `π : D →ₗc[R] C`. -/
def cotensorSquare (π : D →ₗc[R] C) : Submodule R (D ⊗[R] D) :=
  LinearMap.ker
    ((TensorProduct.assoc R D C D).toLinearMap ∘ₗ
        TensorProduct.map
          (TensorProduct.map LinearMap.id π.toLinearMap ∘ₗ Coalgebra.comul (R := R))
          LinearMap.id -
      TensorProduct.map LinearMap.id
        (TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R)))

/-- The canonical Hopf-Galois coextension map `can : D ⊗[R] H →ₗ[R] D ⊗[R] D`,
sending `d ⊗ h ↦ ∑ d₍₁₎ ⊗ (d₍₂₎ · h)`. -/
def coGaloisCan (act : D ⊗[R] H →ₗ[R] D) : D ⊗[R] H →ₗ[R] D ⊗[R] D :=
  TensorProduct.map LinearMap.id act ∘ₗ
    (TensorProduct.assoc R D D H).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id

/-- Dual of Hopf-Galois extension: `π : D → C` is an `H`-Galois coextension if
`coGaloisCan act` maps `D ⊗[R] H` bijectively onto the cotensor product `D □_C D`. -/
def IsHopfGaloisCoext (act : D ⊗[R] H →ₗ[R] D) (π : D →ₗc[R] C) : Prop :=
  (∀ x : D ⊗[R] H, coGaloisCan act x ∈ cotensorSquare π) ∧
  Function.Injective (coGaloisCan act) ∧
  (∀ y ∈ cotensorSquare π, ∃ x : D ⊗[R] H, coGaloisCan act x = y)

/-- Right `H`-action `(c ⊗ h) · k = c ⊗ (h * k)` on `C ⊗[R] H`. -/
def tensorRightAct (C H : Type*) [AddCommGroup C] [Module R C]
    [Ring H] [Algebra R H] : (C ⊗[R] H) ⊗[R] H →ₗ[R] C ⊗[R] H :=
  TensorProduct.map LinearMap.id (LinearMap.mul' R H) ∘ₗ
    (TensorProduct.assoc R C H H).toLinearMap

/-- Dual of the normal basis property: `D ≃ₗ[R] C ⊗[R] H` as left `C`-comodules and
right `H`-modules. -/
def HasNormalBasis (act : D ⊗[R] H →ₗ[R] D) (π : D →ₗc[R] C) : Prop :=
  ∃ Φ : D ≃ₗ[R] C ⊗[R] H,
    (∀ (d : D) (h : H), Φ (act (d ⊗ₜ[R] h)) = tensorRightAct (R := R) C H (Φ d ⊗ₜ[R] h)) ∧
    ((TensorProduct.assoc R C C H).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id ∘ₗ Φ.toLinearMap =
      TensorProduct.map LinearMap.id Φ.toLinearMap ∘ₗ
        TensorProduct.map π.toLinearMap LinearMap.id ∘ₗ Coalgebra.comul (R := R))

/-- Dual of a cleft `H`-extension: there exists a right `H`-linear cleaving map
`γ : D →ₗ[R] H` that is invertible in the Mathlib convolution ring `WithConv (D →ₗ[R] H)`. -/
def IsCleftCoext (act : D ⊗[R] H →ₗ[R] D) : Prop :=
  ∃ γ : D →ₗ[R] H,
    (∀ (d : D) (h : H), γ (act (d ⊗ₜ[R] h)) = γ d * h) ∧
    IsUnit (WithConv.toConv γ)

/-- Pure tensor assembly map for the cocycle crossed coproduct formula, sending
`(c₁ ⊗ (k ⊗ c₂)) ⊗ ((p₁ ⊗ p₂) ⊗ (h₁ ⊗ h₂)) ↦ (c₁ ⊗ (k * (p₁ * h₁))) ⊗ (c₂ ⊗ (p₂ * h₂))`. -/
def crossedAssemble (R C H : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [Ring H] [Algebra R H] :
    (C ⊗[R] (H ⊗[R] C)) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R]
      (C ⊗[R] H) ⊗[R] (C ⊗[R] H) :=
  (TensorProduct.tensorTensorTensorComm R C C H H).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (TensorProduct.map (LinearMap.mul' R H) LinearMap.id ∘ₗ
        (TensorProduct.assoc R H H H).symm.toLinearMap) ∘ₗ
    (TensorProduct.assoc R (C ⊗[R] C) H (H ⊗[R] H)).toLinearMap ∘ₗ
    TensorProduct.map
      ((TensorProduct.assoc R C C H).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.comm R H C).toLinearMap)
      (LinearMap.mul' R (H ⊗[R] H))

/-- The cocycle crossed coproduct comultiplication on `C ⊗[R] H`:
`Δ(c ⊗ h) = ∑ c₍₁₎ ⊗ c₍₂₎⁽⁻¹⁾ ψ(c₍₃₎)⁽¹⁾ h₍₁₎ ⊗ c₍₂₎⁽⁰⁾ ⊗ ψ(c₍₃₎)⁽²⁾ h₍₂₎`. -/
def crossedComul (β : C →ₗ[R] H ⊗[R] C) (ψ : C →ₗ[R] H ⊗[R] H) :
    C ⊗[R] H →ₗ[R] (C ⊗[R] H) ⊗[R] (C ⊗[R] H) :=
  crossedAssemble R C H ∘ₗ
    TensorProduct.map
      (TensorProduct.map LinearMap.id β ∘ₗ Coalgebra.comul (R := R))
      (TensorProduct.map ψ (Coalgebra.comul (R := R))) ∘ₗ
    (TensorProduct.assoc R C C H).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.comul (R := R)) LinearMap.id

/-- The counit `ε(c ⊗ h) = ε_C(c) ε_H(h)` on `C ⊗[R] H`. -/
def crossedCounit (R C H : Type*) [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Ring H] [HopfAlgebra R H] : C ⊗[R] H →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := R)) (Coalgebra.counit (R := R))

/-- Normalization of a weak left `H`-coaction `β : C →ₗ[R] H ⊗[R] C`. -/
def IsNormalizedWeakCoaction (β : C →ₗ[R] H ⊗[R] C) : Prop :=
  ((TensorProduct.lid R C).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ β = LinearMap.id) ∧
  ((TensorProduct.rid R H).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ β =
    Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R))

/-- Normalization and convolution-invertibility of a co-2-cocycle `ψ : C →ₗ[R] H ⊗[R] H`. -/
def IsNormalizedCoCocycle (ψ : C →ₗ[R] H ⊗[R] H) : Prop :=
  IsUnit (WithConv.toConv ψ) ∧
  ((TensorProduct.lid R H).toLinearMap ∘ₗ
      TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id ∘ₗ ψ =
    Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R)) ∧
  ((TensorProduct.rid R H).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ ψ =
    Algebra.linearMap R H ∘ₗ Coalgebra.counit (R := R))

/-- `D` is isomorphic (as a right `H`-module coalgebra over `C`) to a cocycle crossed
coproduct coalgebra `C^ψ ⋊ H`. -/
def IsCrossedCoproductCoext (act : D ⊗[R] H →ₗ[R] D) (π : D →ₗc[R] C) : Prop :=
  ∃ (β : C →ₗ[R] H ⊗[R] C) (ψ : C →ₗ[R] H ⊗[R] H) (Φ : D ≃ₗ[R] C ⊗[R] H),
    IsNormalizedWeakCoaction β ∧
    IsNormalizedCoCocycle ψ ∧
    (TensorProduct.map Φ.toLinearMap Φ.toLinearMap ∘ₗ Coalgebra.comul (R := R) =
      crossedComul β ψ ∘ₗ Φ.toLinearMap) ∧
    (crossedCounit R C H ∘ₗ Φ.toLinearMap = Coalgebra.counit (R := R)) ∧
    (∀ (d : D) (h : H), Φ (act (d ⊗ₜ[R] h)) = tensorRightAct (R := R) C H (Φ d ⊗ₜ[R] h)) ∧
    ((TensorProduct.rid R C).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) ∘ₗ Φ.toLinearMap = π.toLinearMap)

end General

section ConcreteWitness

/-- Right action of the group Hopf algebra `ℤ[ℤˣ]` on `ℤ[ℤˣ × ℤˣ]` via right multiplication
in the second factor. -/
noncomputable def prodGroupAct :
    MonoidAlgebra ℤ (ℤˣ × ℤˣ) ⊗[ℤ] MonoidAlgebra ℤ ℤˣ →ₗ[ℤ] MonoidAlgebra ℤ (ℤˣ × ℤˣ) :=
  LinearMap.mul' ℤ (MonoidAlgebra ℤ (ℤˣ × ℤˣ)) ∘ₗ
    TensorProduct.map LinearMap.id
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.inr ℤˣ ℤˣ)).toLinearMap

end ConcreteWitness

/-- Main Theorem (`mo-158395`):
1. Universal equivalence: for any commutative ring `R`, Hopf algebra `H`, right `H`-module
   coalgebra `D`, and quotient coalgebra `π : D →ₗc[R] C` with `ker π = D H⁺`, being a
   cocycle crossed coproduct coalgebra `C^ψ ⋊ H`, being a cleft `H`-coextension, and being
   a Hopf-Galois `H`-coextension with the normal basis property are mutually equivalent.
2. Concrete Mathlib witness: `ℤ[ℤˣ × ℤˣ] → ℤ[ℤˣ]` as a right `ℤ[ℤˣ]`-module coalgebra
   satisfies all three equivalent conditions. -/
theorem main :
    (∀ {R C D H : Type} [CommRing R]
      [AddCommGroup C] [Module R C] [Coalgebra R C]
      [AddCommGroup D] [Module R D] [Coalgebra R D]
      [Ring H] [HopfAlgebra R H]
      (act : D ⊗[R] H →ₗ[R] D) (π : D →ₗc[R] C),
      IsRightHModCoalg act →
      IsQuotientCoalg act π →
      (IsCrossedCoproductCoext act π ↔ IsCleftCoext act) ∧
      (IsCleftCoext act ↔ (IsHopfGaloisCoext act π ∧ HasNormalBasis act π))) ∧
    (∃ π : MonoidAlgebra ℤ (ℤˣ × ℤˣ) →ₗc[ℤ] MonoidAlgebra ℤ ℤˣ,
      (∀ g : ℤˣ × ℤˣ, π (MonoidAlgebra.single g 1) = MonoidAlgebra.single g.1 1) ∧
      IsRightHModCoalg prodGroupAct ∧
      IsQuotientCoalg prodGroupAct π ∧
      IsCleftCoext prodGroupAct ∧
      IsHopfGaloisCoext prodGroupAct π ∧
      HasNormalBasis prodGroupAct π ∧
      IsCrossedCoproductCoext prodGroupAct π) := by
  sorry

end OMA.S_mo_158395
