import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

namespace OMA.S_mo_267456

/-!
# Affine Lie Algebra Modules: Ordinary Tensor Product vs. VOA Fusion Product (MO-267456)

For an affine Lie algebra `ĝ` associated to a Lie algebra `g` with invariant bilinear form `κ`
and 2-cocycle `ω`, a module has level (central extension parameter) `k` if the central element
acts by `k`.

We formalize the structural difference between:
1. The **ordinary Lie-algebra tensor product** (diagonal action at a single point), where the
   central extension parameter is **additive** (`k₃ = k₁ + k₂`), and
2. The **VOA / Kazhdan-Lusztig fusion product** (3-point `ℙ¹` intertwining operators satisfying
   the global Ward identity for meromorphic functions on `ℙ¹ \ {z₁, z₂, ∞}`), where the
   residue theorem forces all three modules to share the **same level** (`k₁ = k₂ = k₃`).
-/

/-- An affine Lie algebra action of level `k` on an `R`-module `M`, given by `R`-additive
operators `ρ x a : M → M` satisfying the Kac-Moody commutator relation with central
cocycle `k * κ x y * ω a b`. -/
def IsAffineAction {R G A M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (br : G → G → G) (κ : G → G → R) (amul : A → A → A) (ω : A → A → R)
    (k : R) (ρ : G → A → M → M) : Prop :=
  (∀ x : G, ∀ a : A, ∀ u v : M, ρ x a (u + v) = ρ x a u + ρ x a v) ∧
  (∀ x y : G, ∀ a b : A, ∀ v : M,
    ρ x a (ρ y b v) - ρ y b (ρ x a v) =
      ρ (br x y) (amul a b) v + (k * κ x y * ω a b) • v)

/-- `R`-bilinearity of a map `Φ : M₁ → M₂ → M₃` between `R`-modules. -/
def IsBiLinear {R M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (Φ : M₁ → M₂ → M₃) : Prop :=
  (∀ u₁ u₂ : M₁, ∀ v : M₂, Φ (u₁ + u₂) v = Φ u₁ v + Φ u₂ v) ∧
  (∀ u : M₁, ∀ v₁ v₂ : M₂, Φ u (v₁ + v₂) = Φ u v₁ + Φ u v₂) ∧
  (∀ r : R, ∀ u : M₁, ∀ v : M₂, Φ (r • u) v = r • Φ u v) ∧
  (∀ r : R, ∀ u : M₁, ∀ v : M₂, Φ u (r • v) = r • Φ u v)

/-- Diagonal equivariance of a bilinear map `Φ : M₁ → M₂ → M₃` (ordinary Lie tensor product). -/
def IsDiagEquiv {G A M₁ M₂ M₃ : Type} [AddCommGroup M₃]
    (ρ₁ : G → A → M₁ → M₁) (ρ₂ : G → A → M₂ → M₂) (ρ₃ : G → A → M₃ → M₃)
    (Φ : M₁ → M₂ → M₃) : Prop :=
  ∀ x : G, ∀ a : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
    ρ₃ x a (Φ v₁ v₂) = Φ (ρ₁ x a v₁) v₂ + Φ v₁ (ρ₂ x a v₂)

/-- Multiplicative homomorphism property for Laurent expansion maps `e : O → A`. -/
def IsAlgMulHom {O A : Type} (omul : O → O → O) (amul : A → A → A) (e : O → A) : Prop :=
  ∀ f g : O, e (omul f g) = amul (e f) (e g)

/-- Global 3-point Ward / Borcherds equivariance for a VOA intertwining operator
`Y : M₁ → M₂ → M₃` with expansion maps `e₁, e₂, e_inf` at `z₁, z₂, ∞`. -/
def IsWardEquiv {G O A₁ A₂ A₃ M₁ M₂ M₃ : Type} [AddCommGroup M₃]
    (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
    (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
    (Y : M₁ → M₂ → M₃) : Prop :=
  ∀ x : G, ∀ f : O, ∀ v₁ : M₁, ∀ v₂ : M₂,
    ρ₃ x (e_inf f) (Y v₁ v₂) = Y (ρ₁ x (e₁ f) v₁) v₂ + Y v₁ (ρ₂ x (e₂ f) v₂)

/-- The `ℙ¹` residue theorem for the 3-point Kac-Moody cocycles at `z₁, z₂, ∞`
(with outgoing sign convention at `∞`). -/
def IsResidueCocycle {R O A₁ A₂ A₃ : Type} [CommRing R]
    (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
    (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R) : Prop :=
  ∀ f g : O, ω_inf (e_inf f) (e_inf g) = ω₁ (e₁ f) (e₁ g) + ω₂ (e₂ f) (e₂ g)

/-- Faithfulness of the `R`-action on a single vector `w : M`. -/
def IsFaithfulVec {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (w : M) : Prop :=
  ∀ r : R, r • w = 0 → r = 0

/-- Complete structural characterization contrasting the ordinary Lie tensor product
(additive central extension parameter `k₁ + k₂`) and the VOA fusion product
(constant central extension parameter `k₁ = k₂ = k₃`) for affine Lie algebra modules. -/
theorem main :
    ∀ {R G : Type} [CommRing R]
      (br : G → G → G) (κ : G → G → R),
    -- (1) Ordinary tensor product: central extension parameter is additive
    (∀ {A M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (amul : A → A → A) (ω : A → A → R) (k₁ k₂ k₃ : R)
        (ρ₁ : G → A → M₁ → M₁) (ρ₂ : G → A → M₂ → M₂) (ρ₃ : G → A → M₃ → M₃)
        (Φ : M₁ → M₂ → M₃),
        IsAffineAction br κ amul ω k₁ ρ₁ →
        IsAffineAction br κ amul ω k₂ ρ₂ →
        IsAffineAction br κ amul ω k₃ ρ₃ →
        IsBiLinear (R := R) Φ →
        IsDiagEquiv ρ₁ ρ₂ ρ₃ Φ →
        (∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
          ((k₃ - (k₁ + k₂)) * κ x y * ω a b) • Φ v₁ v₂ = 0) ∧
        (∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
          κ x y * ω a b = 1 → IsFaithfulVec (R := R) (Φ v₁ v₂) → k₃ = k₁ + k₂)) ∧
    -- (2) Ordinary tensor product: diagonal action realizes level `k₁ + k₂` on pure tensors
    (∀ {A M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (amul : A → A → A) (ω : A → A → R) (k₁ k₂ : R)
        (ρ₁ : G → A → M₁ → M₁) (ρ₂ : G → A → M₂ → M₂) (ρ₃ : G → A → M₃ → M₃)
        (Φ : M₁ → M₂ → M₃),
        IsAffineAction br κ amul ω k₁ ρ₁ →
        IsAffineAction br κ amul ω k₂ ρ₂ →
        (∀ x : G, ∀ a : A, ∀ u v : M₃, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v) →
        IsBiLinear (R := R) Φ →
        IsDiagEquiv ρ₁ ρ₂ ρ₃ Φ →
        ∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
          ρ₃ x a (ρ₃ y b (Φ v₁ v₂)) - ρ₃ y b (ρ₃ x a (Φ v₁ v₂)) =
            ρ₃ (br x y) (amul a b) (Φ v₁ v₂) + ((k₁ + k₂) * κ x y * ω a b) • Φ v₁ v₂) ∧
    -- (3) Fusion product: exact 3-point central extension obstruction identity
    (∀ {O A₁ A₂ A₃ M₁ M₂ M₃ : Type}
        [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (omul : O → O → O)
        (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂) (amul₃ : A₃ → A₃ → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (k₁ k₂ k₃ : R)
        (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
        (Y : M₁ → M₂ → M₃),
        IsAlgMulHom omul amul₁ e₁ →
        IsAlgMulHom omul amul₂ e₂ →
        IsAlgMulHom omul amul₃ e_inf →
        IsAffineAction br κ amul₁ ω₁ k₁ ρ₁ →
        IsAffineAction br κ amul₂ ω₂ k₂ ρ₂ →
        IsAffineAction br κ amul₃ ω_inf k₃ ρ₃ →
        IsBiLinear (R := R) Y →
        IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y →
        ∀ x y : G, ∀ f g : O, ∀ v₁ : M₁, ∀ v₂ : M₂,
          (κ x y * (k₃ * ω_inf (e_inf f) (e_inf g) -
            k₁ * ω₁ (e₁ f) (e₁ g) - k₂ * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0) ∧
    -- (4) Fusion product: 3-point Ward equivariance forces equal levels `k₁ = k₂ = k₃`
    (∀ {O A₁ A₂ A₃ M₁ M₂ M₃ : Type}
        [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (omul : O → O → O)
        (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂) (amul₃ : A₃ → A₃ → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (k₁ k₂ k₃ : R)
        (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
        (Y : M₁ → M₂ → M₃),
        IsAlgMulHom omul amul₁ e₁ →
        IsAlgMulHom omul amul₂ e₂ →
        IsAlgMulHom omul amul₃ e_inf →
        IsAffineAction br κ amul₁ ω₁ k₁ ρ₁ →
        IsAffineAction br κ amul₂ ω₂ k₂ ρ₂ →
        IsAffineAction br κ amul₃ ω_inf k₃ ρ₃ →
        IsBiLinear (R := R) Y →
        IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y →
        (∃ fA gA : O,
          ω₁ (e₁ fA) (e₁ gA) = 1 ∧ ω₂ (e₂ fA) (e₂ gA) = 0 ∧ ω_inf (e_inf fA) (e_inf gA) = 1) →
        (∃ fB gB : O,
          ω₁ (e₁ fB) (e₁ gB) = 0 ∧ ω₂ (e₂ fB) (e₂ gB) = 1 ∧ ω_inf (e_inf fB) (e_inf gB) = 1) →
        (∃ x y : G, κ x y = 1) →
        (∃ v₁ : M₁, ∃ v₂ : M₂, IsFaithfulVec (R := R) (Y v₁ v₂)) →
        k₁ = k₃ ∧ k₂ = k₃ ∧ k₁ = k₂) ∧
    -- (5) Fusion product: residue theorem guarantees vanishing obstruction at equal level `k`
    (∀ {O A₁ A₂ A₃ : Type}
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (k : R),
        IsResidueCocycle e₁ e₂ e_inf ω₁ ω₂ ω_inf →
        ∀ x y : G, ∀ f g : O,
          κ x y * (k * ω_inf (e_inf f) (e_inf g) -
            k * ω₁ (e₁ f) (e₁ g) - k * ω₂ (e₂ f) (e₂ g)) = 0) ∧
    -- (6) Direct level contrast for two level-`k` modules
    (∀ {A O A₁ A₂ A₃ M₁ M₂ M_ten M_fus : Type}
        [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M_ten] [AddCommGroup M_fus]
        [Module R M₁] [Module R M₂] [Module R M_ten] [Module R M_fus]
        (amul : A → A → A) (ω : A → A → R)
        (omul : O → O → O)
        (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂) (amul₃ : A₃ → A₃ → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (k k_ten k_fus : R)
        (ρ₁ : G → A → M₁ → M₁) (ρ₂ : G → A → M₂ → M₂) (ρ_ten : G → A → M_ten → M_ten)
        (σ₁ : G → A₁ → M₁ → M₁) (σ₂ : G → A₂ → M₂ → M₂) (σ_fus : G → A₃ → M_fus → M_fus)
        (Φ : M₁ → M₂ → M_ten) (Y : M₁ → M₂ → M_fus),
        IsAffineAction br κ amul ω k ρ₁ →
        IsAffineAction br κ amul ω k ρ₂ →
        IsAffineAction br κ amul ω k_ten ρ_ten →
        IsBiLinear (R := R) Φ →
        IsDiagEquiv ρ₁ ρ₂ ρ_ten Φ →
        (∃ x y : G, ∃ a b : A, κ x y * ω a b = 1) →
        (∃ v₁ : M₁, ∃ v₂ : M₂, IsFaithfulVec (R := R) (Φ v₁ v₂)) →
        IsAlgMulHom omul amul₁ e₁ →
        IsAlgMulHom omul amul₂ e₂ →
        IsAlgMulHom omul amul₃ e_inf →
        IsAffineAction br κ amul₁ ω₁ k σ₁ →
        IsAffineAction br κ amul₂ ω₂ k σ₂ →
        IsAffineAction br κ amul₃ ω_inf k_fus σ_fus →
        IsBiLinear (R := R) Y →
        IsWardEquiv e₁ e₂ e_inf σ₁ σ₂ σ_fus Y →
        (∃ fA gA : O,
          ω₁ (e₁ fA) (e₁ gA) = 1 ∧ ω₂ (e₂ fA) (e₂ gA) = 0 ∧ ω_inf (e_inf fA) (e_inf gA) = 1) →
        (∃ x y : G, κ x y = 1) →
        (∃ v₁ : M₁, ∃ v₂ : M₂, IsFaithfulVec (R := R) (Y v₁ v₂)) →
        k_ten = k + k ∧ k_fus = k ∧ k_ten - k_fus = k ∧ (k_ten = k_fus ↔ k = 0)) := by
  sorry

end OMA.S_mo_267456
