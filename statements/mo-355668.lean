import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Restriction of Real Irreducible 2-Brauer Characters to Subnormal Subgroups (MathOverflow 355668)

We formalize the existence and infinite family of finite groups `G`, subnormal subgroups `H ≤ G`,
real-valued irreducible `2`-Brauer characters `χ` of `G`, and real-valued irreducible `2`-Brauer
characters `μ` of `H` such that `μ` occurs with odd multiplicity `≥ 3` in the restriction `χ|_H`:

1. **Unconditional existence**: There exist a finite group `G`, a subnormal subgroup `H ≤ G`, a
   finite field `F` of characteristic `2` with a Brauer lift `θ : Fˣ →* ℂˣ`, a real-valued
   irreducible `2`-Brauer character `χ` of `G`, and a linearly independent family `μ` of
   real-valued irreducible `2`-Brauer characters of `H` decomposing `χ|_H` such that some `μ i₀`
   occurs with odd multiplicity `≥ 3`.
2. **Jürgen Müller's infinite family**: For every prime `p` with `p - 1 = 2^k * m` (`k ≥ 2`, `m`
   odd) and every characteristic-`2` splitting field `F` equipped with a Brauer lift `θ`, a
   primitive `p`-th root of unity, and a primitive `m`-th root of unity, there exist a finite
   group `G` of order `2 * 2^k * (p - 1) * p^2`, a subnormal subgroup `H ≤ G` of order `2 * p`,
   a real-valued irreducible `2`-Brauer character `χ` of `G` of degree `2^k * (p - 1)`, and
   `(p - 1) / 2 + 1` linearly independent real-valued irreducible `2`-Brauer characters `μ` of `H`
   such that `χ|_H = (p - 1) · μ 0 + (2^k - 1) · ∑_{j} μ (j + 1)`, giving odd multiplicity
   `2^k - 1 ≥ 3`.
-/

namespace OMA.S_mo_355668

/-- A subgroup `H` of `G` is subnormal if there is a finite chain
`H = H₀ ◁ H₁ ◁ ... ◁ H_r = G`. -/
inductive IsSubnormal {G : Type*} [Group G] : Subgroup G → Prop
  | top : IsSubnormal (⊤ : Subgroup G)
  | step {H K : Subgroup G} (hHK : H ≤ K)
      (hN : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
      (hK : IsSubnormal K) : IsSubnormal H

/-- An element `g` of a group is `2`-regular if its order is odd. -/
def IsTwoRegular {G : Type*} [Group G] (g : G) : Prop :=
  Odd (orderOf g)

/-- A finite-dimensional `F`-representation `ρ : G →* End_F(F^n)` is irreducible if `n > 0`
and `F^n` has no proper nonzero `G`-invariant `F`-subspaces. -/
def IsIrrep {G F : Type*} [Group G] [Field F] {n : ℕ}
    (ρ : G →* ((Fin n → F) →ₗ[F] (Fin n → F))) : Prop :=
  0 < n ∧ ∀ W : Submodule F (Fin n → F),
    (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- A Brauer lift `θ : Fˣ →* ℂˣ` is an injective group homomorphism into the unit circle
(`conj (θ α) = (θ α)⁻¹`). -/
def IsBrauerLift {F : Type*} [Field F] (θ : Fˣ →* ℂˣ) : Prop :=
  Function.Injective θ ∧ ∀ α : Fˣ, starRingEnd ℂ (θ α : ℂ) = ((θ α)⁻¹ : ℂˣ)

/-- `χ : G → ℂ` is the `2`-Brauer character of the `F`-representation `ρ` with respect to the
Brauer lift `θ`: on every `2`-regular element `g ∈ G`, `ρ g` is diagonalizable over `F` and
`χ g` is the sum of the Brauer lifts of its eigenvalues. -/
def IsBrauerCharOf {G F : Type*} [Group G] [Field F] {n : ℕ}
    (ρ : G →* ((Fin n → F) →ₗ[F] (Fin n → F)))
    (θ : Fˣ →* ℂˣ) (χ : G → ℂ) : Prop :=
  ∀ g : G, IsTwoRegular g →
    ∃ (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) (lam : Fin n → Fˣ),
      (∀ k : Fin n, ρ g (e (Pi.single k 1)) = (lam k : F) • e (Pi.single k 1)) ∧
      χ g = ∑ k : Fin n, (θ (lam k) : ℂ)

/-- `χ` is a real-valued irreducible `2`-Brauer character of `G` over `F` with lift `θ`. -/
def IsRealTwoBrauerChar {G F : Type*} [Group G] [Field F]
    (θ : Fˣ →* ℂˣ) (χ : G → ℂ) : Prop :=
  (∃ (n : ℕ) (ρ : G →* ((Fin n → F) →ₗ[F] (Fin n → F))),
    IsIrrep ρ ∧ IsBrauerCharOf ρ θ χ) ∧
  (∀ g : G, IsTwoRegular g → starRingEnd ℂ (χ g) = χ g)

/-- Main theorem for MO-355668: unconditional existence of `(G, H, χ, μ)` with odd restriction
multiplicity `≥ 3`, together with Jürgen Müller's infinite family for all primes `p ≡ 1 (mod 4)`. -/
theorem main :
    -- Part 1: Unconditional existence answering MO-355668
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G)
       (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2)
       (θ : Fˣ →* ℂˣ) (χ : G → ℂ) (r : ℕ) (μ : Fin r → H → ℂ)
       (mult : Fin r → ℕ) (i₀ : Fin r),
      IsSubnormal H ∧
      IsBrauerLift θ ∧
      IsRealTwoBrauerChar θ χ ∧
      (∀ i : Fin r, IsRealTwoBrauerChar θ (μ i)) ∧
      (∀ c : Fin r → ℂ,
        (∀ h : H, IsTwoRegular h → ∑ i : Fin r, c i * μ i h = 0) → ∀ i, c i = 0) ∧
      (∀ h : H, IsTwoRegular h → χ h = ∑ i : Fin r, (mult i : ℂ) * μ i h) ∧
      Odd (mult i₀) ∧ 3 ≤ mult i₀) ∧
    -- Part 2: Jürgen Müller's infinite family for all primes p with p - 1 = 2^k * m (k ≥ 2, m odd)
    (∀ (p k m : ℕ), Nat.Prime p → 2 ≤ k → Odd m → p - 1 = 2 ^ k * m →
      ∀ (F : Type) [Field F] [CharP F 2] (θ : Fˣ →* ℂˣ), IsBrauerLift θ →
      ∀ (ω η : Fˣ), orderOf ω = p → orderOf η = m →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G) (_ : Fintype H)
        (χ : G → ℂ) (μ : Fin ((p - 1) / 2 + 1) → H → ℂ),
        Fintype.card G = 2 * 2 ^ k * (p - 1) * p ^ 2 ∧
        Fintype.card H = 2 * p ∧
        IsSubnormal H ∧
        IsRealTwoBrauerChar θ χ ∧
        χ 1 = (2 ^ k * (p - 1) : ℂ) ∧
        (∀ i, IsRealTwoBrauerChar θ (μ i)) ∧
        (∀ h : H, IsTwoRegular h → μ 0 h = 1) ∧
        (∀ c : Fin ((p - 1) / 2 + 1) → ℂ,
          (∀ h : H, IsTwoRegular h → ∑ i, c i * μ i h = 0) → ∀ i, c i = 0) ∧
        (∀ h : H, IsTwoRegular h →
          χ h = ((p - 1 : ℕ) : ℂ) * μ 0 h +
            ((2 ^ k - 1 : ℕ) : ℂ) * ∑ j : Fin ((p - 1) / 2), μ j.succ h) ∧
        Odd (2 ^ k - 1) ∧ 3 ≤ 2 ^ k - 1) := by
  sorry

end OMA.S_mo_355668
