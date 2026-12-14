import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_151024

/-- The Lagrange resolvent `τ(u, ω) = ∑ g : G, (ω g)⁻¹ * act g u` for a finite group `G`,
an action `act : G → ℂ → ℂ`, an element `u : ℂ`, and a character `ω : G →* ℂˣ`. -/
noncomputable def lagrangeResolvent {G : Type*} [Monoid G] [Fintype G]
    (act : G → ℂ → ℂ) (u : ℂ) (ω : G →* ℂˣ) : ℂ :=
  ∑ g : G, ((ω g)⁻¹ : ℂ) * act g u

/-- The classical Dirichlet Gauss sum `∑ a : (ZMod m)ˣ, ψ a * ζ ^ a.val`. -/
def gaussSum (m : ℕ) [NeZero m] (ψ : (ZMod m)ˣ →* ℂˣ) (ζ : ℂ) : ℂ :=
  ∑ a : (ZMod m)ˣ, (ψ a : ℂ) * ζ ^ (a : ZMod m).val

/-- A Dirichlet character `ψ` modulo `p ^ k` (`k ≥ 1`) is primitive modulo `p ^ k` if it is
nontrivial on the kernel of the reduction map `(ZMod (p ^ k))ˣ → (ZMod (p ^ (k - 1)))ˣ`
(which for `k = 1` is the entire group `(ZMod p)ˣ`, so primitivity means `ψ ≠ 1`). -/
def IsPrimitiveModPrimePow (p k : ℕ) (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) : Prop :=
  ∃ u : (ZMod (p ^ k))ˣ,
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1))) (u : ZMod (p ^ k)) = 1 ∧
    ψ u ≠ 1

/--
Epsilon factors and Lagrange resolvents for tamely ramified extensions `K = F(α)` of an unramified
extension `F / ℚ_p` of degree `n`, where `α ^ (p ^ n - 1) = -p` and `G = Gal(K(μ_{p^k}) / F)`.

1. General Lagrange resolvent equivariance and character orthogonality on finite groups.
2. Exact vanishing dichotomy and Gauss sum reduction for `τ(α ^ r * ζ, ω)`:
   if `ω` disagrees with `χ_tame ^ r` on `H = ker(χ_cyc)` then `τ(α ^ r * ζ, ω) = 0`;
   if `ω|_H = χ_tame|_H ^ r` then `ω * χ_tame ^ (-r)` descends uniquely to a Dirichlet character
   `ψ` modulo `p ^ k` and `τ(α ^ r * ζ, ω) = |H| * α ^ r * gaussSum (p ^ k) ψ⁻¹ ζ`.
   (In particular, for `n = 1`, `H = ⊥` and `r = 0` recovers `τ(ζ, ω) = gaussSum (p ^ k) ψ⁻¹ ζ`.)
3. Universal twist existence: whenever `χ_tame` is injective on `H`, every character `ω` admits a
   twisting exponent `r < |H|` with `ω|_H = χ_tame|_H ^ r`.
4. Classical Gauss sum reflection `gaussSum (p ^ k) ψ ζ * gaussSum (p ^ k) ψ⁻¹ ζ = ψ(-1) * p ^ k`
   for primitive characters modulo `p ^ k`, and the resulting local `ε`-factor resolvent reflection
   `τ(α ^ r * ζ, ω) * τ(α ^ (p ^ n - 1 - r) * ζ, ω⁻¹) = -|H| ^ 2 * ψ(-1) * p ^ (k + 1)`.
-/
theorem main :
    (∀ {G : Type} [Group G] [Fintype G] (act : G → ℂ →+* ℂ) (u : ℂ) (ω : G →* ℂˣ) (h : G),
      (∀ g₁ g₂ z, act (g₁ * g₂) z = act g₁ (act g₂ z)) →
      (∀ g, act h (ω g : ℂ) = (ω g : ℂ)) →
      act h (lagrangeResolvent (fun g z => act g z) u ω) =
        (ω h : ℂ) * lagrangeResolvent (fun g z => act g z) u ω) ∧
    (∀ {G : Type} [Group G] [Fintype G] (ω : G →* ℂˣ),
      ∑ g : G, (ω g : ℂ) = if (∀ g : G, ω g = 1) then (Fintype.card G : ℂ) else 0) ∧
    (∀ (p k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
      (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ)
      (act : G → ℂ → ℂ) (α ζ : ℂ) (ω : G →* ℂˣ),
      Function.Surjective χ_cyc →
      (∀ g : G, act g (α ^ r * ζ) =
        (χ_tame g : ℂ) ^ r * α ^ r * ζ ^ (χ_cyc g : ZMod (p ^ k)).val) →
      ((∃ h ∈ χ_cyc.ker, ω h ≠ χ_tame h ^ r) →
        lagrangeResolvent act (α ^ r * ζ) ω = 0) ∧
      ((∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r) →
        ∃! ψ : (ZMod (p ^ k))ˣ →* ℂˣ,
          (∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹) ∧
          lagrangeResolvent act (α ^ r * ζ) ω =
            (Nat.card χ_cyc.ker : ℂ) * α ^ r * gaussSum (p ^ k) ψ⁻¹ ζ)) ∧
    (∀ (p k : ℕ) {G : Type} [CommGroup G] [Fintype G]
      (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (ω : G →* ℂˣ),
      Function.Injective (fun h : χ_cyc.ker => χ_tame h.1) →
      ∃ r < Nat.card χ_cyc.ker, ∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r) ∧
    (∀ (p k : ℕ) [NeZero p] (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (ζ : ℂ),
      p.Prime → 1 ≤ k → IsPrimitiveRoot ζ (p ^ k) → IsPrimitiveModPrimePow p k ψ →
      gaussSum (p ^ k) ψ ζ * gaussSum (p ^ k) ψ⁻¹ ζ = (ψ (-1) : ℂ) * (p ^ k : ℂ)) ∧
    (∀ (p n k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
      (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ)
      (act : G → ℂ → ℂ) (α ζ : ℂ) (ω : G →* ℂˣ) (ψ : (ZMod (p ^ k))ˣ →* ℂˣ),
      p.Prime → 1 ≤ k → r ≤ p ^ n - 1 →
      Function.Surjective χ_cyc →
      IsPrimitiveRoot ζ (p ^ k) →
      α ^ (p ^ n - 1) = -(p : ℂ) →
      (∀ g : G, χ_tame g ^ (p ^ n - 1) = 1) →
      (∀ s : ℕ, ∀ g : G, act g (α ^ s * ζ) =
        (χ_tame g : ℂ) ^ s * α ^ s * ζ ^ (χ_cyc g : ZMod (p ^ k)).val) →
      (∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹) →
      IsPrimitiveModPrimePow p k ψ →
      lagrangeResolvent act (α ^ r * ζ) ω *
        lagrangeResolvent act (α ^ (p ^ n - 1 - r) * ζ) ω⁻¹ =
        -((Nat.card χ_cyc.ker : ℂ) ^ 2) * (ψ (-1) : ℂ) * (p ^ (k + 1) : ℂ)) := by
  sorry

end OMA.S_mo_151024
