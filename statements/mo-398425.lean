import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_398425

/-!
# Beurling's Extremality Criterion for Curves: Two Versions (MathOverflow 398425)

In the theory of extremal length for a curve family `Γ` on a space `X`, Beurling's extremality
criterion appears in two seemingly different forms:
1. **McMullen's convex/conic-hull form**: the measure `ρ^2` lies in the convex (or conic) hull
   of the restricted measures `{ρ | γ : γ ∈ Γ, ℓ_ρ(γ) = ℓ_ρ(Γ)}`.
2. **Dual half-space (Beurling–KKT) form**: for every test function `h : X → K` satisfying
   `ℓ_h(γ) ≥ 0` on all minimal-length curves `γ ∈ Γ_0 = {γ ∈ Γ : ℓ_ρ(γ) = ℓ_ρ(Γ)}`, we have
   `∑_{x ∈ X} h(x) ρ(x) ≥ 0`.

We formalize both criteria over any linearly ordered field `K`, finite domain `X`, and nonempty
finite curve family `Γ` with non-negative integration weights `w : ι → α → K`, and prove:
- the exact three-way equivalence `IsExtremal ↔ SatisfiesBeurlingDual ↔ InMinimalConicHull`
  (bridging the two versions via algebraic Farkas / conic duality);
- the exact McMullen measure decomposition `ρ(x)^2 = ∑_{γ ∈ Γ} c_γ (ρ(x) w_γ(x))` with total
  weight `∑_{γ ∈ Γ} c_γ = energy(ρ) / ℓ_ρ(Γ)` (equal to `1` when normalized so
  `energy(ρ) = ℓ_ρ(Γ)`, placing `ρ^2` literally in the convex hull of `{ρ · w_γ : γ ∈ Γ_0}`);
- uniqueness of extremal densities up to positive scaling.
-/

/-- The curve length (integral) `ℓ_f(γ) = ∑_{x ∈ X} f(x) w_γ(x)`. -/
def curveLen {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (w f : α → K) : K :=
  ∑ x ∈ X, f x * w x

/-- The `L^2`-energy (area) `A(ρ) = ∑_{x ∈ X} ρ(x)^2`. -/
def energy {α K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (ρ : α → K) : K :=
  ∑ x ∈ X, ρ x * ρ x

/-- The minimal curve length `ℓ_ρ(Γ) = inf_{γ ∈ Γ} ℓ_ρ(γ)` over a nonempty finite curve family. -/
def familyLen {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) : K :=
  Γ.inf' hΓ (fun γ => curveLen X (w γ) ρ)

/-- Extremality of a density `ρ`: `ρ ≥ 0` on `X`, `A(ρ) > 0`, and `ρ` maximizes
`ℓ_σ(Γ)^2 / A(σ)` over all non-negative densities `σ` with `A(σ) > 0`. -/
def IsExtremal {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) : Prop :=
  (∀ x ∈ X, 0 ≤ ρ x) ∧ 0 < energy X ρ ∧
  ∀ σ : α → K, (∀ x ∈ X, 0 ≤ σ x) → 0 < energy X σ →
    familyLen X Γ hΓ w σ ^ 2 / energy X σ ≤ familyLen X Γ hΓ w ρ ^ 2 / energy X ρ

/-- Version 1 (McMullen's conic/convex-hull criterion): `ρ` lies in the conic hull of the
minimal-length curves `Γ_0 = {γ ∈ Γ : ℓ_ρ(γ) = ℓ_ρ(Γ)}`. -/
def InMinimalConicHull {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) : Prop :=
  ∃ c : ι → K,
    (∀ γ ∈ Γ, 0 ≤ c γ) ∧
    (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
    (∀ x ∈ X, ρ x = ∑ γ ∈ Γ, c γ * w γ x)

/-- Version 2 (Beurling–KKT dual half-space criterion): every test function `h` with
`ℓ_h(γ) ≥ 0` on all minimal-length curves `γ ∈ Γ_0` satisfies `∑_{x ∈ X} h(x) ρ(x) ≥ 0`. -/
def SatisfiesBeurlingDual {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K) (ρ : α → K) : Prop :=
  ∀ h : α → K,
    (∀ γ ∈ Γ, curveLen X (w γ) ρ = familyLen X Γ hΓ w ρ → 0 ≤ curveLen X (w γ) h) →
    0 ≤ ∑ x ∈ X, h x * ρ x

/-- Equivalence of both versions of Beurling's extremality criterion, McMullen's convex-hull
measure representation, and uniqueness of extremal densities up to positive scaling:
1. For any non-negative density `ρ` with `energy(ρ) > 0` and `ℓ_ρ(Γ) > 0`, extremality is
   equivalent to the Beurling–KKT dual half-space criterion, which in turn is equivalent to
   McMullen's conic/convex-hull criterion.
2. Under McMullen's criterion, `ρ(x)^2 = ∑_{γ ∈ Γ} c_γ (ρ(x) w_γ(x))` with `c_γ ≥ 0` supported
   on minimal-length curves and total mass `∑_{γ ∈ Γ} c_γ = energy(ρ) / ℓ_ρ(Γ)` (in particular
   `∑_{γ ∈ Γ} c_γ = 1` whenever `energy(ρ) = ℓ_ρ(Γ)`).
3. Any two extremal densities `ρ, σ` with positive family lengths are positive scalar multiples
   of one another on `X`. -/
theorem main :
    ∀ {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
      (X : Finset α) (Γ : Finset ι) (hΓ : Γ.Nonempty) (w : ι → α → K),
      (∀ γ ∈ Γ, ∀ x ∈ X, 0 ≤ w γ x) →
      (∀ ρ : α → K, (∀ x ∈ X, 0 ≤ ρ x) → 0 < energy X ρ → 0 < familyLen X Γ hΓ w ρ →
        (IsExtremal X Γ hΓ w ρ ↔ SatisfiesBeurlingDual X Γ hΓ w ρ) ∧
        (SatisfiesBeurlingDual X Γ hΓ w ρ ↔ InMinimalConicHull X Γ hΓ w ρ) ∧
        (InMinimalConicHull X Γ hΓ w ρ →
          ∃ c : ι → K,
            (∀ γ ∈ Γ, 0 ≤ c γ) ∧
            (∀ γ ∈ Γ, curveLen X (w γ) ρ ≠ familyLen X Γ hΓ w ρ → c γ = 0) ∧
            (∀ x ∈ X, ρ x * ρ x = ∑ γ ∈ Γ, c γ * (ρ x * w γ x)) ∧
            (∑ γ ∈ Γ, c γ) = energy X ρ / familyLen X Γ hΓ w ρ ∧
            (energy X ρ = familyLen X Γ hΓ w ρ → (∑ γ ∈ Γ, c γ) = 1))) ∧
      (∀ ρ σ : α → K,
        IsExtremal X Γ hΓ w ρ → IsExtremal X Γ hΓ w σ →
        0 < familyLen X Γ hΓ w ρ → 0 < familyLen X Γ hΓ w σ →
        ∀ x ∈ X, σ x = (familyLen X Γ hΓ w σ / familyLen X Γ hΓ w ρ) * ρ x) := by
  sorry

end OMA.S_mo_398425
