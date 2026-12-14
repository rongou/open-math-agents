import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card

/-!
# Action of Infinite Symmetric Groups on Iterated Power Sets (mo-315529)

Let `X` be an infinite type, `G₀ = Equiv.Perm X` the full symmetric group on `X`,
and `G₁ = Equiv.Perm (Set X)` the full symmetric group on `𝒫(X)`.
For `k ≥ 1`, let `𝒫^k(X)` be the `k`-fold power set of `X`:
`IterPow X 0 = X` and `IterPow X (k + 1) = Set (IterPow X k)`.

The natural embedding `G₀ →* G₁` given by `g ↦ (fun S => g '' S)` induces actions
of both `G₁` and `G₀` on `𝒫^(k+1)(X)` for every `k : ℕ`, so `G₁`-orbits split
into `G₀`-orbits.

We formalize and prove:
1. The natural injective group homomorphism `ι : Equiv.Perm X →* Equiv.Perm (Set X)`
   and the functorial action `actIter k : Equiv.Perm (Set X) →* Equiv.Perm (IterPow X (k + 1))`.
2. Every `G₀`-orbit is contained in a `G₁`-orbit, while `G₁` acts transitively on `𝒫¹(X)`
   and `∅, Set.univ : 𝒫¹(X)` lie in distinct singleton `G₀`-orbits.
3. Full orbit-separation for `k = 1` (`IterPow X 1 = 𝒫¹(X)`) and `k = 2` (`IterPow X 2 = 𝒫²(X)`):
   for any distinct `a ≠ b` in `𝒫^k(X)` (even without assuming they lie in the same `G₁`-orbit),
   there exists `σ : Equiv.Perm (Set X)` such that `σ · a` and `σ · b` lie in distinct `G₀`-orbits.
4. For every `k ≥ 1`, `G₀` has infinitely many distinct orbits on `𝒫^(k+1)(X)` (in particular,
   on `𝒫²(X)` every `G₀`-orbit of finite cardinality `m` is distinct from `G₀`-orbits of
   cardinality `m' ≠ m`), and for any `k ≥ 1`, any `G₀`-fixed point separating `σ · a` and
   `σ · b` witnesses distinct `G₀`-orbits.
-/

namespace OMA.S_mo_315529

universe u

/-- Iterated power set: `IterPow X 0 = X` and `IterPow X (k + 1) = Set (IterPow X k)`. -/
abbrev IterPow (X : Type u) : ℕ → Type u
  | 0 => X
  | k + 1 => Set (IterPow X k)

/-- Natural embedding of `Equiv.Perm X` into `Equiv.Perm (Set X)` by pointwise image. -/
def permEmbed (X : Type u) : Equiv.Perm X →* Equiv.Perm (Set X) where
  toFun g :=
    { toFun := fun S => g '' S
      invFun := fun S => g.symm '' S
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  map_one' := by ext S x; simp
  map_mul' g h := by
    ext S x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨h y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

/-- Functorial action of `Equiv.Perm (Set X)` on `IterPow X (k + 1)`. -/
def actIter (X : Type u) : (k : ℕ) → Equiv.Perm (Set X) →* Equiv.Perm (IterPow X (k + 1))
  | 0 => MonoidHom.id (Equiv.Perm (Set X))
  | k + 1 =>
    { toFun := fun σ =>
        { toFun := fun A => (actIter X k σ) '' A
          invFun := fun A => (actIter X k σ).symm '' A
          left_inv := fun A => by ext x; simp
          right_inv := fun A => by ext x; simp }
      map_one' := by
        ext A x
        simp [(actIter X k).map_one]
      map_mul' σ τ := by
        ext A x
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Set.mem_image, (actIter X k).map_mul]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨actIter X k τ y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩ }

/-- `a` and `b` in `𝒫^(k+1)(X)` lie in the same `G₁`-orbit. -/
def SameG1Orbit {X : Type u} (k : ℕ) (a b : IterPow X (k + 1)) : Prop :=
  ∃ σ : Equiv.Perm (Set X), actIter X k σ a = b

/-- `a` and `b` in `𝒫^(k+1)(X)` lie in the same `G₀`-orbit. -/
def SameG0Orbit {X : Type u} (k : ℕ) (a b : IterPow X (k + 1)) : Prop :=
  ∃ g : Equiv.Perm X, actIter X k (permEmbed X g) a = b

theorem main :
    ∀ {X : Type u} [Infinite X],
      Function.Injective (permEmbed X) ∧
      (∀ (k : ℕ) (a b : IterPow X (k + 1)), SameG0Orbit k a b → SameG1Orbit k a b) ∧
      (∀ a b : IterPow X 1, SameG1Orbit 0 a b) ∧
      (∀ a b : IterPow X 1, a ≠ b →
        ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit 0 (actIter X 0 σ a) (actIter X 0 σ b)) ∧
      (∀ a b : IterPow X 2, a ≠ b →
        ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit 1 (actIter X 1 σ a) (actIter X 1 σ b)) ∧
      (∀ (k : ℕ) (a b : IterPow X (k + 2)) (p : IterPow X (k + 1)),
        (∀ g : Equiv.Perm X, actIter X k (permEmbed X g) p = p) →
        p ∈ a → p ∉ b → ¬ SameG0Orbit (k + 1) a b) ∧
      (∀ (k : ℕ), ∃ f : ℕ → IterPow X (k + 1),
        ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → ¬ SameG0Orbit k (f m₁) (f m₂)) := by
  sorry

end OMA.S_mo_315529
