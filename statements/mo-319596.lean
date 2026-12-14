import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Rat.Cast.Defs

namespace OMA.S_mo_319596

/-- The divisible torsion abelian group `ℚ / ℤ`, realized as the quotient of `ℚ`
by the range of `ℤ →+ ℚ`. -/
abbrev QModZ : Type :=
  ℚ ⧸ (Int.castAddHom ℚ).range

/-- The canonical quotient homomorphism `ℚ →+ ℚ / ℤ`. -/
def qToQModZ : ℚ →+ QModZ :=
  QuotientAddGroup.mk' (Int.castAddHom ℚ).range

/-- Pushforward of homomorphisms along `ℚ →+ ℚ / ℤ`. -/
def pushQModZ (A : Type) [AddCommGroup A] : (A →+ ℚ) →+ (A →+ QModZ) where
  toFun f := qToQModZ.comp f
  map_zero' := by ext a; simp
  map_add' f g := by ext a; simp

/-- The first Ext group `Ext¹_ℤ(A, ℤ)` computed from the injective resolution
`0 → ℤ → ℚ → ℚ / ℤ → 0` as `coker(Hom(A, ℚ) → Hom(A, ℚ / ℤ))`. -/
abbrev Ext1Z (A : Type) [AddCommGroup A] : Type :=
  (A →+ QModZ) ⧸ (pushQModZ A).range

/-- A short exact sequence `0 → E → M → F → 0` of abelian groups. -/
def IsShortExact {E M F : Type} [AddCommGroup E] [AddCommGroup M] [AddCommGroup F]
    (ι : E →+ M) (π : M →+ F) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ ι.range

/-- Exact 4-term segment of the long exact sequence obtained by applying
`[X, -]_{-n}` to the defining fiber sequence `I_ℤ → I_ℚ → I_{ℚ/ℤ}` of the
Anderson dual of the sphere spectrum, with `A = π_n X`, `B = π_{n-1} X`, and
`I = I^n_ℤ(X) = π_{-n} F(X, I_ℤ)`. -/
structure AndersonDualLES (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I] where
  delta : (B →+ QModZ) →+ I
  alpha : I →+ (A →+ ℚ)
  exact_delta : ∀ f, delta f = 0 ↔ f ∈ (pushQModZ B).range
  exact_alpha : ∀ x, alpha x = 0 ↔ x ∈ delta.range
  exact_push : ∀ g, pushQModZ A g = 0 ↔ g ∈ alpha.range

/-- Main theorem for `mo-319596` (*A property of the Anderson dual of the sphere spectrum*):
1. For any spectrum data `(A = π_n X, B = π_{n-1} X, I = I^n_ℤ(X))` fitting into the
   Anderson dual long exact sequence, the canonical universal coefficient short exact
   sequence `0 → Ext¹_ℤ(B, ℤ) → I → Hom(A, ℤ) → 0` exists and splits.
2. More generally, without any finiteness hypotheses on `A` or `B`, every short exact
   sequence `0 → Ext¹_ℤ(B, ℤ) → M → Hom(A, ℤ) → 0` of abelian groups splits.
3. The splitting is not natural: there exists a morphism between two such short exact
   sequences for which no pair of splittings makes the right square commute. -/
theorem main :
    (∀ (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
      (h : AndersonDualLES A B I),
      ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
        (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
        (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧
        IsShortExact ι π ∧
        ∃ s : (A →+ ℤ) →+ I, ∀ φ, π (s φ) = φ) ∧
    (∀ (A B M : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
      (ι : Ext1Z B →+ M) (π : M →+ (A →+ ℤ)),
      IsShortExact ι π →
      ∃ s : (A →+ ℤ) →+ M, ∀ φ, π (s φ) = φ) ∧
    (∃ (A₁ B₁ M₁ A₂ B₂ M₂ : Type)
      (_ : AddCommGroup A₁) (_ : AddCommGroup B₁) (_ : AddCommGroup M₁)
      (_ : AddCommGroup A₂) (_ : AddCommGroup B₂) (_ : AddCommGroup M₂)
      (ι₁ : Ext1Z B₁ →+ M₁) (π₁ : M₁ →+ (A₁ →+ ℤ))
      (ι₂ : Ext1Z B₂ →+ M₂) (π₂ : M₂ →+ (A₂ →+ ℤ))
      (fA : A₂ →+ A₁) (fB : B₂ →+ B₁) (fM : M₁ →+ M₂),
      IsShortExact ι₁ π₁ ∧
      IsShortExact ι₂ π₂ ∧
      (∀ f, fM (ι₁ (QuotientAddGroup.mk f)) = ι₂ (QuotientAddGroup.mk (f.comp fB))) ∧
      (∀ x, π₂ (fM x) = (π₁ x).comp fA) ∧
      ∀ (s₁ : (A₁ →+ ℤ) →+ M₁) (s₂ : (A₂ →+ ℤ) →+ M₂),
        (∀ φ, π₁ (s₁ φ) = φ) → (∀ ψ, π₂ (s₂ ψ) = ψ) →
        ∃ φ, fM (s₁ φ) ≠ s₂ (φ.comp fA)) := by
  sorry

end OMA.S_mo_319596
