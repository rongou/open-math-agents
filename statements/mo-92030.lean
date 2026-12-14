import Mathlib

/-!
# Generators and relations for the enveloping algebra of a parabolic nilradical

Source: https://mathoverflow.net/questions/92030

Fix a positive system and the subset of simple roots of the Levi.
The parabolic nilradical has a root-vector basis indexed by the positive
roots outside the Levi root subsystem. Its Cartan action supplies a family
of derivations and the distinct weights of the root vectors.

Use one degree-one generator per root vector. The commutator for roots α
and β is zero if α + β is absent, and otherwise is the generator for α + β
times the corresponding Lie bracket coefficient. If divided powers are
included as generators, each is identified with its factorial-normalized
power. The universal property proves that these relations suffice.
-/

namespace OMA.S_mo_92030

open scoped BigOperators

/-- Factorial-normalized powers in a characteristic-zero algebra. -/
noncomputable def dividedPower {K : Type*} {A : Type*} [Field K] [Ring A]
    [Algebra K A] (x : A) (n : ℕ) : A :=
  ((n.factorial : K)⁻¹) • x ^ n

/-- The normalization and commutator relations on the generators indexed by a Lie basis. -/
def Relations {K L I A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
    [Ring A] [Algebra K A] (b : Module.Basis I K L) (x : I → ℕ → A) : Prop :=
  (∀ i n, x i n = dividedPower (K := K) (x i 1) n) ∧
  (∀ i j, x i 1 * x j 1 - x j 1 * x i 1 = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1)

/-- The bracket term has a single root generator if the sum of the roots occurs. -/
noncomputable def rootBracket {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Ring A] [Algebra K A] (b : Module.Basis I K L) (weight : I ↪ (H → K))
    (x : I → ℕ → A) (i j : I) : A := by
  classical
  exact if h : ∃ k, weight k = weight i + weight j then
    b.repr ⁅b i, b j⁆ h.choose • x h.choose 1 else 0

/-- The normalization and pairwise commutator relations for the root generators. -/
def RootRelations {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Ring A] [Algebra K A] (b : Module.Basis I K L) (weight : I ↪ (H → K))
    (x : I → ℕ → A) : Prop :=
  (∀ i n, x i n = dividedPower (K := K) (x i 1) n) ∧
  (∀ i j, x i 1 * x j 1 - x j 1 * x i 1 = rootBracket b weight x i j)

theorem main :
    ∀ (K L I H : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype I]
      (b : Module.Basis I K L) (d : H → LieDerivation K L L) (weight : I ↪ (H → K)),
      (∀ h i, d h (b i) = weight i h • b i) →
      RootRelations b weight
        (fun i => dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i))) ∧
      ∀ (A : Type*) [Ring A] [Algebra K A] (x : I → ℕ → A),
        RootRelations b weight x ↔
          ∃! f : UniversalEnvelopingAlgebra K L →ₐ[K] A,
            ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n := by
  sorry

end OMA.S_mo_92030
