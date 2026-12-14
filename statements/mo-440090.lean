import Mathlib

/-!
# Exact scalar descent of unitary involutions

Source: https://mathoverflow.net/questions/440090.

Write `F = K_v`. For a central simple algebra over a quadratic étale
extension of a field, a unitary involution is a linear anti-involution whose
fixed elements in the center are exactly the base field. This description
also covers the split étale center after scalar extension.

The descent criterion is that the matrix of the local involution in a
scalar-extended K-basis has entries in K. If the involution is expressed as
an inner twist of the scalar extension of a fixed global involution, use a
twisting unit symmetric for the reference involution, as in Proposition
(2.18) of Knus, Merkurjev, Rost and Tignol's *The Book of Involutions*. The equivalent criterion is that the projective
coordinates of that unit are K-rational. These tests also apply to the
indicated completion of a p-adic function field and do not require a bound
on the index. The split norm in the question ensures the availability of
the global reference involution used in the inner-twist criterion.
-/

namespace OMA.S_mo_440090

open scoped TensorProduct

variable {K F A : Type*} [Field K] [Field F] [Ring A]
  [Algebra K F] [Algebra K A]

abbrev ScalarExtension (K F A : Type*) [Field K] [Field F] [Ring A]
    [Algebra K F] [Algebra K A] := F ⊗[K] A

/-- The natural inclusion of the original algebra in its scalar extension. -/
def embed (K F A : Type*) [Field K] [Field F] [Ring A]
    [Algebra K F] [Algebra K A] : A →ₐ[K] ScalarExtension K F A := Algebra.TensorProduct.includeRight

/-- The fixed center of a unitary involution is precisely the base field. -/
def Unitary {k C : Type*} [Field k] [Ring C] [Algebra k C] (t : C →ₗ[k] C) : Prop :=
  t 1 = 1 ∧ (∀ x y, t (x * y) = t y * t x) ∧ Function.Involutive t ∧
    ∀ z, (∀ x, z * x = x * z) → t z = z → ∃ c : k, algebraMap k C c = z

/-- Exact equality with the scalar extension of a global unitary involution. -/
def Descends (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) : Prop :=
  ∃ t : A →ₗ[K] A, Unitary t ∧ t.baseChange F = s

/-- A coordinate in the scalar extension of a K-basis. -/
noncomputable def coord {ι : Type*} (b : Module.Basis ι K A)
    (z : ScalarExtension K F A) (i : ι) : F :=
  (b.baseChange F).repr z i

/-- Descent can be tested either on the involution matrix or, in the inner
twist description, on the homogeneous coordinates of the symmetric unit. -/
theorem main :
    ∀ {ι : Type*} [Fintype ι] [Nontrivial A] (b : Module.Basis ι K A)
      (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A), Unitary s →
    (Descends s ↔
      ∀ i j, ∃ c : K, algebraMap K F c = coord b (s (embed K F A (b j))) i) ∧
    (∀ (t : A →ₗ[K] A), Unitary t → ∀ u : (ScalarExtension K F A)ˣ,
      t.baseChange F (u : ScalarExtension K F A) = u →
      (∀ x, s x * (u : ScalarExtension K F A) = (u : ScalarExtension K F A) *
        t.baseChange F x) →
      (Descends s ↔ ∃ (v : Aˣ) (c : Fˣ),
        embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A)) ∧
      (Descends s ↔ ∃ p, coord b (u : ScalarExtension K F A) p ≠ 0 ∧
        ∀ i, ∃ c : K, algebraMap K F c =
          coord b (u : ScalarExtension K F A) i /
          coord b (u : ScalarExtension K F A) p)) := by
  sorry

end OMA.S_mo_440090
