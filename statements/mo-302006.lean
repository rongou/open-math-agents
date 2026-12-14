import Mathlib

namespace OMA.S_mo_302006

/-!
MathOverflow 302006, https://mathoverflow.net/questions/302006

At a fixed argument the displayed gauge contraction uses an endomorphism
matrix. Only the gauge indices are traced. The algebraic assertions apply
also on a common invariant domain with its induced inner product. No
continuity is needed for them. We give both a test for one field and a
necessary and sufficient condition on a space of allowed entries.

Oscillator sums are interpreted on each vector. For infinite expansions
we use uniqueness of the image limit when both sums converge. This holds
for closable operators on a common invariant domain, even when unbounded.
We also prove it for continuous operators and for arbitrary finite sums.
The last construction illustrates why annihilators and their complementary
creation modes should not all be put into the same anticommuting space.
Ordinary operators on the two copies can act diagonally.
-/

/-- The graph determines the image when both vector sums exist. -/
def Compatible (P : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.End ℂ H) : Prop :=
  ∀ (f : P → H) (x y : H), HasSum f x → HasSum (fun p => B (f p)) y → B x = y

theorem main :
    ∀ (H I P : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [Fintype I] [Nonempty I],
    (∀ B : Module.End ℂ H, (Continuous B ∨ Finite P) → Compatible P B) ∧
    (∀ X : Matrix I I (Module.End ℂ H),
      Matrix.trace (X * X) = 0 ↔
        ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0) ∧
    (∀ S : Submodule ℂ (Module.End ℂ H),
      ((∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔
        ∀ A ∈ S, A * A = 0) ∧
      ((∀ A ∈ S, A * A = 0) ↔
        ∀ X : Matrix I I (Module.End ℂ H), (∀ i j, X i j ∈ S) →
          Matrix.trace (X * X) = 0)) ∧
    (∀ a : P → I → I → Module.End ℂ H,
      (∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0) →
      (∀ A ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
        ∀ B ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
          A * B + B * A = 0) ∧
      ∀ X : Matrix I I (Module.End ℂ H),
        (∀ p i j, Compatible P (a p i j)) → (∀ i j, Compatible P (X i j)) →
        (∀ i j v, HasSum (fun p => a p i j v) (X i j v)) →
        (∀ i j k l, X i j * X k l + X k l * X i j = 0) ∧
          Matrix.trace (X * X) = 0) ∧
    (∃ c d : Module.End ℂ (H × H), c * c = 0 ∧ d * d = 0 ∧
      c * d + d * c = 1 ∧
      ∀ T : Module.End ℂ H, ∃ U : Module.End ℂ (H × H),
        (∀ x y, U (x,y) = (T x,T y)) ∧ U * c = c * U ∧ U * d = d * U) := by
  sorry

end OMA.S_mo_302006
