import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Order.Filter.Cofinite

/-!
Source: https://mathoverflow.net/questions/459660/orthogonal-representation-of-free-products-of-two-groups

Given two discrete amenable groups `A` and `B`, amenability provides sequences of finitely
supported positive definite functions converging pointwise to `1`, represented via orthogonal
representations `(H_A, π_A, ξ_A)` and `(H_B, π_B, ξ_B)` on real Hilbert spaces.

We show how to explicitly construct orthogonal representations of the free product
`Γ = Monoid.Coprod A B` directly from orthogonal representations of `A` and `B` (via an
infinite tensor product over the vertices of the Bass-Serre tree `(A ∗ B)/A ⊔ (A ∗ B)/B`):
1. For any orthogonal representations `(H_A, π_A, ξ_A)` of `A` and `(H_B, π_B, ξ_B)` of `B`
   with unit vectors `‖ξ_A‖ = 1` and `‖ξ_B‖ = 1`, there is an explicit orthogonal
   representation `(H, π, Ω)` of `Monoid.Coprod A B` with `‖Ω‖ = 1` whose matrix coefficient
   on any alternating reduced word `w = g_1 ⋯ g_k` equals the product of the corresponding
   matrix coefficients `∏_r φ(g_r)`.
2. Applying this construction to sequences of orthogonal representations of `A` and `B` whose
   matrix coefficients are finitely supported and converge pointwise to `1` yields a sequence
   of orthogonal representations `(H_n, π_n, Ω_n)` of `Monoid.Coprod A B` whose matrix
   coefficients vanish at infinity (`Filter.cofinite`) and converge pointwise to `1`, thereby
   explicitly witnessing the Haagerup property for `Monoid.Coprod A B`.
-/

namespace OMA.S_mo_459660

/-- A list of letters in `A ⊕ B` is a reduced alternating word if every letter is non-identity
and consecutive letters come from opposite factors. -/
def IsReducedWord {A B : Type} [Group A] [Group B] : List (A ⊕ B) → Prop
  | [] => True
  | [.inl a] => a ≠ 1
  | [.inr b] => b ≠ 1
  | .inl a :: .inr b :: rest => a ≠ 1 ∧ IsReducedWord (.inr b :: rest)
  | .inr b :: .inl a :: rest => b ≠ 1 ∧ IsReducedWord (.inl a :: rest)
  | .inl _ :: .inl _ :: _ => False
  | .inr _ :: .inr _ :: _ => False

/-- Evaluation of a word in `List (A ⊕ B)` inside the free product `Monoid.Coprod A B`. -/
def evalWord {A B : Type} [Group A] [Group B] : List (A ⊕ B) → Monoid.Coprod A B
  | [] => 1
  | .inl a :: rest => Monoid.Coprod.inl a * evalWord rest
  | .inr b :: rest => Monoid.Coprod.inr b * evalWord rest

/-- Product of the factor functions `φA` and `φB` along a word in `List (A ⊕ B)`. -/
def prodCoeff {A B : Type} (φA : A → ℝ) (φB : B → ℝ) : List (A ⊕ B) → ℝ
  | [] => 1
  | .inl a :: rest => φA a * prodCoeff φA φB rest
  | .inr b :: rest => φB b * prodCoeff φA φB rest

theorem main :
    (∀ (A B : Type) [Group A] [Group B]
      (HA : Type) [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
      (HB : Type) [NormedAddCommGroup HB] [InnerProductSpace ℝ HB] [CompleteSpace HB]
      (πA : A →* (HA ≃ₗᵢ[ℝ] HA)) (ξA : HA) (_ : ‖ξA‖ = 1)
      (πB : B →* (HB ≃ₗᵢ[ℝ] HB)) (ξB : HB) (_ : ‖ξB‖ = 1),
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (π : Monoid.Coprod A B →* (H ≃ₗᵢ[ℝ] H)) (Ω : H),
        ‖Ω‖ = 1 ∧
        ∀ w : List (A ⊕ B), IsReducedWord w →
          @inner ℝ H _ (π (evalWord w) Ω) Ω =
            prodCoeff (fun a => @inner ℝ HA _ (πA a ξA) ξA)
              (fun b => @inner ℝ HB _ (πB b ξB) ξB) w) ∧
    (∀ (A B : Type) [Group A] [Group B]
      (HA : ℕ → Type) [∀ n, NormedAddCommGroup (HA n)] [∀ n, InnerProductSpace ℝ (HA n)]
      [∀ n, CompleteSpace (HA n)]
      (HB : ℕ → Type) [∀ n, NormedAddCommGroup (HB n)] [∀ n, InnerProductSpace ℝ (HB n)]
      [∀ n, CompleteSpace (HB n)]
      (πA : ∀ n, A →* (HA n ≃ₗᵢ[ℝ] HA n)) (ξA : ∀ n, HA n) (_ : ∀ n, ‖ξA n‖ = 1)
      (πB : ∀ n, B →* (HB n ≃ₗᵢ[ℝ] HB n)) (ξB : ∀ n, HB n) (_ : ∀ n, ‖ξB n‖ = 1)
      (_ : ∀ n, (Function.support fun a : A => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n)).Finite)
      (_ : ∀ n, (Function.support fun b : B => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)).Finite)
      (_ : ∀ a : A, Filter.Tendsto (fun n => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n))
        Filter.atTop (nhds 1))
      (_ : ∀ b : B, Filter.Tendsto (fun n => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n))
        Filter.atTop (nhds 1)),
      ∃ (H : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (H n))
        (_ : ∀ n, InnerProductSpace ℝ (H n)) (_ : ∀ n, CompleteSpace (H n))
        (π : ∀ n, Monoid.Coprod A B →* (H n ≃ₗᵢ[ℝ] H n)) (Ω : ∀ n, H n),
        (∀ n, ‖Ω n‖ = 1) ∧
        (∀ n, Filter.Tendsto (fun g : Monoid.Coprod A B =>
          @inner ℝ (H n) _ (π n g (Ω n)) (Ω n)) Filter.cofinite (nhds 0)) ∧
        (∀ g : Monoid.Coprod A B, Filter.Tendsto (fun n =>
          @inner ℝ (H n) _ (π n g (Ω n)) (Ω n)) Filter.atTop (nhds 1))) := by
  sorry

end OMA.S_mo_459660
