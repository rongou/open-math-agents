import Mathlib.Algebra.Group.Hom.Defs

/-! # Connectivity of an induced map between homotopy pullbacks (non-abelian Four/Five Lemma)
Source: https://mathoverflow.net/questions/473507
Credit: @yhay81

Given a homotopy-commutative map of cospans `(A → C ← B) → (A' → C' ← B')`
where `α : A → A'` and `β : B → B'` are `n`-equivalences and `γ : C → C'` is
an `(n + 1)`-equivalence, the induced map on homotopy pullbacks
`A ×^h_C B → A' ×^h_{C'} B'` is an `n`-equivalence.

As explained in the comments, comparing the long exact homotopy sequences of
the fibration sequences `ΩC → A ×^h_C B → A × B` yields a commutative ladder
of exact sequences of (possibly non-abelian) groups:
`... → M_{k+1} → C_{k+1} → P_k → M_k → C_k → ...`
where `M_k = π_k(A) × π_k(B)`, `C_k = π_k(C)`, and `P_k = π_k(A ×^h_C B)`.

We formalize this exact diagram chase for arbitrary (possibly non-abelian)
groups:
1. The non-abelian injective Four Lemma and surjective Four Lemma on a
   4-term commutative ladder of exact sequences of groups.
2. Application to the homotopy-pullback long exact sequence ladder indexed by
   `k : ℕ`: if `m_k : M_k →* M'_k` is bijective for `k < n` and surjective
   for `k = n`, and `c_k : C_k →* C'_k` is bijective for `k ≤ n` and
   surjective for `k = n + 1`, then `p_k : P_k →* P'_k` is bijective for
   `k < n` and surjective for `k = n`.
-/

namespace OMA.S_mo_473507

/-- Exactness of a pair of group homomorphisms `f : G₁ →* G₂`, `g : G₂ →* G₃`:
`im f = ker g`. -/
def Exact {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (f : G₁ →* G₂) (g : G₂ →* G₃) : Prop :=
  ∀ y : G₂, g y = 1 ↔ ∃ x : G₁, f x = y

theorem main :
    ∀ {M M' C C' P P' : ℕ → Type*}
      [∀ k, Group (M k)] [∀ k, Group (M' k)]
      [∀ k, Group (C k)] [∀ k, Group (C' k)]
      [∀ k, Group (P k)] [∀ k, Group (P' k)]
      -- Top exact sequence: M_{k+1} --u--> C_{k+1} --v--> P_k --w--> M_k --u--> C_k
      (u : ∀ k : ℕ, M k →* C k)
      (v : ∀ k : ℕ, C (k + 1) →* P k)
      (w : ∀ k : ℕ, P k →* M k)
      -- Bottom exact sequence
      (u' : ∀ k : ℕ, M' k →* C' k)
      (v' : ∀ k : ℕ, C' (k + 1) →* P' k)
      (w' : ∀ k : ℕ, P' k →* M' k)
      -- Vertical morphisms
      (m : ∀ k : ℕ, M k →* M' k)
      (c : ∀ k : ℕ, C k →* C' k)
      (p : ∀ k : ℕ, P k →* P' k),
      -- Exactness of both rows
      (∀ k : ℕ, Exact (u (k + 1)) (v k)) →
      (∀ k : ℕ, Exact (v k) (w k)) →
      (∀ k : ℕ, Exact (w k) (u k)) →
      (∀ k : ℕ, Exact (u' (k + 1)) (v' k)) →
      (∀ k : ℕ, Exact (v' k) (w' k)) →
      (∀ k : ℕ, Exact (w' k) (u' k)) →
      -- Commutativity of all squares
      (∀ (k : ℕ) (x : M k), c k (u k x) = u' k (m k x)) →
      (∀ (k : ℕ) (x : C (k + 1)), p k (v k x) = v' k (c (k + 1) x)) →
      (∀ (k : ℕ) (x : P k), m k (w k x) = w' k (p k x)) →
      -- Connectivity hypotheses: m is an n-equivalence, c is an (n+1)-equivalence
      ∀ n : ℕ,
        (∀ k : ℕ, k < n → Function.Bijective (m k)) →
        Function.Surjective (m n) →
        (∀ k : ℕ, k ≤ n → Function.Bijective (c k)) →
        Function.Surjective (c (n + 1)) →
        -- Conclusion: p is an n-equivalence
        (∀ k : ℕ, k < n → Function.Bijective (p k)) ∧
        Function.Surjective (p n) := by
  sorry

end OMA.S_mo_473507
