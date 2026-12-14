import Mathlib.RingTheory.Length

/-!
# Proposition 6.2.3 from Goss, Basic Structures of Function Field Arithmetic (MO-476068)

Formalization of the algebraic-geometric step in the proof of Proposition 6.2.3
from David Goss, Basic Structures of Function Field Arithmetic (p. 184).

Given a torsion-free coherent sheaf with a maximal flag step `F_n ⊂ F_{n+1}` of
total length 1 modified at a closed point `P` of a curve `X` over a field `k`,
and a sheaf homomorphism `α : σ̃* F_n → F_{n+1}` whose induced 5-term cohomology
exact sequence satisfies `χ(F_{n+1}) = χ(σ̃* F_n) + 1` and which is not surjective
away from `P`, we prove:

1. `length(coker α) = 1` (both as the sum of local stalk lengths over the support
   and as `dim_k H^0(X, coker α) = 1`).
2. `α` must be surjective at `P`, and in fact fails to be surjective at a unique
   closed point `Q ≠ P` where the cokernel stalk has length 1.
3. Any intermediate subsheaf `F_n ⊆ G ⊆ F_{n+1}` equals either `F_n` or `F_{n+1}`,
   and consequently `F_{n+1} = F_n + α(σ̃* F_n)` at every stalk.
4. `α` cannot be the zero homomorphism (neither at `P` nor globally), and `H^0(α)`
   sends every nonzero global section to a nonzero global section.
5. Goss's inductively defined global sections `s_m := α(σ̃* s_{m-1})` remain
   nonzero for all `m : ℕ` whenever `s_0 ≠ 0` and Frobenius pullback is injective.
-/

namespace OMA.S_mo_476068

/-- Euler characteristic `χ(F) = h⁰(F) - h¹(F)` of a coherent sheaf on a curve over
a field `k`, expressed via the `k`-vector space dimensions of its cohomology groups. -/
noncomputable def eulerChar (k H0 H1 : Type*) [Field k]
    [AddCommGroup H0] [Module k H0] [AddCommGroup H1] [Module k H1] : ℤ :=
  (Module.finrank k H0 : ℤ) - (Module.finrank k H1 : ℤ)

/-- Total length of a torsion coherent sheaf supported on a finite set `S` of closed
points, defined as the sum of the Mathlib `Module.length` of its stalks over `x ∈ S`. -/
noncomputable def totalStalkLength {X : Type*} (O : X → Type*) [∀ x, CommRing (O x)]
    (T : X → Type*) [∀ x, AddCommGroup (T x)] [∀ x, Module (O x) (T x)]
    (S : Finset X) : ℕ∞ :=
  ∑ x ∈ S, Module.length (O x) (T x)

/-- Inductive sequence of global sections `s_m := α(σ̃* s_{m-1})` constructed in the
proof of Goss Proposition 6.2.3 starting from an initial section `s0`. -/
def gossSection {k H0Pull H0Next : Type*} [Field k]
    [AddCommGroup H0Pull] [Module k H0Pull]
    [AddCommGroup H0Next] [Module k H0Next]
    (H0α : H0Pull →ₗ[k] H0Next) (σPull : H0Next → H0Pull) (s0 : H0Next) : ℕ → H0Next
  | 0 => s0
  | m + 1 => H0α (σPull (gossSection H0α σPull s0 m))

theorem main :
    ∀ {k : Type*} [Field k]
      {X : Type*} [DecidableEq X] (P : X)
      (O : X → Type*) [∀ x, CommRing (O x)] [∀ x, Algebra k (O x)]
      (FNext : X → Type*) [∀ x, AddCommGroup (FNext x)] [∀ x, Module (O x) (FNext x)]
      [∀ x, Module k (FNext x)] [∀ x, IsScalarTower k (O x) (FNext x)]
      (Fn : ∀ x : X, Submodule (O x) (FNext x))
      (PullFn : X → Type*) [∀ x, AddCommGroup (PullFn x)] [∀ x, Module (O x) (PullFn x)]
      (α : ∀ x : X, PullFn x →ₗ[O x] FNext x)
      (S : Finset X)
      (_hflag_supp : ∀ x : X, x ∉ S → Fn x = ⊤)
      (_hflag_len : totalStalkLength O (fun x => FNext x ⧸ Fn x) S = 1)
      (_hflag_P : Fn P ≠ ⊤)
      (_hcoker_supp : ∀ x : X, x ∉ S → Function.Surjective (α x))
      (_hnot_surj : ∃ Q : X, Q ≠ P ∧ ¬ Function.Surjective (α Q))
      {H0Pull H1Pull H0Next H1Next H0Coker : Type*}
      [AddCommGroup H0Pull] [Module k H0Pull] [Module.Finite k H0Pull]
      [AddCommGroup H1Pull] [Module k H1Pull] [Module.Finite k H1Pull]
      [AddCommGroup H0Next] [Module k H0Next] [Module.Finite k H0Next]
      [AddCommGroup H1Next] [Module k H1Next] [Module.Finite k H1Next]
      [AddCommGroup H0Coker] [Module k H0Coker] [Module.Finite k H0Coker]
      (H0α : H0Pull →ₗ[k] H0Next)
      (H0q : H0Next →ₗ[k] H0Coker)
      (δ : H0Coker →ₗ[k] H1Pull)
      (H1α : H1Pull →ₗ[k] H1Next)
      (_hH0α_inj : Function.Injective H0α)
      (_hex1 : Function.Exact H0α H0q)
      (_hex2 : Function.Exact H0q δ)
      (_hex3 : Function.Exact δ H1α)
      (_hH1α_surj : Function.Surjective H1α)
      (_ecoker : H0Coker ≃ₗ[k] (∀ x : S, FNext x.1 ⧸ LinearMap.range (α x.1)))
      (_hχ : eulerChar k H0Next H1Next = eulerChar k H0Pull H1Pull + 1),
      (totalStalkLength O (fun x => FNext x ⧸ LinearMap.range (α x)) S = 1 ∧
        Module.finrank k H0Coker = 1) ∧
      (Function.Surjective (α P) ∧
        ∀ Q : X, Q ≠ P → ¬ Function.Surjective (α Q) →
          Module.length (O Q) (FNext Q ⧸ LinearMap.range (α Q)) = 1 ∧
          ∀ x : X, x ≠ Q → Function.Surjective (α x)) ∧
      ((∀ G : ∀ x : X, Submodule (O x) (FNext x),
          (∀ x : X, Fn x ≤ G x) → (∀ x : X, G x = Fn x) ∨ (∀ x : X, G x = ⊤)) ∧
        (∀ x : X, Fn x ⊔ LinearMap.range (α x) = ⊤)) ∧
      (α P ≠ 0 ∧ ¬ (∀ x : X, α x = 0) ∧ (∀ s : H0Pull, s ≠ 0 → H0α s ≠ 0)) ∧
      (∀ (σPull : H0Next → H0Pull) (s0 : H0Next),
        Function.Injective σPull → σPull 0 = 0 → s0 ≠ 0 →
        ∀ m : ℕ, gossSection H0α σPull s0 m ≠ 0) := by
  sorry

end OMA.S_mo_476068
