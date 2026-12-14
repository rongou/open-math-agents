import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Commutator.Basic

/-!
# MathOverflow 427557: Maximal dimension of representations needed to determine a group

For a finite group $G$, let $d_\rho(G)$ be the least natural number $n$ such that complex
representations of $G$ of dimension at most $n$ separate all non-identity elements of $G$
(equivalently, their intersection of kernels is trivial, so they determine $G$ via Tannaka
reconstruction).

We formalize the fundamental properties of $d_\rho(G)$ and refute any bound in terms of derived
length or nilpotency class:
1. Every finite group $G$ admits a well-defined minimal separation dimension $d_\rho(G) \le |G|$.
2. $d_\rho(G) \le 1$ if and only if $G$ is abelian (Pontryagin duality for finite abelian groups).
3. Direct products satisfy $\mathrm{SeparatesUpTo}(G \times H, n) \iff \mathrm{SeparatesUpTo}(G, n) \wedge \mathrm{SeparatesUpTo}(H, n)$.
4. For every prime $p$, there exists a finite group $G$ of order $p^3$ which is nilpotent of class
   $2$ (its commutator subgroup lies in its center, hence derived length $2$ and central series
   length $2$), yet has exact representation dimension $d_\rho(G) = p$.
-/

namespace OMA.S_mo_427557

/-- Complex representations of `G` of dimension at most `n` separate elements of `G` if every
non-identity element lies outside the kernel of some homomorphism `G →* GL (Fin d) ℂ` with
`d ≤ n`. -/
def SeparatesUpTo (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (d : ℕ) (_ : d ≤ n) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), ρ g ≠ 1

theorem main :
    (∀ (G : Type) [Group G] [Fintype G],
      ∃ d : ℕ, d ≤ Fintype.card G ∧ IsLeast {n : ℕ | SeparatesUpTo G n} d) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      SeparatesUpTo G 1 ↔ ∀ g h : G, g * h = h * g) ∧
    (∀ (G H : Type) [Group G] [Group H] (n : ℕ),
      SeparatesUpTo (G × H) n ↔ SeparatesUpTo G n ∧ SeparatesUpTo H n) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = p ^ 3 ∧
        commutator G ≤ Subgroup.center G ∧
        commutator G ≠ ⊥ ∧
        IsLeast {n : ℕ | SeparatesUpTo G n} p) := by
  sorry

end OMA.S_mo_427557
