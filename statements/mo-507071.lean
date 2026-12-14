import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

/-! # Unique p-part and p'-part decomposition in a finite group
Source: https://mathoverflow.net/questions/507071 (question body)

Let `G` be a finite group and `p` a prime. Every element `x : G` admits a unique
decomposition `x = x_p * x_{p'}` into commuting elements such that `orderOf x_p` is
a power of `p` and `orderOf x_{p'}` is coprime to `p`. Moreover, this decomposition
is equivariant under conjugation (`g * x * g⁻¹` has parts `g * x_p * g⁻¹` and
`g * x_{p'} * g⁻¹`), so any function constant on conjugacy classes of `p'`-elements
induces a class function `x ↦ φ(x_{p'})` on `G`.

Credit: @yhay81

This formalizes the existence, uniqueness, and conjugation-equivariance of the
`p`-part / `p'`-part decomposition used in the question body to define the class
function `φ̂(x) = φ(x_{p'})`; it does not formalize Brauer's induction theorem or
Lusztig's construction of the Brauer lift.
-/

namespace OMA.S_mo_507071

def IsPPartDecomp {G : Type} [Group G] (p : ℕ) (x xp xpp : G) : Prop :=
  x = xp * xpp ∧ xp * xpp = xpp * xp ∧
    (∃ k : ℕ, orderOf xp = p ^ k) ∧ Nat.Coprime (orderOf xpp) p

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime →
      (∀ x : G, ∃! pair : G × G, IsPPartDecomp p x pair.1 pair.2) ∧
      (∀ (g x xp xpp : G),
        IsPPartDecomp p x xp xpp →
        IsPPartDecomp p (g * x * g⁻¹) (g * xp * g⁻¹) (g * xpp * g⁻¹)) := by
  sorry

end OMA.S_mo_507071
