import Mathlib

/-!
# Representations with small dual

Source: https://mathoverflow.net/questions/52628
Credit: @EHRobinson

The source asks for an irreducible representation `V` of a group `G` and an
element `∑_{i=1}^{100} a_i g_i` of the group algebra (`a_i ∈ ℂ`, `g_i ∈ G`)
whose action on `V` has kernel of dimension `dim V - 1`, and asks whether this
is possible with `G` small and `dim V` large: "does it possible that
`log |G| / log (dim V) < c` when `dim V → ∞`?"

Reading (standard): `G` is a finite group (the source uses `|G|` and
`log |G|`), `V` is a finite-dimensional complex representation (coefficients
lie in `ℂ`), irreducible means `V ≠ 0` with no `G`-stable subspace other than
`0` and `V`, and the hundred group elements need not be distinct. "When
`dim V → ∞`" is read as: there is one constant `c` that works for examples of
arbitrarily large dimension. `main` states the affirmative answer to the
question as asked.
-/

namespace OMA.S_mo_52628

open Module

/-- `ρ` is irreducible: `V` is nonzero and its only `G`-stable subspaces are
`⊥` and `⊤`. -/
def IsIrred {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `(G, ρ)` is an example of dimension `> N`: an irreducible representation
of a finite group with an operator `∑_{i<100} a_i ρ(g_i)` whose kernel has
dimension `dim V - 1`, and with `log |G| < c · log (dim V)`. -/
def GoodExample (c : ℝ) (N : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V),
    IsIrred ρ ∧ N < finrank ℂ V ∧
    (∃ (a : Fin 100 → ℂ) (g : Fin 100 → G),
      finrank ℂ (LinearMap.ker (∑ i, a i • ρ (g i))) = finrank ℂ V - 1) ∧
    Real.log (Fintype.card G) < c * Real.log (finrank ℂ V)

theorem main : ∃ c : ℝ, ∀ N : ℕ, GoodExample c N := by
  sorry

end OMA.S_mo_52628
