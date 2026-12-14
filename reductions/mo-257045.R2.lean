import OMAStatements.S_mo_257045

/-!
# Reduction R2 of mo-257045: small girth versus girth at least 5

Credit: @bigdegenenergy (reduction). Problem source: MathOverflow 257045 (statement credit @jarrettbranch).

* H1 (provable now, classical): if `g ∈ {3, 4}` then every `(ν, g)`-cage with `ν ≥ 3` is Hamiltonian.
  For `g = 3` the cage is `K_{ν+1}`: it is `ν`-regular with girth 3, and any `ν`-regular graph has at
  least `ν + 1` vertices, so a cage has exactly `ν + 1` vertices and is complete.
  For `g = 4` the cage is `K_{ν,ν}`: a triangle-free `ν`-regular graph has at least `2ν` vertices
  (the neighbourhoods of two adjacent vertices are disjoint), `K_{ν,ν}` attains this, and equality
  forces the graph to be `K_{ν,ν}`. Both `K_{ν+1}` and `K_{ν,ν}` are Hamiltonian for `ν ≥ 3`.
* H2 (open remainder): girth `g ≥ 5`, where the Petersen exception `(3, 5)` lives.

Combination: split on `g ≤ 4` or `g ≥ 5`; in the first case H1 gives Hamiltonicity (left disjunct),
in the second case H2 gives the conclusion directly.
-/

namespace OMA.R_mo_257045_R2

/-- Small girth case (g = 3 or g = 4): every such cage is Hamiltonian. -/
def H1 : Prop :=
  ∀ ν g n : ℕ, 3 ≤ ν → 3 ≤ g → g ≤ 4 → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian

/-- Open remainder: girth at least 5. -/
def H2 : Prop :=
  ∀ ν g n : ℕ, 3 ≤ ν → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian ∨ Nonempty (G ≃g OMA.S_mo_257045.petersen)

theorem main : H1 → H2 → type_of% @OMA.S_mo_257045.main := by
  intro h1 h2 ν g n hν hg G hG
  by_cases h : g ≤ 4
  · exact Or.inl (h1 ν g n hν hg h G hG)
  · exact h2 ν g n hν (by omega) G hG

end OMA.R_mo_257045_R2
