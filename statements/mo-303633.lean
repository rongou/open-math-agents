import Mathlib

/-!
# An explicit contracting homotopy for the rational bar cocomplex of a finite group
Source: https://mathoverflow.net/questions/303633

The asker has the cochain complex `B^p = Functions(G^p, Q)` of a finite group `G` with the standard
(inhomogeneous bar) differential
`dσ(g_0,...,g_p) = σ(g_1,...,g_p) + Σ_{i=1}^{p} (-1)^i σ(g_0,...,g_{i-1} g_i,...,g_p) + (-1)^{p+1} σ(g_0,...,g_{p-1})`
and asks for a closed formula for a chain homotopy between the identity and zero.

Claim: for every `p ≥ 1` the averaging operator
`(ψσ)(x_1,...,x_{p-1}) = (-1)^p (1/|G|) Σ_{h ∈ G} σ(x_1,...,x_{p-1},h)`
satisfies `d ψ + ψ d = id` on `B^p`. In the code, `cobar p` is `d : B^p → B^{p+1}` and
`hom p : B^{p+1} → B^p` is `ψ`; the identity is stated on `B^{p+1}` for all `p ≥ 0`, i.e. in all degrees `≥ 1`.
Degree 0 is excluded: there `d = 0` and `H^0 = Q` (trivial coefficients), so identity is not null-homotopic there.
-/

namespace OMA.S_mo_303633

/-- The bar differential `d : B^p → B^{p+1}`, `B^p = Functions(G^p, ℚ)`. -/
def cobar (G : Type) [Group G] (p : ℕ) (σ : (Fin p → G) → ℚ) : (Fin (p + 1) → G) → ℚ :=
  fun g => σ (fun i => g i.succ)
    + ∑ i : Fin p, (-1 : ℚ) ^ (i.val + 1) * σ (Fin.contractNth i.castSucc (· * ·) g)
    + (-1 : ℚ) ^ (p + 1) * σ (fun i => g i.castSucc)

/-- The averaging homotopy `ψ : B^{p+1} → B^p`. -/
def hom (G : Type) [Group G] [Fintype G] (p : ℕ) (σ : (Fin (p + 1) → G) → ℚ) :
    (Fin p → G) → ℚ :=
  fun x => (-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
    ∑ h : G, σ (Fin.snoc (α := fun _ => G) x h)

theorem main : ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) (σ : (Fin (p + 1) → G) → ℚ),
    cobar G p (hom G p σ) + hom G (p + 1) (cobar G (p + 1) σ) = σ := by
  sorry

end OMA.S_mo_303633
