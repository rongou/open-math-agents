import Mathlib

namespace OMA.S_mo_194051

/-!
# Toric Part of the Jacobian of a Semistable Curve via Dual Graph Cohomology (MO 194051)

In MathOverflow 194051 (about Bosch-Lütkebohmert-Raynaud, *Néron Models*, Section 9.2,
Example 8), for a semistable curve `X` over an algebraically closed field `K` with
normalization `π : X̃ → X`, the kernel `T = ker(π* : Pic⁰(X) → Pic⁰(X̃))` fits into
the exact sequence
  `1 → Kˣ → ∏_{v ∈ V} Kˣ → ∏_{e ∈ E} Kˣ → T → 1`
governed by the incidence (coboundary) map `δ` of the dual graph `G = (V, E)` of `X`
(vertices = irreducible components of `X̃`, edges = nodes of `X`).

The question asks why this exact sequence implies that `T` is a torus (as a `K`-group
scheme, not merely an abstract abelian group). The reason is that choosing a spanning
tree `S ⊆ E` of the connected dual graph `G` yields, for *every* commutative group `A`
(in particular `A = Rˣ` for every `K`-algebra `R`, functorially in `R`), an exact
sequence `1 → A → (V → A) → (E → A) → (E \ S → A) → 1`, so `coker(δ_A) ≃* (E \ S → A)`.
In particular, `coker(𝔾_m^V → 𝔾_m^E) ≅ 𝔾_m^{E \ S}` as group functors.
-/

/-- A directed multigraph `(V, E, src, tgt)` equipped with a rooted spanning tree:
a root vertex, a depth function decreasing along parent links, and for each non-root
vertex `v` a tree edge `treeEdge v` connecting `v` and `parent v`. -/
structure RootedSpanningTree (V E : Type) where
  src : E → V
  tgt : E → V
  root : V
  parent : V → V
  depth : V → ℕ
  depth_parent_lt : ∀ v : V, v ≠ root → depth (parent v) < depth v
  treeEdge : {v : V // v ≠ root} → E
  treeEdge_endpoints : ∀ v : {v : V // v ≠ root},
    (src (treeEdge v) = v.1 ∧ tgt (treeEdge v) = parent v.1) ∨
    (tgt (treeEdge v) = v.1 ∧ src (treeEdge v) = parent v.1)

/-- The dual-graph coboundary (incidence) homomorphism `δ : (V → A) →* (E → A)`,
sending `f` to `e ↦ f(tgt e) * f(src e)⁻¹`. -/
def coboundary {V E A : Type} [CommGroup A]
    (G : RootedSpanningTree V E) : (V → A) →* (E → A) where
  toFun f e := f (G.tgt e) * (f (G.src e))⁻¹
  map_one' := by
    ext e
    simp
  map_mul' f g := by
    ext e
    simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

theorem main :
    ∀ (V E A : Type) [CommGroup A] (G : RootedSpanningTree V E),
      (∀ f : V → A, coboundary G f = 1 ↔ ∀ v : V, f v = f G.root) ∧
      Nonempty (((E → A) ⧸ (coboundary (A := A) G).range) ≃*
        ({e : E // e ∉ Set.range G.treeEdge} → A)) := by
  sorry

end OMA.S_mo_194051
