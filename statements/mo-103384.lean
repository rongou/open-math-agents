import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs

/-!
# MathOverflow 103384: Mean number of n-simplices per (n-2)-simplex in a triangulated n-manifold

We formalize closed finite simplicial $n$-pseudomanifolds $F$ (finite nonempty
collections of $(n+1)$-element subsets of $\mathbb{N}$ such that every $n$-element
ridge lies in exactly $2$ facets), their $f$-vectors $f_k(F)$, bone degrees
$\deg(\tau^{n-2})$, and average bone-degree
$$\mu(F) = \frac{1}{f_{n-2}(F)} \sum_{\tau^{n-2} \in F} \deg(\tau^{n-2}) \in \mathbb{Q}.$$

The main theorem establishes for all dimensions $n \ge 2$:
1. **Double-counting identities**: For every closed $n$-pseudomanifold $F$,
   $2 f_{n-1}(F) = (n+1) f_n(F)$,
   $\sum_{\tau^{n-2}} \deg(\tau^{n-2}) = \binom{n+1}{2} f_n(F)$,
   $f_{n-2}(F) > 0$, and
   $$\mu(F) = \frac{n(n+1)}{2} \frac{f_n(F)}{f_{n-2}(F)} = n \frac{f_{n-1}(F)}{f_{n-2}(F)}.$$
2. **Universal lower bound**: Every bone $\tau^{n-2}$ satisfies $\deg(\tau^{n-2}) \ge 3$,
   and hence $\mu(F) \ge 3$.
3. **Sharpness via $\partial \Delta^{n+1}$**: The boundary of the $(n+1)$-simplex is a
   closed $n$-pseudomanifold with $f_n = n+2$, $f_{n-1} = \binom{n+2}{2}$,
   $f_{n-2} = \binom{n+2}{3}$, uniform bone degree $3$, and $\mu(\partial \Delta^{n+1}) = 3$.
4. **Bistellar $(1 \to n+1)$ stellar subdivision & critical threshold $\frac{3n}{n-1}$**:
   Subdividing any facet $\sigma \in F$ with a fresh vertex $v$ preserves the closed
   $n$-pseudomanifold property, changes the $f$-vector by
   $\Delta f_n = n$, $\Delta f_{n-1} = \binom{n+1}{2}$, $\Delta f_{n-2} = \binom{n+1}{3}$,
   and moves $\mu(F)$ strictly toward the $n$-dimensional critical value
   $\frac{3n}{n-1}$ (which equals $6$ for $n = 2$, $9/2 = 4.5$ for $n = 3$, and $4$ for $n = 4$).
-/

namespace OMA.S_mo_103384

/-- A finite collection `F` of finite vertex sets is a closed $n$-pseudomanifold
if it is nonempty, every facet has cardinality $n + 1$, and every ridge
(face of cardinality $n$) belongs to exactly $2$ facets. -/
def IsClosedPseudomanifold (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F.Nonempty ∧
  (∀ σ ∈ F, σ.card = n + 1) ∧
  (∀ ρ : Finset ℕ, ρ.card = n → (∃ σ ∈ F, ρ ⊆ σ) →
    (F.filter (fun σ => ρ ⊆ σ)).card = 2)

/-- All faces of `F` having cardinality `m` (i.e., `(m - 1)`-simplices). -/
def facesOfCard (F : Finset (Finset ℕ)) (m : ℕ) : Finset (Finset ℕ) :=
  F.biUnion (fun σ => σ.powersetCard m)

/-- The $k$-th entry $f_k(F)$ of the $f$-vector (number of $k$-simplices). -/
def fVec (F : Finset (Finset ℕ)) (k : ℕ) : ℕ :=
  (facesOfCard F (k + 1)).card

/-- The degree $\deg(\tau)$ of a face $\tau$: number of facets of `F` containing $\tau$. -/
def faceDeg (F : Finset (Finset ℕ)) (τ : Finset ℕ) : ℕ :=
  (F.filter (fun σ => τ ⊆ σ)).card

/-- The average bone-degree $\mu(F) = \frac{1}{f_{n-2}(F)} \sum_{\tau^{n-2} \in F} \deg(\tau^{n-2})$. -/
def avgBoneDeg (n : ℕ) (F : Finset (Finset ℕ)) : ℚ :=
  (∑ τ ∈ facesOfCard F (n - 1), (faceDeg F τ : ℚ)) / (fVec F (n - 2) : ℚ)

/-- Facets of the boundary $\partial \Delta^{n+1}$ of the $(n+1)$-simplex on `{0, ..., n+1}`. -/
def simplexBoundaryFacets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 2)).powersetCard (n + 1)

/-- Facets obtained by stellar subdivision (bistellar $1 \to n+1$ move) of facet `σ ∈ F`
with a new apex vertex `v`. -/
def stellarSubdivFacets (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ) : Finset (Finset ℕ) :=
  F.erase σ ∪ σ.image (fun w => insert v (σ.erase w))

/-- Exact double-counting laws, universal lower bound, sharpness at $\partial \Delta^{n+1}$,
and bistellar $(1 \to n+1)$ subdivision dynamics toward the critical threshold $\frac{3n}{n-1}$
for average bone-degree in closed $n$-pseudomanifolds ($n \ge 2$). -/
theorem main :
    (∀ (n : ℕ) (F : Finset (Finset ℕ)), 2 ≤ n → IsClosedPseudomanifold n F →
      2 * fVec F (n - 1) = (n + 1) * fVec F n ∧
      (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n ∧
      0 < fVec F (n - 2) ∧
      avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) ∧
      avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ))) ∧
    (∀ (n : ℕ) (F : Finset (Finset ℕ)), 2 ≤ n → IsClosedPseudomanifold n F →
      (∀ τ ∈ facesOfCard F (n - 1), 3 ≤ faceDeg F τ) ∧
      (3 : ℚ) ≤ avgBoneDeg n F) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsClosedPseudomanifold n (simplexBoundaryFacets n) ∧
      fVec (simplexBoundaryFacets n) n = n + 2 ∧
      fVec (simplexBoundaryFacets n) (n - 1) = (n + 2).choose 2 ∧
      fVec (simplexBoundaryFacets n) (n - 2) = (n + 2).choose 3 ∧
      (∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
        faceDeg (simplexBoundaryFacets n) τ = 3) ∧
      avgBoneDeg n (simplexBoundaryFacets n) = 3) ∧
    (∀ (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ),
      2 ≤ n → IsClosedPseudomanifold n F → σ ∈ F → (∀ τ ∈ F, v ∉ τ) →
      let F' := stellarSubdivFacets F σ v
      let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
      IsClosedPseudomanifold n F' ∧
      fVec F' n = fVec F n + n ∧
      fVec F' (n - 1) = fVec F (n - 1) + (n + 1).choose 2 ∧
      fVec F' (n - 2) = fVec F (n - 2) + (n + 1).choose 3 ∧
      (avgBoneDeg n F < c → avgBoneDeg n F < avgBoneDeg n F' ∧ avgBoneDeg n F' < c) ∧
      (c < avgBoneDeg n F → c < avgBoneDeg n F' ∧ avgBoneDeg n F' < avgBoneDeg n F) ∧
      (avgBoneDeg n F = c → avgBoneDeg n F' = c)) := by
  sorry

end OMA.S_mo_103384
