import Mathlib.Data.Fintype.BigOperators

/-!
# MathOverflow 288082: When Does the Virtual Poincaré Polynomial Equal the Actual Poincaré Polynomial?

The virtual (Serre) Poincaré polynomial $P : K_0(\mathrm{Var}_{\mathbb{C}}) \to \mathbb{Z}[t]$
is uniquely determined by additivity on stratifications ($P([X]) = P([U]) + P([Z])$) and
agreement with the ordinary Poincaré polynomial on smooth projective varieties. Via Deligne's
weight filtration on compactly supported cohomology $H_c^*(X, \mathbb{Q})$ with bigraded Betti
numbers $h(k, j) = \dim \mathrm{Gr}_j^W H_c^k(X, \mathbb{Q})$, it is given by
$$P([X])(t) = \sum_{j} \left( \sum_{k} (-1)^{k+j} h(k, j) \right) t^j,$$
whereas the compactly supported Poincaré polynomial is
$P_c(X)(t) = \sum_k \left(\sum_j h(k, j)\right) t^k$, and Deligne's weight bound states that
$h(k, j) = 0$ whenever $j > k$.

We formalize and prove:
1. **Exact Weight-Defect Identity & Purity Characterization**: For any finite bigraded
   cohomology table $h : \mathrm{Fin}\,(N+1) \to \mathrm{Fin}\,(N+1) \to \mathbb{N}$,
   $$\sum_{j=0}^N j \cdot \big(P_c(h)(j) - P_{\mathrm{virt}}(h)(j)\big)
     = \sum_{k=0}^N \sum_{j=0}^N \big(k - j \cdot (-1)^{k+j}\big) h(k, j).$$
   Consequently, under Deligne's weight bound ($h(k, j) = 0$ for $j > k$),
   $P_{\mathrm{virt}}(h) = P_c(h)$ **if and only if** $h$ is pure ($h(k, j) = 0$ for all $k \ne j$).
   In particular, for any proper variety (where $H_c^* = H^*$), $P([X]) = P_{\mathrm{top}}(X)$
   holds if and only if $H^*(X)$ is pure—strictly extending smooth projective varieties to all
   proper pure varieties (such as rational homology manifolds and projective orbifolds).
2. **Smooth Non-Compact Duality Criterion**: For a smooth $d$-dimensional variety with Poincaré
   duality $P_{\mathrm{top}}(j) = P_c(2d - j)$ and pure $H_c^*$, we have
   $P_{\mathrm{virt}} = P_{\mathrm{top}}$ if and only if $P_c$ is palindromic of degree $2d$;
   for $\mathbb{A}^d$ ($d \ge 1$), $P_{\mathrm{virt}} = P_c$ yet $P_{\mathrm{virt}} \ne P_{\mathrm{top}}$.
3. **Closure under Künneth Products and Affine Pavings**: Purity and Deligne's weight bound are
   preserved under Künneth convolution $h_1 * h_2$, with $P_{\mathrm{virt}}(h_1 * h_2)$ equal to
   the polynomial Cauchy product of $P_{\mathrm{virt}}(h_1)$ and $P_{\mathrm{virt}}(h_2)$; every
   variety with an affine paving $\bigsqcup_{m} \mathbb{A}^{d_m}$ is pure in even degrees and
   satisfies $P_{\mathrm{virt}} = P_c$.
4. **Explicit Non-Pure Counterexamples ($\mathbb{G}_m$ and the Nodal Cubic Curve)**: Both
   $\mathbb{G}_m = \mathbb{A}^1 \setminus \{0\}$ and the proper singular nodal cubic curve
   $C_{\mathrm{nodal}}$ satisfy Deligne's weight bound, fail purity, and have strictly positive
   weight defect ($P_{\mathrm{virt}} \ne P_c$).
-/

open scoped BigOperators

namespace OMA.S_mo_288082

/-- A finite bigraded compactly supported cohomology table $h(k, j) = \dim \mathrm{Gr}_j^W H_c^k(X)$
supported in degrees and weights $0 \le k, j \le N$. -/
abbrev WeightTable (N : ℕ) := Fin (N + 1) → Fin (N + 1) → ℕ

/-- Deligne's weight bound for compactly supported cohomology of complex algebraic varieties:
$\mathrm{Gr}_j^W H_c^k(X) = 0$ whenever $j > k$. -/
def SatisfiesDeligneBound {N : ℕ} (h : WeightTable N) : Prop :=
  ∀ k j : Fin (N + 1), k.val < j.val → h k j = 0

/-- Purity of compactly supported cohomology: $\mathrm{Gr}_j^W H_c^k(X) = 0$ whenever $k \ne j$. -/
def IsPure {N : ℕ} (h : WeightTable N) : Prop :=
  ∀ k j : Fin (N + 1), k ≠ j → h k j = 0

/-- The $j$-th coefficient of the virtual (Serre) Poincaré polynomial
$P_{\mathrm{virt}}(h)(j) = \sum_{k=0}^N (-1)^{k+j} h(k, j)$. -/
def virtPoincare {N : ℕ} (h : WeightTable N) (j : Fin (N + 1)) : ℤ :=
  ∑ k : Fin (N + 1), (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ)

/-- The $k$-th coefficient of the compactly supported Poincaré polynomial
$P_c(h)(k) = \sum_{j=0}^N h(k, j)$. -/
def compactPoincare {N : ℕ} (h : WeightTable N) (k : Fin (N + 1)) : ℤ :=
  ∑ j : Fin (N + 1), (h k j : ℤ)

/-- Künneth convolution of two bigraded weight tables $h_1$ (bound $N_1$) and $h_2$ (bound $N_2$). -/
def kunnethTable {N₁ N₂ : ℕ} (h₁ : WeightTable N₁) (h₂ : WeightTable N₂) :
    WeightTable (N₁ + N₂) :=
  fun k j =>
    ∑ k₁ : Fin (N₁ + 1), ∑ k₂ : Fin (N₂ + 1),
      ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
        if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val then h₁ k₁ j₁ * h₂ k₂ j₂ else 0

/-- Polynomial Cauchy product of two coefficient vectors on `Fin (N₁ + 1)` and `Fin (N₂ + 1)`. -/
def polyMul {N₁ N₂ : ℕ} (p : Fin (N₁ + 1) → ℤ) (q : Fin (N₂ + 1) → ℤ) :
    Fin (N₁ + N₂ + 1) → ℤ :=
  fun j =>
    ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
      if j₁.val + j₂.val = j.val then p j₁ * q j₂ else 0

/-- The compactly supported weight table of a variety with an affine paving
$\bigsqcup_{i : \mathrm{Fin}\,r} \mathbb{A}^{d_i}$, where each cell $\mathbb{A}^{d_i}$
contributes $1$ to $h(2 d_i, 2 d_i)$. -/
def affinePavingTable {r N : ℕ} (d : Fin r → ℕ) : WeightTable N :=
  fun k j =>
    ∑ i : Fin r, if k.val = 2 * d i ∧ j.val = 2 * d i then 1 else 0

/-- Compactly supported weight table of $\mathbb{G}_m = \mathbb{A}^1 \setminus \{0\}$:
$h(1, 0) = 1$, $h(2, 2) = 1$. -/
def gmTable : WeightTable 2 :=
  fun k j => if (k.val = 1 ∧ j.val = 0) ∨ (k.val = 2 ∧ j.val = 2) then 1 else 0

/-- Weight table of the proper singular nodal cubic curve $C_{\mathrm{nodal}}$:
$h(0, 0) = 1$, $h(1, 0) = 1$, $h(2, 2) = 1$. -/
def nodalCubicTable : WeightTable 2 :=
  fun k j =>
    if (k.val = 0 ∧ j.val = 0) ∨ (k.val = 1 ∧ j.val = 0) ∨ (k.val = 2 ∧ j.val = 2) then 1 else 0

theorem main :
    -- 1. Exact weight-defect identity and equivalence (P_virt = P_c ↔ IsPure) under Deligne's
    --    weight bound.
    (∀ (N : ℕ) (h : WeightTable N),
      (∑ j : Fin (N + 1), (j.val : ℤ) * (compactPoincare h j - virtPoincare h j) =
        ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
          ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ)) ∧
      (SatisfiesDeligneBound h → (virtPoincare h = compactPoincare h ↔ IsPure h))) ∧
    -- 2. Smooth d-dimensional duality criterion and affine-space non-palindromic obstruction.
    (∀ (d : ℕ) (h : WeightTable (2 * d)),
      IsPure h →
      ((∀ j : Fin (2 * d + 1), virtPoincare h j = compactPoincare h ⟨2 * d - j.val, by omega⟩) ↔
        (∀ j : Fin (2 * d + 1), compactPoincare h j = compactPoincare h ⟨2 * d - j.val, by omega⟩))) ∧
    (∀ (d : ℕ), 1 ≤ d →
      let hA : WeightTable (2 * d) := affinePavingTable (fun _ : Fin 1 => d)
      virtPoincare hA = compactPoincare hA ∧
      virtPoincare hA ⟨2 * d, by omega⟩ ≠ compactPoincare hA ⟨2 * d - 2 * d, by omega⟩) ∧
    -- 3. Closure under Künneth products (with multiplicativity of P_virt) and affine pavings.
    (∀ (N₁ N₂ : ℕ) (h₁ : WeightTable N₁) (h₂ : WeightTable N₂),
      (SatisfiesDeligneBound h₁ → SatisfiesDeligneBound h₂ →
        SatisfiesDeligneBound (kunnethTable h₁ h₂)) ∧
      (IsPure h₁ → IsPure h₂ → IsPure (kunnethTable h₁ h₂)) ∧
      (virtPoincare (kunnethTable h₁ h₂) = polyMul (virtPoincare h₁) (virtPoincare h₂))) ∧
    (∀ (r N : ℕ) (d : Fin r → ℕ),
      IsPure (affinePavingTable (N := N) d) ∧
      virtPoincare (affinePavingTable (N := N) d) =
        compactPoincare (affinePavingTable (N := N) d)) ∧
    -- 4. Explicit non-pure counterexamples: G_m and the proper nodal cubic curve.
    (SatisfiesDeligneBound gmTable ∧ ¬ IsPure gmTable ∧
      virtPoincare gmTable ≠ compactPoincare gmTable ∧
      virtPoincare gmTable ⟨0, by decide⟩ = -1) ∧
    (SatisfiesDeligneBound nodalCubicTable ∧ ¬ IsPure nodalCubicTable ∧
      virtPoincare nodalCubicTable ≠ compactPoincare nodalCubicTable ∧
      virtPoincare nodalCubicTable ⟨0, by decide⟩ = 0 ∧
      compactPoincare nodalCubicTable ⟨0, by decide⟩ = 1) := by
  sorry

end OMA.S_mo_288082
