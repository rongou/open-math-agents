import Mathlib

/-!
# The center of a Koszul Lie algebra

Source: https://mathoverflow.net/questions/405111

Let `𝔤 = ⨁_{i ≥ 1} 𝔤_i` be a positively graded Lie algebra over a field `F`: each `𝔤_i` is a
finite-dimensional subspace and `[𝔤_i, 𝔤_j] ⊆ 𝔤_{i+j}`. It is Koszul if the bigraded cohomology
`Ext^{•,•}_{U(𝔤)}(F, F)` is concentrated on the diagonal. The source asks:

**Question.** If a positively graded Lie algebra `𝔤` over a field `F` is Koszul, is the center
of `𝔤` concentrated in degree `1`?

`main` states yes: every central element of a Koszul positively graded Lie algebra lies in
`𝔤_1`. A disproof is a Koszul positively graded Lie algebra with a central element outside
`𝔤_1`. A comment on the source points to S. Blumer, Koszul Lie algebras and their subalgebras
(arXiv:2412.08295, J. Algebra 2026), Theorem B, which only shows that the center is
concentrated in odd degrees below `n / 2 + 1` when `𝔤` has cohomological dimension `n`.

Formalization. The grading is a family `gr : ℕ → Submodule F L` forming an internal direct sum
with `gr 0 = ⊥`, finite-dimensional pieces and `⁅gr i, gr j⁆ ⊆ gr (i + j)`. Since `U(𝔤)` is
graded and `F` is the trivial module, `Ext^{n,•}_{U(𝔤)}(F, F)` is the Chevalley-Eilenberg
cohomology `H^n(𝔤, F)` with its internal grading by weight. An `n`-cochain is an alternating
`n`-linear form `L [⋀^Fin n]→ₗ[F] F`; it has weight `j` if it vanishes on every tuple of
homogeneous elements whose degrees do not add up to `j`. These are exactly the linear forms on
`Λⁿ 𝔤` supported on its weight `j` summand, and they form the graded dual complex computing
`Ext^{n,j}`. The Chevalley-Eilenberg coboundary with trivial coefficients is
`(δ f)(x₀, …, x_n) = Σ_{s < t} (-1)^{s+t} f([x_s, x_t], x₀, …, x̂_s, …, x̂_t, …, x_n)` on
`(n + 1)`-cochains, and `δ = 0` on `0`-cochains. In `coboundary` the pair `s < t` is written as
`s` and `t = s.succAbove t'`, and the remaining arguments are listed in increasing order by
`s.succAbove ∘ t'.succAbove`. The coboundary preserves weight and the weight `j` projection of
a cochain is again a cochain, so the weight `j` part of `H^n` vanishes exactly when every
weight `j` cocycle of degree `n` is the coboundary of some `(n - 1)`-cochain. In degree `0`
there is nothing to check for `j ≠ 0`: a `0`-cochain of weight `j ≠ 0` is zero. Koszulity is
the vanishing of the weight `j` part of `H^n` for all `j ≠ n`. The field `F` is arbitrary, as
in the source, and all types live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_405111

def IsPositiveGrading (F L : Type) [Field F] [LieRing L] [LieAlgebra F L]
    (gr : ℕ → Submodule F L) : Prop :=
  DirectSum.IsInternal gr ∧ gr 0 = ⊥ ∧ (∀ i, FiniteDimensional F (gr i)) ∧
    ∀ i j : ℕ, ∀ x ∈ gr i, ∀ y ∈ gr j, ⁅x, y⁆ ∈ gr (i + j)

def HasWeight {F L : Type} [Field F] [LieRing L] [LieAlgebra F L]
    (gr : ℕ → Submodule F L) (j : ℕ) {n : ℕ} (f : L [⋀^Fin n]→ₗ[F] F) : Prop :=
  ∀ (d : Fin n → ℕ) (x : Fin n → L), (∀ k, x k ∈ gr (d k)) → ∑ k, d k ≠ j → f x = 0

def coboundary {F L : Type} [Field F] [LieRing L] [LieAlgebra F L] {m : ℕ}
    (f : L [⋀^Fin (m + 1)]→ₗ[F] F) (x : Fin (m + 2) → L) : F :=
  ∑ s : Fin (m + 2), ∑ t : Fin (m + 1),
    if s < s.succAbove t then
      (-1) ^ ((s : ℕ) + (s.succAbove t : ℕ)) *
        f (Fin.cons ⁅x s, x (s.succAbove t)⁆ (fun k => x (s.succAbove (t.succAbove k))))
    else 0

def CohomologyVanishes {F L : Type} [Field F] [LieRing L] [LieAlgebra F L]
    (gr : ℕ → Submodule F L) (j : ℕ) : ℕ → Prop
  | 0 => True
  | 1 => ∀ f : L [⋀^Fin 1]→ₗ[F] F, HasWeight gr j f → coboundary f = 0 → f = 0
  | m + 2 => ∀ f : L [⋀^Fin (m + 2)]→ₗ[F] F, HasWeight gr j f → coboundary f = 0 →
      ∃ h : L [⋀^Fin (m + 1)]→ₗ[F] F, ∀ x, f x = coboundary h x

def IsKoszul (F L : Type) [Field F] [LieRing L] [LieAlgebra F L]
    (gr : ℕ → Submodule F L) : Prop :=
  ∀ n j : ℕ, j ≠ n → CohomologyVanishes gr j n

theorem main : ∀ (F L : Type) [Field F] [LieRing L] [LieAlgebra F L] (gr : ℕ → Submodule F L),
    IsPositiveGrading F L gr → IsKoszul F L gr →
      ∀ z : L, (∀ x : L, ⁅z, x⁆ = 0) → z ∈ gr 1 := by
  sorry

end OMA.S_mo_405111
