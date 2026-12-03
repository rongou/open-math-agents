import Mathlib

/-!
# A generalized Newton identity for monomial symmetric functions

Source: https://arxiv.org/abs/2409.15691, the Lemma labelled `lem: generalized newton identity`
(Thomas Hameister, "Relative Dolbeault Geometric Langlands via the Regular Quotient"); the
author remarks that no reference could be found and supplies a proof.

The lemma: let `m_λ` be the monomial symmetric function in `n` variables `α₁, …, αₙ` and `aᵢ`
the `i`-th elementary symmetric function in the same variables. Let `μ` be a partition of length
at most `n - 1`, and let `μ(k)` be the partition obtained by reordering the multiset `μ ∪ {k}`.
Then `∑_{k=0}^{n} (-1)^{n-k} a_{n-k} m_{μ(k)} = 0`.

Conventions: `n = N + 1`; `μ` is a weakly decreasing `μ : Fin N → ℕ` (a partition of length at
most `N`, padded with zeros); `μ(k)` is the exponent vector `Fin.cons k μ` (its parts in some
order, which does not change `m`); `m e α` is the monomial symmetric function of the exponent
vector `e`, the sum of `∏ αᵢ^{dᵢ}` over the distinct rearrangements `d` of `e`, evaluated at
`α : Fin n → ℚ`; `aᵢ` is `MvPolynomial.esymm` evaluated at `α`.

Credit: @yhay81

Not stated: the "in particular" form (equivalent), the corollary and the paper's main theorem.
-/

namespace OMA.S_arxiv_2409_15691

/-- The monomial symmetric function of the exponent vector `e`, evaluated at `α`. -/
def m {n : ℕ} (e : Fin n → ℕ) (α : Fin n → ℚ) : ℚ :=
  ∑ d ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ : Equiv.Perm (Fin n) => e ∘ ⇑σ), ∏ i, α i ^ d i

theorem main : ∀ (N : ℕ) (μ : Fin N → ℕ), Antitone μ → ∀ α : Fin (N + 1) → ℚ,
    ∑ k ∈ Finset.range (N + 2),
      (-1 : ℚ) ^ (N + 1 - k) * MvPolynomial.eval α (MvPolynomial.esymm (Fin (N + 1)) ℚ (N + 1 - k)) *
        m (Fin.cons k μ) α = 0 := by
  sorry

end OMA.S_arxiv_2409_15691
