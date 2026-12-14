import OMAStatements.S_arxiv_2501_02639

/-!
# Reduction of Conjecture 3.15 (Goldin–Precup, arXiv:2501.02639) by Hessenberg codimension

Credit: @bigdegenenergy

We decompose Goldin–Precup's flatness conjecture for one-parameter sheet degenerations of matrix
Hessenberg schemes into two disjoint geometric regimes of Hessenberg functions `h : Fin n → Fin n`:

* `H1` (codimension at most `1`, across all matrix sizes `n` and all sheets of `gl_n(ℂ)`): every
  index `a` satisfies either `(h a).val + 1 = n` (trivial rank condition) or `a.val = 0 ∧
  (h a).val + 2 = n` (the Hessenberg hypersurface `x v₁ ∈ span(v₁, …, v_{n-1})`). This covers the
  full flag scheme for every `n`, the unique Hessenberg hypersurface for every `n ≥ 2`, and all
  Hessenberg functions for `n ≤ 2`.
* `H2` (higher codimension, `n ≥ 3`): Hessenberg functions imposing codimension-at-least-`2`
  conditions, characterized via monotonicity and `i ≤ h i` by `3 ≤ n` together with either
  `(h 0).val + 3 ≤ n` (at least two independent conditions on `x v₁`) or `(h 1).val + 2 ≤ n`
  (nontrivial conditions on `x v₂` and possibly further columns).
-/

namespace OMA.R_arxiv_2501_02639_R1

open Polynomial

/-- Flatness of sheet degenerations `φ_{x,h}` for all codimension-`≤ 1` matrix Hessenberg schemes
(the full ambient family and the Hessenberg hypersurface) across all `n` and all sheets of
`gl_n(ℂ)`. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ),
    OMA.S_arxiv_2501_02639.IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), OMA.S_arxiv_2501_02639.IsHessenberg h →
      (∀ a : Fin n, (h a).val + 1 = n ∨ (a.val = 0 ∧ (h a).val + 2 = n)) →
      Module.Flat ℂ[X]
        (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸
          OMA.S_arxiv_2501_02639.saturation
            (OMA.S_arxiv_2501_02639.hessIdeal (OMA.S_arxiv_2501_02639.sheetLine n μ c) h))

/-- Flatness of sheet degenerations `φ_{x,h}` for higher-codimension matrix Hessenberg schemes
(`n ≥ 3` with `(h 0).val + 3 ≤ n` or `(h 1).val + 2 ≤ n`) across all sheets of `gl_n(ℂ)`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 3 ≤ n → ∀ (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ),
    OMA.S_arxiv_2501_02639.IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), OMA.S_arxiv_2501_02639.IsHessenberg h →
      (∃ a : Fin n, (a.val = 0 ∧ (h a).val + 3 ≤ n) ∨ (a.val = 1 ∧ (h a).val + 2 ≤ n)) →
      Module.Flat ℂ[X]
        (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸
          OMA.S_arxiv_2501_02639.saturation
            (OMA.S_arxiv_2501_02639.hessIdeal (OMA.S_arxiv_2501_02639.sheetLine n μ c) h))

/-- Using `i ≤ h i`, every Hessenberg function in dimension `n < 3` has codimension at most `1`. -/
lemma codim_le_one_of_lt_three {n : ℕ} (hn : n < 3) {h : Fin n → Fin n}
    (hH : OMA.S_arxiv_2501_02639.IsHessenberg h) (a : Fin n) :
    (h a).val + 1 = n ∨ (a.val = 0 ∧ (h a).val + 2 = n) := by
  have hge : a.val ≤ (h a).val := Fin.le_def.mp (hH.2 a)
  have hlt : (h a).val < n := (h a).isLt
  omega

/-- Classification of Hessenberg functions into codimension `≤ 1` and higher codimension:
by `i ≤ h i` (for `n < 3`) and `Monotone h` (propagating `(h 1).val + 1 = n` to all `a ≥ 1`
when `3 ≤ n`), every Hessenberg function falls into one of the two regimes. -/
lemma hessenberg_dichotomy {n : ℕ} {h : Fin n → Fin n}
    (hH : OMA.S_arxiv_2501_02639.IsHessenberg h) :
    (∀ a : Fin n, (h a).val + 1 = n ∨ (a.val = 0 ∧ (h a).val + 2 = n)) ∨
      (3 ≤ n ∧ ∃ a : Fin n,
        (a.val = 0 ∧ (h a).val + 3 ≤ n) ∨ (a.val = 1 ∧ (h a).val + 2 ≤ n)) := by
  by_cases hn : n < 3
  · exact Or.inl (codim_le_one_of_lt_three hn hH)
  · push_neg at hn
    let a₀ : Fin n := ⟨0, by omega⟩
    let a₁ : Fin n := ⟨1, by omega⟩
    by_cases h0 : (h a₀).val + 3 ≤ n
    · exact Or.inr ⟨hn, a₀, Or.inl ⟨rfl, h0⟩⟩
    · by_cases h1 : (h a₁).val + 2 ≤ n
      · exact Or.inr ⟨hn, a₁, Or.inr ⟨rfl, h1⟩⟩
      · left
        intro a
        by_cases ha0 : a.val = 0
        · have ha_eq : a = a₀ := Fin.ext ha0
          rw [ha_eq]
          have h0_lt : (h a₀).val < n := (h a₀).isLt
          omega
        · left
          have ha_ge : a₁ ≤ a := Fin.le_def.mpr (by change 1 ≤ a.val; omega)
          have hmono : (h a₁).val ≤ (h a).val := Fin.le_def.mp (hH.1 ha_ge)
          have h1_lt : (h a₁).val < n := (h a₁).isLt
          have ha_lt : (h a).val < n := (h a).isLt
          omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_02639.main := by
  intro h1 h2 n k c μ hJ h hH
  rcases hessenberg_dichotomy hH with hcodim1 | ⟨hn3, hhigh⟩
  · exact h1 n k c μ hJ h hH hcodim1
  · exact h2 n k hn3 c μ hJ h hH hhigh

end OMA.R_arxiv_2501_02639_R1
