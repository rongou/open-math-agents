import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Sym.Card

/-!
# Algebraic relations between Schur functors (mo-89001)

Formalization of the algebraic relations in the Grothendieck ring of polynomial functors
(identified via characters in `MvPolynomial (Fin d) ℤ` for arbitrary dimension `d : ℕ`)
and under functor composition (plethysm):
1. Fundamental Koszul / Newton relation between symmetric and exterior powers:
   `∑ i ∈ Finset.range (n + 1), (-1)^i * symChar d (n - i) * extChar d i = 0` for all `d` and `n ≥ 1`.
2. Degree-3 Schur decomposition and Jacobi–Trudi relations for `S^{(2,1)}` on `V^{\otimes 3}`:
   `schur21Char d = symChar d 2 * symChar d 1 - symChar d 3`,
   `schur21Char d = extChar d 2 * extChar d 1 - extChar d 3`,
   `(symChar d 1)^3 = symChar d 3 + extChar d 3 + 2 * schur21Char d`.
3. Composition (plethysm) algebra laws for arbitrary finite weight systems:
   degree-2 splitting `Sym^2(G) + Λ^2(G) = G^2`, coproduct formulas for `Sym^n(G₁ ⊕ G₂)`
   and `Λ^n(G₁ ⊕ G₂)`, and Cauchy degree-2 tensor laws for `Sym^2(G₁ ⊗ G₂)` and `Λ^2(G₁ ⊗ G₂)`.
4. Adams / power-sum plethysm commutativity (`p_m ∘ p_n = p_{mn} = p_n ∘ p_m`) contrasted with
   non-commutativity of Schur compositions (`Sym^2 ∘ Λ^2 ≠ Λ^2 ∘ Sym^2` at `d = 2`,
   `Sym^2 ∘ Sym^3 ≠ Sym^3 ∘ Sym^2` at `d = 3`).
5. Hermite reciprocity in dimension `d = 2`: `Sym^m ∘ Sym^n = Sym^n ∘ Sym^m` for all `m, n : ℕ`.
-/

namespace OMA.S_mo_89001

/-- Weight monomials of `Sym^n (K^d)` indexed by `Sym (Fin d) n`. -/
noncomputable def symWeights (d n : ℕ) : Sym (Fin d) n → MvPolynomial (Fin d) ℤ :=
  fun m => (m.1.map MvPolynomial.X).prod

/-- Weight monomials of `Λ^n (K^d)` indexed by `n`-element subsets of `Fin d`. -/
noncomputable def extWeights (d n : ℕ) :
    { s : Finset (Fin d) // s ∈ (Finset.univ : Finset (Fin d)).powersetCard n } →
      MvPolynomial (Fin d) ℤ :=
  fun s => ∏ i ∈ s.1, MvPolynomial.X i

/-- Character of the `n`-th symmetric power `Sym^n` on `K^d` (complete homogeneous `h_n`). -/
noncomputable def symChar (d n : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ m : Sym (Fin d) n, symWeights d n m

/-- Character of the `n`-th exterior power `Λ^n` on `K^d` (elementary symmetric `e_n`). -/
noncomputable def extChar (d n : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ s : { s : Finset (Fin d) // s ∈ (Finset.univ : Finset (Fin d)).powersetCard n },
    extWeights d n s

/-- Power-sum symmetric polynomial `p_k` on `K^d` (Adams operation `ψ^k`). -/
noncomputable def powChar (d k : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ i : Fin d, (MvPolynomial.X i) ^ k

/-- Character of the Schur functor `S^{(2,1)}` on `K^d` via semistandard Young tableaux. -/
noncomputable def schur21Char (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ t ∈ (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter
      (fun t => t.1 ≤ t.2.1 ∧ t.1 < t.2.2),
    MvPolynomial.X t.1 * MvPolynomial.X t.2.1 * MvPolynomial.X t.2.2

/-- Composition (plethysm) `Sym^k ∘ G` for a polynomial functor `G` with weight family `w`. -/
noncomputable def compSym {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (w : ι → MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  ∑ m : Sym ι k, (m.1.map w).prod

/-- Composition (plethysm) `Λ^k ∘ G` for a polynomial functor `G` with weight family `w`. -/
noncomputable def compExt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (w : ι → MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, w i

/-- Composition (plethysm) `p_k ∘ G` for a polynomial functor `G` with weight family `w`. -/
noncomputable def compPow {d : ℕ} {ι : Type*} [Fintype ι] (k : ℕ)
    (w : ι → MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  ∑ i : ι, (w i) ^ k

theorem main :
    (∀ (d n : ℕ), 0 < n →
      ∑ i ∈ Finset.range (n + 1), ((-1 : ℤ) ^ i) • (symChar d (n - i) * extChar d i) = 0) ∧
    (∀ d : ℕ,
      schur21Char d = symChar d 2 * symChar d 1 - symChar d 3 ∧
      schur21Char d = extChar d 2 * extChar d 1 - extChar d 3 ∧
      (symChar d 1) ^ 3 = symChar d 3 + extChar d 3 + 2 * schur21Char d) ∧
    ((∀ (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ι → MvPolynomial (Fin d) ℤ),
        compSym 2 w + compExt 2 w = (∑ i : ι, w i) ^ 2) ∧
      (∀ (d n : ℕ) (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
        (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ),
        compSym n (Sum.elim w₁ w₂) =
          ∑ i ∈ Finset.range (n + 1), compSym i w₁ * compSym (n - i) w₂) ∧
      (∀ (d n : ℕ) (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
        (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ),
        compExt n (Sum.elim w₁ w₂) =
          ∑ i ∈ Finset.range (n + 1), compExt i w₁ * compExt (n - i) w₂) ∧
      (∀ (d : ℕ) (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
        (w₁ : ι₁ → MvPolynomial (Fin d) ℤ) (w₂ : ι₂ → MvPolynomial (Fin d) ℤ),
        compSym 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
          compSym 2 w₁ * compSym 2 w₂ + compExt 2 w₁ * compExt 2 w₂ ∧
        compExt 2 (fun p : ι₁ × ι₂ => w₁ p.1 * w₂ p.2) =
          compSym 2 w₁ * compExt 2 w₂ + compExt 2 w₁ * compSym 2 w₂)) ∧
    ((∀ d m n : ℕ,
        compPow m (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) =
          powChar d (m * n) ∧
        compPow m (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ n) =
          compPow n (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ m)) ∧
      compSym 2 (extWeights 2 2) ≠ compExt 2 (symWeights 2 2) ∧
      compSym 2 (symWeights 3 3) ≠ compSym 3 (symWeights 3 2)) ∧
    (∀ m n : ℕ, compSym m (symWeights 2 n) = compSym n (symWeights 2 m)) := by
  sorry

end OMA.S_mo_89001
