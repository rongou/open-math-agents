import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Action.Defs

/-! # Existence and rank bound of a permutation G-lattice resolution P ↠ L
Source: https://mathoverflow.net/questions/208205
Credit: @yhay81

Addressing MO 208205 on the minimal rank of a permutation $G$-lattice $P$ surjecting onto
a $G$-lattice $L$ (a finitely generated free abelian group of rank $r$ with a $G$-action)
for a finite group $G$:
Every $G$-lattice $L$ of $\mathbb{Z}$-rank $r$ admits a surjective $G$-equivariant
$\mathbb{Z}$-linear map $\varphi : P \twoheadrightarrow L$ from a permutation $G$-lattice
$P = \mathbb{Z}[G \times \mathrm{Fin}\,r]$ of $\mathbb{Z}$-rank $|G| \cdot r$ (with a
$\mathbb{Z}$-basis indexed by $G \times \mathrm{Fin}\,r$ permuted by $G$). In particular,
the minimal rank of such a permutation resolution is well-defined and at most $|G| \cdot r$.
-/
namespace OMA.S_mo_208205

theorem main :
    ∀ (G L : Type) [Group G] [Fintype G] [AddCommGroup L] [DistribMulAction G L]
      (r : ℕ) (b : Module.Basis (Fin r) ℤ L),
      ∃ (P : Type) (_ : AddCommGroup P) (_ : DistribMulAction G P)
        (e : Module.Basis (G × Fin r) ℤ P) (φ : P →ₗ[ℤ] L),
        (∀ (g : G) (p : G × Fin r), g • e p = e (g * p.1, p.2)) ∧
        (∀ (g : G) (x : P), φ (g • x) = g • φ x) ∧
        Function.Surjective φ := by
  sorry

end OMA.S_mo_208205
