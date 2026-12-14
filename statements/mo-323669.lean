import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# MathOverflow 323669: Growth of the number of fixed points of a p-adic group under natural filtrations

We formalize the congruence-subgroup fixed-point problem for
$K_0 = \mathrm{GL}_n(\mathbb{Z}_p)$ acting on the homothety space of lattices
$X = \mathrm{GL}_n(\mathbb{Q}_p) / \mathbb{Q}_p^\times \mathrm{GL}_n(\mathbb{Z}_p)$,
modeled via primitive $\mathbb{Z}/p^M\mathbb{Z}$-submodules of $(\mathbb{Z}/p^M\mathbb{Z})^n$
and the principal congruence subgroup $\Gamma(p^m) \le \mathrm{GL}_n(\mathbb{Z}/p^M\mathbb{Z})$.

The main theorem establishes for every prime $p$:
1. **Congruence-invariance characterization (arbitrary rank $n \ge 1$, $1 \le m \le M$)**:
   A primitive submodule $W \le (\mathbb{Z}/p^M\mathbb{Z})^n$ is invariant under every
   $g \in \Gamma(p^m)$ if and only if $p^m (\mathbb{Z}/p^M\mathbb{Z})^n \subseteq W$.
   Consequently, $\Gamma(p^m)$-fixed homothety classes of lattices correspond bijectively
   to primitive submodules of $(\mathbb{Z}/p^m\mathbb{Z})^n$.
2. **Exact Bruhat–Tits fixed-point count for $\mathrm{GL}_2$ (arbitrary $m \ge 1$)**:
   Let $N(p, m)$ denote the number of primitive submodules of $(\mathbb{Z}/p^m\mathbb{Z})^2$
   (the $\Gamma(p^m)$-fixed points on the Bruhat–Tits tree of $\mathrm{PGL}_2(\mathbb{Q}_p)$).
   Then
   $$N(p, m) = 1 + \sum_{k=0}^{m-1} (p + 1) p^k, \qquad (p - 1) \cdot N(p, m) = p^{m+1} + p^m - 2.$$
3. **Exact exponential growth bounds**:
   For every prime $p$ and $m \ge 1$, $p^m < N(p, m) \le 3 p^m$, and for $p = 2$,
   $N(2, m) = 3 \cdot 2^m - 2$.
-/

namespace OMA.S_mo_323669

/-- A submodule `W` of `(ZMod (p ^ M))^n` is **primitive** if it is not contained in
`p • (ZMod (p ^ M))^n`, equivalently if it contains a vector with at least one unit entry. -/
def IsPrimitiveSubmodule {n p M : ℕ}
    (W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M))) : Prop :=
  ∃ v ∈ W, ∃ i : Fin n, IsUnit (v i)

/-- The principal congruence subgroup $\Gamma(p^m)$ in $\mathrm{GL}_n(\mathbb{Z}/p^M\mathbb{Z})$:
invertible matrices $g \equiv I_n \pmod{p^m}$. -/
def InCongruenceSubgroup (n p m M : ℕ)
    (g : Matrix (Fin n) (Fin n) (ZMod (p ^ M))) : Prop :=
  IsUnit g.det ∧ ∃ A : Matrix (Fin n) (Fin n) (ZMod (p ^ M)),
    g = 1 + (p ^ m : ZMod (p ^ M)) • A

/-- The number of $\Gamma(p^m)$-fixed homothety classes of lattices in $\mathbb{Q}_p^2$,
i.e., the number of primitive submodules of $(\mathbb{Z}/p^m\mathbb{Z})^2$. -/
noncomputable def fixedPointCount (p m : ℕ) : ℕ :=
  Nat.card { W : Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) // IsPrimitiveSubmodule W }

/-- Congruence-subgroup invariance characterization for all ranks $n \ge 1$,
exact Bruhat–Tits fixed-point formula for $\mathrm{GL}_2$ at all primes $p$ and levels $m \ge 1$,
and exponential growth bounds. -/
theorem main :
    (∀ (n p m M : ℕ), Nat.Prime p → 1 ≤ n → 1 ≤ m → m ≤ M →
      ∀ W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M)),
        IsPrimitiveSubmodule W →
        ((∀ g : Matrix (Fin n) (Fin n) (ZMod (p ^ M)),
            InCongruenceSubgroup n p m M g → ∀ v ∈ W, g.mulVec v ∈ W) ↔
         (∀ v : Fin n → ZMod (p ^ M), (p ^ m : ZMod (p ^ M)) • v ∈ W))) ∧
    (∀ (p m : ℕ), Nat.Prime p → 1 ≤ m →
      fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k ∧
      (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 ∧
      p ^ m < fixedPointCount p m ∧
      fixedPointCount p m ≤ 3 * p ^ m) ∧
    (∀ m : ℕ, 1 ≤ m → fixedPointCount 2 m = 3 * 2 ^ m - 2) := by
  sorry

end OMA.S_mo_323669
