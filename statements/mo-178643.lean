import Mathlib

/-!
# Ratio of inclusions of finite groups with a distributive lattice

Source: https://mathoverflow.net/questions/178643
Credit: @lwcfr

The question. Two inclusions of finite groups `A ⊂ B` and `C ⊂ D` are equivalent if
`(A/A_B ⊂ B/A_B) ≃ (C/C_D ⊂ D/C_D)`, where `A_B` is the normal core of `A` in `B`. The author
remarks that the equivalence class of `A ⊂ B` "is the same that the conjugacy class of a
transitive permutation group `G` with `(A ⊂ B) ∼ (G_1 ⊂ G)`", and tabulates, for each degree
`n ≤ 47`, the number `T` of transitive permutation groups of degree `n` up to conjugacy and the
number `D` of them whose lattice `L(G_1 ⊂ G)` of intermediate subgroups is distributive.
"Let `p_n` be such a ratio for index `≤ n`, let `α_n = liminf_{r>n} (p_r)` and
`α = lim_{n → ∞} (α_n)`. Question: `α = 0` or `0 < α < 1/2` or `α ≥ 1/2`?"

What is stated.
- Index `≤ n` is read through the author's remark: the inclusions of index `d` up to equivalence
  are counted as the transitive subgroups `G` of `Perm (Fin d)` up to conjugacy in
  `Perm (Fin d)` (this is the author's column `T`), and `L(A ⊂ B)` as the interval of subgroups
  of `Perm (Fin d)` between the point stabilizer `G_1 = G ⊓ stab 0` and `G` (column `D`). The
  interval is a sublattice of the subgroup lattice, so distributivity is checked with the ambient
  `⊓` and `⊔`.
- `p n` is the ratio `(Σ_{d ≤ n} D(d)) / (Σ_{d ≤ n} T(d))` over the degrees `1 ≤ d ≤ n`
  (cumulative, "for index `≤ n`", which matches the author's totals `593896 / 3302368` for
  `n = 47`).
- `α_n` and `α` are defined literally. Since `α_n` does not depend on `n`, `α` is just
  `liminf p`; the literal form is kept.
- Of the three alternatives, `main` states the first one, `α = 0` (in the form: `α_n` tends to
  `0`). The table suggests it: the counts are dominated by degrees that are powers of `2` (degree
  `32` alone has `2801324` classes, with ratio `0.12`). The other two alternatives are the
  negation of `main` split at `1/2`.

Not stated: the "Bonus" (the asymptotics of `α_n` if `α = 0`) and the remark-questions about the
column `v`, which the question does not define.
-/

namespace OMA.S_mo_178643

open Equiv Filter Topology
open scoped Pointwise

/-- A subgroup of `Perm (Fin d)` is transitive if it moves every point to every point. -/
def IsTransitive {d : ℕ} (G : Subgroup (Perm (Fin d))) : Prop :=
  ∀ x y : Fin d, ∃ g ∈ G, g x = y

/-- The interval `[H, G]` of the subgroup lattice is distributive. -/
def IsDistribInterval {K : Type*} [Group K] (H G : Subgroup K) : Prop :=
  ∀ a b c : Subgroup K, H ≤ a → a ≤ G → H ≤ b → b ≤ G → H ≤ c → c ≤ G →
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

/-- The point stabilizer `G_1` of the first point, inside `G`, for degree `d + 1`. -/
def pointStab {d : ℕ} (G : Subgroup (Perm (Fin (d + 1)))) : Subgroup (Perm (Fin (d + 1))) :=
  G ⊓ MulAction.stabilizer (Perm (Fin (d + 1))) (0 : Fin (d + 1))

/-- Conjugacy classes of subgroups of `Perm (Fin d)`. -/
abbrev ConjClass (d : ℕ) : Type :=
  MulAction.orbitRel.Quotient (ConjAct (Perm (Fin d))) (Subgroup (Perm (Fin d)))

/-- `T(d + 1)`: transitive permutation groups of degree `d + 1` up to conjugacy. -/
noncomputable def T (d : ℕ) : ℕ :=
  Nat.card {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G}

/-- `D(d + 1)`: those whose lattice `L(G_1 ⊂ G)` of intermediate subgroups is distributive. -/
noncomputable def D (d : ℕ) : ℕ :=
  Nat.card {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G ∧
      IsDistribInterval (pointStab G) G}

/-- `p_n`: the ratio over all indices (degrees) `1 ≤ d ≤ n`. -/
noncomputable def p (n : ℕ) : ℝ :=
  (∑ d ∈ Finset.range n, (D d : ℝ)) / ∑ d ∈ Finset.range n, (T d : ℝ)

/-- `α_n = liminf_{r > n} p_r`. -/
noncomputable def alphaSeq (n : ℕ) : ℝ :=
  liminf (fun r => p (n + 1 + r)) atTop

/-- `α = lim α_n` is `0`: asymptotically, almost no inclusion of finite groups has a distributive
lattice of intermediate subgroups. -/
theorem main : Tendsto alphaSeq atTop (𝓝 0) := by
  sorry

/-- Sanity check: the trivial group is not transitive on two points. -/
example : ¬ IsTransitive (⊥ : Subgroup (Perm (Fin 2))) := by
  intro h
  obtain ⟨g, hg, hgx⟩ := h 0 1
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp at hgx

end OMA.S_mo_178643
