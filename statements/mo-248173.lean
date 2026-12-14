import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Property FM, icc groups, and conjugation-invariant means

Source: https://mathoverflow.net/questions/248173 (comment on the question).

In a comment on the unanswered question about inner amenable groups with Property (T), the
commenter defines Property FM for a discrete group $G$ (every $G$-set admitting a $G$-invariant
mean has a finite $G$-orbit) and states two equivalences for any group $G$ with Property FM:

1. $G \setminus \{1\}$ has no conjugation-invariant mean if and only if $G$ is icc (every
   nontrivial conjugacy class is infinite, i.e. $FC(G) = \{1\}$).
2. $G$ has no atomless conjugation-invariant mean if and only if $FC(G)$ (the union of all
   finite conjugacy classes of $G$) is finite.

Here a mean on a type $X$ is formalized as a finitely additive probability measure
`m : Set X → ℝ` (`0 ≤ m A`, `m Set.univ = 1`, `m (A ∪ B) = m A + m B` for disjoint `A, B`),
invariance under a `MulAction G X` is `∀ g A, m ((g • ·) '' A) = m A`, and atomlessness is
`∀ x, m {x} = 0`.

Credit: @yhay81

Not stated here: the main question's inquiry on inner amenable groups with Property (T) and the
comment's remark that Property (T) implies Property FM.
-/

namespace OMA.S_mo_248173

/-- A finitely additive probability measure (mean) on a type `X`. -/
def IsMean {X : Type*} (m : Set X → ℝ) : Prop :=
  (∀ A, 0 ≤ m A) ∧ m Set.univ = 1 ∧ ∀ A B, Disjoint A B → m (A ∪ B) = m A + m B

/-- A mean `m` on a `G`-set `X` is `G`-invariant if `m (g • A) = m A` for all `g : G` and
`A : Set X`. -/
def IsActionInvariant (G : Type*) {X : Type*} [Group G] [MulAction G X] (m : Set X → ℝ) : Prop :=
  ∀ g : G, ∀ A : Set X, m ((fun x => g • x) '' A) = m A

/-- A group `G` has Property FM if every `G`-set admitting a `G`-invariant mean has a finite
orbit. -/
def HasPropertyFM (G : Type) [Group G] : Prop :=
  ∀ (X : Type) [MulAction G X] (m : Set X → ℝ),
    IsMean m → IsActionInvariant G m → ∃ x : X, (MulAction.orbit G x).Finite

/-- The conjugacy class of `g` in `G`. -/
def conjClass {G : Type*} [Group G] (g : G) : Set G :=
  {h : G | ∃ x : G, x * g * x⁻¹ = h}

/-- The FC-center `FC(G)`: the union of all finite conjugacy classes of `G`. -/
def fcCenter (G : Type*) [Group G] : Set G :=
  {g : G | (conjClass g).Finite}

/-- Conjugation-invariance of a mean on `G`. -/
def IsConjInvariant {G : Type*} [Group G] (m : Set G → ℝ) : Prop :=
  ∀ g : G, ∀ A : Set G, m ((fun x => g * x * g⁻¹) '' A) = m A

/-- Conjugation-invariance of a mean on `G \ {1}`. -/
def IsConjInvariantNonOne {G : Type*} [Group G] (m : Set {x : G // x ≠ 1} → ℝ) : Prop :=
  ∀ g : G, ∀ A : Set {x : G // x ≠ 1},
    m ((fun x : {x : G // x ≠ 1} => ⟨g * x.1 * g⁻¹, by
      intro h
      apply x.2
      have h1 : g * x.1 = g := by
        calc g * x.1 = (g * x.1 * g⁻¹) * g := by simp [mul_assoc]
        _ = 1 * g := by rw [h]
        _ = g := one_mul g
      exact mul_left_cancel (h1.trans (mul_one g).symm)⟩) '' A) = m A

/-- For any group `G` with Property FM:
(1) `G \ {1}` has no conjugation-invariant mean iff every nontrivial conjugacy class is infinite;
(2) `G` has no atomless conjugation-invariant mean iff `FC(G)` is finite. -/
theorem main :
    ∀ (G : Type) [Group G], HasPropertyFM G →
      ((¬ ∃ m : Set {x : G // x ≠ 1} → ℝ, IsMean m ∧ IsConjInvariantNonOne m) ↔
        ∀ g : G, g ≠ 1 → (conjClass g).Infinite) ∧
      ((¬ ∃ m : Set G → ℝ, IsMean m ∧ IsConjInvariant m ∧ ∀ x : G, m {x} = 0) ↔
        (fcCenter G).Finite) := by
  sorry

end OMA.S_mo_248173
