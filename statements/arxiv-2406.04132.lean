import Mathlib

/-!
# Realizability of Subgroups by Subshifts of Finite Type: periodically rigid groups

Source: https://arxiv.org/abs/2406.04132
Credit: Sudharsan Rajendiran

A group `G` is periodically rigid if every weakly aperiodic `G`-subshift of finite type (SFT) is
strongly aperiodic. Conjecture C (Conjecture 6.6) of arXiv:2406.04132: a finitely generated group
is periodically rigid if and only if it is either virtually `ℤ` or torsion-free virtually `ℤ²`.
(The authors prove it for virtually nilpotent and polycyclic groups; the backward direction follows
from results in the paper, the forward direction is the open part.)

Conventions (following Section 2 of the paper):
* configurations are maps `x : G → A` for a finite alphabet `A`; the shift is
  `(g • x) h = x (g⁻¹ * h)`, so `g` is a period of `x` iff `∀ h, x (g⁻¹ * h) = x h`;
* a pattern is a pair `(F, p)` with `F` a finite subset of `G`; it appears in `x` if for some `g`,
  `p h = x (g * h)` for all `h ∈ F`; an SFT is the set of configurations avoiding a finite set of
  patterns;
* a configuration is periodic if its stabilizer has finite index (equivalently, contains a
  finite-index subgroup); a subshift is weakly aperiodic if it has no periodic configuration and
  strongly aperiodic if every stabilizer is trivial; as in Remark 2.5 only nonempty subshifts are
  considered;
* throughout the paper groups are assumed infinite (finite groups would be vacuously periodically
  rigid), so we assume `Infinite G`;
* virtually `ℤ` (resp. `ℤ²`) means some finite-index subgroup is isomorphic to `ℤ` (resp. `ℤ × ℤ`).
-/

namespace OMA.S_arxiv_2406_04132

/-- The pattern `(F, p)` appears in the configuration `x`. -/
def Appears {G A : Type} [Group G] (q : Finset G × (G → A)) (x : G → A) : Prop :=
  ∃ g : G, ∀ h ∈ q.1, q.2 h = x (g * h)

/-- `X` is a `G`-subshift of finite type over the alphabet `A`. -/
def IsSFT {G A : Type} [Group G] (X : Set (G → A)) : Prop :=
  ∃ P : Finset (Finset G × (G → A)), X = {x | ∀ q ∈ P, ¬ Appears q x}

/-- `g` is a period of `x` under the left shift `(g • x) h = x (g⁻¹ * h)`. -/
def IsPeriod {G A : Type} [Group G] (x : G → A) (g : G) : Prop :=
  ∀ h : G, x (g⁻¹ * h) = x h

/-- `x` is periodic: its stabilizer contains (hence is) a finite-index subgroup. -/
def IsPeriodic {G A : Type} [Group G] (x : G → A) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g ∈ H, IsPeriod x g

/-- A weakly aperiodic subshift: no configuration in it is periodic. -/
def WeaklyAperiodic {G A : Type} [Group G] (X : Set (G → A)) : Prop :=
  ∀ x ∈ X, ¬ IsPeriodic x

/-- A strongly aperiodic subshift: every configuration in it has trivial stabilizer. -/
def StronglyAperiodic {G A : Type} [Group G] (X : Set (G → A)) : Prop :=
  ∀ x ∈ X, ∀ g : G, IsPeriod x g → g = 1

/-- `G` is periodically rigid: every nonempty weakly aperiodic `G`-SFT is strongly aperiodic. -/
def PeriodicallyRigid (G : Type) [Group G] : Prop :=
  ∀ (A : Type) [Fintype A] (X : Set (G → A)),
    IsSFT X → X.Nonempty → WeaklyAperiodic X → StronglyAperiodic X

/-- `G` is virtually `ℤ`. -/
def VirtuallyZ (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ)

/-- `G` is virtually `ℤ²`. -/
def VirtuallyZ2 (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative (ℤ × ℤ))

/-- `G` is torsion-free: no nontrivial element has finite order. (Mathlib's `IsMulTorsionFree`
asks for unique roots, which is stronger for nonabelian groups, so we spell this out.) -/
def TorsionFree (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1

/-- Conjecture C of arXiv:2406.04132. -/
theorem main :
    ∀ (G : Type) [Group G] [Group.FG G] [Infinite G],
      PeriodicallyRigid G ↔ (VirtuallyZ G ∨ (TorsionFree G ∧ VirtuallyZ2 G)) := by
  sorry

end OMA.S_arxiv_2406_04132
