import Mathlib

/-!
# Fundamental degrees of a reductive subgroup versus the ambient group

Source: https://mathoverflow.net/questions/496296

Let `G` be a connected complex reductive group and `K ⊆ G` a connected reductive subgroup. The
invariant algebras `ℂ[𝔤]^G` and `ℂ[𝔨]^K` are polynomial rings, and the degrees of their
homogeneous generators are the fundamental degrees of `G` and `K`. The source asks
(Question 1):

**Question.** Is it true that each fundamental degree of `K` divides some fundamental degree of
`G`?

No assumption that `K` is a Levi subgroup or has maximal rank is made (in those cases the answer
is easily yes). The question has no answers or comments. `main` states the affirmative answer;
a disproof is a reductive pair `𝔨 ⊆ 𝔤` and a fundamental degree of `𝔨` dividing no fundamental
degree of `𝔤`.

Formalization. Everything is expressed through Lie algebras. A connected complex reductive group
is replaced by its Lie algebra, a finite-dimensional complex Lie algebra whose radical equals its
center (`LieAlgebra.HasCentralRadical`). A connected reductive subgroup `K` gives a subalgebra
`𝔨` that is reductive in `𝔤`, i.e. `𝔨` is reductive and its center acts semisimply on `𝔤`.
Conversely such a `𝔨` is reductive with semisimple part algebraic, and its fundamental degrees
are those of the corresponding connected reductive subgroup except possibly for extra degrees
equal to `1`, which divide everything, so quantifying over these subalgebras is equivalent.

Polynomial functions on a Lie algebra `L` are `MvPolynomial` in the coordinates of a chosen
basis. For connected groups, invariance under the group is invariance under the Lie algebra:
`P` is invariant when `dP_y([x, y]) = 0` for all `x, y`, which is `adDeriv L x y P = 0`.
`invariantsDeg L d` is the space of homogeneous invariants of degree `d`, and
`decomposable L d` is the degree-`d` part of `I₊²`, spanned by products of invariants of
positive degrees `a + b = d`. The fundamental degrees are the degrees `d > 0` where
`I₊ / I₊²` is nonzero, i.e. where some degree-`d` invariant is not decomposable; for a
polynomial invariant ring these are exactly the degrees of a homogeneous generating system.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_496296

open MvPolynomial

noncomputable def adDeriv (L : Type) [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    MvPolynomial (Module.Free.ChooseBasisIndex ℂ L) ℂ →ₗ[ℂ] ℂ :=
  ((Module.Free.chooseBasis ℂ L).repr ⁅x, y⁆).sum fun i c =>
    c • ((MvPolynomial.aeval ((Module.Free.chooseBasis ℂ L).repr y)).toLinearMap ∘ₗ
      (pderiv i).toLinearMap)

noncomputable def invariantsDeg (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : ℕ) :
    Submodule ℂ (MvPolynomial (Module.Free.ChooseBasisIndex ℂ L) ℂ) :=
  homogeneousSubmodule (Module.Free.ChooseBasisIndex ℂ L) ℂ d ⊓
    ⨅ x : L, ⨅ y : L, LinearMap.ker (adDeriv L x y)

noncomputable def decomposable (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : ℕ) :
    Submodule ℂ (MvPolynomial (Module.Free.ChooseBasisIndex ℂ L) ℂ) :=
  ⨆ a : ℕ, ⨆ b : ℕ, ⨆ (_ : 0 < a ∧ 0 < b ∧ a + b = d), invariantsDeg L a * invariantsDeg L b

def IsFundamentalDegree (L : Type) [LieRing L] [LieAlgebra ℂ L] (d : ℕ) : Prop :=
  0 < d ∧ ¬ invariantsDeg L d ≤ decomposable L d

theorem main :
    ∀ (G : Type) [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
      [LieAlgebra.HasCentralRadical ℂ G] (K : LieSubalgebra ℂ G),
      LieAlgebra.HasCentralRadical ℂ K →
      (∀ z ∈ LieAlgebra.center ℂ K, (LieAlgebra.ad ℂ G (z : G)).IsSemisimple) →
      ∀ d : ℕ, IsFundamentalDegree K d → ∃ e : ℕ, IsFundamentalDegree G e ∧ d ∣ e := by
  sorry

end OMA.S_mo_496296
