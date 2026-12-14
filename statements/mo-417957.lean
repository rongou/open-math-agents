import Mathlib

/-!
# Dual space of Carleman functions
https://mathoverflow.net/questions/417957

We give a quotient-free description of the entire dual by its unit ball.
Take finite convex mixtures of two-vector tests and then all pointwise
limits of nets of such mixtures, in the space of arbitrary scalar functions.
Scaling this set gives every dual ball. No completeness of X is required.

The inner product is linear in its second argument, so a kernel acts
conjugate-linearly on the test vector and linearly in the kernel.
Membership of every scalar coordinate in L² includes weak measurability
with respect to completed Lebesgue measure. We use L² norms directly
instead of squaring both sides of the uniform bound.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace OMA.S_mo_417957
abbrev D (n : ℕ) := Fin n → ℝ
abbrev H (n : ℕ) := Lp ℂ 2 (volume : Measure (D n))
abbrev Op (n : ℕ) := H n →L⋆[ℂ] H n
variable {n : ℕ}

def coord (k : D n → H n) (g : H n) := fun x => ⟪g, k x⟫_ℂ

def Represents (k : D n → H n) (T : Op n) : Prop :=
  ∀ g, ⇑(T g) =ᵐ[volume] coord k g

def Bound (k : D n → H n) (r : ℝ) : Prop :=
  ∀ g : H n, ∃ y : H n, ⇑y =ᵐ[volume] coord k g ∧ (‖g‖ = 1 → ‖y‖ ≤ r)

def X (n : ℕ) : Submodule ℂ (Op n) where
  carrier := {T | ∃ k, Represents k T}
  zero_mem' := by
    refine ⟨0, fun g => ?_⟩
    refine (Lp.coeFn_zero ℂ 2 (volume : Measure (D n))).trans (Eventually.of_forall fun x => ?_)
    exact (inner_zero_right g).symm
  add_mem' := by
    rintro T U ⟨k,h⟩ ⟨l,i⟩
    refine ⟨k+l, fun g => (Lp.coeFn_add (T g) (U g)).trans ?_⟩
    filter_upwards [h g, i g] with x hx hy
    simp [hx, hy, coord, inner_add_right]
  smul_mem' := by
    rintro c T ⟨k,h⟩
    refine ⟨c • k, fun g => (Lp.coeFn_smul c (T g)).trans ?_⟩
    filter_upwards [h g] with x hx
    simp [hx, coord, inner_smul_right]

def tests (n : ℕ) : Set (X n → ℂ) :=
  {F | ∃ g f : H n, ‖g‖ ≤ 1 ∧ ‖f‖ ≤ 1 ∧ F = fun T => ⟪f, T.val g⟫_ℂ}

def dualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Set (E → ℂ) :=
  {F | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ F = ⇑L}

theorem main :
    ∀ n : ℕ,
    (∀ (k : D n → H n) (r : ℝ), 0 ≤ r →
      (Bound k r ↔ ∃ T : X n, Represents k T.val ∧ ‖T‖ ≤ r)) ∧
    (∀ (k l : D n → H n) (T U : X n), Represents k T.val → Represents l U.val →
      (T = U ↔ k =ᵐ[volume] l)) ∧
    dualBall (X n) =
      closure (convexHull ℝ (tests n)) := by
  sorry
end OMA.S_mo_417957
