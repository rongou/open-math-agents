import Mathlib

/-!
# Moser's linearized equation and the nonlinear mean

Source: https://mathoverflow.net/questions/268507
Reference: J. Moser, Math. Z. 205 (1990), 105–121, Section 3.

We use Lemma 3.1 in the form that the scalar operator M is bijective.
The sequence in the paper ends at V₂. The additional zero in the question
would assert surjectivity onto all alternating matrices, which fails in
dimension at least three. The difference on the left of the residual formula
is g - Av with the stated operators.

For the nonlinear step, we use lifts to retain the precise real rotation
number. Conjugation preserves this number. The displacement of the conjugate
relative to the corresponding translation has a zero, giving Moser's
estimate for absorbing the constant part of the error. In the conjugation
estimate, c can in particular be the mean of the original displacement. The
centered linear residual and the change under composition are the two inputs
to the estimate.
-/

namespace OMA.S_mo_268507

open MeasureTheory

/-- Mean over one period. -/
noncomputable def mean (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

/-- Smooth, periodic, mean-zero functions on the circle, written as lifts. -/
noncomputable def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ⊤ f ∧ Function.Periodic f 1 ∧ mean f = 0}
  zero_mem' := ⟨contDiff_const, fun _ => rfl, by simp [mean]⟩
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨hf, hp, hm⟩
    rcases hg with ⟨hg, hq, hn⟩
    refine ⟨hf.add hg, fun x => ?_, ?_⟩
    · change f (x + 1) + g (x + 1) = f x + g x
      rw [hp x, hq x]
    · change (∫ x in (0 : ℝ)..1, f x + g x) = 0
      rw [intervalIntegral.integral_add (hf.continuous.intervalIntegrable 0 1)
        (hg.continuous.intervalIntegrable 0 1)]
      change mean f + mean g = 0
      rw [hm, hn, add_zero]
  smul_mem' := by
    intro r f hf
    rcases hf with ⟨hf, hp, hm⟩
    refine ⟨contDiff_const.mul hf, fun x => ?_, ?_⟩
    · change r * f (x + 1) = r * f x
      rw [hp x]
    · change (∫ x in (0 : ℝ)..1, r * f x) = 0
      rw [intervalIntegral.integral_const_mul]
      change r * mean f = 0
      rw [hm, mul_zero]

/-- Translation of a scalar function by a real step. -/
noncomputable def shift (a : ℝ) : Module.End ℝ V where
  toFun f := ⟨fun x => f.1 (x + a), by
    rcases f.2 with ⟨hf, hp, hm⟩
    refine ⟨hf.comp (contDiff_id.add contDiff_const), fun x => ?_, ?_⟩
    · change f.1 (x + 1 + a) = f.1 (x + a)
      rw [show x + 1 + a = x + a + 1 by ring, hp (x + a)]
    · unfold mean
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
      simpa only [zero_add] using (hp.intervalIntegral_add_eq a 0).trans
        (show (∫ x in (0 : ℝ)..0 + 1, f.1 x) = 0 by simpa [mean] using hm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The difference operator for the translation by a. -/
noncomputable def L (a : ℝ) : Module.End ℝ V := shift a - LinearMap.id

/-- The scalar-to-vector difference operator. -/
noncomputable def A {n : ℕ} (α : Fin n → ℝ) (v : V) : Fin n → V :=
  fun i => L (α i) v

/-- The vector-to-alternating-matrix difference operator. -/
noncomputable def B {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) : Fin n → Fin n → V :=
  fun i j => L (α i) (w j) - L (α j) (w i)

/-- A matrix whose transposition equals its negation. -/
def Alternating {n : ℕ} (z : Fin n → Fin n → V) : Prop :=
  ∀ i j, z j i = -z i j

/-- The cyclic compatibility condition for an alternating matrix of functions. -/
def Closed {n : ℕ} (α : Fin n → ℝ) (z : Fin n → Fin n → V) : Prop :=
  ∀ i j k, L (α i) (z j k) - L (α j) (z i k) + L (α k) (z i j) = 0

/-- The formal adjoint of A. The negative translation is the adjoint of a translation. -/
noncomputable def Astar {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) : V :=
  ∑ i, L (-α i) (w i)

/-- The formal adjoint of B on alternating matrices with the half-weighted pairing. -/
noncomputable def Bstar {n : ℕ} (α : Fin n → ℝ) (z : Fin n → Fin n → V) : Fin n → V :=
  fun j => ∑ i, L (-α i) (z i j)

/-- Moser's scalar operator, used componentwise on V₁. -/
noncomputable def M {n : ℕ} (α : Fin n → ℝ) (v : V) : V :=
  Astar α (A α v)

/-- The integral pairing used to define the formal adjoints. -/
noncomputable def pairing (v w : V) : ℝ := mean fun x => v.1 x * w.1 x

/-- The lift of the diffeomorphism after one conjugation step. -/
def conjugated (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) : CircleDeg1Lift :=
  ↑u⁻¹ * f * ↑u

/-- The error of a lift relative to translation by a. -/
def displacement (f : CircleDeg1Lift) (a x : ℝ) : ℝ := f x - x - a

/-- The periodic correction defining the conjugating lift. -/
def correction (u : CircleDeg1Liftˣ) (x : ℝ) : ℝ := (u : CircleDeg1Lift) x - x

/-- The two adjoint identities, the corrected residual and exactness formula,
the range of B, and the nonlinear estimate that absorbs the mean. -/
theorem main :
    (∀ (n : ℕ) (α : Fin n → ℝ) (v : V) (w : Fin n → V),
      (∑ i, pairing (A α v i) (w i)) = pairing v (Astar α w)) ∧
    (∀ (n : ℕ) (α : Fin n → ℝ) (w : Fin n → V) (z : Fin n → Fin n → V),
      Alternating z →
        (1 / 2 : ℝ) * (∑ i, ∑ j, pairing (B α w i j) (z i j)) =
          ∑ j, pairing (w j) (Bstar α z j)) ∧
    (∀ (n : ℕ) (α : Fin n → ℝ), Function.Bijective (M α) →
      Function.Injective (A α) ∧
      (∀ g : Fin n → V, (∃ v : V, A α v = g) ↔ B α g = 0) ∧
      (∀ (g w : Fin n → V), (∀ i, M α (w i) = g i) →
        ∀ i, g i - A α (Astar α w) i = Bstar α (B α w) i) ∧
      (∀ w : Fin n → V, Alternating (B α w)) ∧
      (∀ z : Fin n → Fin n → V, (∃ w : Fin n → V, B α w = z) ↔ Closed α z) ∧
      ((∀ z : Fin n → Fin n → V, Alternating z → ∃ w : Fin n → V, B α w = z) ↔
        n ≤ 2)) ∧
    (∀ (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ),
      Continuous f → f.translationNumber = a →
      (∃ x, displacement (conjugated u f) a x = 0) ∧
      (∀ (c e : ℝ), (∀ x, |displacement (conjugated u f) a x - c| ≤ e) →
        ∀ x, |displacement (conjugated u f) a x| ≤ 2 * e) ∧
      (∀ c e t : ℝ,
        (∀ x, |displacement f a x - (correction u (x + a) - correction u x) - c| ≤ e) →
        (∀ x, |displacement f a (u x) - displacement f a x| ≤ t) →
        (∀ x y, |correction u x - correction u y| ≤ (1 / 4 : ℝ) * |x - y|) →
        ∀ x, |displacement (conjugated u f) a x| ≤ 4 * (e + t))) := by sorry

end OMA.S_mo_268507
