import Mathlib

/-!
# Why the unshifted twisted adelic Mellin integral vanishes
https://mathoverflow.net/questions/333428

The zero in the question is correct. The mistake is to expect the unchanged
test vector to give the twisted L-factor even at a ramified place. The local
integral there is zero too, not the normalized Euler factor (whose constant
term is one). For a nonzero integral one needs different test data.

We use the actual restricted product and quotient for Q. F is the restriction
y ↦ f(diag(y,1)) on the idele class group, and W the analogous local restriction.
Only the unit invariance in the question matters, so we allow all such functions.
The weight B includes the norm power for any s. No convergence or unfolding
argument is needed: the integrand itself transforms by a nonidentity scalar.
-/

namespace OMA.S_mo_333428
open MeasureTheory Filter
noncomputable section

abbrev P := Nat.Primes
scoped instance primeFact (p : P) : Fact p.val.Prime := ⟨p.2⟩
abbrev L (p : P) := ℚ_[p.val]ˣ
abbrev Ambient := ℝˣ × ((p : P) → L p)

def ideles : Subgroup Ambient where
  carrier := {x | ∀ᶠ p in cofinite, ‖(x.2 p : ℚ_[p.val])‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [hx, hy] with p hp hq
    simp [norm_mul, hp, hq]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [hx] with p hp
    simp [hp]

abbrev I := ↥ideles

def principal : Subgroup I where
  carrier := {x | ∃ q : ℚ, (x.val.1 : ℝ) = q ∧ ∀ p : P, (x.val.2 p : ℚ_[p.val]) = q}
  one_mem' := by exact ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, k⟩
    exact ⟨a*b, by simp [ha,hb], fun p => by simp [h,k]⟩
  inv_mem' := by
    rintro x ⟨a, ha, h⟩
    exact ⟨a⁻¹, by simp [ha], fun p => by simp [h]⟩

abbrev C := I ⧸ principal
def cl := QuotientGroup.mk' principal

def UnitPart (x : I) : Prop :=
  x.val.1 = 1 ∧ ∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1

def axis (t : ℝ) : I :=
  ⟨(Units.mk0 (Real.exp t) (Real.exp_pos t).ne', 1), by
    change ∀ᶠ p : P in cofinite, ‖((1 : L p) : ℚ_[p.val])‖ = 1
    simp⟩

def atPlace (p : P) (a : L p) : I :=
  ⟨(1, Function.update (1 : (q : P) → L q) p a), by
    change ∀ᶠ q : P in cofinite, ‖(Function.update (1 : (q : P) → L q) p a q : ℚ_[q.val])‖ = 1
    filter_upwards [show ∀ᶠ q in cofinite, q ≠ p from eventually_cofinite.mpr (by simp)] with q h
    simp [Function.update_of_ne h]⟩

/-- The finite product has only finitely many factors different from one. -/
def modulus (x : I) : ℝ :=
  |(x.val.1 : ℝ)| * ∏ᶠ p : P, ‖(x.val.2 p : ℚ_[p.val])‖

/-- In logarithmic coordinates dt is multiplicative Haar measure on the positive reals. -/
def slice (F : C → ℂ) (r : C) := ∫ t : ℝ, F (r * cl (axis t))

/-- S can be the primes dividing the conductor. Being exactly one at these
places is stronger than the required congruences, hence suffices here. -/
theorem main :
    ∀ (χ : C →* ℂ) (S : Finset P),
    (∃ r, χ r ≠ 1) →
    (∀ x : I, 0 < (x.val.1 : ℝ) → (∀ p : P, ‖(x.val.2 p : ℚ_[p.val])‖ = 1) →
      (∀ p ∈ S, x.val.2 p = 1) → χ (cl x) = 1) →
    (∀ r : C, ∃ t : ℝ, ∃ u : I, UnitPart u ∧ r = cl (axis t) * cl u) ∧
    (∀ (B : C → ℂ) (s : ℂ), (∀ x : I, B (cl x) = (modulus x : ℂ) ^ (s - 1/2)) →
      ∀ u, UnitPart u → ∀ y, B (cl u * y) = B y) ∧
    (∀ F : C → ℂ, (∀ u, UnitPart u → ∀ y, F (cl u * y) = F y) →
      ∀ r : C, slice (fun y => F y * χ y) r = χ r * slice F 1) ∧
    ∃ p ∈ S, ∃ a : L p, ‖(a : ℚ_[p.val])‖ = 1 ∧ χ (cl (atPlace p a)) ≠ 1 ∧
      (∀ (F B : C → ℂ),
        (∀ u, UnitPart u → ∀ y, F (cl u * y) = F y) →
        (∀ u, UnitPart u → ∀ y, B (cl u * y) = B y) →
        (∀ y, F (cl (atPlace p a) * y) * χ (cl (atPlace p a) * y) * B (cl (atPlace p a) * y) =
          χ (cl (atPlace p a)) * (F y * χ y * B y)) ∧
        ∀ [MeasurableSpace C] [MeasurableMul C] (μ : Measure C) [μ.IsMulLeftInvariant],
          (∫ y, F y * χ y * B y ∂μ) = 0) ∧
      (∀ (W : L p → ℂ) (s : ℂ),
        (∀ b : L p, ‖(b : ℚ_[p.val])‖ = 1 → ∀ y, W (b * y) = W y) →
        ∀ [MeasurableSpace (L p)] [MeasurableMul (L p)] (ν : Measure (L p)) [ν.IsMulLeftInvariant],
          (∫ y, W y * χ (cl (atPlace p y)) * (‖(y : ℚ_[p.val])‖ : ℂ) ^ (s - 1/2) ∂ν) = 0) := by
  sorry

end
end OMA.S_mo_333428
