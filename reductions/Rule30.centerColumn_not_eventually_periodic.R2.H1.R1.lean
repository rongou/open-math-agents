import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2

-- Reduction Rule30.centerColumn_not_eventually_periodic.R2.H1.R1 of step Rule30.centerColumn_not_eventually_periodic.R2.H1
-- Credit: @EN1AK

/-!
# White-defect alternative for the adjacent-black case

Under the counterfactual assumption that the black-time law is never hit, call a time `u`
a *white defect* if `w u = false` but the first column differs from its translate by the
wall period `p`.  The finite-support/front argument shows that such defects occur arbitrarily
late (`H2`).  The remaining adjacent-black ingredient is precisely the opposite estimate
(`H1`): after some finite time, a black pair forces every white defect to vanish.  These two
statements immediately rule out a counterexample.

Separating the two assertions avoids folding the already understood front propagation into
the remaining black-pair calculation.  `H2` needs only one black time; the stronger hypothesis
of two consecutive black times is used only where it is needed, in `H1`.
-/

namespace OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1

/-- In a trajectory avoiding the black-time law, adjacent black wall cells eventually eliminate
all white-wall disagreements between the first column and its `p`-time translate. -/
def H1 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true ∧ w (t + 1) = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∃ T, ∀ u, T ≤ u → w u = false → X (u + p) 0 = X u 0

/-- In a trajectory avoiding the black-time law, one black wall cell and finite initial support
produce white-wall disagreements between the first column and its `p`-time translate arbitrarily
late.  This is the finite-support/front half of the argument. -/
def H2 : Prop :=
  ∀ (w : ℕ → Bool) (X : ℕ → ℕ → Bool) (p : ℕ), 0 < p →
    (∀ t, w (t + p) = w t) →
    (∃ t, w t = true) →
    (∃ K, ∀ j, K ≤ j → X 0 j = false) →
    (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) →
    (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) →
    (∀ t, w t = true → X t 0 ≠ w (t + 1)) →
    ∀ T, ∃ u, T ≤ u ∧ w u = false ∧ X (u + p) 0 ≠ X u 0

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_not_eventually_periodic_R2.H1 := by
  intro hpair hfront w X p hp hperiodic hblackpair hfinite hwall hstep
  by_contra hno
  have havoid : ∀ t, w t = true → X t 0 ≠ w (t + 1) := by
    intro t ht he
    exact hno ⟨t, ht, he⟩
  obtain ⟨T, hT⟩ := hpair w X p hp hperiodic hblackpair hfinite hwall hstep havoid
  have hblack : ∃ t, w t = true := by
    obtain ⟨t, ht, _⟩ := hblackpair
    exact ⟨t, ht⟩
  obtain ⟨u, hu, hwhite, hdefect⟩ :=
    hfront w X p hp hperiodic hblack hfinite hwall hstep havoid T
  exact hdefect (hT u hu hwhite)

end OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1
