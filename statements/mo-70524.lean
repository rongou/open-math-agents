import Mathlib

/-!
# Gilbert and Elias bounds for odd-alphabet Lee codes

Source: https://mathoverflow.net/questions/70524

The question asks for a Gilbert-type lower bound and a stronger-than-sphere-packing
upper bound beyond the range in the cited reference. Its parameter `δ` is the
ball radius divided by the block length, so a minimum distance of
`2 * floor (δ * n) + 1` is the target. In particular `δ = 1/2` corresponds
to a minimum distance divided by block length approaching one.

We state the quantitative bounds in finite form, for arbitrary odd alphabets
of size at least three, all positive block lengths, and every positive minimum
distance. The lower inequality is the Gilbert covering bound. For the upper
inequality, the auxiliary ball radius can be chosen freely below the mean
distance scale. Optimizing this radius gives the classical Lee Elias bound.
The asker's questions about references, other techniques, and domino tilings
are contextual and are not additional numerical conjectures.
-/

namespace OMA.S_mo_70524

open scoped BigOperators

/-- A word over the odd alphabet of size `2*k+3`. -/
abbrev Word (k n : ℕ) := Fin n → Fin (2*k+3)

/-- The shortest distance around the cyclic alphabet, summed over coordinates. -/
def leeDist {k n : ℕ} (x y : Word k n) : ℕ :=
  let q := 2*k+3
  ∑ i, min (((x i).val + q - (y i).val) % q) (((y i).val + q - (x i).val) % q)

/-- By translation invariance this is the size of a Lee ball at any center. -/
def ballSize (k n r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Word k n)).filter
    (fun x => leeDist x (fun _ => 0) ≤ r)).card

/-- Every pair of distinct codewords is at Lee distance at least `d`. -/
def separated {k n : ℕ} (d : ℕ) (C : Finset (Word k n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ leeDist x y

/-- Mean distance between two independent uniform symbols of the alphabet. -/
noncomputable def meanDist (k : ℕ) : ℝ := ((k : ℝ)+1)*((k : ℝ)+2) / (2*(k : ℝ)+3)

/-- The odd-alphabet Gilbert lower bound and the finite Lee Elias upper bound. -/
theorem main : ∀ k n d : ℕ, 0 < n → 0 < d →
    (∃ C : Finset (Word k n), separated d C ∧
      (2*k+3)^n ≤ C.card * ballSize k n (d-1)) ∧
    (∀ r : ℕ, ∀ C : Finset (Word k n), separated d C →
      (r : ℝ) ≤ (n : ℝ) * meanDist k →
      (2*(r : ℝ) - (r : ℝ)^2 / ((n : ℝ)*meanDist k)) < (d : ℝ) →
      ((C.card : ℝ) * (ballSize k n r : ℝ)) *
        ((d : ℝ) - (2*(r : ℝ) - (r : ℝ)^2 / ((n : ℝ)*meanDist k))) ≤
        (2*(k : ℝ)+3)^n * (d : ℝ)) := by
  sorry

end OMA.S_mo_70524
