import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The original Erdős-Volkmann ring problem

Source: https://mathoverflow.net/questions/397303
Credit: @SpicyTrading

The source fixes the property P: R is a subring of the real line with 0 < dim(R) < 1, where dim is
Hausdorff dimension (defined for arbitrary subsets, with no measurability assumption), and asks:
does ZFC imply that some subset of the real line has P?

Reading taken here. `main` asserts that such a subring exists. Lean with Mathlib includes the axiom
of choice, so a proof of `main` gives a positive answer. The other possible answer, that the
existence cannot be proved in ZFC, is a consistency statement and is not expressed by this file.
By the source, the continuum hypothesis implies `main` (a subfield of every dimension d with
0 < d < 1 then exists), and no Borel subring has the property.

Conventions.
* `dimH` is Mathlib's Hausdorff dimension, with values in `ℝ≥0∞`, for the usual metric on `ℝ`.
* `Subring ℝ` is a subring containing 1. For this existence question that is the same as allowing
  subrings without 1: if `S` is closed under subtraction and multiplication, then `ℤ + S` is a
  subring containing 1 and a countable union of translates of `S`, so it has the same dimension.
* The source also poses a second, related problem (failure of the Marstrand-Mattila projection
  theorem for arbitrary subsets of Euclidean space) and a variant of the present one for subfields.
  Neither is part of `main`.

Related statement already in the catalogue: Erdős Problem 1154 asks for a subring of every
dimension in [0, 1]; `main` follows from it.
-/

namespace OMA.S_mo_397303

theorem main : ∃ R : Subring ℝ, 0 < dimH (R : Set ℝ) ∧ dimH (R : Set ℝ) < 1 := by
  sorry

end OMA.S_mo_397303
