import Mathlib

/-!
# Fermat's Last Theorem in the model space of an infinite Blaschke product

MathOverflow question by Ridwane El Mellass, https://mathoverflow.net/questions/396492.
Credit: @evnsnclr

For each infinite Blaschke product u, the question asks whether its model space
contains no triple of complex span dimension greater than one satisfying the
pointwise Fermat equation for a natural exponent greater than two.

The opening sentence specifies the open unit disk and the Hardy space H².
We use the standard Taylor coefficient realization of H² as complex ℓ² with
its usual inner product. Evaluation sums the Taylor series on the open disk.
The Taylor coefficient identification is complex linear and injective, so
the span dimension can be taken on the coefficients. The sentence defining
K_u as the orthogonal complement of uH² is implemented by taking the inner
product against every Hardy vector whose evaluated function is u times a
Hardy function.

The title and the question about infinite Blaschke products specify the
symbol class. We use a sequence of zeros in the disk, counted with
multiplicity, satisfying the Blaschke summability condition. The product
uses the normalized factors, with z as the factor for a zero at the origin,
and allows a common unimodular constant. The product limit is taken in
sequence order at each disk point. Note (1) supplies the strict dimension
and exponent bounds and the pointwise equality of the three powers.

Not stated here: the closing question for arbitrary inner functions is the
broader follow-up. The finite Blaschke case in note (2) is background.

Controls run. For the symbol z³, coefficient inner products of z^j with
z³z^k for 0 ≤ j ≤ 5 and 0 ≤ k ≤ 3 matched the test j = k + 3. At disk
points 0, (1 + i)/4 and −1/2, the two sides of the square identity for
(2z, 1 − z², 1 + z²) agreed to within 10⁻¹⁴. Its coefficient matrix has
determinant −4 in the basis (1, z, z²) of the finite model for z³. This
checks the excluded exponent. At the same points, the 16- and 32-factor products with zeros
a_k = 1 − 2^(-k-1) differed by less than 4.6 × 10⁻⁶. For a = 0, 1/2
and 1/4 + i/2, the individual factor norms at ±1 and ±i agreed with one
to within 10⁻¹⁴.

Ferudun's unrefereed preprint gives a cubic counterexample with an infinite
Blaschke product in Theorem 1.1, https://eulersolve.org/papers/owr-4531-016/.
-/

namespace OMA.S_mo_396492

open Filter
open scoped BigOperators Topology

noncomputable abbrev Disk := Metric.ball (0 : ℂ) 1

noncomputable abbrev Hardy := lp (fun _ : ℕ => ℂ) 2

noncomputable def hardyValue (f : Hardy) (z : Disk) : ℂ :=
  ∑' k : ℕ, f k * (z : ℂ) ^ k

noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  if a = 0 then z else (‖a‖ : ℂ) / a * ((a - z) / (1 - star a * z))

def IsInfiniteBlaschke (u : Disk → ℂ) : Prop :=
  ∃ (c : ℂ) (a : ℕ → Disk),
    ‖c‖ = 1 ∧ Summable (fun k => 1 - ‖(a k : ℂ)‖) ∧
    ∀ z : Disk,
      Tendsto (fun N : ℕ => c * ∏ k ∈ Finset.range N, blaschkeFactor (a k) z)
        atTop (𝓝 (u z))

def InModelSpace (u : Disk → ℂ) (f : Hardy) : Prop :=
  ∀ v : Hardy, (∃ g : Hardy, hardyValue v = u * hardyValue g) → inner ℂ v f = 0

theorem main :
    ∀ (u : Disk → ℂ), IsInfiniteBlaschke u →
      ∀ (n : ℕ), 2 < n →
        ∀ (f g h : Hardy), InModelSpace u f → InModelSpace u g → InModelSpace u h →
          1 < Module.finrank ℂ (Submodule.span ℂ ({f, g, h} : Set Hardy)) →
            ¬ (∀ z : Disk, hardyValue f z ^ n + hardyValue g z ^ n = hardyValue h z ^ n) := by
  sorry

end OMA.S_mo_396492
