import Mathlib

/-!
# Is the BMO–Hardy duality isometric?

Source: https://mathoverflow.net/questions/188376
Asked by Paul-Benjamin.
Credit: @evnsnclr

For each positive dimension and each finite exponent p > 1, does the
Fefferman–Stein pairing give a linear isometric isomorphism from BMO modulo
constants with its oscillation norm of conjugate exponent to the continuous
dual of the Hardy space with its p-atomic norm?

The first paragraph specifies Lebesgue measure and nondegenerate axis-parallel
cubes in Euclidean space. We take n positive and use closed cubes of positive
side length. Their boundaries have measure zero. For atoms we use L¹ classes
vanishing almost everywhere off their cube, which admit representatives with
support in that closed cube. The displayed definition of the Hardy space
places the series in L¹, so we use convergence in L¹ and absolutely summable
complex coefficients. The displayed infimum gives the Hardy norm.

The atom definition specifies complex-valued functions. We use the complex
Hardy space and its complex-linear dual, with complex-valued BMO modulo
almost everywhere constant functions. This reads the notation BMO/ℝ in the
Fefferman–Stein sentence as the quotient by constants in the corresponding
scalar field. We encode that quotient on representatives by specifying
exactly when two representatives have the same image. The title refers to
the isomorphism of the duality theorem, so we require the map to agree
with integration of the product on atoms. Its values on the Hardy space
are continuous linear functionals with the usual operator norm. The final
paragraph specifies finite p > 1 and the mean-centered oscillation norm
with exponent p′ = p/(p−1).

Numerical controls used the indicator of a coordinate half-space in dimension
two. In a cube where the indicator is one on a fraction t, we compared the
q-th powers of the mean-centered oscillation and the deviation from 1/2.
For q = 2 and t = 1/2 both were 1/4. For q = 4 and t = 1/4 they were 21/256
and 1/16, respectively. The deviation from 1/2 bounds the pairing on the
p-atoms by 1/2, since each atom has integral zero and L¹ norm at most one.
-/

namespace OMA.S_mo_188376

open MeasureTheory
open scoped ENNReal

abbrev Point (n : ℕ) := Fin n → ℝ

structure Cube (n : ℕ) where
  lower : Point n
  side : ℝ
  side_pos : 0 < side

def Cube.carrier {n : ℕ} (Q : Cube n) : Set (Point n) :=
  Set.Icc Q.lower (fun i => Q.lower i + Q.side)

noncomputable def cubeMean {n : ℕ} (Q : Cube n) (b : Point n → ℂ) : ℂ :=
  (volume Q.carrier).toReal⁻¹ • ∫ x in Q.carrier, b x ∂volume

noncomputable def oscillationNorm {n : ℕ} (q : ℝ) (b : Point n → ℂ) : ℝ≥0∞ :=
  ⨆ Q : Cube n,
    ((volume Q.carrier)⁻¹ *
      ∫⁻ x in Q.carrier, (‖b x - cubeMean Q b‖ₑ) ^ q ∂volume) ^ (1 / q)

def BMO (n : ℕ) :=
  {b : Point n → ℂ // LocallyIntegrable b volume ∧ oscillationNorm 1 b < ∞}

def SameBMOClass {n : ℕ} (b d : BMO n) : Prop :=
  ∃ c : ℂ, ∀ᵐ x ∂(volume : Measure (Point n)), b.val x = d.val x + c

noncomputable abbrev IntegrableClass (n : ℕ) := Lp ℂ 1 (volume : Measure (Point n))

def IsAtom {n : ℕ} (p : ℝ) (a : IntegrableClass n) : Prop :=
  ∃ Q : Cube n,
    (∀ᵐ x ∂(volume : Measure (Point n)), x ∉ Q.carrier → a x = 0) ∧
    eLpNorm a (ENNReal.ofReal p) volume ≤ (volume Q.carrier) ^ (1 / p - 1) ∧
    (∫ x, a x ∂volume) = 0

def AtomicExpansion {n : ℕ} (p : ℝ) (f : IntegrableClass n)
    (coeff : ℕ → ℂ) (atoms : ℕ → IntegrableClass n) : Prop :=
  Summable (fun j => ‖coeff j‖) ∧
    (∀ j, IsAtom p (atoms j)) ∧
    HasSum (fun j => coeff j • atoms j) f

def Hardy (n : ℕ) (p : ℝ) :=
  {f : IntegrableClass n // ∃ coeff atoms, AtomicExpansion p f coeff atoms}

noncomputable def hardyNorm {n : ℕ} {p : ℝ} (f : Hardy n p) : ℝ :=
  sInf {cost : ℝ | ∃ coeff atoms, AtomicExpansion p f.val coeff atoms ∧
    cost = ∑' j, ‖coeff j‖}

def HardyDual (n : ℕ) (p : ℝ) :=
  {F : Hardy n p → ℂ //
    (∀ (c : ℂ) (f g h : Hardy n p), h.val = c • f.val + g.val →
      F h = c * F f + F g) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖F f‖ ≤ C * hardyNorm f}

noncomputable def dualNorm {n : ℕ} {p : ℝ} (F : HardyDual n p) : ℝ :=
  sSup {r : ℝ | ∃ f : Hardy n p, hardyNorm f ≤ 1 ∧ r = ‖F.val f‖}

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ p : ℝ, 1 < p →
      ∃ T : BMO n → HardyDual n p,
        Function.Surjective T ∧
        (∀ b d, T b = T d ↔ SameBMOClass b d) ∧
        (∀ (c : ℂ) (b d e : BMO n),
          (∀ᵐ x ∂(volume : Measure (Point n)), e.val x = c * b.val x + d.val x) →
          ∀ f, (T e).val f = c * (T b).val f + (T d).val f) ∧
        (∀ (b : BMO n) (a : Hardy n p), IsAtom p a.val →
          (T b).val a = ∫ x, b.val x * a.val x ∂volume) ∧
        (∀ b, ENNReal.ofReal (dualNorm (T b)) = oscillationNorm (p / (p - 1)) b.val) := by
  sorry

end OMA.S_mo_188376
