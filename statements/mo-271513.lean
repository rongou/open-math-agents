import Mathlib

/-!
# A sharp frequency restriction inequality for Hilbert transforms along curves

Carbery and Pérez discuss the planar singular integral along the curve
(x−t,v−S(x,x−t)) and its one-dimensional oscillatory operators. The
question asks for the reverse L² bound, for the Lᵖ restriction bound at
each real frequency, and for its connection with de Leeuw's theorem.

The truncated integrals below are the original operators after the change
of variable y=x−t. An operator represents the principal values if its
values on compactly supported smooth inputs agree almost everywhere with
the limits of truncations at radii 1/(n+1). A principal value through all
positive radii necessarily has this property.

For each finite p≥1, localize the input and output horizontal variables.
Continuity of S on their compact product bounds the vertical shift by B.
Modulate the input in the vertical variable and multiply by a smooth
cutoff equal to one on [−r−B,r+B] and supported in [−r−B−1,r+B+1].
On the inner rectangle the truncated planar integral equals the truncated
line integral times a unit phase, for every radius. Its area comparison
has loss (r+B+1)/r at the level of p-th powers. Sending r to infinity,
then exhausting the horizontal line, gives constant one. The proof also
handles a measurable candidate principal value before its integrability
is known by truncation and Fatou's lemma. Density gives the operator norm
bound for each frequency.

For p=2 the fibre intertwining identity and Plancherel isometry supplied
in the question are stated explicitly as hypotheses for the other
direction. In those coordinates the planar norm is bounded by the
supremum of the fibre norms. Together the two directions give equality.
The classical de Leeuw restriction theorem restricts a continuous
Euclidean Fourier multiplier to a subspace with preservation of the
norm bound. Here S can depend on horizontal position, and vertical
modulation gives the corresponding restriction argument directly.

Source: https://mathoverflow.net/questions/271513/an-identity-of-operator-norms-and-de-leeuws-theorem
A. Carbery and S. Pérez, Maximal Functions and Hilbert Transforms Along
Variable Flat Curves, Mathematical Research Letters 6 (1999), pp. 237–249, p. 238.
K. de Leeuw, On Lp Multipliers, Annals of Mathematics 81 (1965), 364–379,
https://doi.org/10.2307/1970621.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OMA.S_mo_271513

abbrev Plane := ℝ × ℝ

def phase (a v : ℝ) : ℂ := Complex.exp ((a*v:ℝ) * Complex.I)

def truncLine (S : Plane → ℝ) (a ε : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∫ y in {y : ℝ | ε ≤ |x-y|}, phase a (S (x,y)) * (x-y:ℝ)⁻¹ * f y

def truncPlane (S : Plane → ℝ) (ε : ℝ) (F : Plane → ℂ) (z : Plane) :=
  ∫ y in {y : ℝ | ε ≤ |z.1-y|}, ((z.1-y:ℝ)⁻¹:ℂ) * F (y,z.2-S (z.1,y))

abbrev LineLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure ℝ)

abbrev PlaneLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure Plane)

def RepresentsLine {p : ℝ≥0∞} [Fact (1≤p)] (S : Plane → ℝ) (a : ℝ) (T : LineLp p →L[ℂ] LineLp p) :=
  ∀ (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f),
    ∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop
      (𝓝 (T ((fc.continuous.memLp_of_hasCompactSupport fs).toLp f) x))

def RepresentsPlane {p : ℝ≥0∞} [Fact (1≤p)] (S : Plane → ℝ) (H : PlaneLp p →L[ℂ] PlaneLp p) :=
  ∀ (F : Plane → ℂ) (Fc : ContDiff ℝ ∞ F) (Fs : HasCompactSupport F),
    ∀ᵐ z, Tendsto (fun n : ℕ => truncPlane S ((n:ℝ)+1)⁻¹ F z) atTop
      (𝓝 (H ((Fc.continuous.memLp_of_hasCompactSupport Fs).toLp F) z))

abbrev FibreLp := Lp (LineLp 2) 2 (volume : Measure ℝ)

theorem main :
    (∀ (p : ℝ≥0∞) [Fact (1≤p)], p≠⊤ → ∀ (S : Plane → ℝ), Continuous S → ∀ a
      (H : PlaneLp p →L[ℂ] PlaneLp p), RepresentsPlane S H →
      ∀ (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f)
        (g : ℝ → ℂ), AEStronglyMeasurable g volume →
        (∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop (𝓝 (g x))) →
        MemLp g p volume ∧ eLpNorm g p volume ≤ ENNReal.ofReal (‖H‖*‖(fc.continuous.memLp_of_hasCompactSupport fs (p:=p) (μ:=volume)).toLp f‖)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1≤p)], p≠⊤ → ∀ (S : Plane → ℝ), Continuous S →
      ∀ (T : ℝ → LineLp p →L[ℂ] LineLp p) (H : PlaneLp p →L[ℂ] PlaneLp p),
      (∀ a, RepresentsLine S a (T a)) → RepresentsPlane S H → ∀ a, ‖T a‖ ≤ ‖H‖) ∧
    (∀ (S : Plane → ℝ), Continuous S → ∀ (T : ℝ → LineLp 2 →L[ℂ] LineLp 2)
      (H : PlaneLp 2 →L[ℂ] PlaneLp 2), (∀ a, RepresentsLine S a (T a)) → RepresentsPlane S H →
      ∀ U : PlaneLp 2 →ₗᵢ[ℂ] FibreLp, (∀ F, ∀ᵐ a, U (H F) a = T a (U F a)) →
        sSup (range (fun a => ‖T a‖)) = ‖H‖) := by
  sorry

end OMA.S_mo_271513
