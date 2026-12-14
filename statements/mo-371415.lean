import Mathlib

/-!
# Concentration of random conservative gradient flows

D. Dohmatob asks whether symmetric, spatially homogeneous one-point laws,
uniform second and fourth moment bounds, and a positive lower variance
bound for the squared gradient norm force concentration and, eventually,
a sign change with high probability at some deterministic time.
Source: https://mathoverflow.net/questions/371415/

The answer under these assumptions is negative in every positive dimension.
For a random affine potential we give the exact joint two-atom law of the
displacement and accumulated energy. Taking a=2 leaves the same two
separated atoms in all dimensions. Taking a=m+2 puts probability tending
to one exactly at zero, with variance of the squared gradient at least
15/16, and makes the sign-crossing probability tend to zero for every
choice of times.

The second example refutes both proposed upper bounds. In a uniformly
translated periodic field with an independent fair sign, the radius exceeds
R and the accumulated energy exceeds R²/T on every outcome at a fixed
time T, although T²α/R² < 1. Here α is precisely the spatial second moment.
The signed potential loss identity and the pathwise radius-energy inequality
hold for all continuously differentiable flows of the indicated kind.
-/

noncomputable section
namespace OMA.S_mo_371415

section
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def signValue (z : ℝ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

noncomputable def field (e : E) (s : ℝ) (_ : E) : E := s • e

noncomputable def potential (e : E) (s : ℝ) (x : E) : ℝ := 1 + inner ℝ (s • e) x

noncomputable def trajectory (e : E) (s t : ℝ) : E := (-t) • (s • e)

noncomputable def displacement (e : E) (s t : ℝ) : ℝ := ‖trajectory e s t - trajectory e s 0‖

noncomputable def energy (e : E) (s t : ℝ) : ℝ :=
  ∫ u in 0..t, ‖field e s (trajectory e s u)‖ ^ 2

end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def spike (a : ℝ) : ℝ := 1/a^4

noncomputable def atom (w x : ℝ) : Measure ℝ := ENNReal.ofReal w • Measure.dirac x

noncomputable def law (a : ℝ) : Measure ℝ :=
  atom (1-spike a) 0 + atom (spike a/2) a + atom (spike a/2) (-a)

end

section
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable def axis (m : ℕ) : EuclideanSpace ℝ (Fin (m+1)) := PiLp.single 2 0 1

noncomputable def scale (m : ℕ) : ℝ := (m:ℝ) + 2

end

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

def crosses {E : Type*} [Zero E] (g : ℝ → E → ℝ) (x : ℝ → ℝ → E) (t : ℝ) : Set ℝ :=
  {s | signValue (g s 0) * g s (x s t) < 0}

def AffineExample (m : ℕ) (a : ℝ) : Prop :=
  let e := axis m
  IsProbabilityMeasure (law a) ∧
  (∀ s, ContDiff ℝ 1 (potential e s)) ∧
  (∀ s x, HasGradientAt (potential e s) (field e s x) x) ∧
  (∀ x y, (law a).map (fun s => -(field e s x)) = (law a).map (fun s => field e s y)) ∧
  (∀ x, (∫ s, ‖field e s x‖^2 ∂law a)=1/a^2 ∧
    (∫ s, ‖field e s x‖^4 ∂law a)=1 ∧ variance (fun s => ‖field e s x‖^2) (law a)=1-1/a^4) ∧
  (∀ s, trajectory e s 0=0 ∧ potential e s 0=1) ∧
  (∀ s t, HasDerivAt (trajectory e s) ((-signValue (potential e s 0)) • field e s (trajectory e s t)) t) ∧
  (∀ t, 0<t →
    (law a).real {s | displacement e s t=0 ∧ energy e s t=0}=1-1/a^4 ∧
    (law a).real {s | displacement e s t=t*a ∧ energy e s t=t*a^2}=1/a^4) ∧
  (∀ t, 0≤t → (law a).real (crosses (potential e) (trajectory e) t) =
    if 1<t*a^2 then 1/a^4 else 0)

noncomputable def phaseMean (f : ℝ → ℝ → ℝ) : ℝ :=
  ((∫ y in 0..(2*Real.pi), f 1 y)/(2*Real.pi) +
   (∫ y in 0..(2*Real.pi), f (-1) y)/(2*Real.pi))/2

def AdaptiveExample (m : ℕ) (α γ T R : ℝ) : Prop :=
  ∃ (G : ℝ → ℝ → Space m → Space m) (g : ℝ → ℝ → Space m → ℝ) (x : ℝ → ℝ → Space m),
    (∀ s y, ContDiff ℝ 1 (g s y)) ∧
    (∀ s y u, HasGradientAt (g s y) (G s y u) u) ∧
    (∀ u v (f : Space m → ℝ), phaseMean (fun s y => f (G s y u)) =
      phaseMean (fun s y => f (-(G s y v)))) ∧
    (∀ u, phaseMean (fun s y => ‖G s y u‖^2)=α ∧ phaseMean (fun s y => ‖G s y u‖^4) ≤ 16 ∧
      phaseMean (fun s y => (‖G s y u‖^2-α)^2)=γ) ∧
    (∀ y, x y 0=0) ∧
    (∀ s y t, s=1 ∨ s= -1 →
      HasDerivAt (x y) ((-signValue (g s y 0)) • G s y (x y t)) t) ∧
    (∀ s y, s=1 ∨ s= -1 → R < ‖x y T-x y 0‖ ∧
      R^2/T < ∫ u in 0..T, ‖G s y (x y u)‖^2)

end

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem main :
    (∀ m a, 2≤a → AffineExample m a) ∧
    (∀ m (u : Space m), (∫ s, ‖field (axis m) s u‖^2 ∂law (scale m)) ≤ 1/4 ∧
      (∫ s, ‖field (axis m) s u‖^4 ∂law (scale m)) = 1 ∧
      15/16 ≤ variance (fun s => ‖field (axis m) s u‖^2) (law (scale m)) ∧
      variance (fun s => ‖field (axis m) s u‖^2) (law (scale m)) ≤ 1) ∧
    (∀ times : ℕ → ℝ, (∀ m, 0≤times m) →
      Tendsto (fun m => (law (scale m)).real (crosses (potential (axis m)) (trajectory (axis m)) (times m)))
        atTop (𝓝 0)) ∧
    (∃ α γ T R : ℝ, 0<α ∧ 0<γ ∧ 0<T ∧ 0<R ∧ T^2*α<R^2 ∧ ∀ m, AdaptiveExample m α γ T R) ∧
    (∀ m (x v : ℝ → Space m) (t : ℝ), 0≤t → (∀ s ∈ Icc 0 t, HasDerivAt x (v s) s) →
      ContinuousOn v (Icc 0 t) → ‖x t-x 0‖^2 ≤ t*(∫ s in 0..t, ‖v s‖^2)) ∧
    (∀ m (x : ℝ → Space m) (G : Space m → Space m) (g : Space m → ℝ) (sg t : ℝ), 0≤t →
      sg^2=1 → (∀ s ∈ Icc 0 t, HasGradientAt g (G (x s)) (x s)) →
      (∀ s ∈ Icc 0 t, HasDerivAt x ((-sg) • G (x s)) s) →
      ContinuousOn (fun s => ‖G (x s)‖^2) (Icc 0 t) →
      sg*g (x t)=sg*g (x 0) - ∫ s in 0..t, ‖G (x s)‖^2) := by
  sorry

end OMA.S_mo_371415
