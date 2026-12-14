import Mathlib

/-!
# A compactly supported weight with different twisted and untwisted Mellin asymptotics

H. A. Helfgott asks whether the Mellin transform of a nonnegative, compactly
supported weight twisted by exp(2πiαx) must be proportional to the ordinary
Mellin transform beyond the stationary point. We work on Re(s) = 1/2 for the
counterexample. The general decay assertion applies on every vertical line of
absolute convergence. The explicit estimate gives the leading boundary term
with a uniform error O(1/t²). The ratio tends to zero along the odd sequence.
On the even sequence the ordinary Mellin transform vanishes exactly.
https://mathoverflow.net/questions/453921
-/
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace OMA.S_mo_453921

def weight (x : ℝ) : ℝ :=
  (Ioc (1:ℝ) 2).indicator (fun v => Real.exp (-(Real.log v)/2)) x
def twist (η:ℝ→ℝ) (α:ℝ) (x:ℝ) : ℂ := (η x:ℂ) * exp (((2*Real.pi*α*x:ℝ):ℂ)*I)
def M (η:ℝ→ℝ) (σ α t:ℝ) : ℂ := mellin (twist η α) ((σ:ℂ)+(t:ℂ)*I)
def twisted (t:ℝ) : ℂ := M weight (1/2) (-1/2) t
def ordinary (t:ℝ) : ℂ := M weight (1/2) 0 t
def frequency (n:ℕ) : ℝ := n*Real.pi/Real.log 2
theorem main :
    (∀ (η:ℝ→ℝ) (σ α:ℝ), MellinConvergent (twist η α) (σ:ℂ) →
        Tendsto (M η σ α) atTop (𝓝 0)) ∧
    (∀ x, 0 ≤ weight x) ∧ HasCompactSupport weight ∧
    (∀ α t:ℝ, MellinConvergent (twist weight α) (1/2+(t:ℂ)*I)) ∧
    (∃ C:ℝ, 0≤C ∧ ∀ t:ℝ,
      ‖((t:ℂ)*I)*(((t:ℂ)*I)*twisted t - (Complex.exp (((t:ℂ)*I)*(Real.log 2:ℝ))+1))‖ ≤ C) ∧
    (∀ t:ℝ, ((t:ℂ)*I)*ordinary t = Complex.exp (((t:ℂ)*I)*(Real.log 2:ℝ)) - 1) ∧
    Tendsto frequency atTop atTop ∧
    (∀ n:ℕ, ordinary (frequency (2*(n+1)))=0) ∧
    Tendsto (fun n:ℕ => ((frequency (2*n):ℂ)*I)*twisted (frequency (2*n))) atTop (𝓝 2) ∧
    (∀ n:ℕ, ((frequency (2*n+1):ℂ)*I)*ordinary (frequency (2*n+1))= -2) ∧
    Tendsto (fun n:ℕ => twisted (frequency (2*n+1))/ordinary (frequency (2*n+1))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_453921
