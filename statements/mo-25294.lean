import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# MathOverflow 25294
Source: https://mathoverflow.net/questions/25294
Credit: @agi2029

Scope. A discretized model of the diffusion dX = -U'(X) dt + dW with a fixed start and a
fixed end point: Euler-Gaussian steps between the sites of a finite grid, with positive
quadrature weights `vol`. `back` are the backward weights (they approximate the transition
densities to the endpoint on the grid, a grid version of the h-transform), `kernelB` is the
sampling step (step weight times remaining backward weight, normalized) and `draw` is the
sampler built from it. The theorem: the backward weights are positive, every sampling row is
a probability vector, the sum over all grid paths equals the backward weight, and for every
functional of the interior path the expected value under the sampler equals the normalized
path sum, for every number n of interior times. So the discretized model needs no mixing and
no whole-path rejection.
Not proved: any continuum limit or bound on the grid size, and the cost of the method
(about n m^2 operations for the table and n m per draw with m sites, argued on paper).
-/

namespace OMA.S_mo_25294

/- Finite spatial mesh. The terminal factor is the last step to the
   prescribed endpoint. n counts free interior samples. -/
variable {S : Type} [Fintype S]

noncomputable def back (w : S → S → ℝ) (g : S → ℝ) : ℕ → S → ℝ
  | 0, x => g x
  | n+1, x => ∑ y, w x y * back w g n y

noncomputable def kernelB (w : S → S → ℝ) (g : S → ℝ) (n : ℕ) (x y : S) :=
  w x y * back w g n y / back w g (n+1) x

noncomputable def pathSum (w : S → S → ℝ) (g : S → ℝ) :
    ℕ → S → (List S → ℝ) → ℝ
  | 0, x, f => g x * f []
  | n+1, x, f => ∑ y, w x y * pathSum w g n y (fun l => f (y::l))

noncomputable def draw (w : S → S → ℝ) (g : S → ℝ) :
    ℕ → S → (List S → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, x, f => ∑ y, kernelB w g n x y * draw w g n y (fun l => f (y::l))

/- Gaussian Euler step with unit diffusion, evaluated on grid sites.
   The row normalization constant is common to all paths. -/
noncomputable def edge (h : ℝ) (U' : ℝ → ℝ) (x y : ℝ) :=
  Real.exp (-((y-x+h*U' x)^2)/(2*h))

theorem main : ∀ (S : Type) [Fintype S] [Nonempty S] (site : S → ℝ)
    (vol : S → ℝ), (∀ i, 0 < vol i) → ∀ (h : ℝ), 0 < h →
    ∀ (U' : ℝ → ℝ) (endpoint : ℝ),
    let w := fun i j => vol j * edge h U' (site i) (site j)
    let g := fun i => edge h U' (site i) endpoint
    ∀ (n : ℕ) (x : S),
    0 < back w g n x ∧ (∀ y, 0 < kernelB w g n x y) ∧
    (∑ y, kernelB w g n x y) = 1 ∧
    pathSum w g n x (fun _ => 1) = back w g n x ∧
    ∀ f, draw w g n x f = pathSum w g n x f / back w g n x := by
  sorry

end OMA.S_mo_25294
