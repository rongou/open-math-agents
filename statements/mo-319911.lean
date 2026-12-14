import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Absolute summability of Fourier coefficients implies square-summability and uniform convergence

Source: https://mathoverflow.net/questions/319911 (comments on the question)

Comments on the question note that for a continuous function on the circle (and analogously
on `𝔸 / k`), if its Fourier coefficients are absolutely summable (`∑ |c_n| < ∞`), then
they are square-summable (`∑ |c_n|² < ∞`) and the Fourier series converges uniformly to the
function everywhere.

We formalize this for any period `T > 0` and any continuous function `f : C(AddCircle T, ℂ)`
whose Fourier coefficients satisfy `Summable (fun n : ℤ => ‖fourierCoeff f n‖)`:
1. `Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2)`.
2. The finite partial sums `s ↦ (fun x => ∑ n ∈ s, fourierCoeff f n • fourier n x)`
   converge uniformly to `f` along `Filter.atTop` (`TendstoUniformly`).

Conventions: `AddCircle T`, `fourierCoeff`, `fourier`, and `TendstoUniformly` from Mathlib.

Credit: @yhay81

Not stated: adelic Eisenstein series for `GL₂`, characters of `𝔸 / k`, and Bump's
Chapter 3.7 adelic Fourier expansion.
-/

namespace OMA.S_mo_319911

theorem main :
    ∀ (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ)),
      Summable (fun n : ℤ => ‖fourierCoeff f n‖) →
      Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      TendstoUniformly
        (fun s : Finset ℤ => fun x : AddCircle T => ∑ n ∈ s, fourierCoeff f n • fourier n x)
        f Filter.atTop := by
  sorry

end OMA.S_mo_319911
