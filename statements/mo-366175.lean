import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# On the difference between Malliavin derivative and Gross–Sobolev derivative

Source: https://mathoverflow.net/questions/366175
Credit: @yhay81

For a cylindrical Wiener functional `F(w) = f(W_{t₁}(w), ..., W_{t_n}(w))` on `C_0([0, 1], ℝ)`,
the Gross–Sobolev directional derivative along a Cameron–Martin path `h ∈ H` (`h(0) = 0`) is
`∇_h F(w) = ∑_{i=1}^n c_i h(t_i)` where `c_i = ∂_i f(W_{t₁}(w), ..., W_{t_n}(w))`, while the
Malliavin derivative is the `L²([0, 1])`-valued process `D_s F(w) = ∑_{i=1}^n c_i 1_{[0, t_i]}(s)`.

We formalize the canonical Riesz isometry identifying `∇F ∈ H` with `DF ∈ L²([0, 1])`:
1. Pairing identity: for every `C¹` Cameron–Martin path `h` with `h(0) = 0`,
   `∑ i, c i * h (t i) = ∫ s in (0 : ℝ)..1, (∑ i, (Icc 0 (t i)).indicator (fun _ => c i) s) * h' s`.
2. Cameron–Martin / `L²([0, 1])` norm isometry:
   `∫ s in (0 : ℝ)..1, (∑ i, (Icc 0 (t i)).indicator (fun _ => c i) s) ^ 2 = ∑ i, ∑ j, c i * c j * min (t i) (t j)`.
-/

namespace OMA.S_mo_366175

open Set

theorem main :
    ∀ (n : ℕ) (t c : Fin n → ℝ),
      (∀ i : Fin n, t i ∈ Icc (0 : ℝ) 1) →
      (∀ (h h' : ℝ → ℝ),
        h 0 = 0 →
        ContinuousOn h' (Icc (0 : ℝ) 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' s) s) →
        (∑ i : Fin n, c i * h (t i)) =
          ∫ s in (0 : ℝ)..1,
            (∑ i : Fin n, (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s) * h' s) ∧
      (∫ s in (0 : ℝ)..1,
        (∑ i : Fin n, (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * min (t i) (t j) := by
  sorry

end OMA.S_mo_366175
