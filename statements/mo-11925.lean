import Mathlib

/-! # Mathematical modeling - how to calculate the displacement at any point in a membrane
https://mathoverflow.net/questions/11925

The source asks for displacement from a point force while specifying neither
initial displacement nor initial velocity.  This formalization makes the
standard square-membrane model explicit: the edges are fixed, the wave speed
is `sqrt (T/ρ)`, and `W` is the time primitive of the point-force history.
The modal equations encode the point load (whose sine-series coefficients are
`4/π² * phi i a b`).  The question's listed data therefore mean an admissible
response in this model, with no initial data imposed.  The theorem says that
those data do not determine a displacement: a nonzero normal mode can be
added without changing either the forcing or the fixed-edge condition. -/
namespace OMA.S_mo_11925
open Real
abbrev Index := ℕ × ℕ
noncomputable def phi (i : Index) (x y : ℝ) := sin (((i.1 : ℝ) + 1)*x) * sin (((i.2 : ℝ) + 1)*y)
def eigen (i : Index) : ℝ := ((i.1 : ℝ)+1)^2 + ((i.2 : ℝ)+1)^2

def Response (T ρ a b : ℝ) (W : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ q v : Index → ℝ → ℝ,
    (∀ i t, HasDerivAt (q i) (v i t) t ∧
      HasDerivAt (fun s => v i s - (4 / (π^2*ρ) * phi i a b) * W s)
        (-(T/ρ) * eigen i * q i t) t) ∧
    (∀ x ∈ Set.Icc 0 π, ∀ y ∈ Set.Icc 0 π, ∀ t,
      HasSum (fun i => q i t * phi i x y) (u x y t)) ∧
    (∀ y t, u 0 y t = 0 ∧ u π y t = 0) ∧
    (∀ x t, u x 0 t = 0 ∧ u x π t = 0)

theorem main : ∀ (T ρ a b x y t : ℝ) (W : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ),
  0 < T → 0 < ρ → a ∈ Set.Ioo 0 π → b ∈ Set.Ioo 0 π → x ∈ Set.Ioo 0 π → y ∈ Set.Ioo 0 π →
  (x,y) ≠ (a,b) → Response T ρ a b W u →
  ∃ u', Response T ρ a b W u' ∧ u' x y t ≠ u x y t := by sorry
end OMA.S_mo_11925
