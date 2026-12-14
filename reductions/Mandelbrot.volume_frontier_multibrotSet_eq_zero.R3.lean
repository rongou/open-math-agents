import FormalConjectures.Wikipedia.Mandelbrot

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3

def H1 : Prop :=
  (∀ n m : ℕ, ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))) →
  ∀ n : ℕ, MeasureTheory.volume (frontier (Mandelbrot.multibrotSet n)) = 0

def H2 : Prop :=
  ∀ n m : ℕ, ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_multibrotSet_eq_zero :=
  fun h1 h2 => h1 h2 _

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3
