import Mathlib

namespace OMA.S_mo_396838

/-- Cartan decomposition for the loop group of GL₂(ℂ):
Every element of `GL₂(ℂ((t)))` lies in a unique double coset of `GL₂(ℂ[[t]])`
represented by a dominant coweight `diag(t^a, t^b)` with `a ≥ b`. -/
theorem main :
    ∀ g : Matrix.GeneralLinearGroup (Fin 2) (LaurentSeries ℂ),
      ∃! p : {p : ℤ × ℤ // p.1 ≥ p.2},
        ∃ u v : Matrix.GeneralLinearGroup (Fin 2) (PowerSeries ℂ),
          g.val =
            u.val.map (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) *
            Matrix.diagonal
              ![(algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X) ^ p.1.1,
                (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X) ^ p.1.2] *
            v.val.map (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)) := by
  sorry

end OMA.S_mo_396838
