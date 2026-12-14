import OMAReductions.R_mo_324112_R1
/-! Exact scalar coordinate minimization by the fundamental theorem of calculus.
Credit: @RGerhardt-Pressmind. -/
open OMA.R_mo_324112_R1 MeasureTheory Filter
theorem OMA.solution : OMA.R_mo_324112_R1.H3 := by
  intro f u a mono cont
  constructor
  · intro eq s
    by_cases h : u ≤ s
    · exact intervalIntegral.integral_nonneg h fun x hx => sub_nonneg.mpr (eq ▸ mono hx.1)
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg h' fun x hx => by have := mono hx.2; linarith
  · intro hm
    have hmin : IsLocalMin (fun s => ∫ x in u..s, f x-a) u :=
      Filter.Eventually.of_forall (fun s => by simpa using hm s)
    exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero ((cont.sub continuous_const).integral_hasStrictDerivAt u u).hasDerivAt)

