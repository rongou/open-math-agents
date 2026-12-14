import Mathlib

/-! # Interesting algebraic geometry over large fields?
Source: https://mathoverflow.net/questions/334336
-/

open Polynomial Cardinal
universe u
namespace OMA.S_mo_334336

/-- The Zariski affine line over every large algebraically closed characteristic-zero field
admits a Zariski-dense family of more than continuum many distinct closed points,
whereas over the complex numbers it does not. -/
theorem main :
    (∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K], 𝔠 < #K →
      ∃ (I : Type u) (f : I ↪ PrimeSpectrum K[X]),
        𝔠 < #I ∧ Dense (Set.range f) ∧ ∀ i, IsClosed ({f i} : Set (PrimeSpectrum K[X]))) ∧
    ¬ (∃ (I : Type u) (f : I ↪ PrimeSpectrum ℂ[X]),
      𝔠 < #I ∧ Dense (Set.range f) ∧ ∀ i, IsClosed ({f i} : Set (PrimeSpectrum ℂ[X]))) := by sorry

end OMA.S_mo_334336
