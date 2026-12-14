import Mathlib

/-!
# Morphisms of Spectral Sequences and alternating products

Source: https://mathoverflow.net/questions/117472
Credit: @marcusbuffett

The degreewise isomorphisms alone do not determine the alternating
determinant on the abutment. Take a one-row first page with a copy
of the rational field in every column and multiplication by two on
every entry. If the first differential alternates between identity
and zero, the two choices of parity have the same degreewise maps.
One is acyclic, and the other has a one-dimensional abutment in
degree zero, where the induced map is multiplication by two.
-/

namespace OMA.S_mo_117472

open CategoryTheory CategoryTheory.Limits

abbrev RationalLine := ModuleCat.of ℚ ℚ

noncomputable def alternatingDifferential (start : Bool) (n : ℕ) : RationalLine ⟶ RationalLine :=
  if (n % 2 = 0) = (start = true) then 𝟙 _ else 0

noncomputable def rowComplex (start : Bool) : ChainComplex (ModuleCat ℚ) ℕ :=
  ChainComplex.of (fun _ => RationalLine) (alternatingDifferential start) (by
    intro n
    have hp : (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
    cases start <;> by_cases hn : n % 2 = 0 <;>
      simp [alternatingDifferential, hp, hn])

noncomputable def doubleMap (start : Bool) : rowComplex start ⟶ rowComplex start where
  f _ := (2 : ℚ) • 𝟙 _
  comm' _ _ _ := by simp [Linear.comp_smul, Linear.smul_comp]

theorem main :
  (∀ n : ℕ, (doubleMap false).f n = (doubleMap true).f n ∧ IsIso ((doubleMap true).f n)) ∧
    (∀ n, IsZero ((rowComplex true).homology n)) ∧
    (∀ n, IsZero ((rowComplex false).homology (n + 1))) ∧
    ∃ e : (rowComplex false).homology 0 ≅ RationalLine,
      HomologicalComplex.homologyMap (doubleMap false) 0 ≫ e.hom =
        e.hom ≫ ((2 : ℚ) • 𝟙 RationalLine) := by
  sorry

end OMA.S_mo_117472
