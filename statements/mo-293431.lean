import Mathlib

/-!
# Unbounded ideal generator counts with fixed special fiber

Source: https://mathoverflow.net/questions/293431

Write t, x and y for X₁, X₂ and X₃. Over the rational field, fix
g = t² - x and I₂ = (g). In every dimension m = k + 3, use
f = t² - yt - x, independently of the desired lower bound. The additional
k variables remain free. For each n, the contraction of the constructed
ideal to the coefficient ring is the principal monomial ideal (yxⁿ).
The generator bound fails in three variables and in every higher dimension.
-/

namespace OMA.S_mo_293431

open MvPowerSeries

noncomputable section

abbrev PS (V : Type) := MvPowerSeries V ℚ
abbrev Coeff (k : ℕ) := Option (Option (Fin k))
abbrev Ambient (k : ℕ) := Option (Coeff k)

abbrev t {k : ℕ} : PS (Ambient k) := MvPowerSeries.X none
abbrev x {k : ℕ} : PS (Coeff k) := MvPowerSeries.X none
abbrev y {k : ℕ} : PS (Coeff k) := MvPowerSeries.X (some none)

def someEmb (V : Type) : V ↪ Option V :=
  ⟨some, fun _ _ => Option.some.inj⟩

def keepX (k : ℕ) : Unit ↪ Coeff k :=
  ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩

def keepTX (k : ℕ) : Option Unit ↪ Ambient k :=
  ⟨Option.map (keepX k), by
    intro a b h
    cases a <;> cases b <;> simp_all [keepX]⟩

def includeCoeff (k : ℕ) : PS (Coeff k) →ₐ[ℚ] PS (Ambient k) :=
  rename (someEmb (Coeff k))

def specializeCoeff (k : ℕ) : PS (Coeff k) →ₐ[ℚ] PS Unit :=
  killCompl (keepX k)

def specialize (k : ℕ) : PS (Ambient k) →ₐ[ℚ] PS (Option Unit) :=
  killCompl (keepTX k)

def g : Polynomial (PS Unit) :=
  Polynomial.X ^ 2 - Polynomial.C (MvPowerSeries.X ())

def f (k : ℕ) : Polynomial (PS (Coeff k)) :=
  Polynomial.X ^ 2 - Polynomial.C y * Polynomial.X - Polynomial.C x

def gSeries : PS (Option Unit) :=
  Polynomial.eval₂ (rename (someEmb Unit)).toRingHom (MvPowerSeries.X none) g

def fSeries (k : ℕ) : PS (Ambient k) :=
  Polynomial.eval₂ (includeCoeff k).toRingHom t (f k)

theorem main :
    g.Monic ∧ Irreducible g ∧
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {gSeries})).comp
      (rename (R := ℚ) (someEmb Unit)).toRingHom) ∧
    ∀ k : ℕ,
      (f k).Monic ∧ Irreducible (f k) ∧ (f k).map (specializeCoeff k).toRingHom = g ∧
      Function.Injective ((Ideal.Quotient.mk (Ideal.span {fSeries k})).comp
        (includeCoeff k).toRingHom) ∧
      ∀ n : ℕ, ∃ I : Ideal (PS (Ambient k)),
        fSeries k ∈ I ∧
        I.map (specialize k).toRingHom = Ideal.span {gSeries} ∧
        I.comap (includeCoeff k).toRingHom = Ideal.span {y * x ^ n} ∧
        ∀ S : Finset (PS (Ambient k)), Ideal.span (S : Set (PS (Ambient k))) = I →
          n + 1 ≤ S.card := by sorry

end

end OMA.S_mo_293431
