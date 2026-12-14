import Mathlib

/-!
# Point counts and a zeta function for a restricted Artin–Schreier equation

Source: https://mathoverflow.net/questions/88830
Credit: Heinrich (MathOverflow question).

For y^p − y = f(x) over a finite field of size p^r, the fiber over x has p
points exactly when the absolute trace of f(x) vanishes. Applying the
same formula to all x and to the image of g gives the two counts. It also
gives each extension-field count after extending coefficients to that field.

For any sequence N of counts over extensions of positive degree, indexed
so N 0 is the degree-one count, its point-counting zeta series is defined
by Z(0) = 1 and Z' = Z · ∑ N(n) X^n. For odd p, the example f = 0 and
g = X² has p(q^m + 1)/2 points over the extension of degree m of the
base field of size q. The square of its zeta series is the reciprocal of
((1 − X)(1 − qX))^p.
-/

namespace OMA.S_mo_88830

def absoluteTrace {F : Type} [Field F] (p r : ℕ) (a : F) : F :=
  ∑ i ∈ Finset.range r, a ^ (p ^ i)

noncomputable def pointCount {F : Type} [Field F] (p : ℕ)
    (f : Polynomial F) (S : Set F) : ℕ :=
  Nat.card {xy : F × F // xy.1 ∈ S ∧ xy.2 ^ p - xy.2 = f.eval xy.1}

def IsZeta (N : ℕ → ℕ) (Z : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff Z = 1 ∧
    PowerSeries.derivative ℚ Z = PowerSeries.mk (fun j => (N j : ℚ)) * Z

theorem main :
    (∀ (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
      Nat.Prime p → Fintype.card F = p ^ r →
      ∀ (f : Polynomial F) (S : Set F),
        pointCount p f S =
          p * Nat.card {x : F // x ∈ S ∧ absoluteTrace p r (f.eval x) = 0}) ∧
    (∀ (p r : ℕ) (F : Type) [Field F] [Fintype F] [CharP F p],
      Nat.Prime p → p ≠ 2 → Fintype.card F = p ^ r →
      pointCount p (0 : Polynomial F) (Set.range fun x : F => x ^ 2) =
        p * ((p ^ r + 1) / 2)) ∧
    (∀ N : ℕ → ℕ, ∃! Z : PowerSeries ℚ, IsZeta N Z) ∧
    (∀ p r : ℕ, Nat.Prime p → p ≠ 2 →
      ∀ Z : PowerSeries ℚ,
        IsZeta (fun n => p * (((p ^ r) ^ (n + 1) + 1) / 2)) Z →
        ((1 - PowerSeries.X) *
          (1 - PowerSeries.C ((p ^ r : ℕ) : ℚ) * PowerSeries.X)) ^ p * Z ^ 2 = 1) := by
  sorry

end OMA.S_mo_88830
