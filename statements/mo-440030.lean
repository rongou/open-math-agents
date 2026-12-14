import Mathlib

/-!
# Integral Hodge criterion for the complementary elliptic curve isogeny

Source: https://mathoverflow.net/questions/440030 (CC BY-SA).

Use the period presentation of a complex abelian surface. The dual of the
space of holomorphic one-forms has two coordinates along the Lie lines of
the chosen complementary elliptic curves. The period lattice L is integral
H₁ embedded by integration in this dual space. Thus the surface is ℂ²/L,
and the two elliptic curves have the periods on the respective axes.
No rectangular splitting of L is assumed. The two axes record the chosen
sub-Hodge structures; the abstract complex space of forms alone does not
specify the isogeny.

Rank here means the degree of the addition isogeny, i.e. the size of its
kernel over ℂ. We also recover the entire kernel as a group. The criterion
uses only the index in integral homology of the sum of the two integral
Hodge sublattices. The calculation works for every additive subgroup,
so discreteness, cocompactness and polarizability are unnecessary for
the group identity. For an isogeny the kernel is finite.
-/

namespace OMA.S_mo_440030
noncomputable section

variable (L : AddSubgroup (ℂ × ℂ))

/-- Integral periods on the first Hodge line. -/
def P := L.comap (AddMonoidHom.inl ℂ ℂ)

/-- Integral periods on the second Hodge line. -/
def Q := L.comap (AddMonoidHom.inr ℂ ℂ)

/-- The sum of the two axis lattices, viewed inside the period lattice. -/
def splitPeriods := ((P L).prod (Q L)).comap L.subtype

/-- The map from a line modulo its periods into the surface. -/
def axis (i : ℂ →+ ℂ × ℂ) : (ℂ ⧸ L.comap i) →+ ((ℂ × ℂ) ⧸ L) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' L).comp i)
    (fun x hx => (QuotientAddGroup.eq_zero_iff (N := L) (i x)).2 hx)

/-- Addition of the points on the two elliptic curves. -/
def addition : (ℂ ⧸ P L) × (ℂ ⧸ Q L) →+ ((ℂ × ℂ) ⧸ L) :=
  (axis L (AddMonoidHom.inl ℂ ℂ)).coprod (axis L (AddMonoidHom.inr ℂ ℂ))

/-- The kernel is the integral Hodge lattice quotient, and its order is
exactly the corresponding index. -/
theorem main :
    Function.Surjective (addition L) ∧
    Nonempty ((addition L).ker ≃+ (L ⧸ splitPeriods L)) ∧
    ∀ d : ℕ, Nat.card (addition L).ker = d ↔ (splitPeriods L).index = d := by sorry

end
end OMA.S_mo_440030
