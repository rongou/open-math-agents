import Mathlib

/-!
# A criterion for the graded piece to equal the global sections

Source: https://mathoverflow.net/questions/72739
Asked by Charles Staats.
Credit: @evnsnclr

Over an infinite field, assume the graded module has the bounded finite presentation
in hypothesis 1 and the sequence of linear forms in hypothesis 2. For each k at
least m + 1, restriction induces a bijection from the degree k part of the module
to the global sections of its associated sheaf twisted by k.

The source writes x₀ through xₙ, so the variables are indexed by Fin (n + 1)
with n any natural number. Its graded module and twists have the usual integer
degrees. An additive direct sum decomposition with degree-compatible polynomial action
represents the grading. In hypothesis 1, the degrees of the free basis vectors
are the generator degrees, and the homogeneous vectors spanning the kernel of
the presentation map are the relations. In hypothesis 2, Fin j enumerates the
forms from first to last with zero-based indices. Equality of the product in
degree m + 1 is expressed by a sum with one degree m coefficient in M for each
form. Injectivity on a successive quotient is expressed by the kernel condition
on degree m + 1 representatives modulo the previous forms.

The source uses the associated sheaf on projective space. Its twisted global
sections are represented by their compatible restrictions to the standard opens
D₊(xᵢ). Each restriction is an element of the localization at xᵢ represented by
uᵢ / xᵢ ^ t, with numerator in degree k + t, as required by the twist.
The finite cover allows one common denominator exponent t. The overlap
condition is equality after clearing denominators and multiplying by a power of
xᵢ * xⱼ. The natural map sends x to the family of fractions x / 1.
It is linear for the section operations inherited from the localized modules,
so bijectivity expresses the isomorphism in the question.

Not stated here: The preference for an elementary proof concerns the method
of proving the displayed theorem. The stronger regularity characterization
mentioned in the question is outside that theorem.

Controls over ℚ: In each of the first three degrees k starting at m + 1, and
for denominator exponents 0 through 3, rational matrix ranks compared the
dimension of Mₖ with the dimension of the overlap kernel and the rank of the
restriction map. All three agreed for S = ℚ[x,y] with M = S and m = 0, for
M = S/(x²) and m = 1, and for M = S/(x,y) and m = 0 with the empty sequence.
They also agreed on the one-chart case ℚ[x] with a free generator in degree −2
and m = −2. The presentation bounds and linear-form tests were checked in each case.
-/

namespace OMA.S_mo_72739

open scoped BigOperators

abbrev S (K : Type*) [Field K] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) K

variable {K : Type*} [Field K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (S K n) M]

/-- A finite presentation by free generators of degrees e i, with homogeneous relations. -/
def BoundedPresentation (G : ℤ → AddSubgroup M) (m : ℤ) : Prop :=
  ∃ (a b : ℕ) (e : Fin a → ℤ) (d : Fin b → ℤ)
    (p : (Fin a → S K n) →ₗ[S K n] M) (r : Fin b → Fin a → S K n),
    Function.Surjective p ∧
    (∀ i, e i ≤ m ∧ p (Pi.single i 1) ∈ G (e i)) ∧
    (∀ l, d l ≤ m + 1 ∧ ∀ i (v : Fin (n + 1) →₀ ℕ),
      MvPolynomial.coeff v (r l i) ≠ 0 → (v.sum fun _ x => x : ℕ) + e i = d l) ∧
    LinearMap.ker p = Submodule.span (S K n) (Set.range r)

/-- The submodule obtained by multiplying M by the forms preceding i. -/
noncomputable def PreviousMultiples {j : ℕ} (h : Fin j → S K n) (i : Fin j) :
    Submodule (S K n) M :=
  ⨆ a : {a : Fin j // a < i}, LinearMap.range (LinearMap.lsmul (S K n) M (h a))

/-- The sequence of linear forms and both tests in hypothesis 2. -/
def LinearFormCriterion (G : ℤ → AddSubgroup M) (m : ℤ) : Prop :=
  ∃ (j : ℕ) (h : Fin j → S K n),
    (∀ i, (h i).IsHomogeneous 1) ∧
    (∀ y : M, y ∈ G (m + 1) ↔
      ∃ u : Fin j → G m, y = ∑ i, h i • (u i : M)) ∧
    ∀ (i : Fin j) (y : M), y ∈ G (m + 1) →
      h i • y ∈ PreviousMultiples h i → y ∈ PreviousMultiples h i

noncomputable abbrev coord (i : Fin (n + 1)) : S K n := MvPolynomial.X i

noncomputable abbrev coordPower (i : Fin (n + 1)) (t : ℕ) :
    Submonoid.powers (coord (K := K) i) :=
  ⟨coord i ^ t, ⟨t, rfl⟩⟩

/-- Sections of the degree k twist, given on the standard projective affine cover. -/
def GlobalSections (G : ℤ → AddSubgroup M) (k : ℤ) :=
  {s : (i : Fin (n + 1)) → LocalizedModule (Submonoid.powers (coord (K := K) i)) M //
    ∃ (t : ℕ) (u : Fin (n + 1) → G (k + t)),
      (∀ i, s i = LocalizedModule.mk (u i : M) (coordPower i t)) ∧
      ∀ i j, ∃ r : ℕ,
        ((coord i * coord j) ^ r : S K n) • ((coord j ^ t : S K n) • (u i : M)) =
        ((coord i * coord j) ^ r : S K n) • ((coord i ^ t : S K n) • (u j : M))}

/-- The canonical restriction of a homogeneous element to all standard opens. -/
noncomputable def toGlobalSections (G : ℤ → AddSubgroup M) (k : ℤ) (x : G k) :
    GlobalSections (K := K) (n := n) G k :=
  ⟨fun i => LocalizedModule.mk (x : M) (coordPower i 0), by
    refine ⟨0, fun _ => ⟨x, by simp [x.property]⟩, fun _ => rfl, ?_⟩
    intro i j
    exact ⟨0, by simp⟩⟩

theorem main :
    ∀ (K : Type*) [Field K] [Infinite K] (n : ℕ)
      (M : Type*) [AddCommGroup M] [Module (S K n) M]
      (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G],
    (∀ (d : ℕ) (e : ℤ) (p : S K n) (x : M),
      p.IsHomogeneous d → x ∈ G e → p • x ∈ G ((d : ℤ) + e)) →
    ∀ m : ℤ, BoundedPresentation (K := K) (n := n) G m →
      LinearFormCriterion (K := K) (n := n) G m →
      ∀ k : ℤ, m + 1 ≤ k →
        Function.Bijective (toGlobalSections (K := K) (n := n) G k) := by
  sorry

end OMA.S_mo_72739
