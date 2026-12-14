import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# MathOverflow 339079: A Dynkin diagram locality property of flag varieties

For `n ≥ 2`, let `R = K[X_I]` be the polynomial ring in the Plücker variables `X_I` indexed by
nonempty proper subsets `I ⊂ Fin n` (`1 ≤ |I| ≤ n - 1`). Let `I_Pl ⊂ R` be the ideal generated
by all quadratic Plücker relations of weights `ω_k + ω_l` (`1 ≤ k ≤ l ≤ n - 1`), and let
`J ⊂ I_Pl` be the smaller Dynkin-local ideal generated only by the Plücker relations of weights
`2 ω_k` and `ω_k + ω_{k+1}` (corresponding to vertices and edges of the type `A_{n-1}` Dynkin
diagram). Let `S` be the ring of Laurent polynomials in the Plücker variables, obtained by
localizing `R` at the multiplicative submonoid of monomials in the `X_I`.

We formalize:
1. `J ≤ I_Pl` for all `n ≥ 2` and every commutative ring `K`.
2. Monomial saturation: every `f ∈ I_Pl` can be multiplied by a monomial `m` in the Plücker
   variables so that `m * f ∈ J`.
3. Equality in the Laurent polynomial ring: `I_Pl · S = J · S`.
4. Strictness in the polynomial ring `R`: for every nontrivial commutative ring `K` and every
   `n ≥ 4`, `J < I_Pl`.
-/

namespace OMA.S_mo_339079

open scoped BigOperators

/-- Index type of Plücker variables: nonempty proper subsets of `Fin n`. -/
abbrev PluckerIdx (n : ℕ) := { s : Finset (Fin n) // 1 ≤ s.card ∧ s.card ≤ n - 1 }

/-- Inversion sign `(-1)^(# inversions)` of a tuple `f : Fin k → Fin n`. -/
def invSign {n k : ℕ} (f : Fin k → Fin n) : ℤ :=
  (-1 : ℤ) ^ (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ f p.2 < f p.1)).card

/-- Alternating Plücker symbol `X[f 0, ..., f (k-1)]` in `MvPolynomial (PluckerIdx n) K`:
vanishes if `f` has repeated entries, and equals `invSign f * X_{image f}` otherwise. -/
noncomputable def pluckerAlt (n : ℕ) (K : Type*) [CommRing K] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) (f : Fin k → Fin n) : MvPolynomial (PluckerIdx n) K :=
  if h : Function.Injective f then
    ((invSign f : ℤ) : MvPolynomial (PluckerIdx n) K) *
      MvPolynomial.X ⟨Finset.univ.image f, by
        rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]
        exact ⟨hk1, hk2⟩⟩
  else 0

/-- Quadratic Plücker relation of weight `ω_k + ω_l` (`1 ≤ k ≤ l ≤ n - 1`) associated to
`A : Fin (k - 1) → Fin n` and `B : Fin (l + 1) → Fin n`:
`∑_{j : Fin (l+1)} (-1)^j * X[A, B_j] * X[B \ B_j]`. -/
noncomputable def pluckerRel (n : ℕ) (K : Type*) [CommRing K] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl2 : l ≤ n - 1)
    (A : Fin (k - 1) → Fin n) (B : Fin (l + 1) → Fin n) : MvPolynomial (PluckerIdx n) K :=
  ∑ j : Fin (l + 1),
    ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
      pluckerAlt n K hk1 (le_trans hkl hl2)
        (fun i : Fin k =>
          if hi : i.val < k - 1 then A ⟨i.val, hi⟩ else B j) *
      pluckerAlt n K (le_trans hk1 hkl) hl2 (B ∘ j.succAbove)

/-- The full ideal `I` of quadratic Plücker relations in `K[X_I]`. -/
noncomputable def pluckerIdeal (n : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (PluckerIdx n) K) :=
  Ideal.span { r | ∃ (k l : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl2 : l ≤ n - 1)
    (A : Fin (k - 1) → Fin n) (B : Fin (l + 1) → Fin n),
    r = pluckerRel n K hk1 hkl hl2 A B }

/-- The Dynkin-local ideal `J` generated only by Plücker relations of weights `2 ω_k`
(`l = k`) and `ω_k + ω_{k+1}` (`l = k + 1`). -/
noncomputable def dynkinLocalIdeal (n : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (PluckerIdx n) K) :=
  Ideal.span { r | ∃ (k l : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl2 : l ≤ n - 1)
    (A : Fin (k - 1) → Fin n) (B : Fin (l + 1) → Fin n),
    (l = k ∨ l = k + 1) ∧ r = pluckerRel n K hk1 hkl hl2 A B }

/-- Multiplicative submonoid of monomials in the Plücker variables `X_I`. -/
noncomputable def pluckerMonoid (n : ℕ) (K : Type*) [CommRing K] :
    Submonoid (MvPolynomial (PluckerIdx n) K) :=
  Submonoid.closure (Set.range (MvPolynomial.X : PluckerIdx n → MvPolynomial (PluckerIdx n) K))

/-- Ring of Laurent polynomials in the Plücker variables. -/
abbrev LaurentPlucker (n : ℕ) (K : Type*) [CommRing K] :=
  Localization (pluckerMonoid n K)

theorem main :
    (∀ (K : Type) [CommRing K] (n : ℕ), 2 ≤ n →
      dynkinLocalIdeal n K ≤ pluckerIdeal n K ∧
      (∀ f ∈ pluckerIdeal n K, ∃ m ∈ pluckerMonoid n K, m * f ∈ dynkinLocalIdeal n K) ∧
      Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
        (pluckerIdeal n K) =
      Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
        (dynkinLocalIdeal n K)) ∧
    (∀ (K : Type) [CommRing K] [Nontrivial K] (n : ℕ), 4 ≤ n →
      dynkinLocalIdeal n K < pluckerIdeal n K) := by
  sorry

end OMA.S_mo_339079
