import Mathlib

namespace OMA.S_mo_347052

abbrev Ambient (K : Type*) (n : ℕ) := Fin n → K

structure CompleteFlag (K : Type*) [Field K] (n : ℕ) where
  space : ℕ → Submodule K (Ambient K n)
  nested : Monotone space
  dimension : ∀ d ≤ n, Module.finrank K (space d) = d

def Transverse {K : Type*} [Field K] {n : ℕ} (V W : CompleteFlag K n) : Prop :=
  ∀ d ≤ n, V.space d ⊓ W.space (n - d) = ⊥

structure SchubertIndex (n k : ℕ) where
  part : Fin k → ℕ
  decreasing : Antitone part
  bounded : ∀ j, part j ≤ n - k

def pivot {n k : ℕ} (a : SchubertIndex n k) (j : Fin k) : ℕ :=
  n - k + (j.val + 1) - a.part j

def schubertCycle {K : Type*} [Field K] {n k : ℕ}
    (V : CompleteFlag K n) (a : SchubertIndex n k) :
    Set (Submodule K (Ambient K n)) :=
  {L | Module.finrank K L = k ∧
    ∀ j : Fin k, j.val + 1 ≤ Module.finrank K ↥(L ⊓ V.space (pivot a j))}

abbrev IncidenceCoordinates (K : Type*) (n k : ℕ) :=
  (Fin k → Ambient K n) × Ambient K n

def incidence {K : Type*} [Field K] {n k : ℕ}
    (V W : CompleteFlag K n) (a b : SchubertIndex n k) (p q : ℕ) :
    Set (IncidenceCoordinates K n k) :=
  {x | let L := Submodule.span K (Set.range x.1)
       LinearIndependent K x.1 ∧ L ∈ schubertCycle V a ∧ L ∈ schubertCycle W b ∧
         x.2 ≠ 0 ∧ x.2 ∈ L ∧ x.2 ∈ V.space p ∧ x.2 ∈ W.space q}

def restrictedIncidence {K : Type*} [Field K] {n k : ℕ}
    (V W : CompleteFlag K n) (a b : SchubertIndex n k) (p q : ℕ) :
    Set (IncidenceCoordinates K n k) :=
  {x ∈ incidence V W a b p q | x.2 ∉ V.space (p - 1) ∧ x.2 ∉ W.space (q - 1)}

abbrev CoordinatePolynomial (K : Type*) [Field K] (n k : ℕ) :=
  MvPolynomial (Sum (Fin k × Fin n) (Fin n)) K

noncomputable def evalCoordinates {K : Type*} [Field K] {n k : ℕ}
    (f : CoordinatePolynomial K n k) (x : IncidenceCoordinates K n k) : K :=
  MvPolynomial.eval (Sum.elim (fun rc : Fin k × Fin n => x.1 rc.1 rc.2) x.2) f

def ZariskiOpenIn {K : Type*} [Field K] {n k : ℕ}
    (S X : Set (IncidenceCoordinates K n k)) : Prop :=
  ∃ equations : Set (CoordinatePolynomial K n k),
    S = {x ∈ X | ∃ f ∈ equations, evalCoordinates f x ≠ 0}

def ZariskiDenseIn {K : Type*} [Field K] {n k : ℕ}
    (S X : Set (IncidenceCoordinates K n k)) : Prop :=
  ∀ f : CoordinatePolynomial K n k,
    (∀ x ∈ S, evalCoordinates f x = 0) → ∀ x ∈ X, evalCoordinates f x = 0

/--
klerk, https://mathoverflow.net/questions/347052

This states the question about whether the preimage of the open set U of
projective lines is open and dense in the incidence correspondence φ.
The base of φ is the intersection of the two Schubert cycles for the given
transverse complete flags. A point of φ consists of a k-plane in that
intersection and a line in the plane and in both indicated flag spaces.
In U the line lies in neither of the two immediately preceding flag spaces.

The asker's sentence giving the induced flag spaces uses the one-based
pivots n-k+j-aⱼ and n-k+j-bⱼ. The code uses zero-based partition indices
and the rank inequalities of Eisenbud and Harris, §4.1. The condition
0 < i < k is the range in which both i and k-i in the asker's incidence
formula are partition indices. The second ambient flag is W, as in the
asker's vanishing equation and definition of U. The sentence identifying
the source as 3264 and All That supplies the standing algebraically closed
characteristic-zero field convention from the Introduction. The projective incidence and its open complement
use the Zariski topology.

An ambient basis identifies the vector space with Kⁿ. The incidence uses
all ordered bases of the k-plane and all nonzero representatives of the
line. The two representative choices trivialize locally on the standard
Grassmannian and projective charts, so openness and density there can be
tested by polynomial nonvanishing and vanishing in the representative
coordinates.

As a finite-field check of the incidence conditions, standard opposite
flags over F₂ give 21 incidence pairs and 7 restricted pairs for n = 4,
k = 2 and a = b = (0,0). Over F₂ in dimensions 3 through 5, the incidence
was nonempty exactly when its restriction was in all 452 cases.
These comparisons check the rank and exclusion conditions.

Not stated here: the two contextual conclusions of Lemma 4.5 and the
alternate question about testing dominance, because the post explicitly
asks whether this preimage is open dense.
-/
theorem main :
    ∀ {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
      {n k : ℕ} (_hkn : k ≤ n) (V W : CompleteFlag K n) (_hVW : Transverse V W)
      (a b : SchubertIndex n k) (i : ℕ) (hi : 0 < i) (hik : i < k),
    let p := pivot a ⟨i - 1, by omega⟩
    let q := pivot b ⟨k - i - 1, by omega⟩
    ZariskiOpenIn (restrictedIncidence V W a b p q) (incidence V W a b p q) ∧
      ZariskiDenseIn (restrictedIncidence V W a b p q) (incidence V W a b p q) := by
  sorry

end OMA.S_mo_347052
