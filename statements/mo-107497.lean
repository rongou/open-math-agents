import Mathlib

namespace OMA.S_mo_107497

open FirstOrder

universe u v

inductive FieldFunction : ℕ → Type
  | zero : FieldFunction 0
  | one : FieldFunction 0
  | neg : FieldFunction 1
  | add : FieldFunction 2
  | mul : FieldFunction 2

inductive ValuationRelation : ℕ → Type
  | dvd : ValuationRelation 2

def valuedFieldLanguage : Language :=
  ⟨FieldFunction, ValuationRelation⟩

abbrev valuedFieldStructure {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) :
    valuedFieldLanguage.Structure K where
  funMap := fun {_} f =>
    match f with
    | .zero => fun _ => 0
    | .one => fun _ => 1
    | .neg => fun a => -a 0
    | .add => fun a => a 0 + a 1
    | .mul => fun a => a 0 * a 1
  RelMap := fun {_} r =>
    match r with
    | .dvd => fun a => w (a 1) ≤ w (a 0)

def polynomialTerm {α : Type} (coeffs : List (valuedFieldLanguage.Term α))
    (x : valuedFieldLanguage.Term α) : valuedFieldLanguage.Term α :=
  coeffs.foldr (fun coeff tail =>
    .func FieldFunction.add ![coeff, .func FieldFunction.mul ![x, tail] ])
    (.func FieldFunction.zero ![])

def polynomialSentence (n : ℕ) : valuedFieldLanguage.Sentence :=
  let coeffs : List (valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3))) :=
    List.ofFn fun i : Fin (n + 1) => .var (Sum.inr (Fin.castAdd 2 i))
  let x : valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3)) :=
    .var (Sum.inr (Fin.castSucc (Fin.last (n + 1))))
  let y : valuedFieldLanguage.Term (Empty ⊕ Fin (n + 3)) :=
    .var (Sum.inr (Fin.last (n + 2)))
  let best : valuedFieldLanguage.BoundedFormula Empty (n + 3) :=
    .rel ValuationRelation.dvd ![polynomialTerm coeffs y, polynomialTerm coeffs x]
  best.all.ex.alls

def IsAlgebraicallyMaximal {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation K Γ₀) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (B : ValuationSubring E),
    (B.valuation.comap (algebraMap K E)).IsEquiv w →
    ((∀ z : E, ∃ a : K, B.valuation (algebraMap K E a) = B.valuation z) ∧
      (∀ z : E, B.valuation z ≤ 1 → ∃ a : K,
        B.valuation (algebraMap K E a) ≤ 1 ∧
          B.valuation (z - algebraMap K E a) < 1)) →
    Function.Surjective (algebraMap K E)

/--
MathOverflow question 107497 by nadeau
https://mathoverflow.net/questions/107497

Every valued field is algebraically maximal exactly when it satisfies a first-order
sentence for each positive degree bound. For each coefficient tuple up to that bound,
some field element gives a polynomial value at least as close to zero as every
other field element does.

The question describes algebraic extensions with a bigger value group or residue
field. Here an extension with both unchanged must be trivial, expressed by
surjectivity of the field map. An extension valuation restricts to an equivalent
valuation on the base field. Equality of value groups is tested on realized
values, including zero on both sides. Equality of residue fields means every
integral element is congruent to a base integral element modulo the maximal
ideal. Testing extensions in the base universe suffices because any proper
immediate algebraic extension has a proper simple immediate subextension,
which can be represented by an irreducible polynomial quotient over the base.

The asker asks in a comment for any language witnessing first-order definability.
The answer uses the ring language with valuation divisibility and one sentence
for each positive degree bound. For fixed n, Horner terms with n + 1 coefficient
variables represent all polynomials of degree at most n, including the zero
polynomial. The answer has a repeated argument in its definition of divisibility.
Its displayed polynomial condition compares the values at two inputs. With
Mathlib's multiplicative valuations, x divides y means w(y) ≤ w(x), and the
additive maximum in the answer is a multiplicative minimum.

The characterization is proved in Theorems 1.4 and 1.8 of Kuhlmann's corrected
paper at https://fvkuhlmann.de/CIASECDCOR.pdf.

For degree bound 1, Lean checked that the sentence means that for every
coefficient pair c₀ and c₁ there is an x such that for every y,
w(c₀ + x * c₁) ≤ w(c₀ + y * c₁).
Numerical controls compared Horner evaluation with direct power sums for every
coefficient tuple of bounds 1, 2, and 3 over the fields of sizes 2 and 3. Under
the trivial valuation the minimizers were exactly the roots when roots existed,
and all inputs otherwise. For X² − 2, four successive integer lifts of a root
modulo 7 had multiplicative 7-adic values 1/7, 1/49, 1/343, and 1/2401, checking
that closer approximations yield smaller multiplicative values.
-/
theorem main :
    ∀ {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
      (w : Valuation K Γ₀),
      IsAlgebraicallyMaximal w ↔
        letI := valuedFieldStructure w
        ∀ n : ℕ, 0 < n → K ⊨ polynomialSentence n := by
  sorry

end OMA.S_mo_107497
