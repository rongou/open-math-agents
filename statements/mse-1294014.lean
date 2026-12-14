import Mathlib

/-!
# Proving that a theory settles a sentence without choosing a side

Source: https://math.stackexchange.com/questions/1294014

The question asks whether one can prove that a particular sentence or its negation is
derivable from a theory such as ZFC, without exhibiting a derivation of either side.
The answer gives primality of a fixed integer as an example.

For each natural number n ≥ 2, construct a sentence in the language of set theory,
using only equality. For each pair of candidate factors a, b between 2 and n + 1,
it says there are no two injective enumerations of the same range with lengths
n and a * b. In every structure with at least n elements, this sentence is true
exactly when n is prime. The formula is built from the candidate factors and
does not depend on the outcome of a primality test.

For every satisfiable theory T asserting that there are at least n elements, T
entails the sentence or T entails its negation. By first-order completeness these
entailments correspond to derivability. In particular, this applies to ZFC
assuming consistency, since ZFC proves every finite lower bound on the number
of objects. The theory asserting only infinitude is a satisfiable incomplete
example in the same language.
-/

namespace OMA.S_mse_1294014

open FirstOrder
open scoped FirstOrder

/-- The language with a single binary membership relation and no function symbols. -/
def setLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, fun k => PLift (k = 2)⟩

/-- The first-order equality of the variables indexed by x and y. -/
def varEq {α : Type} (x y : α) : setLanguage.Formula α :=
  (Language.Term.var x).equal (Language.Term.var y)

/-- The variables indexed by f are pairwise distinct. -/
noncomputable def distinctVars {α : Type} {k : ℕ} (f : Fin k → α) :
    setLanguage.Formula α :=
  Language.Formula.iInf fun ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2} =>
    (varEq (f ij.val.1) (f ij.val.2)).not

/-- Each of the variables indexed by f has the same value as some variable indexed by g. -/
noncomputable def coveredVars {α : Type} {k l : ℕ} (f : Fin k → α) (g : Fin l → α) :
    setLanguage.Formula α :=
  Language.Formula.iInf fun i =>
    Language.Formula.iSup fun j => varEq (f i) (g j)

/-- There are injective enumerations of lengths k and l with the same range. -/
noncomputable def sameSize (k l : ℕ) : setLanguage.Sentence :=
  let left : Fin k → Empty ⊕ (Fin k ⊕ Fin l) := Sum.inr ∘ Sum.inl
  let right : Fin l → Empty ⊕ (Fin k ⊕ Fin l) := Sum.inr ∘ Sum.inr
  Language.Formula.iExs (Fin k ⊕ Fin l)
    (distinctVars left ⊓ distinctVars right ⊓ (coveredVars left right ⊓ coveredVars right left))

/-- No candidate product has an injective enumeration with the same range as one of length n. -/
noncomputable def primeSentence (n : ℕ) : setLanguage.Sentence :=
  Language.Formula.iInf fun ab : Fin n × Fin n =>
    (sameSize n ((ab.1.val + 2) * (ab.2.val + 2))).not

theorem main :
    setLanguage.infiniteTheory.IsSatisfiable ∧ ¬setLanguage.infiniteTheory.IsComplete ∧
      ∀ (T : setLanguage.Theory) (n : ℕ), T.IsSatisfiable →
        (T ⊨ᵇ Language.Sentence.cardGe setLanguage n) → 2 ≤ n →
        ((T ⊨ᵇ primeSentence n) ↔ n.Prime) ∧
        ((T ⊨ᵇ (primeSentence n).not) ↔ ¬n.Prime) ∧
        ((T ⊨ᵇ primeSentence n) ∨ (T ⊨ᵇ (primeSentence n).not)) := by
  sorry

end OMA.S_mse_1294014
