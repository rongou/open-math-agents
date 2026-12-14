import Mathlib.Logic.Basic

/-!
# Rigidity of Ultrapowers and Non-Existence of Non-Trivial Elementary Self-Embeddings (mo-323325)

Formalizes the core rigidity results behind MathOverflow 323325
(*Does there exist a non-trivial elementary embedding from an ultrapower `V^I/U` to `V^I/U`?*):
1. **Katětov's Three-Set Lemma**:
   For any set `I` and any map `g : I → I`, there exists a 3-coloring `c : I → Fin 3`
   such that `c (g i) ≠ c i` whenever `g i ≠ i`.
2. **Rudin–Keisler Ultrafilter Rigidity**:
   For any ultrafilter `U` on `I` and any map `g : I → I`, if `g` pushes `U` forward to `U`
   (`∀ P, U P → U (P ∘ g)`), then `g` is the identity `U`-almost everywhere (`U {i | g i = i}`).
3. **No Non-Trivial Elementary Self-Embedding of `V^I/U` Over `j_U` and of Full Structures `X^I/U`**:
   - For any index set `I`, ultrafilter `U`, and universe `V`, any self-embedding
     `(k, kI)` of `(V^I/U, I^I/U)` preserving all lifted unary predicates `P : I → Prop`
     and all lifted unary functions `f : I → V` (in particular, any elementary embedding
     `k : V^I/U → V^I/U` satisfying `k ∘ j_U = j_U`) fixes the canonical generator
     `[id]_U` and is therefore the identity on `V^I/U`.
   - In particular, for the full structure `X` on `I` equipped with all unary predicates
     and all unary functions on `I`, every elementary self-embedding `e : X^I/U → X^I/U`
     is the identity.
-/

namespace OMA.S_mo_323325

/-- An ultrafilter on an index type `I`. -/
structure UltrafilterData (I : Type) where
  U : (I → Prop) → Prop
  univ : U (fun _ => True)
  empty : ¬ U (fun _ => False)
  upward : ∀ {P Q : I → Prop}, (∀ i, P i → Q i) → U P → U Q
  inter : ∀ {P Q : I → Prop}, U P → U Q → U (fun i => P i ∧ Q i)
  ultra : ∀ P : I → Prop, U P ∨ U (fun i => ¬ P i)

/-- Ultrafilter equivalence on `I → V`: `f ~ g` iff `{i | f i = g i} ∈ U`. -/
def ultEquiv {I V : Type} (U : UltrafilterData I) (f g : I → V) : Prop :=
  U.U (fun i => f i = g i)

/-- Setoid on `I → V` induced by `U`. -/
def ultSetoid (I V : Type) (U : UltrafilterData I) : Setoid (I → V) where
  r := ultEquiv U
  iseqv :=
    { refl := fun _ => U.upward (fun _ _ => rfl) U.univ
      symm := fun h => U.upward (fun _ hi => hi.symm) h
      trans := fun hfg hgh => U.upward (fun _ hi => hi.1.trans hi.2) (U.inter hfg hgh) }

/-- The ultrapower `V^I / U`. -/
def Ult (I V : Type) (U : UltrafilterData I) : Type :=
  Quotient (ultSetoid I V U)

/-- Canonical generator `[id]_U ∈ I^I / U`. -/
def ultGen {I : Type} (U : UltrafilterData I) : Ult I I U :=
  Quotient.mk (ultSetoid I I U) id

/-- Interpretation of a unary predicate `P : I → Prop` in the ultrapower `I^I / U`. -/
def ultPred {I : Type} (U : UltrafilterData I) (P : I → Prop) (x : Ult I I U) : Prop :=
  ∃ g : I → I, Quotient.mk (ultSetoid I I U) g = x ∧ U.U (fun i => P (g i))

/-- Interpretation of a unary function `f : I → V` as a map `I^I / U → V^I / U`. -/
def ultFunc {I V : Type} (U : UltrafilterData I) (f : I → V) : Ult I I U → Ult I V U :=
  Quotient.lift (fun g => Quotient.mk (ultSetoid I V U) (fun i => f (g i)))
    (fun _ _ h => Quotient.sound (U.upward (fun _ hi => congrArg f hi) h))

/-- Katětov's Three-Set Lemma, Rudin–Keisler ultrafilter rigidity, and non-existence
of non-trivial elementary self-embeddings of ultrapowers `V^I / U` and `X^I / U`. -/
theorem main :
    (∀ {I : Type} (g : I → I),
      ∃ c : I → Fin 3, ∀ i : I, g i ≠ i → c (g i) ≠ c i) ∧
    (∀ {I : Type} (U : UltrafilterData I) (g : I → I),
      (∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) →
      U.U (fun i => g i = i)) ∧
    (∀ {I V : Type} (U : UltrafilterData I)
      (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U),
      (∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x)) →
      (∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) →
      kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y) ∧
    (∀ {I : Type} (U : UltrafilterData I) (e : Ult I I U → Ult I I U),
      (∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (e x)) →
      (∀ (f : I → I) (x : Ult I I U), e (ultFunc U f x) = ultFunc U f (e x)) →
      ∀ y : Ult I I U, e y = y) := by
  sorry

end OMA.S_mo_323325
