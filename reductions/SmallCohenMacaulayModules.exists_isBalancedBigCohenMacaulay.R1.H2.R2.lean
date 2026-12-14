import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1
import Mathlib

/-!
A finite collection of systems of parameters can be tested on an auxiliary algebra
where a sequence of scalars kills the defects of injectivity modulo each prefix.
Taking a direct limit converts those approximate relations into exact relations.
A reduced product indexed by finite collections then assembles one balanced module.

The mixed-characteristic input is the existence of these algebras for each finite
collection. For the perfectoid construction of big Cohen–Macaulay algebras, see
Y. André, *La conjecture du facteur direct*, https://arxiv.org/abs/1609.00345.
-/
namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2

open IsLocalRing Module
open scoped Pointwise

/-- Finite simultaneous weak regularity and a surviving residue class suffice for balance. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R],
    (∀ F : Finset {rs : List R // IsSystemOfParameters R rs}, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R W),
      maximalIdeal R • (⊤ : Submodule R W) ≠ ⊤ ∧
      ∀ s ∈ F, RingTheory.Sequence.IsWeaklyRegular W s.val) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R W), IsBalancedBigCohenMacaulay R W

/-- Killing all prefix colon defects by sufficiently divisible multipliers produces
a module with exact weak regularity for the given parameter systems. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (F : Finset {rs : List R // IsSystemOfParameters R rs}),
    (∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (t : ℕ → B),
      t 0 ∉ maximalIdeal R • (⊤ : Submodule R B) ∧
      (∀ n, t (n+1)^2 ∣ t n) ∧
      ∀ s ∈ F, ∀ (i : Fin s.val.length) (b : B) (n : ℕ),
        s.val[i] • b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B) →
        t (n+1) * b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B)) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R W),
      maximalIdeal R • (⊤ : Submodule R W) ≠ ⊤ ∧
      ∀ s ∈ F, RingTheory.Sequence.IsWeaklyRegular W s.val

/-- For each finite collection, construct a mixed-characteristic approximate
algebra. The distinguished multiplier survives modulo the maximal ideal. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R],
    (2 : WithBot ℕ∞) ≤ ringKrullDim R → ringChar R ≠ ringChar (ResidueField R) →
    ∀ F : Finset {rs : List R // IsSystemOfParameters R rs}, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (t : ℕ → B),
      t 0 ∉ maximalIdeal R • (⊤ : Submodule R B) ∧
      (∀ n, t (n+1)^2 ∣ t n) ∧
      ∀ s ∈ F, ∀ (i : Fin s.val.length) (b : B) (n : ℕ),
        s.val[i] • b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B) →
        t (n+1) * b ∈ Ideal.ofList (s.val.take i) • (⊤ : Submodule R B)

theorem main : H1 → H2 → H3 → OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1.H2 := by
  intro compactness upgrade approximation R _ _ _ _ hdim hchar
  exact compactness R (fun F => upgrade R F (approximation R hdim hchar F))

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2
