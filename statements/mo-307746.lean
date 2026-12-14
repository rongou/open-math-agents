import Mathlib.ModelTheory.Satisfiability

/-!
# Proof as a `Σ₁` Approximation to Truth: Higher Degrees `Σ_k` (mo-307746)

Formalizes the higher-degree analogue of the deductive approximation `𝒫 ⊆ 𝒯 ⊆ 𝒫^¬` in
first-order Peano Arithmetic (`PA`), including the `k = 2` (`Σ₂`) case of first-order
consequences of all true `Π₁` sentences:

1. For every `k ≥ 1`, `approxTheory k := PA ∪ { ψ ∈ Π_{k-1} | ℕ ⊨ ψ }` is sound in `ℕ` and
   sandwiches the true arithmetic sentences `𝒯`: `𝒫_k ⊆ 𝒯 ⊆ 𝒫_k^¬`.
2. For `k = 1`, `𝒫_1 = 𝒫(PA)` and `𝒫_1^¬ = 𝒫(PA)^¬`.
3. For every `k ≥ 1`, `𝒫_k` coincides with `𝒯` on all `Σ_k` sentences (`𝒫_k ∩ Σ_k = 𝒯 ∩ Σ_k`),
   and `𝒫_k^¬` coincides with `𝒯` on all `Π_k` sentences (`𝒫_k^¬ ∩ Π_k = 𝒯 ∩ Π_k`).
4. Minimality: `𝒫_k` is the weakest sound deductive approximation extending `PA` that captures
   all `Σ_k` truths (`𝒫_k ⊆ 𝒫(U)` and `𝒫(U)^¬ ⊆ 𝒫_k^¬`).
5. Monotonicity: for `1 ≤ k ≤ m`, `𝒫_k ⊆ 𝒫_m ⊆ 𝒯 ⊆ 𝒫_m^¬ ⊆ 𝒫_k^¬`.
-/

namespace OMA.S_mo_307746

open FirstOrder Language

/-- The first-order language of Peano Arithmetic with constants `0`, `1`, binary functions `+`, `*`,
and binary relation `<`. -/
def arithLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | 2 => Bool
    | _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The standard `arithLang`-structure on `ℕ`. -/
instance arithNatStructure : arithLang.Structure ℕ where
  funMap := @fun n f v =>
    match n, f with
    | 0, false => 0
    | 0, true => 1
    | 2, false => v 0 + v 1
    | 2, true => v 0 * v 1
    | 1, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := @fun n r v =>
    match n, r with
    | 2, () => v 0 < v 1
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r

/-- The constant term `0`. -/
def zeroTerm {α : Type*} : arithLang.Term α :=
  Term.func (l := 0) false Fin.elim0

/-- The constant term `1`. -/
def oneTerm {α : Type*} : arithLang.Term α :=
  Term.func (l := 0) true Fin.elim0

/-- The addition term `t₁ + t₂`. -/
def addTerm {α : Type*} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func (l := 2) false ![t₁, t₂]

/-- The multiplication term `t₁ * t₂`. -/
def mulTerm {α : Type*} (t₁ t₂ : arithLang.Term α) : arithLang.Term α :=
  Term.func (l := 2) true ![t₁, t₂]

/-- The atomic strict-order formula `t₁ < t₂`. -/
def ltFormula {α : Type*} {n : ℕ} (t₁ t₂ : arithLang.Term (α ⊕ Fin n)) :
    arithLang.BoundedFormula α n :=
  BoundedFormula.rel (l := 2) () ![t₁, t₂]

/-- The first-order induction axiom for a formula `φ(y₁, ..., yₙ, x)`. -/
def inductionAxiom {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.Sentence :=
  BoundedFormula.alls
    (BoundedFormula.imp
      (BoundedFormula.all
          (BoundedFormula.imp
            (BoundedFormula.equal (Term.var (Sum.inr (Fin.last n))) zeroTerm) φ) ⊓
        BoundedFormula.all
          (BoundedFormula.imp φ
            (BoundedFormula.all
              (BoundedFormula.imp
                (BoundedFormula.equal
                  (Term.var (Sum.inr (Fin.last (n + 1))))
                  (addTerm (Term.var (Sum.inr (Fin.castSucc (Fin.last n)))) oneTerm))
                (φ.liftAt 1 n)))))
      (BoundedFormula.all φ))

/-- First-order Peano Arithmetic `PA` in `arithLang`. -/
def PA : arithLang.Theory :=
  { BoundedFormula.all
      (BoundedFormula.equal (addTerm (Term.var (Sum.inr 0)) zeroTerm) (Term.var (Sum.inr 0))),
    BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (addTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) oneTerm))),
    BoundedFormula.all
      (BoundedFormula.equal (mulTerm (Term.var (Sum.inr 0)) zeroTerm) zeroTerm),
    BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (mulTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
          (Term.var (Sum.inr 0))))),
    BoundedFormula.all (ltFormula (Term.var (Sum.inr 0)) zeroTerm).not,
    BoundedFormula.all (BoundedFormula.all
      ((ltFormula (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm)).iff
        (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
          BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))),
    BoundedFormula.all (ltFormula (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).not } ∪
  { s | ∃ (n : ℕ) (φ : arithLang.BoundedFormula Empty (n + 1)), s = inductionAxiom φ }

/-- Bounded universal quantifier `∀ x < t, φ`. -/
def bdAll {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.BoundedFormula Empty n :=
  BoundedFormula.all
    (BoundedFormula.imp (ltFormula (Term.var (Sum.inr (Fin.last n))) (t.liftAt 1 n)) φ)

/-- Bounded existential quantifier `∃ x < t, φ`. -/
def bdEx {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)) : arithLang.BoundedFormula Empty n :=
  BoundedFormula.ex
    (ltFormula (Term.var (Sum.inr (Fin.last n))) (t.liftAt 1 n) ⊓ φ)

/-- Syntactic `Δ₀` (bounded-quantifier) formulas in `arithLang`. -/
inductive IsDelta0 : ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
  | falsum {n} : IsDelta0 (BoundedFormula.falsum : arithLang.BoundedFormula Empty n)
  | equal {n} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
      IsDelta0 (BoundedFormula.equal t₁ t₂)
  | lt {n} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
      IsDelta0 (ltFormula t₁ t₂)
  | imp {n} {φ ψ : arithLang.BoundedFormula Empty n} :
      IsDelta0 φ → IsDelta0 ψ → IsDelta0 (BoundedFormula.imp φ ψ)
  | bdAll {n} (t : arithLang.Term (Empty ⊕ Fin n))
      {φ : arithLang.BoundedFormula Empty (n + 1)} :
      IsDelta0 φ → IsDelta0 (bdAll t φ)
  | bdEx {n} (t : arithLang.Term (Empty ⊕ Fin n))
      {φ : arithLang.BoundedFormula Empty (n + 1)} :
      IsDelta0 φ → IsDelta0 (bdEx t φ)

mutual
  /-- Syntactic `Σ_k` formulas in the arithmetical hierarchy (`Σ₀ = Δ₀`). -/
  inductive IsSigmaN : ℕ → ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
    | of_delta0 {n} {φ : arithLang.BoundedFormula Empty n} : IsDelta0 φ → IsSigmaN 0 φ
    | of_pi_pred {k n} {φ : arithLang.BoundedFormula Empty n} : IsPiN k φ → IsSigmaN (k + 1) φ
    | inf {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigmaN (k + 1) φ → IsSigmaN (k + 1) ψ → IsSigmaN (k + 1) (φ ⊓ ψ)
    | sup {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigmaN (k + 1) φ → IsSigmaN (k + 1) ψ → IsSigmaN (k + 1) (φ ⊔ ψ)
    | not_pi {k n} {φ : arithLang.BoundedFormula Empty n} :
        IsPiN (k + 1) φ → IsSigmaN (k + 1) φ.not
    | imp {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPiN (k + 1) φ → IsSigmaN (k + 1) ψ → IsSigmaN (k + 1) (BoundedFormula.imp φ ψ)
    | bdAll {k n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigmaN (k + 1) φ → IsSigmaN (k + 1) (bdAll t φ)
    | bdEx {k n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigmaN (k + 1) φ → IsSigmaN (k + 1) (bdEx t φ)
    | ex {k n} {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsSigmaN (k + 1) φ → IsSigmaN (k + 1) φ.ex

  /-- Syntactic `Π_k` formulas in the arithmetical hierarchy (`Π₀ = Δ₀`). -/
  inductive IsPiN : ℕ → ∀ {n : ℕ}, arithLang.BoundedFormula Empty n → Prop
    | of_delta0 {n} {φ : arithLang.BoundedFormula Empty n} : IsDelta0 φ → IsPiN 0 φ
    | of_sigma_pred {k n} {φ : arithLang.BoundedFormula Empty n} :
        IsSigmaN k φ → IsPiN (k + 1) φ
    | inf {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPiN (k + 1) φ → IsPiN (k + 1) ψ → IsPiN (k + 1) (φ ⊓ ψ)
    | sup {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsPiN (k + 1) φ → IsPiN (k + 1) ψ → IsPiN (k + 1) (φ ⊔ ψ)
    | not_sigma {k n} {φ : arithLang.BoundedFormula Empty n} :
        IsSigmaN (k + 1) φ → IsPiN (k + 1) φ.not
    | imp {k n} {φ ψ : arithLang.BoundedFormula Empty n} :
        IsSigmaN (k + 1) φ → IsPiN (k + 1) ψ → IsPiN (k + 1) (BoundedFormula.imp φ ψ)
    | bdAll {k n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPiN (k + 1) φ → IsPiN (k + 1) (bdAll t φ)
    | bdEx {k n} (t : arithLang.Term (Empty ⊕ Fin n))
        {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPiN (k + 1) φ → IsPiN (k + 1) (bdEx t φ)
    | all {k n} {φ : arithLang.BoundedFormula Empty (n + 1)} :
        IsPiN (k + 1) φ → IsPiN (k + 1) (BoundedFormula.all φ)
end

/-- The set `𝒯` of true arithmetic sentences in `ℕ`. -/
def truthSet : Set arithLang.Sentence :=
  { σ | ℕ ⊨ σ }

/-- The set `𝒫(T)` of sentences logically implied by a theory `T`. -/
def conseqSet (T : arithLang.Theory) : Set arithLang.Sentence :=
  { σ | T ⊨ᵇ σ }

/-- The set `𝒫(T)^¬` of sentences not refutable from a theory `T`. -/
def irrefSet (T : arithLang.Theory) : Set arithLang.Sentence :=
  { σ | ¬ (T ⊨ᵇ σ.not) }

/-- The `Σ_k`-level deductive approximation theory `PA ∪ Th_{Π_{k-1}}(ℕ)`. For `k = 2`, this is
`PA` together with all true `Π₁` sentences of arithmetic. -/
def approxTheory (k : ℕ) : arithLang.Theory :=
  PA ∪ { ψ | IsPiN (k - 1) ψ ∧ ℕ ⊨ ψ }

/-- Main theorem: `approxTheory k` provides the canonical `Σ_k`-level approximation
`𝒫_k ⊆ 𝒯 ⊆ 𝒫_k^¬` to true arithmetic `𝒯`, agreeing with `𝒫(PA)` at `k = 1`, deciding all `Σ_k`
and `Π_k` truths, minimal among all sound `Σ_k`-complete extensions of `PA`, and monotone in `k`. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k →
      (ℕ ⊨ approxTheory k) ∧
      conseqSet (approxTheory k) ⊆ truthSet ∧
      truthSet ⊆ irrefSet (approxTheory k)) ∧
    (conseqSet (approxTheory 1) = conseqSet PA ∧ irrefSet (approxTheory 1) = irrefSet PA) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ σ : arithLang.Sentence, IsSigmaN k σ →
        (σ ∈ conseqSet (approxTheory k) ↔ σ ∈ truthSet)) ∧
      (∀ σ : arithLang.Sentence, IsPiN k σ →
        (σ ∈ irrefSet (approxTheory k) ↔ σ ∈ truthSet))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ U : arithLang.Theory,
      (ℕ ⊨ U) → PA ⊆ U → { σ | IsSigmaN k σ ∧ σ ∈ truthSet } ⊆ conseqSet U →
      conseqSet (approxTheory k) ⊆ conseqSet U ∧ irrefSet U ⊆ irrefSet (approxTheory k)) ∧
    (∀ k m : ℕ, 1 ≤ k → k ≤ m →
      conseqSet (approxTheory k) ⊆ conseqSet (approxTheory m) ∧
      irrefSet (approxTheory m) ⊆ irrefSet (approxTheory k)) := by
  sorry

end OMA.S_mo_307746
