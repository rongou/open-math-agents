import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Positive Elementary Induction Referring to Its Own Stage Comparison Relation

Formalizes MathOverflow 480056: given a first-order relational signature `L` and a
positive elementary formula `φ(x, R, S)` in which a unary relation variable `S` and a
binary relation variable `R` occur only positively, define ordinal-indexed stages:

- `S^0 = ∅`,
- `R^α(x, y)` iff there exist `ι < j ≤ α` with `x ∈ S^ι`, `y ∈ S^j`, and `∀ l < j, y ∉ S^l`,
- `S^(α + 1) = {x | φ(x, R^α, S^α)}`,
- `S^γ = ⋃_{α < γ} S^α` for limit ordinals `γ`.

We formalize:
1. Monotonicity of `S^α` and `R^α` in `α`, and existence of the least closure ordinal `Γ`.
2. Positive answer (with uniformity across all `L`-structures): there exist positive
   elementary `L`-formulas `ψ(x, y, Q)` and `χ(x, y, Q)` (positive in a single binary
   relation symbol `Q`, independent of the `L`-structure `M`) such that for every
   `L`-structure `M` and its closure ordinal `Γ`, the least fixed point `I` of `ψ`
   satisfies `x ∈ S^Γ ↔ I x x` and `R^Γ x y ↔ χ(x, y, I) ∧ I y y`.
-/

namespace OMA.S_mo_480056

/-- A first-order relational signature. -/
structure RelSignature where
  Rel : ℕ → Type

/-- A first-order structure interpreting a relational signature `L`. -/
structure RelStructure (L : RelSignature) where
  carrier : Type
  interp : ∀ {n : ℕ}, L.Rel n → (Fin n → carrier) → Prop

/-- Positive elementary first-order formulas in signature `L` with `k` extra positive
relation symbols of arities `ar : Fin k → ℕ` and `m` free variables (in negation normal
form so that every extra relation symbol `posRel p` occurs only positively). -/
inductive PosFormula (L : RelSignature) {k : ℕ} (ar : Fin k → ℕ) : ℕ → Type where
  | eq {m : ℕ} (i j : Fin m) : PosFormula L ar m
  | neq {m : ℕ} (i j : Fin m) : PosFormula L ar m
  | rel {m n : ℕ} (r : L.Rel n) (args : Fin n → Fin m) : PosFormula L ar m
  | notRel {m n : ℕ} (r : L.Rel n) (args : Fin n → Fin m) : PosFormula L ar m
  | posRel {m : ℕ} (p : Fin k) (args : Fin (ar p) → Fin m) : PosFormula L ar m
  | and {m : ℕ} (φ₁ φ₂ : PosFormula L ar m) : PosFormula L ar m
  | or {m : ℕ} (φ₁ φ₂ : PosFormula L ar m) : PosFormula L ar m
  | all {m : ℕ} (φ : PosFormula L ar (m + 1)) : PosFormula L ar m
  | ex {m : ℕ} (φ : PosFormula L ar (m + 1)) : PosFormula L ar m

/-- Semantics of a positive elementary formula in an `L`-structure `M` under extra
relation interpretations `P` and variable assignment `env`. -/
def PosFormula.eval {L : RelSignature} (M : RelStructure L) {k : ℕ} {ar : Fin k → ℕ}
    (P : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop) :
    ∀ {m : ℕ}, (Fin m → M.carrier) → PosFormula L ar m → Prop
  | _, env, .eq i j => env i = env j
  | _, env, .neq i j => env i ≠ env j
  | _, env, .rel r args => M.interp r (fun t => env (args t))
  | _, env, .notRel r args => ¬ M.interp r (fun t => env (args t))
  | _, env, .posRel p args => P p (fun t => env (args t))
  | _, env, .and φ₁ φ₂ => PosFormula.eval M P env φ₁ ∧ PosFormula.eval M P env φ₂
  | _, env, .or φ₁ φ₂ => PosFormula.eval M P env φ₁ ∨ PosFormula.eval M P env φ₂
  | _, env, .all φ => ∀ a : M.carrier, PosFormula.eval M P (Fin.cons a env) φ
  | _, env, .ex φ => ∃ a : M.carrier, PosFormula.eval M P (Fin.cons a env) φ

/-- Arities for a stage-referential formula `φ(x, R, S)`: index `0` is unary `S`,
index `1` is binary `R`. -/
def stageArity : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Arity for a positive elementary formula with a single binary relation symbol `Q`. -/
def binArity : Fin 1 → ℕ
  | ⟨0, _⟩ => 2

/-- Pack a unary relation `S` and a binary relation `R` as interpretations for `stageArity`. -/
def stageInterp {A : Type} (S : Set A) (R : A → A → Prop) :
    ∀ p : Fin 2, (Fin (stageArity p) → A) → Prop
  | ⟨0, _⟩ => fun v => v ⟨0, Nat.zero_lt_one⟩ ∈ S
  | ⟨1, _⟩ => fun v => R (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)

/-- Pack a binary relation `Q` as an interpretation for `binArity`. -/
def binInterp {A : Type} (Q : A → A → Prop) :
    ∀ p : Fin 1, (Fin (binArity p) → A) → Prop
  | ⟨0, _⟩ => fun v => Q (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)

/-- Two-element environment `x, y : A` indexed by `Fin 2`. -/
def pairEnv {A : Type} (x y : A) : Fin 2 → A
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- The ordinal-indexed stage sequence `S^α` defined by:
- `S^0 = ∅`,
- `S^γ = ⋃_{β < γ} S^β` for limit ordinals `γ`,
- `S^(δ + 1) = {x | φ(x, R^δ, S^δ)}` where `R^δ` is the stage comparison relation up to `δ`. -/
noncomputable def stageS {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) : Ordinal.{0} → Set M.carrier := by
  classical
  exact wellFounded_lt.fix fun α rec =>
    if _h0 : α = 0 then ∅
    else if _hlim : Order.IsSuccLimit α then
      ⋃ (β : Ordinal.{0}) (hβ : β < α), rec β hβ
    else
      if hsucc : ∃ δ : Ordinal.{0}, α = δ + 1 then
        let δ := Classical.choose hsucc
        have hδα : δ < α := by
          have heq : α = δ + 1 := Classical.choose_spec hsucc
          rw [heq]
          exact Order.lt_succ δ
        let Sδ : Set M.carrier := rec δ hδα
        let Rδ : M.carrier → M.carrier → Prop := fun x y =>
          ∃ (ι j : Ordinal.{0}) (hι : ι < j) (hj : j ≤ δ),
            x ∈ rec ι (lt_trans hι (hj.trans_lt hδα)) ∧
            y ∈ rec j (hj.trans_lt hδα) ∧
            ∀ (l : Ordinal.{0}) (hl : l < j), y ∉ rec l (lt_trans hl (hj.trans_lt hδα))
        {x : M.carrier | PosFormula.eval M (stageInterp Sδ Rδ) (fun _ => x) φ}
      else ∅

/-- The stage comparison relation `R^α` at ordinal `α`:
`R^α(x, y)` iff there exist `ι < j ≤ α` with `x ∈ S^ι`, `y ∈ S^j`, and `∀ l < j, y ∉ S^l`. -/
def stageR {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (α : Ordinal.{0}) (x y : M.carrier) : Prop :=
  ∃ ι j : Ordinal.{0}, ι < j ∧ j ≤ α ∧
    x ∈ stageS M φ ι ∧ y ∈ stageS M φ j ∧ ∀ l < j, y ∉ stageS M φ l

/-- `I` is the least fixed point of the positive elementary operator defined by `ψ(x, y, Q)`. -/
def IsBinLfp {L : RelSignature} (M : RelStructure L) (ψ : PosFormula L binArity 2)
    (I : M.carrier → M.carrier → Prop) : Prop :=
  (∀ x y : M.carrier, I x y ↔ PosFormula.eval M (binInterp I) (pairEnv x y) ψ) ∧
  (∀ Q : M.carrier → M.carrier → Prop,
    (∀ x y : M.carrier, PosFormula.eval M (binInterp Q) (pairEnv x y) ψ → Q x y) →
    ∀ x y : M.carrier, I x y → Q x y)

/-- Main theorem (MathOverflow 480056):
For any first-order relational signature `L` and positive elementary formula `φ(x, R, S)`:
1. On every `L`-structure `M`, the stages `S^α` and `R^α` are monotone in `α` and admit
   a least closure ordinal `Γ` past which `S^α` stabilizes.
2. There exist uniform (structure-independent) positive elementary `L`-formulas
   `ψ(x, y, Q)` and `χ(x, y, Q)` such that on every `L`-structure `M` with closure
   ordinal `Γ`, the least fixed point `I` of `ψ` exists and defines both `S^Γ` and `R^Γ`:
   `x ∈ S^Γ ↔ I x x` and `R^Γ x y ↔ χ(x, y, I) ∧ I y y`. -/
theorem main :
    ∀ (L : RelSignature) (φ : PosFormula L stageArity 1),
      (∀ (M : RelStructure L),
        (∀ α β : Ordinal.{0}, α ≤ β → stageS M φ α ⊆ stageS M φ β) ∧
        (∀ α β : Ordinal.{0}, α ≤ β → ∀ x y, stageR M φ α x y → stageR M φ β x y) ∧
        (∃ Γ : Ordinal.{0},
          (∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) ∧
          (∀ Γ' < Γ, ∃ α : Ordinal.{0}, Γ' ≤ α ∧ stageS M φ α ≠ stageS M φ Γ'))) ∧
      (∃ (ψ χ : PosFormula L binArity 2),
        ∀ (M : RelStructure L) (Γ : Ordinal.{0}),
          (∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) →
          ∃ I : M.carrier → M.carrier → Prop,
            IsBinLfp M ψ I ∧
            (∀ x : M.carrier, x ∈ stageS M φ Γ ↔ I x x) ∧
            (∀ x y : M.carrier,
              stageR M φ Γ x y ↔ PosFormula.eval M (binInterp I) (pairEnv x y) χ ∧ I y y)) := by
  sorry

end OMA.S_mo_480056
