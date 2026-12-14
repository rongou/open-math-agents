import Mathlib.Data.Nat.Basic

/-!
# When Does Π₂-Reflection on X Fail to Imply Iterated Π₁-Reflection on X? (MathOverflow 419900)

This file formalizes the relationship between Π₂-reflection, iterated Π₁-reflection,
stationarity, and the Cantor-Bendixson topography of Σ₁-elementary substructures
in cumulative transitive hierarchies of ∈-structures (Richter-Aczel 1974;
MathOverflow 419900):

1. **Richter-Aczel equivalence for iterated Π₁-reflection**: For any cumulative
   transitive hierarchy `H`, any limit ordinal `α`, any class `X`, and any `n ≥ 1`,
   `α` is `n`-fold Π₁-reflecting on `X` if and only if `α` lies in the `n`-th
   Cantor-Bendixson derived set `IterDerived n X` of `X`.
2. **Σ₁-elementary cofinality implies Π₂-reflection**: For any cumulative transitive
   hierarchy `H` and any limit ordinal `α`, if `X_α = {β < α | M_β ≺_{Σ₁} M_α}` is
   cofinal in `α`, then `α` is Π₂-reflecting on `X_α`.
3. **Contrast with stationarity**: For any cumulative transitive hierarchy `H` and
   any limit ordinal `α` whose cofinal subsets have cofinal derived sets (the
   cofinality `> ω` property of regular uncountable cardinals), if `α` is stationary
   on `X`, then `α` is `n`-fold Π₁-reflecting on `X` for every `n ≥ 1`.
4. **Exact topographical characterization of failure points**: For any closed class
   enumerated by a strictly increasing continuous normal function `e` and any
   ordinal `θ > 0`, letting `X = {e ξ | 0 < ξ < θ}`, `e θ` is `n`-fold Π₁-reflecting
   on `X` if and only if `ω^n` divides `θ`. In particular, `e θ` is `n`-fold
   Π₁-reflecting on `X` and fails to be `(n + 1)`-fold Π₁-reflecting on `X` if and
   only if `ω^n ∣ θ` and `¬ (ω^(n + 1) ∣ θ)` (the least Cantor Normal Form exponent
   of `θ` is exactly `n`).
5. **Constructive witness hierarchy for every finite iteration depth `n ≥ 1`**:
   For the canonical ordinal cumulative hierarchy `M_α = (α, <)` over constructive
   Cantor Normal Form ordinals `< ω^(ω²)`, for every `θ > 0` we have the exact
   identification `X_{ω^ω · θ} = {ω^ω · ξ | 0 < ξ < θ}`. Consequently, for every
   `n ≥ 1` and every `θ` with `ω^n ∣ θ` and `¬ (ω^(n + 1) ∣ θ)` (in particular
   `θ = ω^n`, giving `α = ω^(ω + n)`), `α = ω^ω · θ` is Π₂-reflecting on `X_α`,
   `n`-fold Π₁-reflecting on `X_α`, and not `(n + 1)`-fold Π₁-reflecting on `X_α`.
-/

namespace OMA.S_mo_419900

/-- Exponents `< ω²`, represented as `ω · hi + lo` in lexicographic order. -/
structure OrdExp where
  hi : Nat
  lo : Nat
  deriving DecidableEq

/-- Strict lexicographic order on `OrdExp`. -/
def OrdExp.lt (a b : OrdExp) : Bool :=
  a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)

/-- A single term `ω^exp · coeff` in Cantor Normal Form. -/
structure OrdTerm where
  exp : OrdExp
  coeff : Nat
  deriving DecidableEq

/-- Predicate asserting that a list of terms is a valid Cantor Normal Form:
    strictly decreasing exponents and strictly positive coefficients. -/
def IsCNF : List OrdTerm → Prop
  | [] => True
  | [t] => 0 < t.coeff
  | t₁ :: t₂ :: rest =>
      0 < t₁.coeff ∧ OrdExp.lt t₂.exp t₁.exp = true ∧ IsCNF (t₂ :: rest)

/-- Constructive ordinals below `ω^(ω²)` in Cantor Normal Form. -/
structure Ord where
  terms : List OrdTerm
  valid : IsCNF terms

/-- Strict lexicographic comparison of Cantor Normal Form term lists. -/
def termsLt : List OrdTerm → List OrdTerm → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | t₁ :: r₁, t₂ :: r₂ =>
      if OrdExp.lt t₁.exp t₂.exp then true
      else if OrdExp.lt t₂.exp t₁.exp then false
      else if t₁.coeff < t₂.coeff then true
      else if t₂.coeff < t₁.coeff then false
      else termsLt r₁ r₂

/-- Strict order on `Ord`. -/
def Ord.lt (a b : Ord) : Prop := termsLt a.terms b.terms = true

/-- Non-strict order on `Ord`. -/
def Ord.le (a b : Ord) : Prop := a.lt b ∨ a = b

/-- The zero ordinal `0`. -/
def Ord.zero : Ord := ⟨[], trivial⟩

/-- The ordinal `ω^n` for `n : Nat`. -/
def Ord.omegaPow (n : Nat) : Ord :=
  ⟨[⟨⟨0, n⟩, 1⟩], Nat.zero_lt_one⟩

/-- Shifting exponents by `ω`: maps `ω^e` to `ω^(ω + e)`. -/
def shiftTerms : List OrdTerm → List OrdTerm
  | [] => []
  | t :: rest => ⟨⟨t.exp.hi + 1, t.exp.lo⟩, t.coeff⟩ :: shiftTerms rest

/-- Left multiplication by `ω^ω`: maps `θ` to `ω^ω · θ`. -/
def Ord.mulOmegaOmega (θ : Ord) : Ord :=
  ⟨shiftTerms θ.terms, by
    let rec go : ∀ l, IsCNF l → IsCNF (shiftTerms l)
      | [], _ => trivial
      | [_], h => h
      | t₁ :: t₂ :: rest, ⟨hc, hlt, hr⟩ =>
          ⟨hc, by
            unfold OrdExp.lt at hlt ⊢
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlt ⊢
            rcases hlt with h1 | ⟨h1, h2⟩
            · exact Or.inl (Nat.add_lt_add_right h1 1)
            · exact Or.inr ⟨congrArg (· + 1) h1, h2⟩,
           go (t₂ :: rest) hr⟩
    exact go θ.terms θ.valid⟩

/-- An ordinal `α` is a limit ordinal if `0 < α` and it has no immediate predecessor. -/
def LimitOrd (α : Ord) : Prop :=
  Ord.zero.lt α ∧ ∀ (β : Ord), β.lt α → ∃ (γ : Ord), β.lt γ ∧ γ.lt α

/-- `DividesOmegaPow n θ` means `θ > 0` and `ω^n` left-divides `θ`
    (equivalently, every Cantor Normal Form term of `θ` has exponent `≥ (0, n)`). -/
def DividesOmegaPow (n : Nat) (θ : Ord) : Prop :=
  θ.terms ≠ [] ∧ ∀ t ∈ θ.terms, OrdExp.lt t.exp ⟨0, n⟩ = false

/-- Cofinality of a class `X` below an ordinal `α`. -/
def CofinalBelow (α : Ord) (X : Ord → Prop) : Prop :=
  ∀ (γ : Ord), γ.lt α → ∃ (β : Ord), γ.lt β ∧ β.lt α ∧ X β

/-- Cantor-Bendixson derived set (limit points) of a class `X`. -/
def DerivedSet (X : Ord → Prop) : Ord → Prop :=
  fun α => LimitOrd α ∧ CofinalBelow α X

/-- `n`-th iterated Cantor-Bendixson derived set of `X`. -/
def IterDerived : Nat → (Ord → Prop) → Ord → Prop
  | 0, X => X
  | n + 1, X => DerivedSet (IterDerived n X)

/-- A class `C` is closed and unbounded (club) below `α`. -/
def IsClubBelow (α : Ord) (C : Ord → Prop) : Prop :=
  CofinalBelow α C ∧ ∀ (β : Ord), β.lt α → LimitOrd β → CofinalBelow β C → C β

/-- `α` is stationary on `X` if `X` meets every club below `α`. -/
def StationaryBelow (α : Ord) (X : Ord → Prop) : Prop :=
  ∀ C, IsClubBelow α C → ∃ (β : Ord), β.lt α ∧ C β ∧ X β

/-- A strictly increasing, continuous, closed-range normal enumeration of ordinals. -/
structure NormalEnum where
  fn : Ord → Ord
  strictMono : ∀ {a b : Ord}, a.lt b → (fn a).lt (fn b)
  continuous : ∀ {θ : Ord}, LimitOrd θ → ∀ (γ : Ord), γ.lt (fn θ) →
    ∃ (ξ : Ord), ξ.lt θ ∧ γ.lt (fn ξ)
  closed : ∀ {β θ : Ord}, β.lt (fn θ) → LimitOrd β →
    CofinalBelow β (fun x => ∃ (ξ : Ord), Ord.zero.lt ξ ∧ ξ.lt θ ∧ x = fn ξ) →
    ∃ (η : Ord), Ord.zero.lt η ∧ η.lt θ ∧ β = fn η

/-- Bounded (`Δ₀`) first-order formulas in the language of set theory `{=, ∈}`
    using de Bruijn variable indices. -/
inductive Delta0 : Type
  | eq (i j : Nat) : Delta0
  | mem (i j : Nat) : Delta0
  | not (φ : Delta0) : Delta0
  | and (φ ψ : Delta0) : Delta0
  | bEx (boundVar : Nat) (body : Delta0) : Delta0

/-- Strict upper bound on free variable indices in a `Delta0` formula. -/
def Delta0.fvBound : Delta0 → Nat
  | .eq i j => max (i + 1) (j + 1)
  | .mem i j => max (i + 1) (j + 1)
  | .not φ => φ.fvBound
  | .and φ ψ => max φ.fvBound ψ.fvBound
  | .bEx b body => max (b + 1) (body.fvBound - 1)

/-- `Σ₁` formulas: a block of existential quantifiers over a `Δ₀` matrix. -/
structure Sigma1 where
  exCount : Nat
  matrix : Delta0

/-- Strict upper bound on free variable indices of a `Σ₁` formula. -/
def Sigma1.fvBound (φ : Sigma1) : Nat := φ.matrix.fvBound - φ.exCount

/-- `Π₁` formulas: a block of universal quantifiers over a `Δ₀` matrix. -/
structure Pi1 where
  allCount : Nat
  matrix : Delta0

/-- Strict upper bound on free variable indices of a `Π₁` formula. -/
def Pi1.fvBound (φ : Pi1) : Nat := φ.matrix.fvBound - φ.allCount

/-- `Π₂` formulas: a block of universal quantifiers followed by existential
    quantifiers over a `Δ₀` matrix. -/
structure Pi2 where
  allCount : Nat
  exCount : Nat
  matrix : Delta0

/-- Strict upper bound on free variable indices of a `Π₂` formula. -/
def Pi2.fvBound (φ : Pi2) : Nat := φ.matrix.fvBound - (φ.allCount + φ.exCount)

/-- Extending a variable assignment by binding de Bruijn index `0` to `a`. -/
def consEnv {U : Type} (a : U) (env : Nat → U) : Nat → U
  | 0 => a
  | n + 1 => env n

/-- A cumulative, transitive, strictly growing hierarchy of `∈`-structures
    `(M_α, ∈)` indexed by `Ord`. -/
structure CumHierarchy where
  U : Type
  mem : U → U → Prop
  dom : Ord → U → Prop
  mono : ∀ {β α : Ord} {x : U}, Ord.le β α → dom β x → dom α x
  trans : ∀ {α : Ord} {x y : U}, dom α x → mem y x → dom α y
  cumul : ∀ {α : Ord} {x : U}, LimitOrd α → dom α x → ∃ (β : Ord), β.lt α ∧ dom β x
  strict_growth : ∀ {γ α : Ord}, γ.lt α → ∃ x, dom α x ∧ ¬ dom γ x

/-- Tarski satisfaction for `Δ₀` formulas at stage `α` of `H`. -/
def satD0 (H : CumHierarchy) (α : Ord) : Delta0 → (Nat → H.U) → Prop
  | .eq i j, env => env i = env j
  | .mem i j, env => H.mem (env i) (env j)
  | .not φ, env => ¬ satD0 H α φ env
  | .and φ ψ, env => satD0 H α φ env ∧ satD0 H α ψ env
  | .bEx b body, env => ∃ x, H.mem x (env b) ∧ satD0 H α body (consEnv x env)

/-- Satisfaction for a block of `k` existential quantifiers over domain `P`. -/
def satExBlock {U : Type} (P : U → Prop) : Nat → ((Nat → U) → Prop) → (Nat → U) → Prop
  | 0, body, env => body env
  | k + 1, body, env => ∃ x, P x ∧ satExBlock P k body (consEnv x env)

/-- Satisfaction for a block of `k` universal quantifiers over domain `P`. -/
def satAllBlock {U : Type} (P : U → Prop) : Nat → ((Nat → U) → Prop) → (Nat → U) → Prop
  | 0, body, env => body env
  | k + 1, body, env => ∀ x, P x → satAllBlock P k body (consEnv x env)

/-- Satisfaction for `Σ₁`, `Π₁`, and `Π₂` formulas at stage `α` of `H`. -/
def satS1 (H : CumHierarchy) (α : Ord) (φ : Sigma1) (env : Nat → H.U) : Prop :=
  satExBlock (H.dom α) φ.exCount (satD0 H α φ.matrix) env

def satP1 (H : CumHierarchy) (α : Ord) (φ : Pi1) (env : Nat → H.U) : Prop :=
  satAllBlock (H.dom α) φ.allCount (satD0 H α φ.matrix) env

def satP2 (H : CumHierarchy) (α : Ord) (φ : Pi2) (env : Nat → H.U) : Prop :=
  satAllBlock (H.dom α) φ.allCount
    (satExBlock (H.dom α) φ.exCount (satD0 H α φ.matrix)) env

/-- All free-variable parameters up to `bound` belong to the stage domain `P`. -/
def ParamsIn {U : Type} (P : U → Prop) (bound : Nat) (env : Nat → U) : Prop :=
  ∀ i, i < bound → P (env i)

/-- Richter-Aczel `Π₁`-reflection of stage `α` on class `X`. -/
def Pi1Reflecting (H : CumHierarchy) (α : Ord) (X : Ord → Prop) : Prop :=
  ∀ (φ : Pi1) (env : Nat → H.U),
    ParamsIn (H.dom α) φ.fvBound env →
    satP1 H α φ env →
    ∃ (β : Ord), β.lt α ∧ X β ∧ ParamsIn (H.dom β) φ.fvBound env ∧ satP1 H β φ env

/-- Richter-Aczel `Π₂`-reflection of stage `α` on class `X`. -/
def Pi2Reflecting (H : CumHierarchy) (α : Ord) (X : Ord → Prop) : Prop :=
  ∀ (φ : Pi2) (env : Nat → H.U),
    ParamsIn (H.dom α) φ.fvBound env →
    satP2 H α φ env →
    ∃ (β : Ord), β.lt α ∧ X β ∧ ParamsIn (H.dom β) φ.fvBound env ∧ satP2 H β φ env

/-- Iterated `n`-fold `Π₁`-reflection on `X`:
    `0`-fold is membership in `X`, and `(n + 1)`-fold is `Π₁`-reflection on the
    class of `n`-fold `Π₁`-reflecting ordinals. -/
def IterPi1Reflecting (H : CumHierarchy) : Nat → Ord → (Ord → Prop) → Prop
  | 0, α, X => X α
  | n + 1, α, X => Pi1Reflecting H α (fun σ => IterPi1Reflecting H n σ X)

/-- `Σ₁`-elementary substructure relation `M_β ≺_{Σ₁} M_α`. -/
def Sigma1Elem (H : CumHierarchy) (β α : Ord) : Prop :=
  β.lt α ∧ ∀ (φ : Sigma1) (env : Nat → H.U),
    ParamsIn (H.dom β) φ.fvBound env →
    (satS1 H β φ env ↔ satS1 H α φ env)

/-- The class `X_α = {β < α | M_β ≺_{Σ₁} M_α}` of `Σ₁`-elementary substages. -/
def Sigma1Sub (H : CumHierarchy) (α : Ord) : Ord → Prop :=
  fun β => Sigma1Elem H β α

/-- Main theorem for MathOverflow 419900:
    characterizing when `Π₂`-reflection on `X` fails to imply iterated
    `Π₁`-reflection on `X`. -/
theorem main :
    -- Part 1: Richter-Aczel equivalence between iterated Π₁-reflection and
    -- iterated Cantor-Bendixson derived sets for any cumulative hierarchy
    (∀ (H : CumHierarchy) (α : Ord) (X : Ord → Prop) (n : Nat),
      LimitOrd α → 0 < n →
      (IterPi1Reflecting H n α X ↔ IterDerived n X α)) ∧
    -- Part 2: Cofinality of Σ₁-elementary substages implies Π₂-reflection
    (∀ (H : CumHierarchy) (α : Ord),
      LimitOrd α →
      CofinalBelow α (Sigma1Sub H α) →
      Pi2Reflecting H α (Sigma1Sub H α)) ∧
    -- Part 3: Contrast with stationarity under cofinality > ω club closure
    (∀ (H : CumHierarchy) (α : Ord) (X : Ord → Prop),
      LimitOrd α →
      (∀ Y, CofinalBelow α Y → CofinalBelow α (DerivedSet Y)) →
      StationaryBelow α X →
      ∀ n, 0 < n → IterPi1Reflecting H n α X) ∧
    -- Part 4: Exact topographical characterization of failure points for any
    -- closed class enumerated by a normal function
    (∀ (H : CumHierarchy) (e : NormalEnum) (θ : Ord) (n : Nat),
      Ord.zero.lt θ → 0 < n →
      let X : Ord → Prop := fun β => ∃ (ξ : Ord), Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = e.fn ξ
      (IterPi1Reflecting H n (e.fn θ) X ↔ DividesOmegaPow n θ) ∧
      ((IterPi1Reflecting H n (e.fn θ) X ∧ ¬ IterPi1Reflecting H (n + 1) (e.fn θ) X) ↔
        (DividesOmegaPow n θ ∧ ¬ DividesOmegaPow (n + 1) θ))) ∧
    -- Part 5: Constructive witness hierarchy realizing arbitrary finite
    -- iteration depth n ≥ 1 before Π₁-reflection fails while Π₂-reflection holds
    (∃ H : CumHierarchy,
      (∀ (θ : Ord), Ord.zero.lt θ →
        ∀ (β : Ord), Sigma1Elem H β (Ord.mulOmegaOmega θ) ↔
          ∃ (ξ : Ord), Ord.zero.lt ξ ∧ ξ.lt θ ∧ β = Ord.mulOmegaOmega ξ) ∧
      (∀ (n : Nat) (θ : Ord), 0 < n →
        DividesOmegaPow n θ → ¬ DividesOmegaPow (n + 1) θ →
        let α := Ord.mulOmegaOmega θ
        Pi2Reflecting H α (Sigma1Sub H α) ∧
        IterPi1Reflecting H n α (Sigma1Sub H α) ∧
        ¬ IterPi1Reflecting H (n + 1) α (Sigma1Sub H α)) ∧
      (∀ n : Nat, 0 < n →
        let α := Ord.mulOmegaOmega (Ord.omegaPow n)
        Pi2Reflecting H α (Sigma1Sub H α) ∧
        IterPi1Reflecting H n α (Sigma1Sub H α) ∧
        ¬ IterPi1Reflecting H (n + 1) α (Sigma1Sub H α))) := by
  sorry

end OMA.S_mo_419900
