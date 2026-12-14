import Mathlib.Order.Heyting.Basic

/-!
# MathOverflow 405055: Is intuitionistic predicate logic (semantically) complete or incomplete?

Full first-order intuitionistic predicate logic (IQC) is constructively sound and complete with
respect to Heyting algebra semantics (Troelstra & van Dalen, via the Lindenbaum-Tarski algebra),
whereas it is strictly incomplete with respect to restricted classes of Kripke models (finite
Kripke models, constant-domain Kripke models, and one-world classical/Boolean models).

We formalize full first-order IQC with de Bruijn indices (`⊥`, `∧`, `∨`, `→`, `∀`, `∃`, and
arbitrary-arity predicates), Heyting algebra semantics (`HeytingModel`), and Kripke semantics
(`KripkeModel`), and prove constructively (without `Classical.choice`):
1. Soundness and completeness of full IQC for Heyting algebra semantics:
   `Provable [] φ ↔ ValidInHeyting φ`.
2. Soundness of full IQC for Kripke semantics: `Provable [] φ → ValidInKripke φ`.
3. Finite-Kripke incompleteness: the double-negation shift formula
   `DNS = (∀x, ¬¬P(x)) → ¬¬(∀x, P(x))` holds in every finite Kripke model, yet is unprovable in
   full IQC.
4. Constant-domain and Boolean separation: the constant-domain schema
   `CD = (∀x, P(x) ∨ Q) → (∀x, P(x)) ∨ Q` holds in every decidable constant-domain Kripke model
   and `LEM = Q ∨ ¬Q` holds in every decidable one-world Kripke model, yet neither is provable in
   full IQC.
-/

namespace OMA.S_mo_405055

/-- Formulas of full first-order intuitionistic predicate logic (IQC) with de Bruijn variables. -/
inductive Formula : Type where
  | bot : Formula
  | pred : ℕ → List ℕ → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq

/-- Lift a variable renaming under a quantifier binder. -/
def liftRen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

/-- Simultaneous capture-avoiding variable renaming for de Bruijn formulas. -/
def rename (f : ℕ → ℕ) : Formula → Formula
  | .bot => .bot
  | .pred p args => .pred p (args.map f)
  | .and φ ψ => .and (rename f φ) (rename f ψ)
  | .or φ ψ => .or (rename f φ) (rename f ψ)
  | .imp φ ψ => .imp (rename f φ) (rename f ψ)
  | .all φ => .all (rename (liftRen f) φ)
  | .ex φ => .ex (rename (liftRen f) φ)

/-- Shift all free variables up by 1. -/
def shift : Formula → Formula := rename (· + 1)

/-- Instantiate bound variable `0` with free variable `t` and shift remaining free variables down. -/
def inst0 (t : ℕ) : Formula → Formula :=
  rename (fun n => match n with | 0 => t | k + 1 => k)

/-- Prepend a domain element `d` to a variable assignment `ρ : ℕ → D`. -/
def envCons {D : Type} (d : D) (ρ : ℕ → D) : ℕ → D
  | 0 => d
  | n + 1 => ρ n

/-- Natural deduction proof system for full first-order intuitionistic predicate logic (IQC). -/
inductive Provable : List Formula → Formula → Prop where
  | ax {Γ φ} : φ ∈ Γ → Provable Γ φ
  | botE {Γ φ} : Provable Γ .bot → Provable Γ φ
  | andI {Γ φ ψ} : Provable Γ φ → Provable Γ ψ → Provable Γ (.and φ ψ)
  | andEL {Γ φ ψ} : Provable Γ (.and φ ψ) → Provable Γ φ
  | andER {Γ φ ψ} : Provable Γ (.and φ ψ) → Provable Γ ψ
  | orIL {Γ φ ψ} : Provable Γ φ → Provable Γ (.or φ ψ)
  | orIR {Γ φ ψ} : Provable Γ ψ → Provable Γ (.or φ ψ)
  | orE {Γ φ ψ χ} : Provable Γ (.or φ ψ) → Provable (φ :: Γ) χ → Provable (ψ :: Γ) χ →
      Provable Γ χ
  | impI {Γ φ ψ} : Provable (φ :: Γ) ψ → Provable Γ (.imp φ ψ)
  | impE {Γ φ ψ} : Provable Γ (.imp φ ψ) → Provable Γ φ → Provable Γ ψ
  | allI {Γ φ} : Provable (Γ.map shift) φ → Provable Γ (.all φ)
  | allE {Γ φ} (t : ℕ) : Provable Γ (.all φ) → Provable Γ (inst0 t φ)
  | exI {Γ φ} (t : ℕ) : Provable Γ (inst0 t φ) → Provable Γ (.ex φ)
  | exE {Γ φ ψ} : Provable Γ (.ex φ) → Provable (φ :: Γ.map shift) (shift ψ) → Provable Γ ψ

/-- A Heyting-valued model for full IQC (Rasiowa-Sikorski / Troelstra-van Dalen): a Heyting
algebra `H`, a nonempty domain `D`, predicate interpretations `interp`, and an evaluation map `val`
witnessing the Heyting operations and quantifier infima/suprema. -/
structure HeytingModel where
  H : Type
  instHA : HeytingAlgebra H
  D : Type
  d0 : D
  interp : ℕ → List D → H
  val : Formula → (ℕ → D) → H
  val_bot : ∀ ρ, val .bot ρ = @Bot.bot H instHA.toBot
  val_pred : ∀ p args ρ, val (.pred p args) ρ = interp p (args.map ρ)
  val_and : ∀ φ ψ ρ, val (.and φ ψ) ρ = instHA.inf (val φ ρ) (val ψ ρ)
  val_or : ∀ φ ψ ρ, val (.or φ ψ) ρ = instHA.sup (val φ ρ) (val ψ ρ)
  val_imp : ∀ φ ψ ρ, val (.imp φ ψ) ρ = @HImp.himp H instHA.toHImp (val φ ρ) (val ψ ρ)
  val_all : ∀ φ ρ,
    (∀ d : D, @LE.le H instHA.toLE (val (.all φ) ρ) (val φ (envCons d ρ))) ∧
    (∀ x : H, (∀ d : D, @LE.le H instHA.toLE x (val φ (envCons d ρ))) →
      @LE.le H instHA.toLE x (val (.all φ) ρ))
  val_ex : ∀ φ ρ,
    (∀ d : D, @LE.le H instHA.toLE (val φ (envCons d ρ)) (val (.ex φ) ρ)) ∧
    (∀ x : H, (∀ d : D, @LE.le H instHA.toLE (val φ (envCons d ρ)) x) →
      @LE.le H instHA.toLE (val (.ex φ) ρ) x)

/-- Validity of a formula in all Heyting-valued models. -/
def ValidInHeyting (φ : Formula) : Prop :=
  ∀ (M : HeytingModel) (ρ : ℕ → M.D), M.val φ ρ = @Top.top M.H M.instHA.toTop

/-- A Kripke model for full IQC with partially ordered worlds and monotone domains. -/
structure KripkeModel where
  World : Type
  le : World → World → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {w₁ w₂ w₃}, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  le_antisymm : ∀ {w₁ w₂}, le w₁ w₂ → le w₂ w₁ → w₁ = w₂
  Dom : World → Type
  dom0 : ∀ w, Dom w
  trans : ∀ {w₁ w₂}, le w₁ w₂ → Dom w₁ → Dom w₂
  trans_refl : ∀ w (d : Dom w), trans (le_refl w) d = d
  trans_comp : ∀ {w₁ w₂ w₃} (h₁ : le w₁ w₂) (h₂ : le w₂ w₃) (d : Dom w₁),
    trans h₂ (trans h₁ d) = trans (le_trans h₁ h₂) d
  forcesPred : ∀ w, ℕ → List (Dom w) → Prop
  forcesPred_mono : ∀ {w₁ w₂} (h : le w₁ w₂) p args,
    forcesPred w₁ p args → forcesPred w₂ p (args.map (trans h))

/-- Kripke forcing relation `w ⊩_ρ φ`. -/
def Forces (M : KripkeModel) : ∀ (w : M.World), (ℕ → M.Dom w) → Formula → Prop
  | _, _, .bot => False
  | w, ρ, .pred p args => M.forcesPred w p (args.map ρ)
  | w, ρ, .and φ ψ => Forces M w ρ φ ∧ Forces M w ρ ψ
  | w, ρ, .or φ ψ => Forces M w ρ φ ∨ Forces M w ρ ψ
  | w, ρ, .imp φ ψ => ∀ w' (h : M.le w w'),
      Forces M w' (fun n => M.trans h (ρ n)) φ → Forces M w' (fun n => M.trans h (ρ n)) ψ
  | w, ρ, .all φ => ∀ w' (h : M.le w w') (d : M.Dom w'),
      Forces M w' (envCons d (fun n => M.trans h (ρ n))) φ
  | w, ρ, .ex φ => ∃ d : M.Dom w, Forces M w (envCons d ρ) φ

/-- Validity of a formula in all Kripke models. -/
def ValidInKripke (φ : Formula) : Prop :=
  ∀ (M : KripkeModel) (w : M.World) (ρ : ℕ → M.Dom w), Forces M w ρ φ

/-- Double-negation shift: `(∀x, ¬¬P(x)) → ¬¬(∀x, P(x))`. -/
def dnsFormula : Formula :=
  .imp (.all (.imp (.imp (.pred 0 [0]) .bot) .bot))
       (.imp (.imp (.all (.pred 0 [0])) .bot) .bot)

/-- Constant-domain schema: `(∀x, P(x) ∨ Q) → (∀x, P(x)) ∨ Q`. -/
def cdFormula : Formula :=
  .imp (.all (.or (.pred 0 [0]) (.pred 1 [])))
       (.or (.all (.pred 0 [0])) (.pred 1 []))

/-- Law of excluded middle: `Q ∨ ¬Q`. -/
def lemFormula : Formula :=
  .or (.pred 1 []) (.imp (.pred 1 []) .bot)

theorem main :
    -- 1. Constructive soundness and completeness of full IQC for Heyting algebra semantics.
    (∀ φ : Formula, Provable [] φ ↔ ValidInHeyting φ) ∧
    -- 2. Soundness of full IQC for Kripke semantics.
    (∀ φ : Formula, Provable [] φ → ValidInKripke φ) ∧
    -- 3. Incompleteness of full IQC for finite Kripke models via DNS.
    ((∀ (M : KripkeModel),
        (∃ ws : List M.World, ∀ w : M.World, w ∈ ws) →
        (∀ w₁ w₂ : M.World, Decidable (M.le w₁ w₂)) →
        (∀ w : M.World, ∃ ds : List (M.Dom w), ∀ d : M.Dom w, d ∈ ds) →
        ∀ w ρ, Forces M w ρ dnsFormula) ∧
      ¬ Provable [] dnsFormula) ∧
    -- 4. Separation from constant-domain Kripke models (CD) and 1-world Boolean models (LEM).
    ((∀ (M : KripkeModel),
        (∀ w₁ w₂ (h : M.le w₁ w₂) (d : M.Dom w₂), ∃ d₀ : M.Dom w₁, M.trans h d₀ = d) →
        (∀ w p args, Decidable (M.forcesPred w p args)) →
        ∀ w ρ, Forces M w ρ cdFormula) ∧
      ¬ Provable [] cdFormula ∧
      (∀ (M : KripkeModel),
        (∀ w₁ w₂ : M.World, w₁ = w₂) →
        (∀ w p args, Decidable (M.forcesPred w p args)) →
        ∀ w ρ, Forces M w ρ lemFormula) ∧
      ¬ Provable [] lemFormula) := by
  sorry

end OMA.S_mo_405055
