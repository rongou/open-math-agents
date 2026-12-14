import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_395930

/-!
# Formalization of MathOverflow 395930
Connection between Ralph Loader's combinatorial strong normalization proof for the simply typed
lambda calculus $\lambda^\to$ (via inductively normalizing terms, applicative types, and
substitutive types) and Gentzen's cut-elimination proof for propositional sequent calculus
(via the Mix / multi-cut rule and induction on cut-formula rank).
-/

/-! ### 1. Simple Types, Rank, and Spine Decomposition -/

/-- Simple types (implicational propositional formulas) generated from a base type `base` ($o$). -/
inductive Ty where
  | base : Ty
  | arr : Ty → Ty → Ty
deriving DecidableEq

/-- Formula/type rank (arrow height), matching Gentzen's cut-formula degree. -/
def Ty.rank : Ty → Nat
  | .base => 0
  | .arr A B => Nat.max A.rank B.rank + 1

/-- Iterated arrow constructor `mkArr [σ₁, ..., σₙ] τ = σ₁ → ... → σₙ → τ`. -/
def Ty.mkArr : List Ty → Ty → Ty
  | [], B => B
  | A :: As, B => .arr A (Ty.mkArr As B)

/-- Argument spine of a simple type: `spine (σ₁ → ... → σₙ → o) = [σ₁, ..., σₙ]`. -/
def Ty.spine : Ty → List Ty
  | .base => []
  | .arr A B => A :: B.spine

/-! ### 2. Simply Typed Lambda Calculus ($\lambda^\to$) in de Bruijn Form -/

/-- Untyped $\lambda$-terms in de Bruijn index representation. -/
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
deriving DecidableEq

/-- Shift free de Bruijn indices `≥ c` upward by `d`. -/
def lift (c d : Nat) : Term → Term
  | .var n => if n < c then .var n else .var (n + d)
  | .lam t => .lam (lift (c + 1) d t)
  | .app t u => .app (lift c d t) (lift c d u)

/-- Capture-avoiding single-variable substitution `t[r / k]` (lowering indices `> k` by 1). -/
def subst (k : Nat) (r : Term) : Term → Term
  | .var n =>
      if n < k then .var n
      else if n = k then r
      else .var (n - 1)
  | .lam t => .lam (subst (k + 1) (lift 0 1 r) t)
  | .app t u => .app (subst k r t) (subst k r u)

/-- Spine application `appList t [u₁, ..., uₙ] = (((t u₁) u₂) ... uₙ)`. -/
def appList : Term → List Term → Term
  | t, [] => t
  | t, u :: us => appList (.app t u) us

/-- Simple typing judgment $\Gamma \vdash t : \sigma$ in de Bruijn contexts. -/
inductive HasType : List Ty → Term → Ty → Prop where
  | var {Γ : List Ty} {n : Nat} {σ : Ty} :
      Γ[n]? = some σ → HasType Γ (.var n) σ
  | lam {Γ : List Ty} {t : Term} {σ τ : Ty} :
      HasType (σ :: Γ) t τ → HasType Γ (.lam t) (.arr σ τ)
  | app {Γ : List Ty} {t r : Term} {σ τ : Ty} :
      HasType Γ t (.arr σ τ) → HasType Γ r σ → HasType Γ (.app t r) τ

/-- One-step $\beta$-reduction $t \to_\beta t'$. -/
inductive BetaStep : Term → Term → Prop where
  | beta (t r : Term) : BetaStep (.app (.lam t) r) (subst 0 r t)
  | lam {t t' : Term} : BetaStep t t' → BetaStep (.lam t) (.lam t')
  | appL {t t' r : Term} : BetaStep t t' → BetaStep (.app t r) (.app t' r)
  | appR {t r r' : Term} : BetaStep r r' → BetaStep (.app t r) (.app t r')

/-- Reflexive-transitive closure $t \to_\beta^* t'$ of $\beta$-reduction. -/
inductive BetaStar : Term → Term → Prop where
  | refl (t : Term) : BetaStar t t
  | step {t t' t'' : Term} : BetaStep t t' → BetaStar t' t'' → BetaStar t t''

/-- Strong normalization: every $\beta$-reduction sequence starting from `t` terminates. -/
def SN (t : Term) : Prop :=
  Acc (fun t' t => BetaStep t t') t

/-! ### 3. Loader's Inductively Normalizing Terms, Applicative Types & Substitutive Types -/

/-- Inductively normalizing terms (`IN`), following Joachimski–Matthes and Loader §3.3. -/
inductive IN : Term → Prop where
  | var (n : Nat) (us : List Term) : (∀ u ∈ us, IN u) → IN (appList (.var n) us)
  | lam {t : Term} : IN t → IN (.lam t)
  | beta {t r : Term} {us : List Term} :
      IN (appList (subst 0 r t) us) → IN r → IN (appList (.app (.lam t) r) us)

/-- A type $\sigma$ is applicative if applying any `IN` term of type $\sigma \to \tau$
to any `IN` term of type $\sigma$ preserves `IN`. -/
def IsApplicative (σ : Ty) : Prop :=
  ∀ (Γ : List Ty) (τ : Ty) (t r : Term),
    HasType Γ t (.arr σ τ) → HasType Γ r σ → IN t → IN r → IN (.app t r)

/-- A type $\sigma$ is substitutive if substituting any `IN` term of type $\sigma$
for a free variable of type $\sigma$ in any `IN` term preserves `IN`
(the $\lambda$-calculus analogue of Gentzen's Mix / multi-cut rule). -/
def IsSubstitutive (σ : Ty) : Prop :=
  ∀ (Γ₁ Γ₂ : List Ty) (τ : Ty) (t r : Term),
    HasType (Γ₁ ++ σ :: Γ₂) t τ → HasType (Γ₁ ++ Γ₂) r σ →
    IN t → IN r → IN (subst Γ₁.length r t)

/-! ### 4. Gentzen's Propositional Sequent Calculus (Cut-Free, Cut, and Mix Rule) -/

/-- Cut-free implicational sequent calculus $\Gamma \vdash_{\mathrm{cf}} C$. -/
inductive CutFree : List Ty → Ty → Prop where
  | ax {Γ : List Ty} {C : Ty} : C ∈ Γ → CutFree Γ C
  | impR {Γ : List Ty} {A B : Ty} : CutFree (A :: Γ) B → CutFree Γ (.arr A B)
  | impL {Γ : List Ty} {A B C : Ty} :
      .arr A B ∈ Γ → CutFree Γ A → CutFree (B :: Γ) C → CutFree Γ C

/-- Implicational sequent calculus with Cut $\Gamma \vdash_{\mathrm{cut}} C$. -/
inductive SeqProof : List Ty → Ty → Prop where
  | ax {Γ : List Ty} {C : Ty} : C ∈ Γ → SeqProof Γ C
  | impR {Γ : List Ty} {A B : Ty} : SeqProof (A :: Γ) B → SeqProof Γ (.arr A B)
  | impL {Γ : List Ty} {A B C : Ty} :
      .arr A B ∈ Γ → SeqProof Γ A → SeqProof (B :: Γ) C → SeqProof Γ C
  | cut {Γ : List Ty} {A C : Ty} :
      SeqProof Γ A → SeqProof (A :: Γ) C → SeqProof Γ C

/-- Gentzen's Mix (multi-cut) admissibility at formula $A$: eliminating all copies of $A$
from the context $\Delta$ simultaneously. -/
def MixAdmissible (A : Ty) : Prop :=
  ∀ (Γ Δ : List Ty) (C : Ty),
    CutFree Γ A → CutFree Δ C → CutFree (Γ ++ Δ.filter (fun B => decide (B ≠ A))) C

/-! ### 5. Main Theorem Statement -/

theorem main :
    -- Part 1: Exact equivalence between inductively normalizing (`IN`) and strongly normalizing (`SN`) terms
    (∀ t : Term, IN t ↔ SN t) ∧
    -- Part 2: Loader's combinatorial SN proof via type-rank induction (substitutive ↔ applicative)
    ((∀ σ : Ty, Ty.mkArr σ.spine .base = σ ∧ ∀ τ ∈ σ.spine, τ.rank < σ.rank) ∧
     (∀ σ : Ty, IsSubstitutive σ → IsApplicative σ) ∧
     (∀ σ : Ty, (∀ τ : Ty, τ.rank < σ.rank → IsApplicative τ) → IsSubstitutive σ) ∧
     (∀ σ : Ty, IsSubstitutive σ ∧ IsApplicative σ) ∧
     (∀ (Γ : List Ty) (t : Term) (σ : Ty), HasType Γ t σ → IN t ∧ SN t)) ∧
    -- Part 3: Gentzen's cut-elimination via Mix-rule induction on cut-formula rank
    ((∀ A : Ty, (∀ B : Ty, B.rank < A.rank → MixAdmissible B) → MixAdmissible A) ∧
     (∀ A : Ty, MixAdmissible A) ∧
     (∀ (Γ : List Ty) (C : Ty), SeqProof Γ C → CutFree Γ C)) ∧
    -- Part 4: Curry–Howard correspondence between cut-free proofs, normal forms, and SN
    ((∀ (Γ : List Ty) (C : Ty), CutFree Γ C →
        ∃ t : Term, HasType Γ t C ∧ ∀ t', ¬ BetaStep t t') ∧
     (∀ (Γ : List Ty) (t : Term) (C : Ty), HasType Γ t C →
        SeqProof Γ C ∧ CutFree Γ C ∧
        ∃ t₀ : Term, BetaStar t t₀ ∧ HasType Γ t₀ C ∧ ∀ t', ¬ BetaStep t₀ t')) := by
  sorry

end OMA.S_mo_395930
