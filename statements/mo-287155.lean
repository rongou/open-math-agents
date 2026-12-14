import Mathlib.Data.List.Perm.Basic

/-!
# Linear Logic with Storage Preserving Positives

Formalizes a first-order intuitionistic dual-zone linear logic sequent calculus
(in the style of Girard's LU / Pfenning's LV, with an unrestricted modal context zone
and a linear context zone) enhanced with modal-zone left rules for the positive
connectives and quantifiers (tensor, additive disjunction, additive falsity, and
existential quantification), addressing MathOverflow 287155:

1. Exact preservation of positive connectives and quantifiers by the storage modality:
   !(A ⊗ B) ⊣⊢ !A ⊗ !B, !(A ⊕ B) ⊣⊢ !A ⊕ !B, !(∃x. A) ⊣⊢ ∃x. !A, !1 ⊣⊢ 1, !0 ⊣⊢ 0,
   alongside the standard exponential comonad and Seely laws.
2. Consistency and strict linearity (non-collapse): falsity is unprovable, and linear
   weakening, contraction, and promotion fail for atomic formulas.
3. Failure of naive cut-elimination: !(1 ⊸ (P ⊗ Q)) ⊢ P is derivable in the calculus
   with cut, but not in its cut-free fragment.
-/

namespace OMA.S_mo_287155

/-- Formulas of first-order intuitionistic linear logic with de Bruijn variable indices. -/
inductive Formula : Type where
  | atom : ℕ → ℕ → Formula
  | one : Formula
  | zero : Formula
  | top : Formula
  | tensor : Formula → Formula → Formula
  | lolli : Formula → Formula → Formula
  | oplus : Formula → Formula → Formula
  | with_ : Formula → Formula → Formula
  | bang : Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq

/-- De Bruijn index shifting above cutoff `c`. -/
def shiftVar (c x : ℕ) : ℕ :=
  if x < c then x else x + 1

/-- Shift free de Bruijn variables in a formula above cutoff `c`. -/
def Formula.shift (c : ℕ) : Formula → Formula
  | .atom p x => .atom p (shiftVar c x)
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .tensor A B => .tensor (A.shift c) (B.shift c)
  | .lolli A B => .lolli (A.shift c) (B.shift c)
  | .oplus A B => .oplus (A.shift c) (B.shift c)
  | .with_ A B => .with_ (A.shift c) (B.shift c)
  | .bang A => .bang (A.shift c)
  | .ex A => .ex (A.shift (c + 1))

/-- Substitute de Bruijn variable `t` for index `c`, shifting indices above `c` down by 1. -/
def substVar (c t x : ℕ) : ℕ :=
  if x < c then x else if x = c then t else x - 1

/-- Substitute de Bruijn variable `t` for index `c` in a formula. -/
def Formula.subst (c t : ℕ) : Formula → Formula
  | .atom p x => .atom p (substVar c t x)
  | .one => .one
  | .zero => .zero
  | .top => .top
  | .tensor A B => .tensor (A.subst c t) (B.subst c t)
  | .lolli A B => .lolli (A.subst c t) (B.subst c t)
  | .oplus A B => .oplus (A.subst c t) (B.subst c t)
  | .with_ A B => .with_ (A.subst c t) (B.subst c t)
  | .bang A => .bang (A.subst c t)
  | .ex A => .ex (A.subst (c + 1) (t + 1))

/-- Dual-zone sequent calculus `Γ ; Δ ⊢ C` for intuitionistic first-order linear logic
with modal-zone positive left rules. The boolean flag `allowCut` toggles admissibility
of explicit linear and modal cut rules. -/
inductive Prov (allowCut : Bool) : List Formula → List Formula → Formula → Prop where
  | id (Γ : List Formula) (A : Formula) :
      Prov allowCut Γ [A] A
  | exchLin {Γ Δ₁ Δ₂ C} :
      List.Perm Δ₁ Δ₂ → Prov allowCut Γ Δ₁ C → Prov allowCut Γ Δ₂ C
  | modalSub {Γ₁ Γ₂ Δ C} :
      (∀ A, A ∈ Γ₁ → A ∈ Γ₂) → Prov allowCut Γ₁ Δ C → Prov allowCut Γ₂ Δ C
  | derelict {Γ Δ A C} :
      A ∈ Γ → Prov allowCut Γ (A :: Δ) C → Prov allowCut Γ Δ C
  | oneR (Γ : List Formula) :
      Prov allowCut Γ [] .one
  | oneL {Γ Δ C} :
      Prov allowCut Γ Δ C → Prov allowCut Γ (.one :: Δ) C
  | zeroL (Γ Δ : List Formula) (C : Formula) :
      Prov allowCut Γ (.zero :: Δ) C
  | topR (Γ Δ : List Formula) :
      Prov allowCut Γ Δ .top
  | tensorL {Γ Δ A B C} :
      Prov allowCut Γ (A :: B :: Δ) C → Prov allowCut Γ (.tensor A B :: Δ) C
  | tensorR {Γ Δ₁ Δ₂ A B} :
      Prov allowCut Γ Δ₁ A → Prov allowCut Γ Δ₂ B →
      Prov allowCut Γ (Δ₁ ++ Δ₂) (.tensor A B)
  | lolliL {Γ Δ₁ Δ₂ A B C} :
      Prov allowCut Γ Δ₁ A → Prov allowCut Γ (B :: Δ₂) C →
      Prov allowCut Γ (.lolli A B :: (Δ₁ ++ Δ₂)) C
  | lolliR {Γ Δ A B} :
      Prov allowCut Γ (A :: Δ) B → Prov allowCut Γ Δ (.lolli A B)
  | oplusL {Γ Δ A B C} :
      Prov allowCut Γ (A :: Δ) C → Prov allowCut Γ (B :: Δ) C →
      Prov allowCut Γ (.oplus A B :: Δ) C
  | oplusR1 {Γ Δ A B} :
      Prov allowCut Γ Δ A → Prov allowCut Γ Δ (.oplus A B)
  | oplusR2 {Γ Δ A B} :
      Prov allowCut Γ Δ B → Prov allowCut Γ Δ (.oplus A B)
  | withL1 {Γ Δ A B C} :
      Prov allowCut Γ (A :: Δ) C → Prov allowCut Γ (.with_ A B :: Δ) C
  | withL2 {Γ Δ A B C} :
      Prov allowCut Γ (B :: Δ) C → Prov allowCut Γ (.with_ A B :: Δ) C
  | withR {Γ Δ A B} :
      Prov allowCut Γ Δ A → Prov allowCut Γ Δ B → Prov allowCut Γ Δ (.with_ A B)
  | exL {Γ Δ A C} :
      Prov allowCut (Γ.map (Formula.shift 0)) (A :: Δ.map (Formula.shift 0)) (C.shift 0) →
      Prov allowCut Γ (.ex A :: Δ) C
  | exR {Γ Δ A} (t : ℕ) :
      Prov allowCut Γ Δ (A.subst 0 t) → Prov allowCut Γ Δ (.ex A)
  | bangL {Γ Δ A C} :
      Prov allowCut (A :: Γ) Δ C → Prov allowCut Γ (.bang A :: Δ) C
  | bangR {Γ A} :
      Prov allowCut Γ [] A → Prov allowCut Γ [] (.bang A)
  | modalTensorL {Γ Δ A B C} :
      Prov allowCut (A :: B :: Γ) Δ C → Prov allowCut (.tensor A B :: Γ) Δ C
  | modalOplusL {Γ Δ A B C} :
      Prov allowCut (A :: Γ) Δ C → Prov allowCut (B :: Γ) Δ C →
      Prov allowCut (.oplus A B :: Γ) Δ C
  | modalZeroL (Γ Δ : List Formula) (C : Formula) :
      Prov allowCut (.zero :: Γ) Δ C
  | modalExL {Γ Δ A C} :
      Prov allowCut (A :: Γ.map (Formula.shift 0)) (Δ.map (Formula.shift 0)) (C.shift 0) →
      Prov allowCut (.ex A :: Γ) Δ C
  | cutLin {Γ Δ₁ Δ₂ A C} :
      allowCut = true →
      Prov allowCut Γ Δ₁ A → Prov allowCut Γ (A :: Δ₂) C →
      Prov allowCut Γ (Δ₁ ++ Δ₂) C
  | cutModal {Γ Δ A C} :
      allowCut = true →
      Prov allowCut Γ [] A → Prov allowCut (A :: Γ) Δ C →
      Prov allowCut Γ Δ C

/-- Main theorem: in the dual-zone linear logic sequent calculus with modal-zone positive
left rules, (1) the storage modality `!` preserves `⊗`, `⊕`, `∃`, `1`, and `0` while
satisfying the standard exponential comonad and Seely laws, (2) the calculus is consistent
and strictly linear (non-collapsing), and (3) naive cut-elimination fails at
`!(1 ⊸ (P ⊗ Q)) ⊢ P`. -/
theorem main :
    (∀ A B : Formula,
      (Prov true [] [.bang (.tensor A B)] (.tensor (.bang A) (.bang B)) ∧
        Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.tensor A B))) ∧
      (Prov true [] [.bang (.oplus A B)] (.oplus (.bang A) (.bang B)) ∧
        Prov true [] [.oplus (.bang A) (.bang B)] (.bang (.oplus A B))) ∧
      (Prov true [] [.bang (.ex A)] (.ex (.bang A)) ∧
        Prov true [] [.ex (.bang A)] (.bang (.ex A))) ∧
      (Prov true [] [.bang .one] .one ∧ Prov true [] [.one] (.bang .one)) ∧
      (Prov true [] [.bang .zero] .zero ∧ Prov true [] [.zero] (.bang .zero)) ∧
      (Prov true [] [.bang A] A ∧
        Prov true [] [.bang A] (.bang (.bang A)) ∧
        Prov true [] [.bang A] (.tensor (.bang A) (.bang A)) ∧
        Prov true [] [.bang A] .one) ∧
      (Prov true [] [.bang (.with_ A B)] (.tensor (.bang A) (.bang B)) ∧
        Prov true [] [.tensor (.bang A) (.bang B)] (.bang (.with_ A B)))) ∧
    (¬ Prov true [] [] .zero ∧
      ¬ Prov true [] [.atom 0 0] .one ∧
      ¬ Prov true [] [.atom 0 0] (.tensor (.atom 0 0) (.atom 0 0)) ∧
      ¬ Prov true [] [.atom 0 0] (.bang (.atom 0 0))) ∧
    (Prov true [] [.bang (.lolli .one (.tensor (.atom 0 0) (.atom 1 0)))] (.atom 0 0) ∧
      ¬ Prov false [] [.bang (.lolli .one (.tensor (.atom 0 0) (.atom 1 0)))] (.atom 0 0)) := by
  sorry

end OMA.S_mo_287155
