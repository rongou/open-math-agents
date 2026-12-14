import OMAStatements.S_mo_303562
import Mathlib.Data.Set.Insert

namespace OMA_Helpers

open OMA.S_mo_303562

/-- Insert a value at index `c` in a de Bruijn environment. -/
def insertEnv {α : Type} (c : ℕ) (x : α) (ρ : ℕ → α) : ℕ → α :=
  fun k => if k < c then ρ k else if k = c then x else ρ (k - 1)

lemma insertEnv_zero {α : Type} (x : α) (ρ : ℕ → α) :
    insertEnv 0 x ρ = consEnv x ρ := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp [insertEnv, consEnv]

lemma consEnv_insertEnv {α : Type} (c : ℕ) (x y : α) (ρ : ℕ → α) :
    consEnv y (insertEnv c x ρ) = insertEnv (c + 1) x (consEnv y ρ) := by
  funext k
  cases k with
  | zero => simp [consEnv, insertEnv]
  | succ k =>
    simp only [consEnv, insertEnv]
    by_cases h1 : k < c
    · have h1' : k + 1 < c + 1 := Nat.succ_lt_succ h1
      simp [h1, h1']
    · have h1' : ¬ k + 1 < c + 1 := fun h => h1 (Nat.lt_of_succ_lt_succ h)
      by_cases h2 : k = c
      · subst h2
        simp [h1]
      · have h2' : k + 1 ≠ c + 1 := fun h => h2 (Nat.succ.inj h)
        simp only [h1, h1', h2, h2', ↓reduceIte, Nat.add_sub_cancel]
        cases k with
        | zero =>
          exfalso
          have : c = 0 := by omega
          exact h2 this.symm
        | succ m => rfl

/-- Shift all free set variables `≥ c` up by 1. -/
def shiftSet (c : ℕ) : Formula → Formula
  | Formula.eq t₁ t₂ => Formula.eq t₁ t₂
  | Formula.mem t X => Formula.mem t (if X < c then X else X + 1)
  | Formula.neg φ => Formula.neg (shiftSet c φ)
  | Formula.and φ ψ => Formula.and (shiftSet c φ) (shiftSet c ψ)
  | Formula.exNat φ => Formula.exNat (shiftSet c φ)
  | Formula.exSet φ => Formula.exSet (shiftSet (c + 1) φ)
  | Formula.allSet φ => Formula.allSet (shiftSet (c + 1) φ)

lemma isArithmetical_shiftSet (c : ℕ) {φ : Formula} (h : IsArithmetical φ) :
    IsArithmetical (shiftSet c φ) := by
  induction h with
  | eq t₁ t₂ => exact IsArithmetical.eq t₁ t₂
  | mem t X => exact IsArithmetical.mem t _
  | neg _ ih => exact IsArithmetical.neg ih
  | and _ _ ih₁ ih₂ => exact IsArithmetical.and ih₁ ih₂
  | exNat _ ih => exact IsArithmetical.exNat ih

lemma isAnalytical_shiftSet (c : ℕ) {φ : Formula} (h : IsAnalytical φ) :
    IsAnalytical (shiftSet c φ) := by
  induction h generalizing c with
  | arith h => exact IsAnalytical.arith (isArithmetical_shiftSet c h)
  | exSet _ ih => exact IsAnalytical.exSet (ih (c + 1))
  | allSet _ ih => exact IsAnalytical.allSet (ih (c + 1))

lemma eval_shiftSet (M : Set (Set ℕ)) (c : ℕ) (S : Set ℕ) (φ : Formula)
    (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (shiftSet c φ) ρN (insertEnv c S ρS) ↔ eval M φ ρN ρS := by
  induction φ generalizing c ρN ρS with
  | eq t₁ t₂ => rfl
  | mem t X =>
    simp only [shiftSet, eval, insertEnv]
    by_cases h : X < c
    · simp [h]
    · have h1 : ¬ X + 1 < c := by omega
      have h2 : X + 1 ≠ c := by omega
      simp [h, h1, h2]
  | neg φ ih =>
    simp only [shiftSet, eval]
    exact not_congr (ih c ρN ρS)
  | and φ ψ ih₁ ih₂ =>
    simp only [shiftSet, eval]
    exact and_congr (ih₁ c ρN ρS) (ih₂ c ρN ρS)
  | exNat φ ih =>
    simp only [shiftSet, eval]
    exact exists_congr fun n => ih c (consEnv n ρN) ρS
  | exSet φ ih =>
    simp only [shiftSet, eval]
    refine exists_congr fun T => and_congr_right fun _ => ?_
    rw [consEnv_insertEnv]
    exact ih (c + 1) ρN (consEnv T ρS)
  | allSet φ ih =>
    simp only [shiftSet, eval]
    refine forall_congr' fun T => imp_congr_right fun _ => ?_
    rw [consEnv_insertEnv]
    exact ih (c + 1) ρN (consEnv T ρS)

lemma eval_shiftSet_zero (M : Set (Set ℕ)) (S : Set ℕ) (φ : Formula)
    (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (shiftSet 0 φ) ρN (consEnv S ρS) ↔ eval M φ ρN ρS := by
  rw [← insertEnv_zero]
  exact eval_shiftSet M 0 S φ ρN ρS

/-- Derived connectives: implication and universal first-order quantifier. -/
def impF (φ ψ : Formula) : Formula :=
  Formula.neg (Formula.and φ (Formula.neg ψ))

def allNatF (φ : Formula) : Formula :=
  Formula.neg (Formula.exNat (Formula.neg φ))

lemma isArithmetical_impF {φ ψ : Formula} (h₁ : IsArithmetical φ) (h₂ : IsArithmetical ψ) :
    IsArithmetical (impF φ ψ) :=
  IsArithmetical.neg (IsArithmetical.and h₁ (IsArithmetical.neg h₂))

lemma isArithmetical_allNatF {φ : Formula} (h : IsArithmetical φ) :
    IsArithmetical (allNatF φ) :=
  IsArithmetical.neg (IsArithmetical.exNat (IsArithmetical.neg h))

lemma eval_impF (M : Set (Set ℕ)) (φ ψ : Formula) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (impF φ ψ) ρN ρS ↔ (eval M φ ρN ρS → eval M ψ ρN ρS) := by
  simp only [impF, eval]
  by_cases h : eval M φ ρN ρS <;> simp [h]

lemma eval_allNatF (M : Set (Set ℕ)) (φ : Formula) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (allNatF φ) ρN ρS ↔ ∀ n : ℕ, eval M φ (consEnv n ρN) ρS := by
  simp only [allNatF, eval]
  push Not
  rfl

/-- Arithmetical formula asserting that set variable `X` is a singleton:
`∃ n, n ∈ X ∧ ∀ m, m ∈ X → m = n`. -/
def isSingletonF (X : ℕ) : Formula :=
  Formula.exNat
    (Formula.and
      (Formula.mem (Term.var 0) X)
      (allNatF (impF (Formula.mem (Term.var 0) X) (Formula.eq (Term.var 0) (Term.var 1)))))

lemma isArithmetical_isSingletonF (X : ℕ) : IsArithmetical (isSingletonF X) :=
  IsArithmetical.exNat
    (IsArithmetical.and
      (IsArithmetical.mem _ _)
      (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.eq _ _))))

lemma eval_isSingletonF (M : Set (Set ℕ)) (X : ℕ) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (isSingletonF X) ρN ρS ↔ ∃ n : ℕ, ρS X = {n} := by
  simp only [isSingletonF, eval, eval_allNatF, eval_impF, evalTerm, consEnv]
  constructor
  · rintro ⟨n, hn, hall⟩
    refine ⟨n, Set.ext fun m => ⟨fun hm => hall m hm, fun hm => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hm
    exact hm ▸ hn
  · rintro ⟨n, hS⟩
    refine ⟨n, ?_, fun m hm => ?_⟩
    · rw [hS]; exact Set.mem_singleton n
    · rw [hS, Set.mem_singleton_iff] at hm; exact hm

/-- Push negation through an analytical prefix. -/
def negAnal : Formula → Formula
  | Formula.exSet φ => Formula.allSet (negAnal φ)
  | Formula.allSet φ => Formula.exSet (negAnal φ)
  | φ => Formula.neg φ

lemma isAnalytical_negAnal {φ : Formula} (h : IsAnalytical φ) :
    IsAnalytical (negAnal φ) := by
  induction h with
  | arith h =>
    cases h with
    | eq t₁ t₂ => exact IsAnalytical.arith (IsArithmetical.neg (IsArithmetical.eq t₁ t₂))
    | mem t X => exact IsAnalytical.arith (IsArithmetical.neg (IsArithmetical.mem t X))
    | neg h => exact IsAnalytical.arith (IsArithmetical.neg (IsArithmetical.neg h))
    | and h₁ h₂ => exact IsAnalytical.arith (IsArithmetical.neg (IsArithmetical.and h₁ h₂))
    | exNat h => exact IsAnalytical.arith (IsArithmetical.neg (IsArithmetical.exNat h))
  | exSet _ ih => exact IsAnalytical.allSet ih
  | allSet _ ih => exact IsAnalytical.exSet ih

lemma eval_negAnal (M : Set (Set ℕ)) (φ : Formula) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (negAnal φ) ρN ρS ↔ ¬ eval M φ ρN ρS := by
  induction φ generalizing ρN ρS with
  | exSet φ ih =>
    simp only [negAnal, eval]
    push Not
    exact forall_congr' fun S => imp_congr_right fun _ => ih ρN (consEnv S ρS)
  | allSet φ ih =>
    simp only [negAnal, eval]
    push Not
    exact exists_congr fun S => and_congr_right fun _ => ih ρN (consEnv S ρS)
  | eq _ _ => rfl
  | mem _ _ => rfl
  | neg _ => rfl
  | and _ _ => rfl
  | exNat _ => rfl

/-- Pull an analytical prefix on the right out of `φ ∧ ψ` when `φ` is arithmetical. -/
def andArithAnal (φ : Formula) : Formula → Formula
  | Formula.exSet ψ => Formula.exSet (andArithAnal (shiftSet 0 φ) ψ)
  | Formula.allSet ψ => Formula.allSet (andArithAnal (shiftSet 0 φ) ψ)
  | ψ => Formula.and φ ψ

lemma isAnalytical_andArithAnal {φ ψ : Formula}
    (hφ : IsArithmetical φ) (hψ : IsAnalytical ψ) :
    IsAnalytical (andArithAnal φ ψ) := by
  induction hψ generalizing φ with
  | arith hψ =>
    cases hψ with
    | eq _ _ => exact IsAnalytical.arith (IsArithmetical.and hφ (IsArithmetical.eq _ _))
    | mem _ _ => exact IsAnalytical.arith (IsArithmetical.and hφ (IsArithmetical.mem _ _))
    | neg h => exact IsAnalytical.arith (IsArithmetical.and hφ (IsArithmetical.neg h))
    | and h₁ h₂ => exact IsAnalytical.arith (IsArithmetical.and hφ (IsArithmetical.and h₁ h₂))
    | exNat h => exact IsAnalytical.arith (IsArithmetical.and hφ (IsArithmetical.exNat h))
  | exSet _ ih => exact IsAnalytical.exSet (ih (isArithmetical_shiftSet 0 hφ))
  | allSet _ ih => exact IsAnalytical.allSet (ih (isArithmetical_shiftSet 0 hφ))

lemma eval_andArithAnal (M : Set (Set ℕ)) (hM : M.Nonempty) (φ ψ : Formula)
    (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (andArithAnal φ ψ) ρN ρS ↔ (eval M φ ρN ρS ∧ eval M ψ ρN ρS) := by
  induction ψ generalizing φ ρN ρS with
  | exSet ψ ih =>
    simp only [andArithAnal, eval]
    constructor
    · rintro ⟨S, hS, h⟩
      rw [ih (shiftSet 0 φ) ρN (consEnv S ρS), eval_shiftSet_zero] at h
      exact ⟨h.1, S, hS, h.2⟩
    · rintro ⟨hφ, S, hS, hψ⟩
      refine ⟨S, hS, ?_⟩
      rw [ih (shiftSet 0 φ) ρN (consEnv S ρS), eval_shiftSet_zero]
      exact ⟨hφ, hψ⟩
  | allSet ψ ih =>
    simp only [andArithAnal, eval]
    constructor
    · intro h
      obtain ⟨S₀, hS₀⟩ := hM
      have h0 := h S₀ hS₀
      rw [ih (shiftSet 0 φ) ρN (consEnv S₀ ρS), eval_shiftSet_zero] at h0
      refine ⟨h0.1, fun S hS => ?_⟩
      have h1 := h S hS
      rw [ih (shiftSet 0 φ) ρN (consEnv S ρS), eval_shiftSet_zero] at h1
      exact h1.2
    · rintro ⟨hφ, hψ⟩ S hS
      rw [ih (shiftSet 0 φ) ρN (consEnv S ρS), eval_shiftSet_zero]
      exact ⟨hφ, hψ S hS⟩
  | eq _ _ => rfl
  | mem _ _ => rfl
  | neg _ => rfl
  | and _ _ => rfl
  | exNat _ => rfl

/-- Conjunction of two analytical formulas, pulling both prefixes to the front. -/
def andAnal : Formula → Formula → Formula
  | Formula.exSet φ, ψ => Formula.exSet (andAnal φ (shiftSet 0 ψ))
  | Formula.allSet φ, ψ => Formula.allSet (andAnal φ (shiftSet 0 ψ))
  | φ, ψ => andArithAnal φ ψ

lemma isAnalytical_andAnal {φ ψ : Formula}
    (hφ : IsAnalytical φ) (hψ : IsAnalytical ψ) :
    IsAnalytical (andAnal φ ψ) := by
  induction hφ generalizing ψ with
  | arith hφ =>
    cases hφ with
    | eq _ _ => exact isAnalytical_andArithAnal (IsArithmetical.eq _ _) hψ
    | mem _ _ => exact isAnalytical_andArithAnal (IsArithmetical.mem _ _) hψ
    | neg h => exact isAnalytical_andArithAnal (IsArithmetical.neg h) hψ
    | and h₁ h₂ => exact isAnalytical_andArithAnal (IsArithmetical.and h₁ h₂) hψ
    | exNat h => exact isAnalytical_andArithAnal (IsArithmetical.exNat h) hψ
  | exSet _ ih => exact IsAnalytical.exSet (ih (isAnalytical_shiftSet 0 hψ))
  | allSet _ ih => exact IsAnalytical.allSet (ih (isAnalytical_shiftSet 0 hψ))

lemma eval_andAnal (M : Set (Set ℕ)) (hM : M.Nonempty) (φ ψ : Formula)
    (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (andAnal φ ψ) ρN ρS ↔ (eval M φ ρN ρS ∧ eval M ψ ρN ρS) := by
  induction φ generalizing ψ ρN ρS with
  | exSet φ ih =>
    simp only [andAnal, eval]
    constructor
    · rintro ⟨S, hS, h⟩
      rw [ih (shiftSet 0 ψ) ρN (consEnv S ρS), eval_shiftSet_zero] at h
      exact ⟨⟨S, hS, h.1⟩, h.2⟩
    · rintro ⟨⟨S, hS, hφ⟩, hψ⟩
      refine ⟨S, hS, ?_⟩
      rw [ih (shiftSet 0 ψ) ρN (consEnv S ρS), eval_shiftSet_zero]
      exact ⟨hφ, hψ⟩
  | allSet φ ih =>
    simp only [andAnal, eval]
    constructor
    · intro h
      obtain ⟨S₀, hS₀⟩ := hM
      have h0 := h S₀ hS₀
      rw [ih (shiftSet 0 ψ) ρN (consEnv S₀ ρS), eval_shiftSet_zero] at h0
      refine ⟨fun S hS => ?_, h0.2⟩
      have h1 := h S hS
      rw [ih (shiftSet 0 ψ) ρN (consEnv S ρS), eval_shiftSet_zero] at h1
      exact h1.1
    · rintro ⟨hφ, hψ⟩ S hS
      rw [ih (shiftSet 0 ψ) ρN (consEnv S ρS), eval_shiftSet_zero]
      exact ⟨hφ S hS, hψ⟩
  | eq _ _ => exact eval_andArithAnal M hM _ ψ ρN ρS
  | mem _ _ => exact eval_andArithAnal M hM _ ψ ρN ρS
  | neg _ => exact eval_andArithAnal M hM _ ψ ρN ρS
  | and _ _ => exact eval_andArithAnal M hM _ ψ ρN ρS
  | exNat _ => exact eval_andArithAnal M hM _ ψ ρN ρS

/-- Push `∀ n, n ∈ X_k → ...` inside the set quantifier prefix of an analytical
formula. When `X_k` is a singleton `{n₀}`, this commutes with both `∃ S ∈ M`
and `∀ S ∈ M` without any choice axiom! -/
def guardSingleton (k : ℕ) : Formula → Formula
  | Formula.exSet φ => Formula.exSet (guardSingleton (k + 1) φ)
  | Formula.allSet φ => Formula.allSet (guardSingleton (k + 1) φ)
  | φ => allNatF (impF (Formula.mem (Term.var 0) k) φ)

lemma isAnalytical_guardSingleton (k : ℕ) {φ : Formula} (h : IsAnalytical φ) :
    IsAnalytical (guardSingleton k φ) := by
  induction h generalizing k with
  | arith h =>
    cases h with
    | eq _ _ =>
      exact IsAnalytical.arith
        (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.eq _ _)))
    | mem _ _ =>
      exact IsAnalytical.arith
        (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.mem _ _)))
    | neg h =>
      exact IsAnalytical.arith
        (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.neg h)))
    | and h₁ h₂ =>
      exact IsAnalytical.arith
        (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.and h₁ h₂)))
    | exNat h =>
      exact IsAnalytical.arith
        (isArithmetical_allNatF (isArithmetical_impF (IsArithmetical.mem _ _) (IsArithmetical.exNat h)))
  | exSet _ ih => exact IsAnalytical.exSet (ih (k + 1))
  | allSet _ ih => exact IsAnalytical.allSet (ih (k + 1))

lemma eval_guardSingleton (M : Set (Set ℕ)) (k : ℕ) (n₀ : ℕ) (φ : Formula)
    (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) (hS : ρS k = {n₀}) :
    eval M (guardSingleton k φ) ρN ρS ↔ eval M φ (consEnv n₀ ρN) ρS := by
  induction φ generalizing k ρN ρS with
  | exSet φ ih =>
    simp only [guardSingleton, eval]
    refine exists_congr fun T => and_congr_right fun _ => ?_
    exact ih (k + 1) ρN (consEnv T ρS) (by simpa [consEnv] using hS)
  | allSet φ ih =>
    simp only [guardSingleton, eval]
    refine forall_congr' fun T => imp_congr_right fun _ => ?_
    exact ih (k + 1) ρN (consEnv T ρS) (by simpa [consEnv] using hS)
  | eq _ _ =>
    simp only [guardSingleton, eval_allNatF, eval_impF, eval, evalTerm, consEnv, hS,
      Set.mem_singleton_iff]
    exact ⟨fun h => h n₀ rfl, fun h n hn => hn ▸ h⟩
  | mem _ _ =>
    simp only [guardSingleton, eval_allNatF, eval_impF, eval, evalTerm, consEnv, hS,
      Set.mem_singleton_iff]
    exact ⟨fun h => h n₀ rfl, fun h n hn => hn ▸ h⟩
  | neg _ =>
    simp only [guardSingleton, eval_allNatF, eval_impF, eval, evalTerm, consEnv, hS,
      Set.mem_singleton_iff]
    exact ⟨fun h => h n₀ rfl, fun h n hn => hn ▸ h⟩
  | and _ _ =>
    simp only [guardSingleton, eval_allNatF, eval_impF, eval, evalTerm, consEnv, hS,
      Set.mem_singleton_iff]
    exact ⟨fun h => h n₀ rfl, fun h n hn => hn ▸ h⟩
  | exNat _ =>
    simp only [guardSingleton, eval_allNatF, eval_impF, eval, evalTerm, consEnv, hS,
      Set.mem_singleton_iff]
    exact ⟨fun h => h n₀ rfl, fun h n hn => hn ▸ h⟩

/-- Simulate `∃ n, φ(n)` as an analytical formula using a singleton set quantifier. -/
def exNatAnal (φ : Formula) : Formula :=
  Formula.exSet (andArithAnal (isSingletonF 0) (guardSingleton 0 (shiftSet 0 φ)))

lemma isAnalytical_exNatAnal {φ : Formula} (h : IsAnalytical φ) :
    IsAnalytical (exNatAnal φ) :=
  IsAnalytical.exSet
    (isAnalytical_andArithAnal (isArithmetical_isSingletonF 0)
      (isAnalytical_guardSingleton 0 (isAnalytical_shiftSet 0 h)))

lemma eval_exNatAnal (M : Set (Set ℕ)) (hSing : ∀ n : ℕ, ({n} : Set ℕ) ∈ M)
    (φ : Formula) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (exNatAnal φ) ρN ρS ↔ ∃ n : ℕ, eval M φ (consEnv n ρN) ρS := by
  have hM : M.Nonempty := ⟨{0}, hSing 0⟩
  simp only [exNatAnal, eval]
  constructor
  · rintro ⟨S, _, h⟩
    rw [eval_andArithAnal M hM] at h
    rw [eval_isSingletonF] at h
    obtain ⟨⟨n₀, hSn₀⟩, hg⟩ := h
    have hSn₀' : consEnv S ρS 0 = {n₀} := hSn₀
    rw [eval_guardSingleton M 0 n₀ _ ρN (consEnv S ρS) hSn₀', eval_shiftSet_zero] at hg
    exact ⟨n₀, hg⟩
  · rintro ⟨n₀, hφ⟩
    refine ⟨{n₀}, hSing n₀, ?_⟩
    rw [eval_andArithAnal M hM, eval_isSingletonF]
    refine ⟨⟨n₀, rfl⟩, ?_⟩
    rw [eval_guardSingleton M 0 n₀ _ ρN (consEnv {n₀} ρS) rfl, eval_shiftSet_zero]
    exact hφ

/-- Translate any formula of second-order arithmetic to an equivalent
analytical formula. -/
def toAnalytical : Formula → Formula
  | Formula.eq t₁ t₂ => Formula.eq t₁ t₂
  | Formula.mem t X => Formula.mem t X
  | Formula.neg φ => negAnal (toAnalytical φ)
  | Formula.and φ ψ => andAnal (toAnalytical φ) (toAnalytical ψ)
  | Formula.exNat φ => exNatAnal (toAnalytical φ)
  | Formula.exSet φ => Formula.exSet (toAnalytical φ)
  | Formula.allSet φ => Formula.allSet (toAnalytical φ)

lemma isAnalytical_toAnalytical (φ : Formula) : IsAnalytical (toAnalytical φ) := by
  induction φ with
  | eq t₁ t₂ => exact IsAnalytical.arith (IsArithmetical.eq t₁ t₂)
  | mem t X => exact IsAnalytical.arith (IsArithmetical.mem t X)
  | neg _ ih => exact isAnalytical_negAnal ih
  | and _ _ ih₁ ih₂ => exact isAnalytical_andAnal ih₁ ih₂
  | exNat _ ih => exact isAnalytical_exNatAnal ih
  | exSet _ ih => exact IsAnalytical.exSet ih
  | allSet _ ih => exact IsAnalytical.allSet ih

lemma eval_toAnalytical (M : Set (Set ℕ)) (hSing : ∀ n : ℕ, ({n} : Set ℕ) ∈ M)
    (φ : Formula) (ρN : ℕ → ℕ) (ρS : ℕ → Set ℕ) :
    eval M (toAnalytical φ) ρN ρS ↔ eval M φ ρN ρS := by
  have hM : M.Nonempty := ⟨{0}, hSing 0⟩
  induction φ generalizing ρN ρS with
  | eq _ _ => rfl
  | mem _ _ => rfl
  | neg φ ih =>
    simp only [toAnalytical, eval_negAnal, eval]
    exact not_congr (ih ρN ρS)
  | and φ ψ ih₁ ih₂ =>
    simp only [toAnalytical, eval_andAnal M hM, eval]
    exact and_congr (ih₁ ρN ρS) (ih₂ ρN ρS)
  | exNat φ ih =>
    simp only [toAnalytical, eval_exNatAnal M hSing, eval]
    exact exists_congr fun n => ih (consEnv n ρN) ρS
  | exSet φ ih =>
    simp only [toAnalytical, eval]
    exact exists_congr fun S => and_congr_right fun _ => ih ρN (consEnv S ρS)
  | allSet φ ih =>
    simp only [toAnalytical, eval]
    exact forall_congr' fun S => imp_congr_right fun _ => ih ρN (consEnv S ρS)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_303562 in
theorem OMA.solution : type_of% @OMA.S_mo_303562.main := by
  intro M hSing
  refine ⟨?_, ?_⟩
  · intro φ
    exact ⟨toAnalytical φ, isAnalytical_toAnalytical φ,
      fun ρN ρS _ => (eval_toAnalytical M hSing φ ρN ρS).symm⟩
  · intro hComp φ _ ρN ρS hρS
    have hEq : {n : ℕ | eval M φ (consEnv n ρN) ρS} =
        {n : ℕ | eval M (toAnalytical φ) (consEnv n ρN) ρS} := by
      ext n
      exact (eval_toAnalytical M hSing φ (consEnv n ρN) ρS).symm
    rw [hEq]
    exact hComp (toAnalytical φ) (isAnalytical_toAnalytical φ) ρN ρS hρS
