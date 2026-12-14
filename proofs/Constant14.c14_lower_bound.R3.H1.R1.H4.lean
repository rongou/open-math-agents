import OMAReductions.R_Constant14_c14_lower_bound_R3_H1_R1
-- Adapted from proofs/Constant14.c14_ge_5.R1.H3.lean (upstream)
import Mathlib.Tactic

-- Four-state nonhalting in ZFC for Constant14.c14_ge_5.R1.H3.
-- The completeness and model-invariant proofs below are adapted from Constant14.c14_ge_4.R1.H2.
-- Credit: @KevinBigham
-- Credit: @steveDOTdigital (BeaverBound finite-automata BB(3) decider tree from proofs/BusyBeaver.BB_3.lean)

/-!
# Stage 1: Gödel's Completeness Theorem for `FFL.FirstOrder.Derivation` over `ℒₛₑₜ`
-/

namespace Completeness14

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/- ## 1. Direct Tarski semantics on arbitrary `(V, req, rmem)` -/

def tvRaw {V : Type} {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm ℒₛₑₜ ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => (f : Empty).elim

def evalRaw {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => ¬ req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.or φ ψ => evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, evalRaw req rmem (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, evalRaw req rmem (d :> e) ε φ

abbrev evalM {V : Type} (mem : V → V → Prop) {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  evalRaw (V := V) Eq mem e ε φ

lemma evalRaw_neg {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      evalRaw req rmem e ε (∼φ) ↔ ¬ evalRaw req rmem e ε φ
  | _, _, _, Semiformula.verum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.falsum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∨ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∧ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∀ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∃ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_exists.symm

lemma tvRaw_rew {V : Type} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    tvRaw e ε (ω t) = tvRaw (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma tvRaw_bShift {V : Type} {ξ : Type*} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    tvRaw (d :> e) ε (Rew.bShift t) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma evalRaw_congr {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n),
      e₁ = e₂ → ε₁ = ε₂ → (evalRaw req rmem e₁ ε₁ φ ↔ evalRaw req rmem e₂ ε₂ φ) := by
  intro n e₁ e₂ ε₁ ε₂ φ he hε
  subst he hε; rfl

lemma evalRaw_rew {V : Type} (req rmem : V → V → Prop) {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      evalRaw req rmem e ε (ω ▹ φ) ↔
        evalRaw req rmem (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) φ
  | _, _, _, _, _, Semiformula.verum => Iff.rfl
  | _, _, _, _, _, Semiformula.falsum => Iff.rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change ¬ req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change ¬ rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.and φ ψ =>
      and_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ =>
      or_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine forall_congr' fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine exists_congr fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _

/- ## 2. Basic syntactic properties of `Semiformula` and `Rew` -/

lemma neg_neg_formula {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), ∼(∼φ) = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.or φ ψ => by
      change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.all φ => by
      change Semiformula.all (∼(∼φ)) = Semiformula.all φ
      rw [neg_neg_formula φ]
  | _, Semiformula.exs φ => by
      change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
      rw [neg_neg_formula φ]

lemma rew_ext {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂}
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i) (hf : ∀ x : ξ₁, ω₁ &x = ω₂ &x) : ω₁ = ω₂ := by
  rcases ω₁ with ⟨f₁, _⟩
  rcases ω₂ with ⟨f₂, _⟩
  congr 1
  funext t
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f _ => exact (f : Empty).elim

lemma rew_q_comp {ξ₁ ξ₂ ξ₃ : Type*} {n₁ n₂ n₃ : ℕ}
    (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) :
    (ω₂.comp ω₁).q = ω₂.q.comp ω₁.q := by
  apply rew_ext
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Rew.bShift (ω₂ (ω₁ #i)) = ω₂.q (Rew.bShift (ω₁ #i))
      cases ω₁ #i with
      | bvar j => rfl
      | fvar x => rfl
      | func f _ => exact (f : Empty).elim
  · intro x
    change Rew.bShift (ω₂ (ω₁ &x)) = ω₂.q (Rew.bShift (ω₁ &x))
    cases ω₁ &x with
    | bvar j => rfl
    | fvar y => rfl
    | func f _ => exact (f : Empty).elim

lemma rew_comp {ξ₁ ξ₂ ξ₃ : Type*} :
    ∀ {n₁ n₂ n₃ : ℕ} (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      ω₂ ▹ (ω₁ ▹ φ) = (ω₂.comp ω₁) ▹ φ
  | _, _, _, _, _, Semiformula.verum => rfl
  | _, _, _, _, _, Semiformula.falsum => rfl
  | _, _, _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, _, ω₂, ω₁, Semiformula.and φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋏ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.or φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋎ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.all φ => by
      change ∀¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∀¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]
  | _, _, _, ω₂, ω₁, Semiformula.exs φ => by
      change ∃¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∃¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]

lemma rew_id_q {ξ : Type*} (n : ℕ) :
    (Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q = Rew.id := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

lemma rew_id_eq {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), Rew.id ▹ φ = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change (Rew.id ▹ φ) ⋏ (Rew.id ▹ ψ) = φ ⋏ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | _, Semiformula.or φ ψ => by
      change (Rew.id ▹ φ) ⋎ (Rew.id ▹ ψ) = φ ⋎ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | n, Semiformula.all φ => by
      change ∀¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∀¹ φ
      rw [rew_id_q n, rew_id_eq φ]
  | n, Semiformula.exs φ => by
      change ∃¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∃¹ φ
      rw [rew_id_q n, rew_id_eq φ]

lemma rew_term_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] {n₁ n₂ : ℕ}
    {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (t : Semiterm ℒₛₑₜ ξ₁ n₁)
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i)
    (hf : ∀ x ∈ t.freeVariables, ω₁ &x = ω₂ &x) : ω₁ t = ω₂ t := by
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma rew_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] :
    ∀ {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      (∀ i : Fin n₁, ω₁ #i = ω₂ #i) →
      (∀ x ∈ φ.freeVariables, ω₁ &x = ω₂ &x) →
      ω₁ ▹ φ = ω₂ ▹ φ
  | _, _, _, _, Semiformula.verum, _, _ => rfl
  | _, _, _, _, Semiformula.falsum, _, _ => rfl
  | _, _, _, _, Semiformula.rel r v, hb, hf => by
      change Semiformula.rel r _ = Semiformula.rel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.nrel r v, hb, hf => by
      change Semiformula.nrel r _ = Semiformula.nrel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.and φ ψ, hb, hf => by
      change (_ ▹ φ) ⋏ (_ ▹ ψ) = (_ ▹ φ) ⋏ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, _, _, Semiformula.or φ ψ, hb, hf => by
      change (_ ▹ φ) ⋎ (_ ▹ ψ) = (_ ▹ φ) ⋎ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, ω₁, ω₂, Semiformula.all φ, hb, hf => by
      change ∀¹ (ω₁.q ▹ φ) = ∀¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]
  | _, _, ω₁, ω₂, Semiformula.exs φ, hb, hf => by
      change ∃¹ (ω₁.q ▹ φ) = ∃¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]

def complexity {ξ : Type*} : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ξ n → ℕ
  | _, Semiformula.verum => 0
  | _, Semiformula.falsum => 0
  | _, Semiformula.rel _ _ => 0
  | _, Semiformula.nrel _ _ => 0
  | _, Semiformula.and φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.or φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.all φ => complexity φ + 1
  | _, Semiformula.exs φ => complexity φ + 1

lemma complexity_neg {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n),
    complexity (∼φ) = complexity φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.or φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.all φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]
  | _, Semiformula.exs φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]

lemma complexity_rew {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      complexity (ω ▹ φ) = complexity φ
  | _, _, _, Semiformula.verum => rfl
  | _, _, _, Semiformula.falsum => rfl
  | _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, ω, Semiformula.and φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.or φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.all φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]
  | _, _, ω, Semiformula.exs φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]

lemma fv_lt_fvSup {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) {x : ℕ} (hx : x ∈ φ.freeVariables) :
    x < φ.fvSup := by
  unfold Semiformula.fvSup
  have hne : φ.freeVariables.Nonempty := ⟨x, hx⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm]
  exact Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

lemma rew_emb_q (m : ℕ) :
    (Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q = Rew.emb := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; exact x.elim

lemma freeVariables_emb {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (Rewriting.emb φ : Semiproposition ℒₛₑₜ n).freeVariables = ∅ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | nrel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | and φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | or φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | @all m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih
  | @exs m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih

lemma freeVariables_neg {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) :
    (∼φ).freeVariables = φ.freeVariables := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | or φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | all φ ih => exact ih
  | exs φ ih => exact ih

lemma neg_map {α : Type*} [Tilde α] (A : Multiset α) : ∼A = A.map (∼·) := rfl
lemma atom_eq {α : Type*} (a : α) : ⦃a⦄ = {a} := rfl
lemma neg_exs (ψ : Semiproposition ℒₛₑₜ 1) : ∼(∃¹ ψ) = ∀¹ (∼ψ) := rfl
lemma neg_all (ψ : Semiproposition ℒₛₑₜ 1) : ∼(∀¹ ψ) = ∃¹ (∼ψ) := rfl
lemma neg_and (φ ψ : Proposition ℒₛₑₜ) : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ := rfl
lemma neg_or (φ ψ : Proposition ℒₛₑₜ) : ∼(φ ⋎ ψ) = ∼φ ⋏ ∼ψ := rfl

/- ## 3. Derivation constructors: renaming, fresh universal generalization, excluded middle -/

def fvarMap (f : ℕ → ℕ) {n : ℕ} : SyntacticRew ℒₛₑₜ n n :=
  Rew.map id f

lemma fvarMap_q (f : ℕ → ℕ) (n : ℕ) : (fvarMap f (n := n)).q = fvarMap f (n := n + 1) := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

noncomputable def deriv_fvarMap (f : ℕ → ℕ) {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    Derivation (Γ.map (fvarMap f ▹ ·)) := by
  induction d generalizing f with
  | identity r v =>
    have heq : (⦃Semiformula.rel r v, Semiformula.nrel r v⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) =
        ⦃Semiformula.rel r (fvarMap f ∘ v), Semiformula.nrel r (fvarMap f ∘ v)⦄ := by
      simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.identity r (fvarMap f ∘ v)
  | @cut Γ φ Δ d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    have hneg : fvarMap f ▹ (∼φ) = ∼(fvarMap f ▹ φ) := (Semiformula.rew (fvarMap f)).map_neg' φ
    rw [hneg] at h2
    exact Derivation.cut h1 h2
  | contraction d hsub ih =>
    exact Derivation.contraction (ih f) (Multiset.map_subset_map hsub)
  | verum =>
    have heq : (⦃⊤⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) = ⦃⊤⦄ := by simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.verum
  | or d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    exact Derivation.or h
  | and d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    exact Derivation.and h1 h2
  | @all Γ φ d ih =>
    let f' : ℕ → ℕ := Nat.cases 0 (fun k => f k + 1)
    have h := ih f'
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hshift : Γ⁺.map (fvarMap f' ▹ ·) = Rewriting.shifts (Γ.map (fvarMap f ▹ ·)) := by
      simp only [Rewriting.shifts, Multiset.map_map]
      congr 1; funext ψ
      change fvarMap f' ▹ (Rew.shift ▹ ψ) = Rew.shift ▹ (fvarMap f ▹ ψ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 0 0 => ω ▹ ψ)
        (rew_ext (fun i => Fin.elim0 i) (fun _ => rfl))
    have hfree : fvarMap f' ▹ φ.free = (fvarMap f ▹ φ).free := by
      change fvarMap f' ▹ (Rew.free ▹ φ) = Rew.free ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
    rw [hshift, hfree] at h
    have hall : fvarMap f ▹ (∀¹ φ) = ∀¹ (fvarMap f ▹ φ) := by
      change ∀¹ ((fvarMap f).q ▹ φ) = ∀¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hall]
    exact Derivation.all h
  | @exs Γ φ t d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hsubst : fvarMap f ▹ (φ/[t]) = (fvarMap f ▹ φ)/[fvarMap f t] := by
      change fvarMap f ▹ (Rew.subst ![t] ▹ φ) = Rew.subst ![fvarMap f t] ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl) (fun _ => rfl))
    rw [hsubst] at h
    have hexs : fvarMap f ▹ (∃¹ φ) = ∃¹ (fvarMap f ▹ φ) := by
      change ∃¹ ((fvarMap f).q ▹ φ) = ∃¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hexs]
    exact Derivation.exs h

noncomputable def deriv_all_of_fresh {Γ : Sequent ℒₛₑₜ} {φ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables) (hφ : c ∉ φ.freeVariables)
    (d : Derivation (Γ + ⦃φ/[&c]⦄)) : Derivation (Γ + ⦃∀¹ φ⦄) := by
  let f : ℕ → ℕ := fun k => if k = c then 0 else k + 1
  have hd := deriv_fvarMap f d
  simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at hd
  have hΓ' : Γ.map (fvarMap f ▹ ·) = Γ⁺ := by
    unfold Rewriting.shifts
    apply Multiset.map_congr rfl
    intro ψ hψ
    refine rew_congr_fv ψ (fun i => Fin.elim0 i) ?_
    intro x hx
    have hxc : x ≠ c := fun h => hΓ ψ hψ (h ▸ hx)
    change &(if x = c then 0 else x + 1) = &(x + 1)
    rw [if_neg hxc]
  have hφ' : fvarMap f ▹ (φ/[&c]) = φ.free := by
    change fvarMap f ▹ (Rew.subst ![&c] ▹ φ) = Rew.free ▹ φ
    rw [rew_comp]
    refine rew_congr_fv φ ?_ ?_
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change &(if c = c then 0 else c + 1) = &0
      rw [if_pos rfl]
    · intro x hx
      have hxc : x ≠ c := fun h => hφ (h ▸ hx)
      change &(if x = c then 0 else x + 1) = &(x + 1)
      rw [if_neg hxc]
  rw [hΓ', hφ'] at hd
  exact Derivation.all hd

noncomputable def deriv_em : ∀ (φ : Proposition ℒₛₑₜ), Derivation ⦃∼φ, φ⦄ := by
  intro φ
  suffices h : ∀ k : ℕ, ∀ φ : Proposition ℒₛₑₜ, complexity φ ≤ k → Derivation ⦃∼φ, φ⦄ from
    h (complexity φ) φ le_rfl
  intro k
  induction k with
  | zero =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v =>
      exact Derivation.identity r v
    | and _ _ => simp [complexity] at hk
    | or _ _ => simp [complexity] at hk
    | all _ => simp [complexity] at hk
    | exs _ => simp [complexity] at hk
  | succ k ih =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v => exact Derivation.identity r v
    | and ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl)
      have d2 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl)
      have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      have dor := Derivation.or dand
      exact Derivation.contraction dor (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | or ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl))
      have d2 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inr rfl))
      have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      exact Derivation.or dand
    | all ψ =>
      simp only [complexity] at hk
      have hcomp : complexity ψ.free ≤ k := by
        change complexity (Rew.free ▹ ψ) ≤ k
        rw [complexity_rew]; omega
      have d0 : Derivation ⦃∼ψ.free, ψ.free⦄ := ih ψ.free hcomp
      have hshift_subst : (Rew.shift.q ▹ (∼ψ))/[&0] = ∼ψ.free := by
        have h1 : ∼ψ.free = (∼ψ).free := ((Semiformula.rew Rew.free).map_neg' ψ).symm
        rw [h1]
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ (∼ψ)) = Rew.free ▹ (∼ψ)
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ (∼ψ)) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃ψ.free⦄ + ⦃(Rew.shift.q ▹ (∼ψ))/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃ψ.free⦄ + ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ (∼ψ)⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄ := rfl
      have d3 : Derivation (⦃∃¹ (∼ψ)⦄⁺ + ⦃ψ.free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      exact Derivation.all d3
    | exs ψ =>
      simp only [complexity] at hk
      have hcomp : complexity (∼ψ).free ≤ k := by
        change complexity (Rew.free ▹ (∼ψ)) ≤ k
        rw [complexity_rew, complexity_neg]; omega
      have d0 : Derivation ⦃∼(∼ψ).free, (∼ψ).free⦄ := ih (∼ψ).free hcomp
      have hneg_free : ∼(∼ψ).free = ψ.free := by
        have h1 : ∼(∼ψ).free = (∼(∼ψ)).free := ((Semiformula.rew Rew.free).map_neg' (∼ψ)).symm
        rw [h1, neg_neg_formula]
      have hshift_subst : (Rew.shift.q ▹ ψ)/[&0] = ψ.free := by
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ ψ) = Rew.free ▹ ψ
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ ψ) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃(∼ψ).free⦄ + ⦃(Rew.shift.q ▹ ψ)/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hneg_free, hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃(∼ψ).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ)⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ ψ⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ)⦄ := rfl
      have d3 : Derivation (⦃∃¹ ψ⦄⁺ + ⦃(∼ψ).free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d4 : Derivation (⦃∃¹ ψ⦄ + ⦃∀¹ (∼ψ)⦄) := Derivation.all d3
      exact Derivation.contraction d4 (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)

/- ## 4. Countability of `Proposition ℒₛₑₜ` -/

def encodeTerm {n : ℕ} : Semiterm ℒₛₑₜ ℕ n → ℕ
  | Semiterm.bvar i => Nat.pair 0 i.val
  | Semiterm.fvar x => Nat.pair 1 x
  | Semiterm.func f _ => (f : Empty).elim

lemma encodeTerm_injective {n : ℕ} : Function.Injective (encodeTerm (n := n)) := by
  intro t₁ t₂ h
  cases t₁ with
  | func f _ => exact (f : Empty).elim
  | bvar i =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.bvar (Fin.ext h1)
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
  | fvar x =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.fvar h1

def encodeFormula : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ℕ n → ℕ
  | _, Semiformula.verum => Nat.pair 0 0
  | _, Semiformula.falsum => Nat.pair 1 0
  | _, Semiformula.rel Language.Set.Rel.eq v => Nat.pair 2 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.rel Language.Set.Rel.mem v => Nat.pair 3 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.eq v => Nat.pair 4 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.mem v => Nat.pair 5 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.and φ ψ => Nat.pair 6 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.or φ ψ => Nat.pair 7 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.all φ => Nat.pair 8 (encodeFormula φ)
  | _, Semiformula.exs φ => Nat.pair 9 (encodeFormula φ)

lemma vec2_eq_of_encode {n : ℕ} {v₁ v₂ : Fin 2 → Semiterm ℒₛₑₜ ℕ n}
    (h : Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1)) =
      Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))) : v₁ = v₂ := by
  have h0 : encodeTerm (v₁ 0) = encodeTerm (v₂ 0) := by
    have := congrArg (fun k => (Nat.unpair k).1) h; simpa [Nat.unpair_pair] using this
  have h1 : encodeTerm (v₁ 1) = encodeTerm (v₂ 1) := by
    have := congrArg (fun k => (Nat.unpair k).2) h; simpa [Nat.unpair_pair] using this
  funext i
  fin_cases i
  · exact encodeTerm_injective h0
  · exact encodeTerm_injective h1

def formulaTag {n : ℕ} : Semiformula ℒₛₑₜ ℕ n → ℕ
  | Semiformula.verum => 0
  | Semiformula.falsum => 1
  | Semiformula.rel Language.Set.Rel.eq _ => 2
  | Semiformula.rel Language.Set.Rel.mem _ => 3
  | Semiformula.nrel Language.Set.Rel.eq _ => 4
  | Semiformula.nrel Language.Set.Rel.mem _ => 5
  | Semiformula.and _ _ => 6
  | Semiformula.or _ _ => 7
  | Semiformula.all _ => 8
  | Semiformula.exs _ => 9

lemma unpair_fst_encodeFormula {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) :
    (Nat.unpair (encodeFormula φ)).1 = formulaTag φ := by
  cases φ with
  | rel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | nrel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | _ => simp [encodeFormula, formulaTag]

lemma encodeFormula_injective : ∀ {n : ℕ}, Function.Injective (encodeFormula (n := n)) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | verum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | verum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | falsum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | falsum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | rel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
        | mem => simp [formulaTag] at ht
      | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | mem =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq => simp [formulaTag] at ht
        | mem =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | nrel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
        | mem => simp [formulaTag] at ht
      | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | mem =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq => simp [formulaTag] at ht
        | mem =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | and φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | and φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | or φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | or φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | all φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | all φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | exs φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | exs φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht

lemma exists_enum_prop : ∃ enum : ℕ → Proposition ℒₛₑₜ, Function.Surjective enum := by
  have : Countable (Proposition ℒₛₑₜ) := Function.Injective.countable encodeFormula_injective
  have : Nonempty (Proposition ℒₛₑₜ) := ⟨Semiformula.verum⟩
  exact exists_surjective_nat (Proposition ℒₛₑₜ)

/- ## 5. Henkin maximal consistent set construction -/

def Consistent (S : Set (Proposition ℒₛₑₜ)) : Prop :=
  ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A))

lemma consistent_mono {S₁ S₂ : Set (Proposition ℒₛₑₜ)} (h : S₁ ⊆ S₂) (h2 : Consistent S₂) :
    Consistent S₁ :=
  fun A hA => h2 A (fun φ hφ => h (hA φ hφ))

lemma consistent_base {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    Consistent ({∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}) := by
  intro A hA ⟨d⟩
  have hsplit : ∃ axms : Multiset (Sentence ℒₛₑₜ),
      (∀ ψ ∈ axms, ψ ∈ T) ∧ ∼A ⊆ (⦃σ⦄ + ∼axms).map Rewriting.emb := by
    clear d
    induction A using Multiset.induction_on with
    | empty =>
      refine ⟨0, by simp, by simp [neg_map]⟩
    | cons a s ih =>
      obtain ⟨axms, hax, hsub⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
      have ha := hA a (Multiset.mem_cons_self a s)
      rcases ha with rfl | ⟨ψ, hψT, rfl⟩
      · refine ⟨axms, hax, ?_⟩
        intro x hx
        rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
        rcases hx with rfl | hxs
        · rw [neg_neg_formula]
          rw [Multiset.map_add, atom_eq, Multiset.map_singleton, Multiset.mem_add]
          exact Or.inl (Multiset.mem_singleton_self _)
        · exact hsub hxs
      · refine ⟨ψ ::ₘ axms, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact hψT
          · exact hax x hx'
        · intro x hx
          rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
          rcases hx with rfl | hxs
          · have hneg : ∼(Rewriting.emb ψ : Proposition ℒₛₑₜ) = Rewriting.emb (∼ψ) :=
              ((Semiformula.rew Rew.emb).map_neg' ψ).symm
            rw [hneg, Multiset.map_add, Multiset.mem_add]
            right
            rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
            exact Or.inl rfl
          · have hmem := hsub hxs
            simp only [Multiset.map_add, Multiset.mem_add] at hmem ⊢
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · right
              rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
              exact Or.inr h2
  obtain ⟨axms, hax, hsub⟩ := hsplit
  exact hnp ⟨⟨axms, hax, Derivation.contraction d hsub⟩⟩

lemma consistent_union_witness {S : Set (Proposition ℒₛₑₜ)} {ψ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hcon : Consistent (S ∪ {∃¹ ψ}))
    (hfreshS : ∀ φ ∈ S, c ∉ φ.freeVariables)
    (hfreshψ : c ∉ ψ.freeVariables) :
    Consistent (S ∪ {∃¹ ψ, ψ/[&c]}) := by
  intro A hA ⟨d⟩
  let B := A.filter (fun φ => φ ∈ S)
  have hB_mem : ∀ φ ∈ B, φ ∈ S := fun φ hφ => (Multiset.mem_filter.mp hφ).2
  have hsub : ∼A ⊆ (∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄ := by
    intro x hx
    obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
    have ha := hA a haA
    by_cases haS : a ∈ S
    · have haB : a ∈ B := Multiset.mem_filter.mpr ⟨haA, haS⟩
      have hnaB : ∼a ∈ ∼B := Multiset.mem_map.mpr ⟨a, haB, rfl⟩
      simp [atom_eq, hnaB]
    · rcases ha with h1 | (rfl | rfl)
      · exact (haS h1).elim
      · rw [neg_exs]; simp [atom_eq]
      · have hneg : ∼(ψ/[&c]) = (∼ψ)/[&c] :=
          ((Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ).symm
        rw [hneg]; simp [atom_eq]
  have d1 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄) := Derivation.contraction d hsub
  have hfresh_ctx : ∀ φ ∈ ∼B + ⦃∀¹ (∼ψ)⦄, c ∉ φ.freeVariables := by
    intro φ hφ
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hφ
    rcases hφ with h1 | rfl
    · obtain ⟨b, hbB, rfl⟩ := Multiset.mem_map.mp h1
      rw [freeVariables_neg]
      exact hfreshS b (hB_mem b hbB)
    · exact (freeVariables_neg ψ) ▸ hfreshψ
  have hfresh_negψ : c ∉ (∼ψ).freeVariables := (freeVariables_neg ψ) ▸ hfreshψ
  have d2 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃∀¹ (∼ψ)⦄) :=
    deriv_all_of_fresh hfresh_ctx hfresh_negψ d1
  have d3 : Derivation (∼((∃¹ ψ) ::ₘ B)) := by
    refine Derivation.contraction d2 ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with (h1 | rfl) | rfl
    · exact Or.inr h1
    · exact Or.inl (neg_exs ψ).symm
    · exact Or.inl (neg_exs ψ).symm
  refine hcon ((∃¹ ψ) ::ₘ B) ?_ ⟨d3⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hxB
  · exact Or.inr rfl
  · exact Or.inl (hB_mem x hxB)

noncomputable def henkinExtra (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) :
    ℕ → Finset (Proposition ℒₛₑₜ)
  | 0 => ∅
  | k + 1 =>
    let E := henkinExtra S₀ enum k
    let φ := enum k
    if Consistent (S₀ ∪ (E : Set (Proposition ℒₛₑₜ)) ∪ {φ}) then
      match φ with
      | Semiformula.exs ψ =>
        let c := max ψ.fvSup (E.sup Semiformula.fvSup)
        insert (ψ/[&c]) (insert (Semiformula.exs ψ) E)
      | _ => insert φ E
    else E

lemma henkinExtra_mono (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) :
    henkinExtra S₀ enum k ⊆ henkinExtra S₀ enum (k + 1) := by
  rw [henkinExtra]
  dsimp only
  split_ifs
  · intro x hx
    cases enum k <;> simp [hx]
  · exact Finset.Subset.refl _

lemma henkinExtra_mono_le (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    {j k : ℕ} (h : j ≤ k) :
    henkinExtra S₀ enum j ⊆ henkinExtra S₀ enum k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (henkinExtra_mono S₀ enum _)

lemma henkin_consistent (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    (hS₀_con : Consistent S₀) (hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅) :
    ∀ k : ℕ, Consistent (S₀ ∪ (henkinExtra S₀ enum k : Set (Proposition ℒₛₑₜ))) := by
  intro k
  induction k with
  | zero =>
    simpa [henkinExtra] using hS₀_con
  | succ k ih =>
    unfold henkinExtra
    dsimp only
    split_ifs with hcon
    · cases hφ : enum k with
      | exs ψ =>
        rw [hφ] at hcon
        set E := henkinExtra S₀ enum k
        set c := max ψ.fvSup (E.sup Semiformula.fvSup)
        have hfreshS : ∀ χ ∈ S₀ ∪ (E : Set (Proposition ℒₛₑₜ)), c ∉ χ.freeVariables := by
          intro χ hχ hc
          rcases hχ with h1 | h2
          · rw [hS₀_closed χ h1] at hc; exact Finset.notMem_empty c hc
          · have hlt := fv_lt_fvSup χ hc
            have hle : χ.fvSup ≤ E.sup Semiformula.fvSup :=
              Finset.le_sup (f := Semiformula.fvSup) h2
            omega
        have hfreshψ : c ∉ ψ.freeVariables := by
          intro hc
          have hlt := fv_lt_fvSup ψ hc
          omega
        have hcon' := consistent_union_witness hcon hfreshS hfreshψ
        refine consistent_mono ?_ hcon'
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | rfl | hE
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr hE)
      | _ =>
        refine consistent_mono ?_ hcon
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | hE
          · rw [← hφ]; exact Or.inr rfl
          · exact Or.inl (Or.inr hE)
    · exact ih

/- ## 6. Properties of the maximal consistent Henkin set `S` and Term/Quotient Model -/

lemma deriv_neg_elim {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    {φ : Proposition ℒₛₑₜ} (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S) :
    φ ∈ S ↔ ∼φ ∉ S := by
  constructor
  · intro hφ hnφ
    exact hcon ⦃∼φ, φ⦄ (by
      intro x hx
      simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      ⟨Derivation.contraction (deriv_em φ) (by
        intro x hx
        simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton,
          neg_map, Multiset.map_add, Multiset.map_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg_formula _).symm)⟩
  · intro hnφ
    by_contra hφ
    have h1 : ¬ Consistent (S ∪ {φ}) := fun hc => hφ (hmax φ hc)
    have h2 : ¬ Consistent (S ∪ {∼φ}) := fun hc => hnφ (hmax (∼φ) hc)
    unfold Consistent at h1 h2
    push Not at h1 h2
    obtain ⟨A₁, hA₁, ⟨d₁⟩⟩ := h1
    obtain ⟨A₂, hA₂, ⟨d₂⟩⟩ := h2
    let B₁ := A₁.filter (· ∈ S)
    let B₂ := A₂.filter (· ∈ S)
    have hsub₁ : ∼A₁ ⊆ ∼B₁ + ⦃∼φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₁ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr rfl
    have hsub₂ : ∼A₂ ⊆ ∼B₂ + ⦃φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₂ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr (neg_neg_formula _)
    have dcut : Derivation (∼B₂ + ∼B₁) :=
      Derivation.cut (Derivation.contraction d₂ hsub₂) (Derivation.contraction d₁ hsub₁)
    refine hcon (B₂ + B₁) ?_ ⟨by simpa [neg_map] using dcut⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (Multiset.mem_filter.mp h).2
    · exact (Multiset.mem_filter.mp h).2

lemma mem_of_deriv {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S)
    {A : Multiset (Proposition ℒₛₑₜ)} (hA : ∀ ψ ∈ A, ψ ∈ S)
    {φ : Proposition ℒₛₑₜ} (d : Derivation (∼A + ⦃φ⦄)) : φ ∈ S := by
  rw [deriv_neg_elim hcon hmax]
  intro hnφ
  refine hcon ((∼φ) ::ₘ A) ?_ ⟨?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hxA
    · exact hnφ
    · exact hA x hxA
  · refine Derivation.contraction d ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with h | rfl
    · exact Or.inr h
    · exact Or.inl (neg_neg_formula _).symm

theorem completeness_raw {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    ∃ (req rmem : ℕ → ℕ → Prop),
      (∀ ψ ∈ T, evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ)) ∧
      ¬ evalRaw req rmem Fin.elim0 id (Rewriting.emb σ) := by
  let S₀ : Set (Proposition ℒₛₑₜ) :=
    {∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}
  have hS₀_con : Consistent S₀ := consistent_base hnp
  have hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅ := by
    intro φ hφ
    rcases hφ with rfl | ⟨ψ, _, rfl⟩
    · rw [freeVariables_neg]; exact freeVariables_emb σ
    · exact freeVariables_emb ψ
  obtain ⟨enum, henum⟩ := exists_enum_prop
  let Sk : ℕ → Set (Proposition ℒₛₑₜ) := fun k => S₀ ∪ (henkinExtra S₀ enum k : Set _)
  let S : Set (Proposition ℒₛₑₜ) := ⋃ k : ℕ, Sk k
  have hSk_con : ∀ k, Consistent (Sk k) := henkin_consistent S₀ enum hS₀_con hS₀_closed
  have hS_con : Consistent S := by
    intro A hA hd
    have hex : ∃ N : ℕ, ∀ φ ∈ A, φ ∈ Sk N := by
      clear hd
      induction A using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons a s ih =>
        obtain ⟨N₁, hN₁⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (hA a (Multiset.mem_cons_self a s))
        refine ⟨max N₁ N₂, fun φ hφ => ?_⟩
        rcases Multiset.mem_cons.mp hφ with rfl | hs
        · rcases hN₂ with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_right N₁ N₂) hE)
        · rcases hN₁ φ hs with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_left N₁ N₂) hE)
    obtain ⟨N, hN⟩ := hex
    exact hSk_con N A hN hd
  have hS_max : ∀ φ : Proposition ℒₛₑₜ, Consistent (S ∪ {φ}) → φ ∈ S := by
    intro φ hcon
    obtain ⟨k, rfl⟩ := henum φ
    have hsub : Sk k ∪ {enum k} ⊆ S ∪ {enum k} := by
      intro x hx
      rcases hx with h | h
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩)
      · exact Or.inr h
    have hconk : Consistent (Sk k ∪ {enum k}) := consistent_mono hsub hcon
    refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
    show enum k ∈ henkinExtra S₀ enum (k + 1)
    unfold henkinExtra
    dsimp only
    rw [if_pos hconk]
    cases enum k <;> simp
  have hS_witness : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S → ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ hmem
    obtain ⟨k, hk⟩ := henum (∃¹ ψ)
    have hconk : Consistent (Sk k ∪ {enum k}) := by
      rw [hk]
      refine consistent_mono ?_ hS_con
      intro x hx
      rcases hx with h | rfl
      · exact Set.mem_iUnion.mpr ⟨k, h⟩
      · exact hmem
    refine ⟨max ψ.fvSup ((henkinExtra S₀ enum k).sup Semiformula.fvSup),
      Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩⟩
    show ψ/[&_] ∈ henkinExtra S₀ enum (k + 1)
    rw [henkinExtra]
    dsimp only
    rw [if_pos hconk, hk]
    simp
  have hS_neg : ∀ φ, φ ∈ S ↔ ∼φ ∉ S := fun _ => deriv_neg_elim hS_con hS_max
  have hS_verum : (⊤ : Proposition ℒₛₑₜ) ∈ S :=
    mem_of_deriv hS_con hS_max (A := 0) (by simp) (by
      have h0 : ∼(0 : Multiset (Proposition ℒₛₑₜ)) + ⦃⊤⦄ = ⦃⊤⦄ := by simp [neg_map]
      rw [h0]; exact Derivation.verum)
  have hS_falsum : (⊥ : Proposition ℒₛₑₜ) ∉ S := by
    intro h
    exact (hS_neg ⊤).mp hS_verum h
  have hS_and : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋏ ψ) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
    intro φ ψ
    constructor
    · intro h
      have h1 : φ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction (deriv_em φ) (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      have h2 : ψ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction (deriv_em ψ) (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact mem_of_deriv hS_con hS_max (A := ⦃φ, ψ⦄) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by
        have d1 : Derivation (∼⦃φ, ψ⦄ + ⦃φ⦄) :=
          Derivation.contraction (deriv_em φ) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have d2 : Derivation (∼⦃φ, ψ⦄ + ⦃ψ⦄) :=
          Derivation.contraction (deriv_em ψ) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        exact Derivation.and d1 d2)
  have hS_or : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋎ ψ) ∈ S ↔ φ ∈ S ∨ ψ ∈ S := by
    intro φ ψ
    rw [hS_neg (φ ⋎ ψ)]
    change (∼φ ⋏ ∼ψ) ∉ S ↔ _
    rw [hS_and, not_and_or, ← hS_neg φ, ← hS_neg ψ]
  have hS_exs : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S ↔ ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    constructor
    · exact hS_witness ψ
    · rintro ⟨c, hc⟩
      exact mem_of_deriv hS_con hS_max (A := ⦃ψ/[&c]⦄) (by simpa [atom_eq]) (by
        have d0 : Derivation (∼⦃ψ/[&c]⦄ + ⦃ψ/[&c]⦄) :=
          Derivation.contraction (deriv_em (ψ/[&c])) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
              Multiset.mem_singleton] at hx ⊢
            exact hx)
        exact Derivation.exs d0)
  have hS_all : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ S ↔ ∀ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    rw [hS_neg (∀¹ ψ)]
    change (∃¹ (∼ψ)) ∉ S ↔ _
    rw [hS_exs, not_exists]
    refine forall_congr' fun c => ?_
    have hneg : (∼ψ)/[&c] = ∼(ψ/[&c]) :=
      (Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ
    rw [hneg, ← hS_neg]
  let req : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.eq ![&a, &b]) ∈ S
  let rmem : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.mem ![&a, &b]) ∈ S
  have hvec_subst : ∀ {n : ℕ} (e : Fin n → ℕ) (v : Fin 2 → Semiterm ℒₛₑₜ ℕ n),
      (fun i : Fin 2 => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) =
        ![(&(tvRaw e id (v 0)) : Semiterm ℒₛₑₜ ℕ 0), (&(tvRaw e id (v 1)) : Semiterm ℒₛₑₜ ℕ 0)] := by
    intro n e v
    funext i; fin_cases i
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 0) = &(tvRaw e id (v 0))
      cases v 0 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 1) = &(tvRaw e id (v 1))
      cases v 1 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
  have htruth : ∀ (k : ℕ) {n : ℕ} (φ : Semiproposition ℒₛₑₜ n), complexity φ ≤ k →
      ∀ (e : Fin n → ℕ),
        evalRaw req rmem e id φ ↔ (Rew.subst (fun i => &(e i)) ▹ φ) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v =>
        cases r with
        | eq =>
          change req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
        | mem =>
          change rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
      | nrel r v =>
        cases r with
        | eq =>
          change ¬ req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
        | mem =>
          change ¬ rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
      | and _ _ => simp [complexity] at hk
      | or _ _ => simp [complexity] at hk
      | all _ => simp [complexity] at hk
      | exs _ => simp [complexity] at hk
    | succ k ih =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v => exact ih (Semiformula.rel r v) (by simp [complexity]) e
      | nrel r v => exact ih (Semiformula.nrel r v) (by simp [complexity]) e
      | and φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∧ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋏ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_and, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | or φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∨ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋎ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_or, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | all φ =>
        simp only [complexity] at hk
        change (∀ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
          (∀¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_all]
        refine forall_congr' fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
      | exs φ =>
        simp only [complexity] at hk
        change (∃ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
          (∃¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_exs]
        refine exists_congr fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
  have hsubst0 : ∀ φ : Proposition ℒₛₑₜ,
      Rew.subst (fun i : Fin 0 => &(Fin.elim0 i)) ▹ φ = φ := by
    intro φ
    have h1 : Rew.subst (L := ℒₛₑₜ) (ξ := ℕ) (fun i : Fin 0 => &(Fin.elim0 i)) = Rew.id :=
      rew_ext (fun i => Fin.elim0 i) (fun _ => rfl)
    rw [h1, rew_id_eq]
  refine ⟨req, rmem, ?_, ?_⟩
  · intro ψ hψ
    rw [htruth (complexity (Rewriting.emb ψ)) (Rewriting.emb ψ) le_rfl Fin.elim0, hsubst0]
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)⟩
  · rw [htruth (complexity (Rewriting.emb σ)) (Rewriting.emb σ) le_rfl Fin.elim0, hsubst0, hS_neg]
    push Not
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩

/- ## 7. Quotienting by `req` to obtain a normal model `(V, mem) ⊨ 𝗭𝗙𝗖` -/

lemma evalRaw_quotient {req rmem : ℕ → ℕ → Prop} (heqv : Equivalence req)
    (hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂)) :
    let s : Setoid ℕ := ⟨req, heqv⟩
    let V := Quotient s
    let mem : V → V → Prop := Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
    ∀ {ξ : Type*} {n : ℕ} (e : Fin n → ℕ) (ε : ξ → ℕ) (φ : Semiformula ℒₛₑₜ ξ n),
      evalM mem (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) φ ↔ evalRaw req rmem e ε φ := by
  intro s V mem ξ n e ε φ
  have htv : ∀ (m : ℕ) (e : Fin m → ℕ) (ε : ξ → ℕ) (t : Semiterm ℒₛₑₜ ξ m),
      tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) t = Quotient.mk s (tvRaw e ε t) := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact (f : Empty).elim
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | eq =>
      change tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change ¬ mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | and φ ψ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    change (∀ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∀ d : ℕ, evalRaw req rmem (d :> e) ε φ
    constructor
    · intro h d
      have hd := h (Quotient.mk s d)
      have hcons : (Quotient.mk s d :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (d :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at hd
      exact (ih (d :> e)).mp hd
    · intro h d
      refine Quotient.inductionOn d fun a => ?_
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr (h a)
  | exs φ ih =>
    change (∃ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∃ d : ℕ, evalRaw req rmem (d :> e) ε φ
    constructor
    · rintro ⟨d, hd⟩
      refine Quotient.inductionOn d (fun a ha => ?_) hd
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at ha
      exact ⟨a, (ih (a :> e)).mp ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨Quotient.mk s a, ?_⟩
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr ha

theorem zfc_complete (σ : SetTheorySentence)
    (h : ∀ (V : Type) (mem : V → V → Prop),
      (∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ) →
      evalM mem Fin.elim0 Empty.elim σ) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 σ := by
  by_contra hnp
  obtain ⟨req, rmem, hT, hnσ⟩ := completeness_raw hnp
  have hemb : ∀ (ψ : SetTheorySentence),
      evalRaw req rmem Fin.elim0 Empty.elim ψ ↔
        evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ) := by
    intro ψ
    symm
    refine (evalRaw_rew req rmem Fin.elim0 id Rew.emb ψ).trans ?_
    exact evalRaw_congr req rmem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)
  have hT0 : ∀ ψ ∈ 𝗭𝗙𝗖, evalRaw req rmem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (hemb ψ).mpr (hT ψ hψ)
  have hrefl : ∀ a, req a a :=
    hT0 (Theory.Eq.refl ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
  have hsymm : ∀ {a b}, req a b → req b a := by
    have h1 := hT0 (Theory.Eq.symm ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    intro a b hab
    have h2 := h1 a b
    change ¬ req a b ∨ req b a at h2
    exact h2.resolve_left (not_not.mpr hab)
  have htrans : ∀ {a b c}, req a b → req b c → req a c := by
    have h1 := hT0 (Theory.Eq.trans ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans))
    intro a b c hab hbc
    have h2 := h1 a b c
    change ¬ req a b ∨ (¬ req b c ∨ req a c) at h2
    exact (h2.resolve_left (not_not.mpr hab)).resolve_left (not_not.mpr hbc)
  have heqv : Equivalence req := ⟨hrefl, hsymm, htrans⟩
  have hmem_fwd : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → rmem a₁ b₁ → rmem a₂ b₂ := by
    have hax : @Theory.Eq.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem ∈ 𝗭𝗙𝗖 :=
      Or.inl (ZermeloFraenkel.axiom_of_equality _ (@Theory.eqAxiom.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem))
    have h1 := hT0 _ hax
    intro a₁ b₁ a₂ b₂ h12 h34 hm
    have h2 := h1 b₂ a₂ b₁ a₁
    change ((¬ req a₁ a₂ ∨ (¬ req b₁ b₂ ∨ False)) ∨ (¬ rmem a₁ b₁ ∨ rmem a₂ b₂)) at h2
    rcases h2 with (h | h | h) | h | h
    · exact (h h12).elim
    · exact (h h34).elim
    · exact h.elim
    · exact (h hm).elim
    · exact h
  have hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂) :=
    fun a₁ b₁ a₂ b₂ h1 h2 =>
      ⟨hmem_fwd a₁ b₁ a₂ b₂ h1 h2, hmem_fwd a₂ b₂ a₁ b₁ (hsymm h1) (hsymm h2)⟩
  let s : Setoid ℕ := ⟨req, heqv⟩
  let V := Quotient s
  let mem : V → V → Prop :=
    Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
  have hV_zfc : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ := by
    intro ψ hψ
    have hq := (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim ψ).mpr (hT0 ψ hψ)
    exact (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hq
  have hV_σ := h V mem hV_zfc
  have hraw_σ : evalRaw req rmem Fin.elim0 Empty.elim σ := by
    have hq : evalM mem (Quotient.mk s ∘ Fin.elim0) (Quotient.mk s ∘ Empty.elim) σ :=
      (evalRaw_congr Eq mem σ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hV_σ
    exact (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim σ).mp hq
  exact hnσ ((hemb σ).mp hraw_σ)

end Completeness14

namespace StageTwo

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14
open scoped Classical

/- ## Section 1: `evalM` Connective Rules and `univCl` Elimination -/

lemma evalM_top {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    evalM mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

lemma evalM_bot {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    evalM mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

lemma evalM_eq {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (op(=).operator ![t₁, t₂]) ↔ tvRaw e ε t₁ = tvRaw e ε t₂ := Iff.rfl

lemma evalM_mem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      mem (tvRaw e ε t₁) (tvRaw e ε t₂) := Iff.rfl

lemma evalM_not {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (∼φ) ↔ ¬ evalM mem e ε φ :=
  evalRaw_neg Eq mem e ε φ

lemma evalM_and {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋏ ψ) ↔ evalM mem e ε φ ∧ evalM mem e ε ψ := Iff.rfl

lemma evalM_or {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋎ ψ) ↔ evalM mem e ε φ ∨ evalM mem e ε ψ := Iff.rfl

lemma evalM_imp {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡒 ψ) ↔ (evalM mem e ε φ → evalM mem e ε ψ) := by
  change evalM mem e ε (∼φ) ∨ evalM mem e ε ψ ↔ _
  rw [evalM_not, imp_iff_not_or]

lemma evalM_iff {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡘 ψ) ↔ (evalM mem e ε φ ↔ evalM mem e ε ψ) := by
  change evalM mem e ε (φ 🡒 ψ) ∧ evalM mem e ε (ψ 🡒 φ) ↔ _
  rw [evalM_imp, evalM_imp]
  exact iff_iff_implies_and_implies.symm

lemma evalM_all {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∀¹ φ) ↔ ∀ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_exs {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹ φ) ↔ ∃ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_ballMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (tvRaw e ε t) → evalM mem (d :> e) ε φ := by
  change (∀ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] 🡒 φ)) ↔ _
  refine forall_congr' fun d => ?_
  rw [evalM_imp, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) → _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_bexsMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (tvRaw e ε t) ∧ evalM mem (d :> e) ε φ := by
  change (∃ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] ⋏ φ)) ↔ _
  refine exists_congr fun d => ?_
  rw [evalM_and, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) ∧ _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_subst {V : Type} {mem : V → V → Prop} {ξ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    evalM mem e ε (φ ⇜ v) ↔ evalM mem (fun i => tvRaw e ε (v i)) ε φ := by
  exact evalRaw_rew Eq mem e ε (Rew.subst v) φ

lemma evalM_emb {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semisentence ℒₛₑₜ n) :
    evalM mem e ε (Rewriting.emb φ) ↔ evalM mem e Empty.elim φ := by
  refine (evalRaw_rew Eq mem e ε Rew.emb φ).trans ?_
  exact evalRaw_congr Eq mem φ rfl (funext fun x => x.elim)

lemma evalM_existsUnique {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹! φ) ↔ ∃! y : V, evalM mem (y :> e) ε φ := by
  unfold Semiformula.existsUnique ExistsUnique
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and, evalM_subst, evalM_all]
  have he1 : (fun k : Fin (n + 1) =>
      tvRaw (y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) k)) =
      (y :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [evalM_imp, evalM_subst, evalM_eq]
  have he2 : (fun k : Fin (n + 1) =>
      tvRaw (z :> y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) k)) =
      (z :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he2]
  rfl

lemma tvRaw_toEmpty {V : Type} {n : ℕ} (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V)
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    tvRaw e ε0 (t.toEmpty h) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => exact absurd h (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma evalM_toEmpty {V : Type} {mem : V → V → Prop} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) (h : φ.freeVariables = ∅)
      (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V),
      evalM mem e ε0 (φ.toEmpty h) ↔ evalM mem e ε φ
  | _, Semiformula.verum, _, _, _, _ => Iff.rfl
  | _, Semiformula.falsum, _, _, _, _ => Iff.rfl
  | _, Semiformula.rel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.rel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change ¬ tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        ¬ tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change ¬ mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        ¬ mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.and φ ψ, h, e, ε, ε0 =>
      and_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.or φ ψ, h, e, ε, ε0 =>
      or_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.all φ, h, e, ε, ε0 =>
      forall_congr' fun d => evalM_toEmpty φ h (d :> e) ε ε0
  | _, Semiformula.exs φ, h, e, ε, ε0 =>
      exists_congr fun d => evalM_toEmpty φ h (d :> e) ε ε0

lemma evalM_allClosure_elim {V : Type} {mem : V → V → Prop} :
    ∀ {m : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ m) (ε : ℕ → V),
      evalM mem (Fin.elim0 : Fin 0 → V) ε (∀¹* ψ) →
        ∀ w : Fin m → V, evalM mem w ε ψ
  | 0, ψ, ε, h, w => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      rwa [hw]
  | m + 1, ψ, ε, h, w => by
      have h1 := evalM_allClosure_elim (m := m) (∀¹ ψ) ε h (fun i => w i.succ)
      have h2 := h1 (w 0)
      have hw : (w 0 :> fun i : Fin m => w i.succ) = w := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hw] at h2

lemma fixitr_fvar_aux (n m x : ℕ) :
    Rew.fixitr n m (Semiterm.fvar x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then Semiterm.bvar (Fin.natAdd n ⟨x, h⟩) else Semiterm.fvar (x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m (Semiterm.fvar x)) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

lemma evalM_univCl_elim {V : Type} {mem : V → V → Prop} (ψ : Proposition ℒₛₑₜ)
    (h : evalM mem Fin.elim0 Empty.elim (Semiformula.univCl ψ)) (ε : ℕ → V) :
    evalM mem Fin.elim0 ε ψ := by
  let m := ψ.fvSup
  let εOuter : ℕ → V := fun k => ε (k + m)
  unfold Semiformula.univCl at h
  rw [evalM_toEmpty _ _ Fin.elim0 εOuter Empty.elim] at h
  unfold Semiformula.univCl' at h
  have h1 := evalM_allClosure_elim (Rew.fixitr 0 m ▹ ψ) εOuter h (fun i => ε i.val)
  have h2 := (evalRaw_rew Eq mem (fun i : Fin (0 + m) => ε i.val) εOuter (Rew.fixitr 0 m) ψ).mp h1
  refine (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) ?_).mp h2
  funext x
  rw [fixitr_fvar_aux 0 m x]
  by_cases hx : x < m
  · simp only [dif_pos hx, tvRaw, Fin.natAdd]
    simp
  · simp only [dif_neg hx, tvRaw, εOuter]
    congr 1
    omega

/- ## Section 2: Arbitrary Model of ZFC Toolkit -/

structure ZFCModel where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ

section WithModel

variable (M0 : ZFCModel)

def mEv {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) : Prop :=
  evalM M0.mem e Empty.elim φ

lemma mEv_top {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊤ : SetTheorySemisentence n) ↔ True := Iff.rfl
lemma mEv_bot {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊥ : SetTheorySemisentence n) ↔ False := Iff.rfl
lemma mEv_eq {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (op(=).operator ![t₁, t₂]) ↔ tvRaw e Empty.elim t₁ = tvRaw e Empty.elim t₂ := Iff.rfl
lemma mEv_mem {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      M0.mem (tvRaw e Empty.elim t₁) (tvRaw e Empty.elim t₂) := Iff.rfl
lemma mEv_not {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) :
    mEv M0 e (∼φ) ↔ ¬ mEv M0 e φ := evalM_not e Empty.elim φ
lemma mEv_and {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋏ ψ) ↔ mEv M0 e φ ∧ mEv M0 e ψ := Iff.rfl
lemma mEv_or {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋎ ψ) ↔ mEv M0 e φ ∨ mEv M0 e ψ := Iff.rfl
lemma mEv_imp {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡒 ψ) ↔ (mEv M0 e φ → mEv M0 e ψ) := evalM_imp e Empty.elim φ ψ
lemma mEv_iff {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡘 ψ) ↔ (mEv M0 e φ ↔ mEv M0 e ψ) := evalM_iff e Empty.elim φ ψ
lemma mEv_all {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∀¹ φ) ↔ ∀ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_exs {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹ φ) ↔ ∃ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_ballMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.ballMem t φ) ↔
      ∀ d : M0.V, M0.mem d (tvRaw e Empty.elim t) → mEv M0 (d :> e) φ :=
  evalM_ballMem e Empty.elim t φ
lemma mEv_bexsMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.bexsMem t φ) ↔
      ∃ d : M0.V, M0.mem d (tvRaw e Empty.elim t) ∧ mEv M0 (d :> e) φ :=
  evalM_bexsMem e Empty.elim t φ
lemma mEv_subst {n₁ n₂ : ℕ} (e : Fin n₂ → M0.V) (v : Fin n₁ → Semiterm ℒₛₑₜ Empty n₂)
    (φ : SetTheorySemisentence n₁) :
    mEv M0 e (φ ⇜ v) ↔ mEv M0 (fun i => tvRaw e Empty.elim (v i)) φ :=
  evalM_subst e Empty.elim v φ
lemma mEv_existsUnique {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹! φ) ↔ ∃! y : M0.V, mEv M0 (y :> e) φ :=
  evalM_existsUnique e Empty.elim φ

lemma extV {x y : M0.V} (h : ∀ z : M0.V, M0.mem z x ↔ M0.mem z y) : x = y := by
  have hax : mEv M0 Fin.elim0 Axiom.extentionality :=
    M0.sat Axiom.extentionality (Or.inl ZermeloFraenkel.axiom_of_extentionality)
  unfold Axiom.extentionality at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_iff, mEv_eq, mEv_all] at h2
  refine h2.mpr fun z => ?_
  rw [mEv_iff, mEv_mem, mEv_mem]
  exact h z

lemma exists_emptyV : ∃ e : M0.V, ∀ y : M0.V, ¬ M0.mem y e := by
  have hax : mEv M0 Fin.elim0 Axiom.empty :=
    M0.sat Axiom.empty (Or.inl ZermeloFraenkel.axiom_of_empty_set)
  unfold Axiom.empty at hax
  rw [mEv_exs] at hax
  obtain ⟨e, he⟩ := hax
  rw [mEv_all] at he
  refine ⟨e, fun y => ?_⟩
  have hy := he y
  rw [mEv_not, mEv_mem] at hy
  exact hy

noncomputable def emptyV : M0.V := (exists_emptyV M0).choose

lemma not_mem_emptyV (y : M0.V) : ¬ M0.mem y (emptyV M0) :=
  (exists_emptyV M0).choose_spec y

lemma exists_doubletonV (x y : M0.V) :
    ∃ p : M0.V, ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y := by
  have hax : mEv M0 Fin.elim0 Axiom.pairing :=
    M0.sat Axiom.pairing (Or.inl ZermeloFraenkel.axiom_of_pairing)
  unfold Axiom.pairing at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_exs] at h2
  obtain ⟨p, hp⟩ := h2
  rw [mEv_all] at hp
  refine ⟨p, fun z => ?_⟩
  have hz := hp z
  rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq] at hz
  exact hz

noncomputable def doubletonV (x y : M0.V) : M0.V := (exists_doubletonV M0 x y).choose

lemma mem_doubletonV {z x y : M0.V} :
    M0.mem z (doubletonV M0 x y) ↔ z = x ∨ z = y :=
  (exists_doubletonV M0 x y).choose_spec z

noncomputable def singletonV (x : M0.V) : M0.V := doubletonV M0 x x

lemma mem_singletonV {z x : M0.V} :
    M0.mem z (singletonV M0 x) ↔ z = x := by
  unfold singletonV
  rw [mem_doubletonV, or_self]

lemma exists_sUnionV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w := by
  have hax : mEv M0 Fin.elim0 Axiom.union :=
    M0.sat Axiom.union (Or.inl ZermeloFraenkel.axiom_of_union)
  unfold Axiom.union at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨u, hu⟩ := h1
  rw [mEv_all] at hu
  refine ⟨u, fun z => ?_⟩
  have hz := hu z
  rw [mEv_iff, mEv_mem, mEv_bexsMem] at hz
  exact hz

noncomputable def sUnionV (x : M0.V) : M0.V := (exists_sUnionV M0 x).choose

lemma mem_sUnionV {z x : M0.V} :
    M0.mem z (sUnionV M0 x) ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w :=
  (exists_sUnionV M0 x).choose_spec z

noncomputable def unionV (x y : M0.V) : M0.V := sUnionV M0 (doubletonV M0 x y)

lemma mem_unionV {z x y : M0.V} :
    M0.mem z (unionV M0 x y) ↔ M0.mem z x ∨ M0.mem z y := by
  unfold unionV
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl), hz⟩
    · exact ⟨y, (mem_doubletonV M0).mpr (Or.inr rfl), hz⟩

noncomputable def insertV (x y : M0.V) : M0.V := unionV M0 (singletonV M0 x) y

lemma mem_insertV {z x y : M0.V} :
    M0.mem z (insertV M0 x y) ↔ z = x ∨ M0.mem z y := by
  unfold insertV
  rw [mem_unionV, mem_singletonV]

lemma sUnionV_singletonV (x : M0.V) : sUnionV M0 (singletonV M0 x) = x := by
  apply extV M0
  intro z
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rwa [(mem_singletonV M0).mp hw] at hz
  · intro hz
    exact ⟨x, (mem_singletonV M0).mpr rfl, hz⟩

lemma exists_powersetV (x : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x := by
  have hax : mEv M0 Fin.elim0 Axiom.power :=
    M0.sat Axiom.power (Or.inl ZermeloFraenkel.axiom_of_power_set)
  unfold Axiom.power at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨P, hP⟩ := h1
  rw [mEv_all] at hP
  refine ⟨P, fun z => ?_⟩
  have hz := hP z
  rw [mEv_iff, mEv_mem, mEv_subst] at hz
  refine hz.trans ?_
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

noncomputable def powersetV (x : M0.V) : M0.V := (exists_powersetV M0 x).choose

lemma mem_powersetV {z x : M0.V} :
    M0.mem z (powersetV M0 x) ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x :=
  (exists_powersetV M0 x).choose_spec z

lemma foundationV (x : M0.V) (hne : ∃ y : M0.V, M0.mem y x) :
    ∃ y : M0.V, M0.mem y x ∧ ∀ z : M0.V, M0.mem z x → ¬ M0.mem z y := by
  have hax : mEv M0 Fin.elim0 Axiom.foundation :=
    M0.sat Axiom.foundation (Or.inl ZermeloFraenkel.axiom_of_foundation)
  unfold Axiom.foundation at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_imp, mEv_subst, mEv_bexsMem] at h1
  have hne' : mEv M0 ![x] SetTheory.isNonempty := hne
  have h2 := h1 (by
    unfold mEv at hne' ⊢
    refine (evalRaw_congr Eq M0.mem SetTheory.isNonempty ?_ rfl).mpr hne'
    funext i; fin_cases i; rfl)
  obtain ⟨y, hyx, hymin⟩ := h2
  rw [mEv_ballMem] at hymin
  refine ⟨y, hyx, fun z hzx => ?_⟩
  have hz := hymin z hzx
  rw [mEv_not, mEv_mem] at hz
  exact hz

lemma irreflV (x : M0.V) : ¬ M0.mem x x := by
  intro hxx
  obtain ⟨y, hy, hmin⟩ := foundationV M0 (singletonV M0 x) ⟨x, (mem_singletonV M0).mpr rfl⟩
  have hyx : y = x := (mem_singletonV M0).mp hy
  subst y
  exact hmin x ((mem_singletonV M0).mpr rfl) hxx

lemma asymmV {x y : M0.V} (hxy : M0.mem x y) (hyx : M0.mem y x) : False := by
  obtain ⟨u, hu, hmin⟩ := foundationV M0 (doubletonV M0 x y) ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl)⟩
  rcases (mem_doubletonV M0).mp hu with rfl | rfl
  · exact hmin y ((mem_doubletonV M0).mpr (Or.inr rfl)) hyx
  · exact hmin x ((mem_doubletonV M0).mpr (Or.inl rfl)) hxy

lemma succV_inj {a b : M0.V} (h : insertV M0 a a = insertV M0 b b) : a = b := by
  by_contra hne
  have ha : M0.mem a (insertV M0 b b) := h ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hb : M0.mem b (insertV M0 a a) := h.symm ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hab : M0.mem a b := ((mem_insertV M0).mp ha).resolve_left hne
  have hba : M0.mem b a := ((mem_insertV M0).mp hb).resolve_left (Ne.symm hne)
  exact asymmV M0 hab hba

lemma sepV (X : M0.V) (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V) :
    ∃ Y : M0.V, ∀ z : M0.V, M0.mem z Y ↔ M0.mem z X ∧ evalM M0.mem ![z] ε φ := by
  have hax := M0.sat (Axiom.separationSchema φ) (Or.inl (ZermeloFraenkel.axiom_of_separation φ))
  have hinst := evalM_univCl_elim _ hax ε
  rw [evalM_all] at hinst
  have h1 := hinst X
  rw [evalM_exs] at h1
  obtain ⟨Y, hY⟩ := h1
  rw [evalM_all] at hY
  refine ⟨Y, fun z => ?_⟩
  have hz := hY z
  rw [evalM_iff, evalM_mem, evalM_and, evalM_mem, evalM_subst] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine evalRaw_congr Eq M0.mem φ ?_ rfl
  funext i; fin_cases i; rfl

lemma exists_sInterV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
  by_cases hne : ∃ w₀ : M0.V, M0.mem w₀ x
  · obtain ⟨w₀, hw₀⟩ := hne
    let φ : SetTheorySemiproposition 1 :=
      Semiformula.ballMem (&0) (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
    obtain ⟨Y, hY⟩ := sepV M0 w₀ φ (fun _ => x)
    refine ⟨Y, fun z => ?_⟩
    rw [hY z]
    have hφ : evalM M0.mem ![z] (fun _ => x) φ ↔ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
      dsimp only [φ]
      rw [evalM_ballMem]
      rfl
    rw [hφ]
    exact ⟨fun ⟨_, hall⟩ => ⟨⟨w₀, hw₀⟩, hall⟩, fun ⟨_, hall⟩ => ⟨hall w₀ hw₀, hall⟩⟩
  · refine ⟨emptyV M0, fun z => ?_⟩
    simp only [not_mem_emptyV, hne, false_and]

noncomputable def sInterV (x : M0.V) : M0.V := (exists_sInterV M0 x).choose

lemma mem_sInterV {z x : M0.V} :
    M0.mem z (sInterV M0 x) ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y :=
  (exists_sInterV M0 x).choose_spec z

noncomputable def kpairV (a b : M0.V) : M0.V :=
  doubletonV M0 (singletonV M0 a) (doubletonV M0 a b)

lemma kpairV_inj {a b c d : M0.V} (h : kpairV M0 a b = kpairV M0 c d) : a = c ∧ b = d := by
  have hc_mem : M0.mem (singletonV M0 c) (kpairV M0 a b) :=
    h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
  have hac : a = c := by
    have ha_mem : M0.mem (singletonV M0 a) (kpairV M0 c d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
    rcases (mem_doubletonV M0).mp ha_mem with h1 | h1
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_singletonV M0).mpr rfl
      exact ((mem_singletonV M0).mp this).symm
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
      exact ((mem_singletonV M0).mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  by_cases hab : a = b
  · subst hab
    have hd_mem : M0.mem (doubletonV M0 a d) (kpairV M0 a a) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have hdaa : doubletonV M0 a d = singletonV M0 a := by
      rcases (mem_doubletonV M0).mp hd_mem with h1 | h1
      · exact h1
      · exact h1
    have : M0.mem d (singletonV M0 a) := hdaa ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_singletonV M0).mp this).symm
  · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
      intro heq
      have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
      exact hab ((mem_singletonV M0).mp this).symm
    have hab_mem : M0.mem (doubletonV M0 a b) (kpairV M0 a d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have heq : doubletonV M0 a b = doubletonV M0 a d :=
      ((mem_doubletonV M0).mp hab_mem).resolve_left hne
    have : M0.mem b (doubletonV M0 a d) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_doubletonV M0).mp this).resolve_left (Ne.symm hab)

lemma sInterV_kpairV (a b : M0.V) : sInterV M0 (kpairV M0 a b) = singletonV M0 a := by
  apply extV M0
  intro z
  rw [mem_sInterV, mem_singletonV]
  constructor
  · rintro ⟨_, hall⟩
    exact (mem_singletonV M0).mp (hall (singletonV M0 a) ((mem_doubletonV M0).mpr (Or.inl rfl)))
  · rintro rfl
    refine ⟨⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl)⟩, fun y hy => ?_⟩
    rcases (mem_doubletonV M0).mp hy with rfl | rfl
    · exact (mem_singletonV M0).mpr rfl
    · exact (mem_doubletonV M0).mpr (Or.inl rfl)

lemma sUnionV_kpairV (a b : M0.V) : sUnionV M0 (kpairV M0 a b) = doubletonV M0 a b := by
  apply extV M0
  intro z
  rw [mem_sUnionV, mem_doubletonV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl ((mem_singletonV M0).mp hz)
    · exact (mem_doubletonV M0).mp hz
  · rintro (rfl | rfl)
    · exact ⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl), (mem_singletonV M0).mpr rfl⟩
    · exact ⟨doubletonV M0 a z, (mem_doubletonV M0).mpr (Or.inr rfl), (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def pi1V (w : M0.V) : M0.V := sUnionV M0 (sInterV M0 w)

lemma pi1V_kpairV (a b : M0.V) : pi1V M0 (kpairV M0 a b) = a := by
  unfold pi1V
  rw [sInterV_kpairV, sUnionV_singletonV]

lemma exists_pi2SepV (w : M0.V) :
    ∃ s : M0.V, ∀ z : M0.V, M0.mem z s ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![#0, &0] 🡒
      Semiformula.rel Language.Set.Rel.eq ![&1, &0]
  let ε : ℕ → M0.V := fun k => if k = 0 then sInterV M0 w else sUnionV M0 w
  obtain ⟨s, hs⟩ := sepV M0 (sUnionV M0 w) φ ε
  refine ⟨s, fun z => ?_⟩
  rw [hs z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_imp]
  rfl

noncomputable def pi2SepV (w : M0.V) : M0.V := (exists_pi2SepV M0 w).choose

lemma mem_pi2SepV {z w : M0.V} :
    M0.mem z (pi2SepV M0 w) ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) :=
  (exists_pi2SepV M0 w).choose_spec z

noncomputable def pi2V (w : M0.V) : M0.V := sUnionV M0 (pi2SepV M0 w)

lemma pi2V_kpairV (a b : M0.V) : pi2V M0 (kpairV M0 a b) = b := by
  unfold pi2V
  have hsep : pi2SepV M0 (kpairV M0 a b) = singletonV M0 b := by
    apply extV M0
    intro z
    rw [mem_pi2SepV, sUnionV_kpairV, sInterV_kpairV, mem_doubletonV, mem_singletonV, mem_singletonV]
    by_cases hab : a = b
    · subst hab
      have hdd : doubletonV M0 a a = singletonV M0 a := rfl
      simp [hdd]
    · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
        intro heq
        have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
        exact hab ((mem_singletonV M0).mp this).symm
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · exact (hne (h2 rfl)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun hba => (hab hba.symm).elim⟩
  rw [hsep, sUnionV_singletonV]

/- ## Section 3: Basic `mEv` Evaluations & Remaining ZFC Set Constructors -/

lemma mEv_e0 (e1 e2 : Fin 0 → M0.V) (φ : SetTheorySemisentence 0) :
    mEv M0 e1 φ ↔ mEv M0 e2 φ := by
  rw [Subsingleton.elim e1 e2]

lemma mEv_e1 (y : M0.V) (e : Fin 0 → M0.V) (φ : SetTheorySemisentence 1) :
    mEv M0 (y :> e) φ ↔ mEv M0 ![y] φ := by
  rw [Subsingleton.elim e ![]]

lemma mEv_congr {n : ℕ} {e₁ e₂ : Fin n → M0.V} (φ : SetTheorySemisentence n) (he : e₁ = e₂) :
    mEv M0 e₁ φ ↔ mEv M0 e₂ φ := by
  subst he; rfl

lemma mEv_subst1 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 1) (i₀ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀]) ↔ mEv M0 ![e i₀] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k; rfl

lemma mEv_subst2 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 2) (i₀ i₁ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁]) ↔ mEv M0 ![e i₀, e i₁] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma mEv_subst3 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 3) (i₀ i₁ i₂ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ mEv M0 ![e i₀, e i₁, e i₂] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma ev_isEmpty (x : M0.V) : mEv M0 ![x] SetTheory.isEmpty ↔ x = emptyV M0 := by
  unfold SetTheory.isEmpty
  rw [mEv_all]
  constructor
  · intro h
    apply extV M0
    intro z
    have hz := h z
    rw [mEv_not, mEv_mem] at hz
    exact ⟨fun hzx => (hz hzx).elim, fun hze => (not_mem_emptyV M0 z hze).elim⟩
  · rintro rfl y
    rw [mEv_not, mEv_mem]
    exact not_mem_emptyV M0 y

lemma ev_isNonempty (x : M0.V) : mEv M0 ![x] SetTheory.isNonempty ↔ ∃ y : M0.V, M0.mem y x := Iff.rfl

lemma ev_isSubsetOf (x y : M0.V) :
    mEv M0 ![x, y] SetTheory.isSubsetOf ↔ ∀ z : M0.V, M0.mem z x → M0.mem z y := by
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

lemma ev_doubleton (p x y : M0.V) :
    mEv M0 ![p, x, y] SetTheory.doubleton.dfn ↔ p = doubletonV M0 x y := by
  unfold SetTheory.doubleton.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_doubletonV]
    · rintro rfl z
      rw [mem_doubletonV]

lemma ev_singleton (p x : M0.V) :
    mEv M0 ![p, x] SetTheory.singleton.dfn ↔ p = singletonV M0 x := by
  unfold SetTheory.singleton.dfn
  exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 p x x)

lemma ev_sUnion (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sUnion.dfn ↔ u = sUnionV M0 x := by
  unfold SetTheory.sUnion.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sUnionV]
    · rintro rfl z
      rw [mem_sUnionV]

lemma ev_union (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.union.dfn ↔ u = unionV M0 x y := by
  unfold SetTheory.union.dfn unionV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d : M0.V, d = doubletonV M0 x y → u = sUnionV M0 d).trans
    ⟨fun h => h (doubletonV M0 x y) rfl, fun h d hd => hd ▸ h⟩
  refine forall_congr' fun d => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 d x y))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u d))

lemma ev_insert (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.insert.dfn ↔ u = insertV M0 x y := by
  unfold SetTheory.insert.dfn insertV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ s : M0.V, s = singletonV M0 x → u = unionV M0 s y).trans
    ⟨fun h => h (singletonV M0 x) rfl, fun h s hs => hs ▸ h⟩
  refine forall_congr' fun s => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 s x))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_union M0 u s y))

lemma ev_sInter (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sInter.dfn ↔ u = sInterV M0 x := by
  unfold SetTheory.sInter.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V,
      M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_and, mEv_ballMem]
    exact iff_congr Iff.rfl (and_congr ((mEv_subst1 M0 _ _ _).trans (ev_isNonempty M0 x)) Iff.rfl)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sInterV]
    · rintro rfl z
      rw [mem_sInterV]

lemma ev_kpair (k x y : M0.V) :
    mEv M0 ![k, x, y] SetTheory.kpair.dfn ↔ k = kpairV M0 x y := by
  unfold SetTheory.kpair.dfn kpairV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x' : M0.V, x' = singletonV M0 x →
      ∀ z : M0.V, z = doubletonV M0 x y → k = doubletonV M0 x' z).trans
    ⟨fun h => h (singletonV M0 x) rfl (doubletonV M0 x y) rfl,
     fun h x' hx' z hz => by subst hx' hz; exact h⟩
  refine forall_congr' fun x' => ?_
  rw [mEv_imp, mEv_all]
  refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 x' x)) (forall_congr' fun z => ?_)
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 z x y))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 k x' z))

lemma ev_pi1 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1V M0 w := by
  unfold SetTheory.kpair.π₁.dfn pi1V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ i : M0.V, i = sInterV M0 w → p = sUnionV M0 i).trans
    ⟨fun h => h (sInterV M0 w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p i))

lemma ev_pi2 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2V M0 w := by
  unfold SetTheory.kpair.π₂.dfn pi2V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ u : M0.V, u = sUnionV M0 w → ∀ i : M0.V, i = sInterV M0 w →
      ∀ s : M0.V, (∀ z : M0.V, M0.mem z s ↔ M0.mem z u ∧ (M0.mem z i → u = i)) →
        p = sUnionV M0 s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u w)) (forall_congr' fun i => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w)) (forall_congr' fun s => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p s))
    rw [mEv_iff, mEv_mem, mEv_and, mEv_mem, mEv_imp, mEv_mem, mEv_eq]
    rfl
  · constructor
    · intro h
      exact h (sUnionV M0 w) rfl (sInterV M0 w) rfl (pi2SepV M0 w) (fun z => mem_pi2SepV M0)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = pi2SepV M0 w := extV M0 fun z => (hs z).trans (mem_pi2SepV M0).symm
      rw [hseq, hp]

lemma ev_succ (y x : M0.V) :
    mEv M0 ![y, x] SetTheory.succ.dfn ↔ y = insertV M0 x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z y ↔ z = x ∨ M0.mem z x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_mem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_insertV]
    · rintro rfl z
      rw [mem_insertV]

lemma ev_IsInductive (I : M0.V) :
    mEv M0 ![I] SetTheory.IsInductive.dfn ↔
      (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) := by
  unfold SetTheory.IsInductive.dfn
  rw [mEv_and, mEv_all, mEv_ballMem]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : M0.V, e = emptyV M0 → M0.mem e I).trans
      ⟨fun h => h (emptyV M0) rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [mEv_all]
    refine (?_ : _ ↔ ∀ y' : M0.V, y' = insertV M0 y y → M0.mem y' I).trans
      ⟨fun h => h (insertV M0 y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_succ M0 y' y)) Iff.rfl

/- Product, Von Neumann numerals, `vnOmegaV`, `relRangeV`, `funsV`, `zfcAppV` -/

lemma exists_prodV (X Y : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
  let ambient := powersetV M0 (powersetV M0 (unionV M0 X Y))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&1)
        (Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))
  let ε : ℕ → M0.V := fun k => if k = 0 then X else Y
  obtain ⟨P, hP⟩ := sepV M0 ambient φ ε
  refine ⟨P, fun z => ?_⟩
  rw [hP z]
  have hφ : evalM M0.mem ![z] ε φ ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    change evalM M0.mem (y :> x :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 z x y)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨x, hx, y, hy, rfl⟩
  rw [mem_powersetV]
  intro w hw
  rw [mem_powersetV]
  intro u hu
  rw [mem_unionV]
  rcases (mem_doubletonV M0).mp hw with rfl | rfl
  · rw [(mem_singletonV M0).mp hu]; exact Or.inl hx
  · rcases (mem_doubletonV M0).mp hu with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hy

noncomputable def prodV (X Y : M0.V) : M0.V := (exists_prodV M0 X Y).choose

lemma mem_prodV {z X Y : M0.V} :
    M0.mem z (prodV M0 X Y) ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y :=
  (exists_prodV M0 X Y).choose_spec z

lemma kpairV_mem_prodV {x y X Y : M0.V} :
    M0.mem (kpairV M0 x y) (prodV M0 X Y) ↔ M0.mem x X ∧ M0.mem y Y := by
  rw [mem_prodV]
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

lemma ev_prod (p X Y : M0.V) :
    mEv M0 ![p, X, Y] SetTheory.prod.dfn ↔ p = prodV M0 X Y := by
  unfold SetTheory.prod.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [mEv_bexsMem]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_kpair M0 z x y)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_prodV]
    · rintro rfl z
      rw [mem_prodV]

noncomputable def vnNatV : ℕ → M0.V
  | 0 => emptyV M0
  | k + 1 => insertV M0 (vnNatV k) (vnNatV k)

lemma mem_vnNatV_iff {x : M0.V} {m : ℕ} :
    M0.mem x (vnNatV M0 m) ↔ ∃ k < m, x = vnNatV M0 k := by
  induction m with
  | zero =>
    simp [vnNatV, not_mem_emptyV]
  | succ m ih =>
    simp only [vnNatV, mem_insertV, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

lemma vnNatV_lt_mem {a b : ℕ} (h : a < b) : M0.mem (vnNatV M0 a) (vnNatV M0 b) :=
  (mem_vnNatV_iff M0).mpr ⟨a, h, rfl⟩

lemma vnNatV_inj : Function.Injective (vnNatV M0) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm := vnNatV_lt_mem M0 hlt
    rw [← hab] at hm
    exact (irreflV M0 _ hm).elim
  · rfl
  · have hm := vnNatV_lt_mem M0 hgt
    rw [hab] at hm
    exact (irreflV M0 _ hm).elim

lemma exists_inductiveV :
    ∃ I : M0.V, M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
  have hax : mEv M0 Fin.elim0 Axiom.infinity :=
    M0.sat Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  unfold Axiom.infinity at hax
  rw [mEv_exs] at hax
  obtain ⟨I, hI⟩ := hax
  refine ⟨I, (ev_IsInductive M0 I).mp ?_⟩
  exact (mEv_congr M0 SetTheory.IsInductive.dfn (by funext i; fin_cases i; rfl)).mp hI

lemma exists_vnOmegaV :
    ∃ ω : M0.V, ∀ x : M0.V, M0.mem x ω ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
  obtain ⟨I₀, hI₀⟩ := exists_inductiveV M0
  let φ : SetTheorySemiproposition 1 :=
    Rewriting.emb “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I”
  obtain ⟨ω, hω⟩ := sepV M0 I₀ φ (fun _ => emptyV M0)
  refine ⟨ω, fun x => ?_⟩
  rw [hω x]
  have hφ : evalM M0.mem ![x] (fun _ => emptyV M0) φ ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
    dsimp only [φ]
    rw [evalM_emb]
    change mEv M0 ![x] “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I” ↔ _
    rw [mEv_all]
    refine forall_congr' fun I => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun hall => ⟨hall I₀ hI₀, hall⟩⟩

noncomputable def vnOmegaV : M0.V := (exists_vnOmegaV M0).choose

lemma mem_vnOmegaV_iff {x : M0.V} :
    M0.mem x (vnOmegaV M0) ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I :=
  (exists_vnOmegaV M0).choose_spec x

lemma vnNatV_mem_vnOmegaV (k : ℕ) : M0.mem (vnNatV M0 k) (vnOmegaV M0) := by
  rw [mem_vnOmegaV_iff]
  intro I ⟨h0, hs⟩
  induction k with
  | zero => exact h0
  | succ k ih => exact hs (vnNatV M0 k) ih

lemma exists_relRangeV (R : M0.V) :
    ∃ r : M0.V, ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
  let ambient := sUnionV M0 (sUnionV M0 R)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (∃¹
        ((Rew.subst ![#0, #1, #2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          Semiformula.rel Language.Set.Rel.mem ![#0, &0]))
  obtain ⟨r, hr⟩ := sepV M0 ambient φ (fun _ => R)
  refine ⟨r, fun y => ?_⟩
  rw [hr y]
  have hφ : evalM M0.mem ![y] (fun _ => R) φ ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun x => ?_
    rw [evalM_exs]
    constructor
    · rintro ⟨p, hp1, hp2⟩
      change evalM M0.mem (p :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2]) at hp1
      rw [evalM_subst, evalM_emb] at hp1
      have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
        funext i; fin_cases i <;> rfl)
      subst hpeq
      exact hp2
    · intro hxy
      refine ⟨kpairV M0 x y, ?_, hxy⟩
      change evalM M0.mem (kpairV M0 x y :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [mem_sUnionV]
  refine ⟨doubletonV M0 x y, ?_, (mem_doubletonV M0).mpr (Or.inr rfl)⟩
  rw [mem_sUnionV]
  exact ⟨kpairV M0 x y, hx, (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def relRangeV (R : M0.V) : M0.V := (exists_relRangeV M0 R).choose

lemma mem_relRangeV {y R : M0.V} :
    M0.mem y (relRangeV M0 R) ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R :=
  (exists_relRangeV M0 R).choose_spec y

lemma exists_funsV (X Y : M0.V) :
    ∃ F : M0.V, ∀ f : M0.V, M0.mem f F ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f := by
  let ambient := powersetV M0 (prodV M0 X Y)
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.existsUnique
        (∃¹
          ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, #3])))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => X)
  refine ⟨F, fun f => ?_⟩
  rw [hF f, mem_powersetV]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_ballMem]
  refine forall₂_congr fun x _ => ?_
  rw [evalM_existsUnique]
  refine existsUnique_congr fun y => ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def funsV (X Y : M0.V) : M0.V := (exists_funsV M0 X Y).choose

lemma mem_funsV {f X Y : M0.V} :
    M0.mem f (funsV M0 X Y) ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f :=
  (exists_funsV M0 X Y).choose_spec f

lemma exists_zfcAppV (f x : M0.V) :
    ∃ v : M0.V, ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f := by
  let ambient := sUnionV M0 (relRangeV M0 f)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
        (∃¹ ((Rew.subst ![#0, &1, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, &0])))
  let ε : ℕ → M0.V := fun k => if k = 0 then f else x
  obtain ⟨v, hv⟩ := sepV M0 ambient φ ε
  refine ⟨v, fun z => ?_⟩
  rw [hv z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and]
  refine and_congr Iff.rfl ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def zfcAppV (f x : M0.V) : M0.V := (exists_zfcAppV M0 f x).choose

lemma mem_zfcAppV {z f x : M0.V} :
    M0.mem z (zfcAppV M0 f x) ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f :=
  (exists_zfcAppV M0 f x).choose_spec z

lemma zfcAppV_of_unique {f x y : M0.V} (huniq : ∀ y' : M0.V, M0.mem (kpairV M0 x y') f ↔ y' = y) :
    zfcAppV M0 f x = y := by
  apply extV M0
  intro z
  rw [mem_zfcAppV]
  constructor
  · rintro ⟨_, y', hzy', hp⟩
    rw [(huniq y').mp hp] at hzy'
    exact hzy'
  · intro hzy
    have hmem : M0.mem (kpairV M0 x y) f := (huniq y).mpr rfl
    refine ⟨?_, y, hzy, hmem⟩
    rw [mem_sUnionV]
    exact ⟨y, (mem_relRangeV M0).mpr ⟨x, hmem⟩, hzy⟩

lemma zfcAppV_of_mem_funs {X Y f x y : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) (hp : M0.mem (kpairV M0 x y) f) :
    zfcAppV M0 f x = y := by
  obtain ⟨_, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y0, hy0, hyeq⟩ := huniq x hx
  have hy : y = y0 := hyeq y hp
  subst hy
  exact zfcAppV_of_unique M0 fun y' => ⟨fun h => hyeq y' h, fun h => h ▸ hy0⟩

lemma zfcAppV_mem_codomain {X Y f x : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) :
    M0.mem (zfcAppV M0 f x) Y := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y, hy, _⟩ := huniq x hx
  rw [zfcAppV_of_mem_funs M0 hf hx hy]
  exact ((kpairV_mem_prodV M0).mp (hsub _ hy)).2

lemma funsV_ext {X Y f1 f2 : M0.V}
    (hf1 : M0.mem f1 (funsV M0 X Y)) (hf2 : M0.mem f2 (funsV M0 X Y))
    (heq : ∀ x : M0.V, M0.mem x X → zfcAppV M0 f1 x = zfcAppV M0 f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := (mem_funsV M0).mp hf1
  obtain ⟨hsub2, huniq2⟩ := (mem_funsV M0).mp hf2
  apply extV M0
  intro p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub1 p hp1)
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hy2
    have hy : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub2 p hp2)
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hy1
    have hy : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy]

/- Encoded integers, finite lists, configurations, and tapes inside `M0` -/

noncomputable def intSetV : M0.V := prodV M0 (vnNatV M0 2) (vnOmegaV M0)

noncomputable def encodeIntV : ℤ → M0.V
  | Int.ofNat k => kpairV M0 (vnNatV M0 0) (vnNatV M0 k)
  | Int.negSucc k => kpairV M0 (vnNatV M0 1) (vnNatV M0 k)

lemma encodeIntV_mem (z : ℤ) : M0.mem (encodeIntV M0 z) (intSetV M0) := by
  unfold intSetV
  cases z with
  | ofNat k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), vnNatV_mem_vnOmegaV M0 k⟩
  | negSucc k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), vnNatV_mem_vnOmegaV M0 k⟩

lemma encodeIntV_inj : Function.Injective (encodeIntV M0) := by
  intro z1 z2 heq
  cases z1 <;> cases z2 <;> dsimp only [encodeIntV] at heq
  · rw [vnNatV_inj M0 (kpairV_inj M0 heq).2]
  · exact absurd (vnNatV_inj M0 (kpairV_inj M0 heq).1) (by decide)
  · exact absurd (vnNatV_inj M0 (kpairV_inj M0 heq).1) (by decide)
  · rw [vnNatV_inj M0 (kpairV_inj M0 heq).2]

noncomputable def listToV : List M0.V → M0.V
  | [] => emptyV M0
  | x :: xs => insertV M0 x (listToV xs)

lemma mem_listToV {z : M0.V} {xs : List M0.V} :
    M0.mem z (listToV M0 xs) ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToV, not_mem_emptyV]
  | cons x xs ih => simp [listToV, mem_insertV, ih]

noncomputable def cfgSetV (N : ℕ) : M0.V :=
  prodV M0 (vnNatV M0 N) (prodV M0 (intSetV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)))

lemma exists_emptyTapeV :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => vnNatV M0 0)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => vnNatV M0 0) φ ↔ ∃ u : M0.V, p = kpairV M0 u (vnNatV M0 0) := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u (vnNatV M0 0))
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩, u, rfl⟩

noncomputable def emptyTapeV : M0.V := (exists_emptyTapeV M0).choose

lemma mem_emptyTapeV {p : M0.V} :
    M0.mem p (emptyTapeV M0) ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) :=
  (exists_emptyTapeV M0).choose_spec p

lemma emptyTapeV_mem_funs : M0.mem (emptyTapeV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_emptyTapeV M0).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩
  · intro u hu
    refine ⟨vnNatV M0 0, (mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨u', _, heq⟩ := (mem_emptyTapeV M0).mp hy
    exact (kpairV_inj M0 heq).2

lemma emptyTapeV_app {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (emptyTapeV M0) u = vnNatV M0 0 :=
  zfcAppV_of_mem_funs M0 (emptyTapeV_mem_funs M0) hu ((mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩)

lemma exists_updateTapeV (g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0, &1, &2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        (∀¹ (∼(Rew.subst ![#1, &1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then pos else val
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_or, evalM_and, evalM_all]
  refine or_congr ?_ (and_congr Iff.rfl (forall_congr' fun v => ?_))
  · change evalM M0.mem ![p] ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, &2]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos val)
    funext i; fin_cases i <;> rfl
  · rw [evalM_not]
    refine not_congr ?_
    change evalM M0.mem (v :> p :> ![]) ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, &1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos v)
    funext i; fin_cases i <;> rfl

noncomputable def updateTapeV (g pos val : M0.V) : M0.V := (exists_updateTapeV M0 g pos val).choose

lemma mem_updateTapeV {p g pos val : M0.V} :
    M0.mem p (updateTapeV M0 g pos val) ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateTapeV M0 g pos val).choose_spec p

lemma updateTapeV_mem_funs {g pos val : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2)) :
    M0.mem (updateTapeV M0 g pos val) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateTapeV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateTapeV_app {g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2))
    (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (updateTapeV M0 g pos val) u =
      if u = pos then val else zfcAppV M0 g u := by
  have hf := updateTapeV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

/- ## Section 4: `EvalTermAt` Combinators and `Constant14` Evaluations in `M0` -/

def EvalTermAt {m : ℕ} (e : Fin m → M0.V) (Ψ : SetTheorySemisentence (m + 1)) (val : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 (y :> e) Ψ ↔ y = val

def DefinesConst (Ψ : SetTheorySemisentence 1) (c : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 ![y] Ψ ↔ y = c

lemma et_bvar_succ {m : ℕ} (e : Fin m → M0.V) (i : Fin m) :
    EvalTermAt M0 e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  change y = (y :> e) i.succ ↔ y = e i
  rfl

lemma et_bvar1 {m : ℕ} (a : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ M0 (a :> e) 0

lemma et_bvar2 {m : ℕ} (a b : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ M0 (a :> b :> e) 1

lemma et_bvar3 {m : ℕ} (a b c : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ M0 (a :> b :> c :> e) 2

lemma et_bvar4 {m : ℕ} (a b c d : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ M0 (a :> b :> c :> d :> e) 3

lemma et_bvar5 {m : ℕ} (a b c d f : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> e) 4

lemma et_bvar6 {m : ℕ} (a b c d f g : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> g :> e) 5

lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : M0.V) (e : Fin m → M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ mEv M0 ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_imp, mEv_top, mEv_subst]
  simp only [true_imp_iff]
  refine mEv_congr M0 φ ?_
  funext i; fin_cases i; rfl

lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : M0.V}
    (hΨ : DefinesConst M0 Ψ c) (e : Fin m → M0.V) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ mEv M0 ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · rfl
  have he1 : (fun k : Fin 2 =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k; fin_cases k <;> rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : M0.V → M0.V}
    (hφ : ∀ y x₀ : M0.V, mEv M0 ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw M0 φ h₀ y, hφ y v₀]

lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he_psi0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he_psi1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 3 =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · rfl
    · change tvRaw (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tvRaw]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3} {G : M0.V → M0.V → M0.V}
    (hφ : ∀ y x₀ x₁ : M0.V, mEv M0 ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw M0 φ h₀ h₁ y, hφ y v₀ v₁]

lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ mEv M0 ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin 1 =>
      tvRaw (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k; fin_cases k; rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k; refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 2 =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · change tvRaw (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tvRaw]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma ev_faf_eq {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro heq d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact heq

lemma ev_faf_ne {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_eq] at hv2
  · intro hne d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_eq]
    exact hne

lemma ev_faf_mem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro hmem d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact hmem

lemma ev_faf_notMem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      ¬ M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_mem] at hv2
  · intro hnm d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_mem]
    exact hnm

lemma ev_faf_ball {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x : M0.V, M0.mem x v₁ → mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h x hx
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_ballMem] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_ballMem]
    exact h

lemma ev_faf_bexs {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x : M0.V, M0.mem x v₁ ∧ mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_bexsMem] at hv1
    exact hv1
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_bexsMem]
    exact h

lemma dc_isω : DefinesConst M0 SetTheory.isω (vnOmegaV M0) := by
  intro w
  unfold SetTheory.isω
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x : M0.V, M0.mem x w ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [mEv_iff, mEv_mem, mEv_all]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  · constructor
    · intro h
      apply extV M0
      intro x
      rw [h x, mem_vnOmegaV_iff]
    · rintro rfl x
      rw [mem_vnOmegaV_iff]

lemma ev_range (r R : M0.V) :
    mEv M0 ![r, R] SetTheory.range.dfn ↔ r = relRangeV M0 R := by
  unfold SetTheory.range.dfn
  change mEv M0 ![r, R] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 y _) (et_bvar3 M0 _ y r _)) ?_
    rw [mEv_exs]
    refine exists_congr fun x => ?_
    exact ev_faf_mem M0
      (et_comp2 M0 (ev_kpair M0) (et_bvar1 M0 x _) (et_bvar2 M0 x y _))
      (et_bvar5 M0 _ x y r R _)
  · constructor
    · intro h
      apply extV M0
      intro y
      rw [h y, mem_relRangeV]
    · rintro rfl y
      rw [mem_relRangeV]

lemma ev_function (F Y X : M0.V) :
    mEv M0 ![F, Y, X] SetTheory.function.dfn ↔ F = funsV M0 X Y := by
  unfold SetTheory.function.dfn
  change mEv M0 ![F, Y, X] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ f : M0.V, M0.mem f F ↔ M0.mem f (funsV M0 X Y)).trans ?_
  · refine forall_congr' fun f => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 f _) (et_bvar3 M0 _ f F _)) ?_
    rw [mEv_and, mem_funsV]
    refine and_congr ?_ ?_
    · rw [ev_nest2 M0 SetTheory.isSubsetOf (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_prod M0) (et_bvar4 M0 f F Y X _) (et_bvar3 M0 f F Y _)), ev_isSubsetOf]
    · rw [ev_faf_ball M0 (et_bvar4 M0 f F Y X _)]
      refine forall₂_congr fun x _ => ?_
      rw [mEv_existsUnique]
      refine existsUnique_congr fun y => ?_
      exact ev_faf_mem M0
        (et_comp2 M0 (ev_kpair M0) (et_bvar2 M0 y x _) (et_bvar1 M0 y _))
        (et_bvar5 M0 _ y x _ f _)
  · constructor
    · intro h; exact extV M0 h
    · rintro rfl f; rfl

lemma ev_value (v f x : M0.V) :
    mEv M0 ![v, f, x] SetTheory.value.dfn ↔ v = zfcAppV M0 f x := by
  unfold SetTheory.value.dfn
  change mEv M0 ![v, f, x] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z v _)) ?_
    rw [mEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem M0 (et_bvar1 M0 z _)
        (et_comp1 M0 (ev_sUnion M0) (et_comp1 M0 (ev_range M0) (et_bvar4 M0 _ z v f _)))
    · rw [mEv_exs]
      refine exists_congr fun y => ?_
      rw [mEv_and]
      refine and_congr
        (ev_faf_mem M0 (et_bvar2 M0 y z _) (et_bvar2 M0 _ y _))
        (ev_faf_mem M0 (et_comp2 M0 (ev_kpair M0) (et_bvar5 M0 y z v f x _) (et_bvar1 M0 y _))
          (et_bvar5 M0 _ y z v f _))
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_zfcAppV]
    · rintro rfl z
      rw [mem_zfcAppV]

/- `Constant14` evaluations -/

lemma dc_zero : DefinesConst M0 Constant14.zero (emptyV M0) := by
  intro z
  unfold Constant14.zero
  exact (mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 z)

lemma dc_numeral (k : ℕ) : DefinesConst M0 (Constant14.numeral k) (vnNatV M0 k) := by
  induction k with
  | zero => exact dc_zero M0
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNatV
    exact et_comp1 M0 (ev_succ M0) ih y

lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) :
    DefinesConst M0 (Constant14.setPair Ψ₁ Ψ₂) (kpairV M0 v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 M0 (ev_kpair M0) (h₁ ·) (h₂ ·) y
  rwa [mEv_e1] at h

lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) (h₃ : DefinesConst M0 Ψ₃ v₃) :
    DefinesConst M0 (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (kpairV M0 v₁ (kpairV M0 v₂ v₃)) :=
  dc_setPair M0 h₁ (dc_setPair M0 h₂ h₃)

lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → M0.V)
    (hf : ∀ a, DefinesConst M0 (fForm a) (fVal a)) :
    DefinesConst M0 (Constant14.finiteSet (l.map fForm)) (listToV M0 (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero M0
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToV]
    have h := et_comp2 M0 (ev_insert M0) (hf a ·) (ih ·) y
    rwa [mEv_e1] at h

lemma dc_integers : DefinesConst M0 Constant14.integers (intSetV M0) := by
  intro y
  unfold Constant14.integers intSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_isω M0) _))

lemma dc_integerZero : DefinesConst M0 Constant14.integerZero (encodeIntV M0 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _) (et_const0 M0 (dc_numeral M0 0) _))

lemma ev_integerSucc_of_mem {w : M0.V} (hw : M0.mem w (intSetV M0)) (w' : M0.V) :
    mEv M0 ![w', w] Constant14.integerSucc.dfn ↔
      ((pi1V M0 w = vnNatV M0 0 ∧
          w' = kpairV M0 (vnNatV M0 0) (insertV M0 (pi2V M0 w) (pi2V M0 w))) ∨
        (pi1V M0 w = vnNatV M0 1 ∧
          ((pi2V M0 w = vnNatV M0 0 ∧ w' = encodeIntV M0 0) ∨
            ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ pi2V M0 w = insertV M0 m m ∧
              w' = kpairV M0 (vnNatV M0 1) m))) := by
  unfold Constant14.integerSucc.dfn
  rw [mEv_or, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_notMem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hw, not_true_eq_false, false_and, or_false, true_and]
  rw [mEv_or, mEv_and, mEv_and, mEv_or, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
      (ev_faf_eq M0 (et_bvar1 M0 w' _)
        (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
          (et_comp1 M0 (ev_succ M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ w' w _))))))
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 1) _))
      (or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_eq M0 (et_bvar1 M0 w' _) (et_const0 M0 (dc_integerZero M0) _)))
        ?_))
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_isω M0) _)]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 m (vnOmegaV M0) w' w _))
      (et_comp1 M0 (ev_succ M0) (et_bvar2 M0 _ m _)))
    (ev_faf_eq M0 (et_bvar3 M0 m (vnOmegaV M0) w' _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 1) _) (et_bvar2 M0 _ m _)))

lemma ev_integerSucc_encode (z : ℤ) (w' : M0.V) :
    mEv M0 ![w', encodeIntV M0 z] Constant14.integerSucc.dfn ↔ w' = encodeIntV M0 (z + 1) := by
  rw [ev_integerSucc_of_mem M0 (encodeIntV_mem M0 z)]
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := h01.symm
  cases z with
  | ofNat k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h01, false_and, or_false, true_and]
    rfl
  | negSucc k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h10, false_and, false_or, true_and]
    cases k with
    | zero =>
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          vnNatV M0 0 = insertV M0 m m ∧ w' = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        have : M0.mem m (vnNatV M0 0) := hm ▸ (mem_insertV M0).mpr (Or.inl rfl)
        exact not_mem_emptyV M0 m this
      simp only [true_and, hno, or_false]
      rfl
    | succ k =>
      have hne0 : vnNatV M0 (k + 1) ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by omega)
      simp only [hne0, false_and, false_or]
      constructor
      · rintro ⟨m, _, hsucc, rfl⟩
        have hm : vnNatV M0 k = m := succV_inj M0 hsucc
        subst hm
        rfl
      · rintro rfl
        exact ⟨vnNatV M0 k, vnNatV_mem_vnOmegaV M0 k, rfl, rfl⟩

lemma ev_integerPred_encode (z : ℤ) (w' : M0.V) :
    mEv M0 ![w', encodeIntV M0 z] Constant14.integerPred.dfn ↔ w' = encodeIntV M0 (z - 1) := by
  unfold Constant14.integerPred.dfn
  rw [mEv_or, mEv_and, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_mem M0 (et_bvar1 M0 w' _) (et_const0 M0 (dc_integers M0) _),
      ev_nest2 M0 Constant14.integerSucc.dfn (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_bvar1 M0 w' _),
      ev_faf_notMem M0 (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_const0 M0 (dc_integers M0) _)]
  simp only [encodeIntV_mem M0 z, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw', hsucc⟩
    rw [ev_integerSucc_of_mem M0 hw'] at hsucc
    obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hw'
    rw [pi1V_kpairV, pi2V_kpairV] at hsucc
    have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
    rcases hsucc with ⟨rfl, hzeq⟩ | ⟨rfl, ⟨rfl, hzeq⟩ | ⟨m, _, hr_eq, hzeq⟩⟩
    · cases z with
      | ofNat k =>
        have hk := (kpairV_inj M0 hzeq).2
        cases k with
        | zero =>
          have : M0.mem r (vnNatV M0 0) := hk ▸ (mem_insertV M0).mpr (Or.inl rfl)
          exact (not_mem_emptyV M0 r this).elim
        | succ k' =>
          have hrk : vnNatV M0 k' = r := succV_inj M0 hk
          subst r
          change encodeIntV M0 (Int.ofNat k') = _
          exact congrArg (encodeIntV M0) (by simp only [Int.ofNat_eq_natCast]; omega)
      | negSucc k =>
        exact (h01.symm (kpairV_inj M0 hzeq).1).elim
    · have hz0 : z = 0 := encodeIntV_inj M0 hzeq
      subst hz0
      rfl
    · cases z with
      | ofNat k =>
        exact (h01 (kpairV_inj M0 hzeq).1).elim
      | negSucc k =>
        have hmk : vnNatV M0 k = m := (kpairV_inj M0 hzeq).2
        subst m
        rw [hr_eq]
        change encodeIntV M0 (Int.negSucc (k + 1)) = _
        exact congrArg (encodeIntV M0) (by omega)
  · rintro rfl
    refine ⟨encodeIntV_mem M0 (z - 1), ?_⟩
    rw [ev_integerSucc_encode M0 (z - 1) (encodeIntV M0 z)]
    congr 1
    omega

lemma dc_configSet (N : ℕ) : DefinesConst M0 (Constant14.configSet N) (cfgSetV M0 N) := by
  intro y
  unfold Constant14.configSet cfgSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 N) _)
      (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_integers M0) _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))))

def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

noncomputable def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : M0.V :=
  kpairV M0 (kpairV M0 (vnNatV M0 t.1) (vnNatV M0 t.2.1))
    (kpairV M0 (vnNatV M0 t.2.2.1) (kpairV M0 (vnNatV M0 t.2.2.2.1) (vnNatV M0 t.2.2.2.2)))

lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst M0 (entryForm t) (entryVal M0 t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair M0 (dc_setPair M0 (dc_numeral M0 _) (dc_numeral M0 _))
    (dc_setTriple M0 (dc_numeral M0 _) (dc_numeral M0 _) (dc_numeral M0 _))

def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

noncomputable def instrTableV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  listToV M0 ((transTuples M).map (entryVal M0))

lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.instructionTable M) (instrTableV M0 M) := by
  unfold Constant14.instructionTable instrTableV
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map M0 (transTuples M) entryForm (entryVal M0) (dc_entryForm M0)

def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (qCode symCode : ℕ) :
    ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (q : Fin n) (sym : Fin 2) :
    let o := Constant14.transitionCode M q sym
    o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
  dsimp only [Constant14.transitionCode]
  cases M q sym with
  | none =>
    dsimp only [Constant14.directionCode]
    exact ⟨Nat.lt_succ_self n, sym.isLt, by decide⟩
  | some p =>
    rcases p with ⟨q', ⟨sym', d⟩⟩
    dsimp only
    refine ⟨?_, sym'.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some qv => exact Nat.lt_succ_of_lt qv.isLt
    · cases d <;> decide

lemma instrTableV_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) (hq : qCode < n + 1) (hs : symCode < 2) :
    zfcAppV M0 (instrTableV M0 M) (kpairV M0 (vnNatV M0 qCode) (vnNatV M0 symCode)) =
      let o := transLookup M qCode symCode
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2)) := by
  have hmem_iff : ∀ p : M0.V, M0.mem p (instrTableV M0 M) ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal M0 (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal M0 (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableV
    rw [mem_listToV, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn, Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · exact ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  let o := transLookup M qCode symCode
  apply zfcAppV_of_unique M0
  intro y
  rw [hmem_iff]
  constructor
  · rintro (⟨q, sym, heq⟩ | ⟨sym, heq⟩)
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = q.val := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst hqc hsc
      dsimp only [o, transLookup]
      rw [dif_pos q.isLt, dif_pos sym.isLt]
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = n := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst qCode symCode
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]
  · rintro rfl
    by_cases hqn : qCode < n
    · left
      refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right
      refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]; rfl

lemma dc_emptyTape : DefinesConst M0 Constant14.emptyTape (emptyTapeV M0) := by
  intro f
  unfold Constant14.emptyTape
  rw [mEv_and]
  rw [ev_faf_mem M0 (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _)),
      ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcAppV M0 f i = vnNatV M0 0))).trans ?_
  · exact ev_faf_eq M0
      (et_comp2 M0 (ev_value M0) (et_bvar3 M0 i (intSetV M0) f _) (et_bvar1 M0 i _))
      (et_const0 M0 (dc_numeral M0 0) _)
  · constructor
    · rintro ⟨hf, hall⟩
      refine funsV_ext M0 hf (emptyTapeV_mem_funs M0) fun u hu => ?_
      rw [hall u hu, emptyTapeV_app M0 hu]
    · rintro rfl
      exact ⟨emptyTapeV_mem_funs M0, fun u hu => emptyTapeV_app M0 hu⟩

/- ## Section 5: `nextStepV`, Halting Trace Simulation, and `model_satisfies_halts` -/

lemma exists_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∃ F : M0.V, ∀ e : M0.V, M0.mem e F ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
  let ambient := prodV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&0)
        ((Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          (Rew.subst ![#0, #1] ▹
            Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)))))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => cfgSetV M0 (n + 1))
  refine ⟨F, fun e => ?_⟩
  rw [hF e]
  have hφ : evalM M0.mem ![e] (fun _ => cfgSetV M0 (n + 1)) φ ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun z' => and_congr Iff.rfl ?_
    rw [evalM_and]
    refine and_congr ?_ ?_
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 e z z')
      funext i; fin_cases i <;> rfl
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))) ⇜ ![#0, #1]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine evalRaw_congr Eq M0.mem _ ?_ rfl
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨z, hz, z', hz', rfl, _⟩
  exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩

noncomputable def nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  (exists_nextStepV M0 M).choose

lemma mem_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) {e : M0.V} :
    M0.mem e (nextStepV M0 M) ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) :=
  (exists_nextStepV M0 M).choose_spec e

lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepV M0 M) := by
  intro p
  unfold Constant14.nextStep
  change mEv M0 ![p] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ e : M0.V, M0.mem e p ↔ M0.mem e (nextStepV M0 M)).trans
    ⟨fun h => extV M0 h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [mEv_iff, mem_nextStepV]
  refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 e _) (et_bvar3 M0 _ e p _)) ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z' => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_bvar5 M0 z' _ z _ e _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar4 M0 _ z' _ z _) (et_bvar2 M0 _ z' _)))
    (ev_nest2 M0 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
      (et_bvar1 M0 z' _) (et_bvar3 M0 z' _ z _))

abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

def extInit (n : ℕ) [NeZero n] : ExtCfg n := (some 0, 0, Tape.mk₁ [])

def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

lemma blank_tape_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i = 0 := by
  cases i with
  | ofNat k =>
    cases k <;> simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]
  | negSucc k =>
    simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]

noncomputable def simStepTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) (g : M0.V) : M0.V :=
  match c with
  | (none, _, _) => g
  | (some q, pos, T) =>
    match M q T.head with
    | none => g
    | some (_, Stmt.write sym _) =>
      updateTapeV M0 g (encodeIntV M0 pos) (vnNatV M0 sym.val)

noncomputable def simTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ℕ → M0.V
  | 0 => emptyTapeV M0
  | k + 1 => simStepTape M0 M ((extStep M)^[k] (extInit n)) (simTape M k)

lemma simTape_spec {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    let c := (extStep M)^[k] (extInit n)
    M0.mem (simTape M0 M k) (funsV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∀ m : ℤ, zfcAppV M0 (simTape M0 M k) (encodeIntV M0 m) =
        vnNatV M0 (c.2.2.nth (m - c.2.1)).val := by
  induction k with
  | zero =>
    refine ⟨emptyTapeV_mem_funs M0, fun m => ?_⟩
    rw [simTape, emptyTapeV_app M0 (encodeIntV_mem M0 m)]
    change vnNatV M0 0 = vnNatV M0 ((Tape.mk₁ ([] : List (Fin 2))).nth (m - 0)).val
    rw [blank_tape_nth]
    rfl
  | succ k ih =>
    rcases hext : (extStep M)^[k] (extInit n) with ⟨qOpt, pos, T⟩
    rw [hext] at ih
    dsimp only at ih
    obtain ⟨hg, happ⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply', hext, simTape, hext]
    cases qOpt with
    | none =>
      exact ⟨hg, happ⟩
    | some q =>
      dsimp only [extStep, simStepTape]
      cases hMq : M q T.head with
      | none =>
        exact ⟨hg, happ⟩
      | some out =>
        rcases out with ⟨q', ⟨sym, d⟩⟩
        dsimp only
        have hg' : M0.mem (updateTapeV M0 (simTape M0 M k) (encodeIntV M0 pos) (vnNatV M0 sym.val))
            (funsV M0 (intSetV M0) (vnNatV M0 2)) :=
          updateTapeV_mem_funs M0 hg (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt)
        refine ⟨hg', fun m => ?_⟩
        rw [updateTapeV_app M0 hg (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) (encodeIntV_mem M0 m)]
        cases d with
        | left =>
          dsimp only
          rw [Tape.move_left_nth]
          have hidx : m - (pos - 1) - 1 = m - pos := by omega
          rw [hidx, Tape.write_nth]
          by_cases hmp : m = pos
          · subst hmp
            rw [if_pos rfl, sub_self, if_pos rfl]
          · have hne1 : encodeIntV M0 m ≠ encodeIntV M0 pos := fun h => hmp (encodeIntV_inj M0 h)
            have hne2 : m - pos ≠ 0 := by omega
            rw [if_neg hne1, if_neg hne2, happ m]
        | right =>
          dsimp only
          rw [Tape.move_right_nth]
          have hidx : m - (pos + 1) + 1 = m - pos := by omega
          rw [hidx, Tape.write_nth]
          by_cases hmp : m = pos
          · subst hmp
            rw [if_pos rfl, sub_self, if_pos rfl]
          · have hne1 : encodeIntV M0 m ≠ encodeIntV M0 pos := fun h => hmp (encodeIntV_inj M0 h)
            have hne2 : m - pos ≠ 0 := by omega
            rw [if_neg hne1, if_neg hne2, happ m]

noncomputable def simCfgV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) : M0.V :=
  let c := (extStep M)^[k] (extInit n)
  kpairV M0 (vnNatV M0 (Constant14.stateCode c.1))
    (kpairV M0 (encodeIntV M0 c.2.1) (simTape M0 M k))

lemma simCfgV_mem {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    M0.mem (simCfgV M0 M k) (cfgSetV M0 (n + 1)) := by
  unfold simCfgV cfgSetV
  refine (kpairV_mem_prodV M0).mpr ⟨?_, (kpairV_mem_prodV M0).mpr ⟨encodeIntV_mem M0 _, (simTape_spec M0 M k).1⟩⟩
  apply vnNatV_lt_mem
  cases ((extStep M)^[k] (extInit n)).1 with
  | none => exact Nat.lt_succ_self n
  | some q => exact Nat.lt_succ_of_lt q.isLt

lemma dc_initialConfig {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 Constant14.initialConfig (simCfgV M0 M 0) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq M0 (et_bvar1 M0 z _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_integerZero M0) _) (et_const0 M0 (dc_emptyTape M0) _)))]
  rfl

end WithModel

end StageTwo

namespace BeaverBound
variable {n : ℕ}

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position n) (m : Move n) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with
  | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
  · exact (ListBlank.cons_mk a xs).symm

def Position.view [NeZero n] (c : Position n) : Cfg Symbol (Fin n) :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start (n : ℕ) [NeZero n] : (start n).view = Machine.init [] := rfl

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

theorem step_move [NeZero n] (M : MachineOf n) (c : Position n) (m : Move n)
    (h : ongoing M (c.state, c.head) = some m) :
    M.step c.view = some (c.move m).view := by
  have he := ongoing_command M (c.state, c.head) m h
  change M c.state c.head = m.command at he
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push]

theorem step_stop [NeZero n] (M : MachineOf n) (c : Position n)
    (h : ongoing M (c.state, c.head) = none) : M.HaltsAfter c.view 1 := by
  unfold ongoing at h
  split at h
  all_goals try contradiction
  cases hc : M c.state c.head with
  | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
  | some pair =>
    obtain ⟨q, b, d⟩ := pair
    cases q with
    | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
    | some q => cases d <;> simp_all

theorem multi_succ_front [NeZero n] (M : MachineOf n) (c : Cfg Symbol (Fin n)) (k : ℕ) :
    M.multiStep c (k+1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

theorem get_flip (tb : Program n) (k : Key n) : tb.flip.get k = (tb.get k).map Move.flip := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', m⟩ := x
    by_cases h : k = k' <;> simp [Program.flip, Program.get, h] at ih ⊢
    exact ih

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

theorem matches_empty [NeZero n] (M : MachineOf n) : Matches M [] := by
  intro k m h
  contradiction

theorem matches_add [NeZero n] {M : MachineOf n} {tb : Program n} {k : Key n} {m : Move n}
    (hm : Matches M tb) (h : ongoing M k = some m) : Matches M ((k, m) :: tb) := by
  intro k' m' hh
  by_cases e : k' = k
  · subst k'
    simp [Program.get] at hh
    simpa [← hh] using h
  · apply hm k' m'
    simpa [Program.get, e] using hh

end BeaverBound

namespace BeaverBound
variable {n : ℕ}

open Turing Turing.BusyBeaver

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate n) := Option (Fin n × Fin cert.dfa.size)

def nodeId (cert : Certificate n) : Node cert → ℕ
  | none => n * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edge (cert : Certificate n) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  match p with
  | none => q.isNone
  | some _ => decide (cert.edges / 2^((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1) + nodeId cert q) % 2 = 1)

def Certificate.onBlank (cert : Certificate n) (p : Node cert) : Bool :=
  decide (cert.blankReach / 2^(nodeId cert p) % 2 = 1)

def unpack (n val : ℕ) : Certificate n :=
  let extra := val / 2 % 8
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 16 / dfaBase
  let width := n * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 16 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate n) : List (Node cert) :=
  none :: (List.finRange n).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate n} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩
  · simp [nodes]
  · simp [nodes]

def checkBlank (cert : Certificate n) [NeZero n] : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all (fun p => if cert.onBlank p then
      (nodes cert).all fun q => !cert.edge p 0 q || cert.onBlank q
    else true)

def checkAt (tb : Program n) (cert : Certificate n) (q : Fin n) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  match tb.get (q, a) with
  | none => cert.edge p a none
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if cert.dfa.next a' l' = l then
          (nodes cert).all fun s => if cert.edge (some (m.state, l')) a' s then
            (nodes cert).all fun t => !cert.edge s m.write t || cert.edge p a t
          else true
        else true
    else cert.edge p a (some (m.state, cert.dfa.next m.write l))

def checkMachine (tb : Program n) (cert : Certificate n) : Bool :=
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

def checkCertificate [NeZero n] (tb : Program n) (val : ℕ) : Bool :=
  let C := unpack n val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C

end BeaverBound

namespace BeaverBound
variable {n : ℕ}

open Turing Turing.BusyBeaver

def firstMissing (tb : Program n) : ℕ → Position n → Option (Key n)
  | 0, _ => none
  | fuel + 1, c =>
    match tb.get (c.state, c.head) with
    | none => some (c.state, c.head)
    | some m => firstMissing tb fuel (c.move m)

theorem firstMissing_stops [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (fuel : ℕ) (c : Position n) {k : Key n}
    (h : firstMissing tb fuel c = some k) (halt : ongoing M k = none) : M.HaltsAfter c.view fuel := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases ht : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, ht] at h
      subst k
      exact Machine.multiStep_eq_none_mono (step_stop M c halt) (by omega)
    | some m =>
      have htail : firstMissing tb fuel (c.move m) = some k := by
        simpa [firstMissing, ht] using h
      unfold Machine.HaltsAfter
      rw [multi_succ_front, step_move M c m (hm _ _ ht), Option.bind_some]
      exact ih _ htail

def holes (tb : Program n) : Finset (Key n) :=
  Finset.univ.filter fun k => tb.get k = none

theorem missing_is_hole {tb : Program n} {c : Position n} {k : Key n} {fuel : ℕ}
    (h : firstMissing tb fuel c = some k) : k ∈ holes tb := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases he : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, he] at h
      subst k
      simp [holes, he]
    | some m =>
      exact ih (by simpa [firstMissing, he] using h)

theorem holes_add (tb : Program n) (k : Key n) (m : Move n) :
    holes ((k, m) :: tb) = (holes tb).erase k := by
  ext k'
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [Program.get]
  by_cases e : k' = k <;> simp [e]

def moves (n : ℕ) : List (Move n) := (List.finRange n).flatMap fun q =>
  (List.finRange 2).flatMap fun a => [⟨q, a, false⟩, ⟨q, a, true⟩]

theorem mem_moves (m : Move n) : m ∈ moves n := by
  obtain ⟨q, a, d⟩ := m
  rw [moves, List.mem_flatMap]
  refine ⟨q, by simp, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, by simp, ?_⟩
  cases d <;> simp

end BeaverBound

namespace BeaverBound
variable {n : ℕ}

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

def orient (mirror : Bool) (d : Dir) : Dir :=
  if mirror then match d with
  | .left => .right
  | .right => .left
  else d

def orientTape (mirror : Bool) (t : Tape Symbol) : Tape Symbol :=
  if mirror then ⟨t.head, t.right, t.left⟩ else t

def orientCfg (e : Fin n ≃ Fin n) (mirror : Bool) (c : Cfg Symbol (Fin n)) : Cfg Symbol (Fin n) :=
  ⟨c.q.map e, orientTape mirror c.tape⟩

def reindex (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool) : MachineOf n :=
  fun q a => (M (e.symm q) a).map fun (s, b) => (s.map e, ⟨b.symbol, orient mirror b.dir⟩)

theorem reindex_step (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) : (reindex M e mirror).step (orientCfg e mirror c) =
      (M.step c).map (orientCfg e mirror) := by
  obtain ⟨q, ⟨a, l, r⟩⟩ := c
  cases q with
  | none => rfl
  | some p =>
    cases mirror <;>
      simp only [Machine.step, orientCfg, orientTape, Bool.false_eq_true, if_false, if_true,
        Option.map_some, reindex, Equiv.symm_apply_apply]
    all_goals
      cases h : M p a with
      | none => rfl
      | some entry =>
        rcases entry with ⟨p', b, d⟩
        cases d <;> rfl

theorem reindex_init (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool) :
    orientCfg e mirror (Machine.init []) = Machine.init [] := by
  cases mirror <;> simpa [orientCfg, orientTape, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    using h0

theorem reindex_multi (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) (k : ℕ) :
    (reindex M e mirror).multiStep (orientCfg e mirror c) k =
      (M.multiStep c k).map (orientCfg e mirror) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases he : M.multiStep c k with
    | none => rfl
    | some c' => exact reindex_step M e mirror c'

theorem reindex_haltsAfter (M : MachineOf n) (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) (k : ℕ) : (reindex M e mirror).HaltsAfter (Machine.init []) k ↔
      M.HaltsAfter (Machine.init []) k := by
  unfold Machine.HaltsAfter
  conv_lhs => rw [← reindex_init e h0 mirror, reindex_multi]
  exact Option.map_eq_none_iff

omit [NeZero n] in
theorem orient_command (m : Move n) (e : Fin n ≃ Fin n) :
    m.command.map (fun (q, b) => (q.map e, ⟨b.symbol, orient m.left b.dir⟩)) =
      (Move.mk (e m.state) m.write false).command := by
  rcases m with ⟨q, b, d⟩
  cases d <;> rfl

theorem first_reindex {M : MachineOf n} (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (m : Move n)
    (h : ongoing M (0, 0) = some m) :
    ongoing (reindex M e m.left) (0, 0) = some ⟨e m.state, m.write, false⟩ := by
  have he : e.symm 0 = (0 : Fin n) := e.symm_apply_eq.mpr h0.symm
  have hcmd := ongoing_command M (0, 0) m h
  change M 0 0 = m.command at hcmd
  have hr : reindex M e m.left 0 0 = (Move.mk (e m.state) m.write false).command := by
    unfold reindex
    rw [he, hcmd, orient_command]
  simp [ongoing, hr, Move.command]

end Symmetry

end BeaverBound

namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo
open scoped Classical

/- ## Part 1: Finite Conjunction Helper and `vnOmegaV` Ordinal Theory -/

def bigAnd {ξ : Type*} {m : ℕ} : List (Semiformula ℒₛₑₜ ξ m) → Semiformula ℒₛₑₜ ξ m
  | [] => ⊤
  | φ :: φs => φ ⋏ bigAnd φs

lemma evalM_bigAnd {V : Type} {mem : V → V → Prop} {ξ : Type*} {m : ℕ}
    (e : Fin m → V) (ε : ξ → V) (l : List (Semiformula ℒₛₑₜ ξ m)) :
    evalM mem e ε (bigAnd l) ↔ ∀ φ ∈ l, evalM mem e ε φ := by
  induction l with
  | nil => simp [bigAnd, evalM_top]
  | cons φ φs ih =>
    simp only [bigAnd, evalM_and, ih, List.mem_cons, forall_eq_or_imp]

section ModelBridge

variable (M0 : ZFCModel)

lemma vnOmegaV_inductive :
    M0.mem (emptyV M0) (vnOmegaV M0) ∧
      ∀ y : M0.V, M0.mem y (vnOmegaV M0) → M0.mem (insertV M0 y y) (vnOmegaV M0) := by
  constructor
  · rw [mem_vnOmegaV_iff]; exact fun _ hI => hI.1
  · intro y hy
    rw [mem_vnOmegaV_iff] at hy ⊢
    exact fun I hI => hI.2 y (hy I hI)

lemma vnOmegaV_ind (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V)
    (h0 : evalM M0.mem ![emptyV M0] ε φ)
    (hs : ∀ y : M0.V, M0.mem y (vnOmegaV M0) → evalM M0.mem ![y] ε φ →
      evalM M0.mem ![insertV M0 y y] ε φ) :
    ∀ x : M0.V, M0.mem x (vnOmegaV M0) → evalM M0.mem ![x] ε φ := by
  obtain ⟨I, hI⟩ := sepV M0 (vnOmegaV M0) φ ε
  have hI_ind : M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
    refine ⟨(hI _).mpr ⟨(vnOmegaV_inductive M0).1, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨(vnOmegaV_inductive M0).2 y hyω, hs y hyω hyφ⟩
  intro x hx
  exact ((hI x).mp ((mem_vnOmegaV_iff M0).mp hx I hI_ind)).2

lemma vnOmegaV_zero_or_succ {r : M0.V} (hr : M0.mem r (vnOmegaV M0)) :
    r = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ r = insertV M0 m m := by
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0] ▹ Rewriting.emb SetTheory.isEmpty) ⋎
      Semiformula.bexsMem (&0) (Rew.subst ![#1, #0] ▹ Rewriting.emb SetTheory.succ.dfn)
  have hφ : ∀ x : M0.V, evalM M0.mem ![x] (fun _ => vnOmegaV M0) φ ↔
      x = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ x = insertV M0 m m := by
    intro x
    dsimp only [φ]
    rw [evalM_or, evalM_bexsMem]
    refine or_congr ?_ (exists_congr fun m => and_congr Iff.rfl ?_)
    · change evalM M0.mem ![x] _ ((Rewriting.emb SetTheory.isEmpty) ⇜ ![#0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.isEmpty ?_ rfl).trans (ev_isEmpty M0 x)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (m :> x :> ![]) _ ((Rewriting.emb SetTheory.succ.dfn) ⇜ ![#1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.succ.dfn ?_ rfl).trans (ev_succ M0 x m)
      funext i; fin_cases i <;> rfl
  exact (hφ r).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun y hy _ => (hφ _).mpr (Or.inr ⟨y, hy, rfl⟩))
    r hr)

lemma vnOmegaV_trans_mem {x y : M0.V} (hx : M0.mem x (vnOmegaV M0)) (hyx : M0.mem y x) :
    M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (#0)
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        Semiformula.ballMem (#0) (Semiformula.rel Language.Set.Rel.mem ![#0, #2]))
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ y : M0.V, M0.mem y u → M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z u := by
    intro u
    dsimp only [φ]
    rw [evalM_ballMem]
    refine forall₂_congr fun y _ => ?_
    rw [evalM_and, evalM_ballMem]
    rfl
  have hall := (hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun y hy => (not_mem_emptyV M0 y hy).elim)
    (fun u hu ih => (hφ _).mpr fun y hy => by
      rcases (mem_insertV M0).mp hy with rfl | hyu
      · exact ⟨hu, fun z hz => (mem_insertV M0).mpr (Or.inr hz)⟩
      · obtain ⟨hyω, htrans⟩ := ((hφ u).mp ih) y hyu
        exact ⟨hyω, fun z hz => (mem_insertV M0).mpr (Or.inr (htrans z hz))⟩)
    x hx)
  exact hall y hyx

lemma vnOmegaV_zero_le {y : M0.V} (hy : M0.mem y (vnOmegaV M0)) :
    y = emptyV M0 ∨ M0.mem (emptyV M0) y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.eq ![#0, &0] ⋎
      Semiformula.rel Language.Set.Rel.mem ![&0, #0]
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => emptyV M0) φ ↔
      u = emptyV M0 ∨ M0.mem (emptyV M0) u := by
    intro u; dsimp only [φ]; rw [evalM_or]; rfl
  exact (hφ y).mp (vnOmegaV_ind M0 φ (fun _ => emptyV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun u _ ih => (hφ _).mpr (Or.inr ((mem_insertV M0).mpr
      (by rcases (hφ u).mp ih with rfl | h0; exact Or.inl rfl; exact Or.inr h0))))
    y hy)

lemma vnOmegaV_succ_le_of_mem {x y : M0.V}
    (_hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) (hxy : M0.mem x y) :
    M0.mem (insertV M0 x x) y ∨ insertV M0 x x = y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![&0, #0] 🡒
      (Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![&1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then x else insertV M0 x x
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] ε φ ↔
      (M0.mem x u → M0.mem (insertV M0 x x) u ∨ insertV M0 x x = u) := by
    intro u; dsimp only [φ]; rw [evalM_imp, evalM_or]; rfl
  exact ((hφ y).mp (vnOmegaV_ind M0 φ ε
    ((hφ _).mpr fun h => (not_mem_emptyV M0 x h).elim)
    (fun u _ ih => (hφ _).mpr fun hxu => by
      rcases (mem_insertV M0).mp hxu with rfl | hxu'
      · exact Or.inr rfl
      · left
        rcases ((hφ u).mp ih) hxu' with h1 | h2
        · exact (mem_insertV M0).mpr (Or.inr h1)
        · exact (mem_insertV M0).mpr (Or.inl h2))
    y hy)) hxy

lemma vnOmegaV_trichotomy {x y : M0.V}
    (hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) :
    M0.mem x y ∨ x = y ∨ M0.mem y x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.mem ![#0, #1])
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ v : M0.V, M0.mem v (vnOmegaV M0) → M0.mem u v ∨ u = v ∨ M0.mem v u := by
    intro u; dsimp only [φ]; rw [evalM_ballMem]
    refine forall₂_congr fun v _ => ?_
    rw [evalM_or, evalM_or]; rfl
  exact ((hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun v hv => by
      rcases vnOmegaV_zero_le M0 hv with rfl | h0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h0)
    (fun u hu ih => (hφ _).mpr fun v hv => by
      rcases ((hφ u).mp ih) v hv with huv | rfl | hvu
      · rcases vnOmegaV_succ_le_of_mem M0 hu hv huv with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inl rfl)))
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inr hvu))))
    x hx)) y hy

/- ## Part 2: Total `intSuccV`, `intPredV`, `intLtV`, `intNegV` on `intSetV M0` -/

lemma exists_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧
      ∀ w : M0.V, mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = u' := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · refine ⟨kpairV M0 (vnNatV M0 0) (insertV M0 r r),
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩,
      fun w => ?_⟩
    rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
    simp [h01]
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 0, encodeIntV_mem M0 0, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          emptyV M0 = insertV M0 m m ∧ w = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        exact not_mem_emptyV M0 m (hm ▸ (mem_insertV M0).mpr (Or.inl rfl))
      have h0eq : (emptyV M0 = vnNatV M0 0) ↔ True := iff_true_intro rfl
      simp only [eq_false h01.symm, h0eq, false_and, false_or, true_and, hno, or_false]
    · refine ⟨kpairV M0 (vnNatV M0 1) m,
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hne0 : insertV M0 m m ≠ vnNatV M0 0 := by
        intro h
        change insertV M0 m m = emptyV M0 at h
        exact not_mem_emptyV M0 m (h ▸ (mem_insertV M0).mpr (Or.inl rfl))
      simp only [h01.symm, false_and, false_or, true_and, hne0]
      constructor
      · rintro ⟨m', _, hsucc, rfl⟩
        have hmm : m = m' := succV_inj M0 hsucc
        subst hmm; rfl
      · rintro rfl
        exact ⟨m, hm, rfl, rfl⟩

noncomputable def intSuccV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intSuccV M0 hu).choose else emptyV M0

lemma intSuccV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intSuccV M0 u) (intSetV M0) := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.1

lemma ev_integerSucc_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = intSuccV M0 u := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.2 w

lemma exists_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧ intSuccV M0 u' = u := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 (-1), encodeIntV_mem M0 (-1), ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 (encodeIntV_mem M0 (-1)), ev_integerSucc_encode]
      rfl
    · let u' := kpairV M0 (vnNatV M0 0) m
      have hu' : M0.mem u' (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), hm⟩
      refine ⟨u', hu', ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
      left
      simp [u', pi1V_kpairV, pi2V_kpairV]
  · let u' := kpairV M0 (vnNatV M0 1) (insertV M0 r r)
    have hu' : M0.mem u' (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 r hr⟩
    refine ⟨u', hu', ?_⟩
    symm
    rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
    right
    refine ⟨by simp [u', pi1V_kpairV], Or.inr ⟨r, hr, by simp [u', pi2V_kpairV], rfl⟩⟩

lemma intSuccV_inj {u₁ u₂ : M0.V} (h₁ : M0.mem u₁ (intSetV M0)) (h₂ : M0.mem u₂ (intSetV M0))
    (heq : intSuccV M0 u₁ = intSuccV M0 u₂) : u₁ = u₂ := by
  have hs1 : mEv M0 ![intSuccV M0 u₂, u₁] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₁ _).mpr heq.symm
  have hs2 : mEv M0 ![intSuccV M0 u₂, u₂] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₂ _).mpr rfl
  rw [ev_integerSucc_of_mem M0 h₁] at hs1
  rw [ev_integerSucc_of_mem M0 h₂] at hs2
  obtain ⟨a₁, ha₁, r₁, hr₁, rfl⟩ := (mem_prodV M0).mp h₁
  obtain ⟨a₂, ha₂, r₂, hr₂, rfl⟩ := (mem_prodV M0).mp h₂
  rw [pi1V_kpairV, pi2V_kpairV] at hs1 hs2
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases hs1 with ⟨rfl, hw1⟩ | ⟨rfl, ⟨rfl, hw1⟩ | ⟨m₁, _, hr1, hw1⟩⟩ <;>
    rcases hs2 with ⟨rfl, hw2⟩ | ⟨rfl, ⟨rfl, hw2⟩ | ⟨m₂, _, hr2, hw2⟩⟩
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    rw [succV_inj M0 hsucc]
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change insertV M0 r₁ r₁ = emptyV M0 at hsucc
    exact (not_mem_emptyV M0 r₁ (hsucc ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change emptyV M0 = insertV M0 r₂ r₂ at hsucc
    exact (not_mem_emptyV M0 r₂ (hsucc.symm ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · rfl
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hm : m₁ = m₂ := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    subst hm; rw [hr1, hr2]

noncomputable def intPredV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intPredV M0 hu).choose else emptyV M0

lemma intPredV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intPredV M0 u) (intSetV M0) := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.1

lemma intSuccV_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intSuccV M0 (intPredV M0 u) = u := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.2

lemma intPredV_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intPredV M0 (intSuccV M0 u) = u :=
  intSuccV_inj M0 (intPredV_mem M0 (intSuccV_mem M0 hu)) hu (intSuccV_intPredV M0 (intSuccV_mem M0 hu))

lemma ev_integerPred_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerPred.dfn ↔ w = intPredV M0 u := by
  unfold Constant14.integerPred.dfn
  rw [mEv_or, mEv_and, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_mem M0 (et_bvar1 M0 w _) (et_const0 M0 (dc_integers M0) _),
      ev_nest2 M0 Constant14.integerSucc.dfn (et_bvar2 M0 w u _) (et_bvar1 M0 w _),
      ev_faf_notMem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hu, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw, hsucc⟩
    rw [ev_integerSucc_iff M0 hw] at hsucc
    exact intSuccV_inj M0 hw (intPredV_mem M0 hu) (hsucc.symm.trans (intSuccV_intPredV M0 hu).symm)
  · rintro rfl
    refine ⟨intPredV_mem M0 hu, ?_⟩
    rw [ev_integerSucc_iff M0 (intPredV_mem M0 hu), intSuccV_intPredV M0 hu]

/- ## Part 3: Order `intLtV`, Negation `intNegV`, Total `nextStepV`, and `not_halts_of_invariant` -/

def intLtV (u v : M0.V) : Prop :=
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 0) ∨
  (pi1V M0 u = vnNatV M0 0 ∧ pi1V M0 v = vnNatV M0 0 ∧ M0.mem (pi2V M0 u) (pi2V M0 v)) ∨
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 1 ∧ M0.mem (pi2V M0 v) (pi2V M0 u))

def intLeV (u v : M0.V) : Prop := u = v ∨ intLtV M0 u v

def intLtFormula : SetTheorySemisentence 2 :=
  f“u v. (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0)) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₂.dfn u ∈ !SetTheory.kpair.π₂.dfn v) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₂.dfn v ∈ !SetTheory.kpair.π₂.dfn u)”

lemma ev_intLt (u v : M0.V) : mEv M0 ![u, v] intLtFormula ↔ intLtV M0 u v := by
  unfold intLtFormula intLtV
  rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and, mEv_and, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _)))
    (or_congr
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 0) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 u _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ u v _)))))
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 1) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 u v _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ u _))))))

lemma intLtV_irrefl (u : M0.V) : ¬ intLtV M0 u u := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rintro (⟨h1, h0⟩ | ⟨_, _, hm⟩ | ⟨_, _, hm⟩)
  · exact h01 (h0.symm.trans h1)
  · exact irreflV M0 _ hm
  · exact irreflV M0 _ hm

lemma intLtV_asymm {u v : M0.V} (huv : intLtV M0 u v) (hvu : intLtV M0 v u) : False := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvu with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact h01 (h2.symm.trans g1)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (h2.symm.trans g1)
  · exact h01 (h2.symm.trans g1)
  · exact asymmV M0 hm gm
  · exact h01 (h1.symm.trans g2)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (g1.symm.trans h2)
  · exact asymmV M0 hm gm

lemma intLtV_trans {u v w : M0.V} (hu : M0.mem u (intSetV M0))
    (hv : M0.mem v (intSetV M0)) (hw : M0.mem w (intSetV M0))
    (huv : intLtV M0 u v) (hvw : intLtV M0 v w) : intLtV M0 u w := by
  obtain ⟨_, _, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨_, _, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨_, _, rw_, hrw, rfl⟩ := (mem_prodV M0).mp hw
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV] at huv hvw ⊢
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvw with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inr (Or.inl ⟨h1, g2, (vnOmegaV_trans_mem M0 hrw gm).2 _ hm⟩)
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (g1.symm.trans h2)).elim
  · exact Or.inr (Or.inr ⟨h1, g2, (vnOmegaV_trans_mem M0 hru hm).2 _ gm⟩)

lemma intLtV_trichotomy {u v : M0.V} (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ∨ u = v ∨ intLtV M0 v u := by
  obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨su, hsu, rfl⟩ := (mem_vnNatV_iff M0).mp hau
  obtain ⟨sv, hsv, rfl⟩ := (mem_vnNatV_iff M0).mp hav
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV]
  interval_cases su <;> interval_cases sv
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, h⟩))

lemma intLtV_self_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intLtV M0 u (intSuccV M0 u) := by
  have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
  rw [ev_integerSucc_of_mem M0 hu] at hs
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at hs
  rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, _, rfl, heq⟩⟩
  · rw [heq]; right; left
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)
  · rw [heq]; left
    simp only [encodeIntV, pi1V_kpairV, and_self]
  · rw [heq]; right; right
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)

lemma intLtV_iff_intLeV_intSuccV {u v : M0.V}
    (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ↔ intLeV M0 (intSuccV M0 u) v := by
  constructor
  · intro huv
    have hsu := intSuccV_mem M0 hu
    rcases intLtV_trichotomy M0 hsu hv with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exfalso
      have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
      rw [ev_integerSucc_of_mem M0 hu] at hs
      obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
      obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
      rw [pi1V_kpairV, pi2V_kpairV] at hs
      have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
      rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, hm, rfl, heq⟩⟩
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01, false_and, and_false,
          or_false, false_or, true_and] at huv hgt
        obtain ⟨hav0, h1⟩ := huv
        rw [hav0] at hgt
        simp only [eq_false h01, false_and, false_or, true_and] at hgt
        rcases (mem_insertV M0).mp hgt with rfl | h3
        · exact irreflV M0 _ h1
        · exact asymmV M0 h1 h3
      · rw [heq] at hgt
        simp only [intLtV, encodeIntV, pi1V_kpairV, pi2V_kpairV, eq_false h01, eq_false h01.symm,
          false_and, and_false, or_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and, false_or, true_and] at hgt
          exact not_mem_emptyV M0 _ hgt
        · exact not_mem_emptyV M0 _ h1
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01.symm, false_and,
          and_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and] at hgt
        · rw [hav1] at hgt
          simp only [true_and] at hgt
          rcases (mem_insertV M0).mp h1 with rfl | h3
          · exact irreflV M0 _ hgt
          · exact asymmV M0 hgt h3
  · rintro (rfl | hlt)
    · exact intLtV_self_intSuccV M0 hu
    · exact intLtV_trans M0 hu (intSuccV_mem M0 hu) hv (intLtV_self_intSuccV M0 hu) hlt

lemma intLtV_intPredV_self {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intLtV M0 (intPredV M0 u) u := by
  have h := intLtV_self_intSuccV M0 (intPredV_mem M0 hu)
  rwa [intSuccV_intPredV M0 hu] at h

/- Generic `constFunV` and `updateFunV` on arbitrary `(X, Y)` -/

lemma exists_constFunV (X Y c : M0.V) (hc : M0.mem c Y) :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c := by
  let ambient := prodV M0 X Y
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => c)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => c) φ ↔ ∃ u : M0.V, p = kpairV M0 u c := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _ ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u c)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hc⟩, u, rfl⟩

noncomputable def constFunV (X Y c : M0.V) (hc : M0.mem c Y) : M0.V :=
  (exists_constFunV M0 X Y c hc).choose

lemma mem_constFunV {X Y c p : M0.V} (hc : M0.mem c Y) :
    M0.mem p (constFunV M0 X Y c hc) ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c :=
  (exists_constFunV M0 X Y c hc).choose_spec p

lemma constFunV_mem_funs {X Y c : M0.V} (hc : M0.mem c Y) :
    M0.mem (constFunV M0 X Y c hc) (funsV M0 X Y) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_constFunV M0 hc).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, hc⟩
  · intro u hu
    refine ⟨c, (mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, _, heq⟩ := (mem_constFunV M0 hc).mp hy
    exact (kpairV_inj M0 heq).2

lemma constFunV_app {X Y c u : M0.V} (hc : M0.mem c Y) (hu : M0.mem u X) :
    zfcAppV M0 (constFunV M0 X Y c hc) u = c :=
  zfcAppV_of_mem_funs M0 (constFunV_mem_funs M0 hc) hu ((mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩)

lemma exists_updateFunV (X Y g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 X Y
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0, &1, &2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        (∀¹ (∼(Rew.subst ![#1, &1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then pos else val
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_or, evalM_and, evalM_all]
  refine or_congr ?_ (and_congr Iff.rfl (forall_congr' fun v => ?_))
  · change evalM M0.mem ![p] ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, &2]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos val)
    funext i; fin_cases i <;> rfl
  · rw [evalM_not]
    refine not_congr ?_
    change evalM M0.mem (v :> p :> ![]) ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, &1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos v)
    funext i; fin_cases i <;> rfl

noncomputable def updateFunV (X Y g pos val : M0.V) : M0.V :=
  (exists_updateFunV M0 X Y g pos val).choose

lemma mem_updateFunV {X Y p g pos val : M0.V} :
    M0.mem p (updateFunV M0 X Y g pos val) ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateFunV M0 X Y g pos val).choose_spec p

lemma updateFunV_mem_funs {X Y g pos val : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y) :
    M0.mem (updateFunV M0 X Y g pos val) (funsV M0 X Y) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateFunV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateFunV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateFunV_app {X Y g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y)
    (hu : M0.mem u X) :
    zfcAppV M0 (updateFunV M0 X Y g pos val) u = if u = pos then val else zfcAppV M0 g u := by
  have hf := updateFunV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateFunV M0).mpr ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

/- ## Part 4: `intNegV`, `flipTapeV`, Total `nextStepV`, and `HasNonHaltingInvariant` -/

def intNegFormula : SetTheorySemisentence 2 :=
  f“y u.
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
      !SetTheory.kpair.π₂.dfn u = !(Constant14.numeral 0) ∧
      y = !Constant14.integerZero) ∨
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
      ∃ m ∈ !SetTheory.isω,
        !SetTheory.kpair.π₂.dfn u = !SetTheory.succ.dfn m ∧
        y = !SetTheory.kpair.dfn (!(Constant14.numeral 1)) m) ∨
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
      y = !SetTheory.kpair.dfn (!(Constant14.numeral 0))
        (!SetTheory.succ.dfn (!SetTheory.kpair.π₂.dfn u)))”

lemma ev_intNegFormula (y u : M0.V) :
    mEv M0 ![y, u] intNegFormula ↔
      (pi1V M0 u = vnNatV M0 0 ∧ pi2V M0 u = vnNatV M0 0 ∧ y = encodeIntV M0 0) ∨
      (pi1V M0 u = vnNatV M0 0 ∧
        ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ pi2V M0 u = insertV M0 m m ∧
          y = kpairV M0 (vnNatV M0 1) m) ∨
      (pi1V M0 u = vnNatV M0 1 ∧
        y = kpairV M0 (vnNatV M0 0) (insertV M0 (pi2V M0 u) (pi2V M0 u))) := by
  unfold intNegFormula
  rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
        (ev_faf_eq M0 (et_bvar1 M0 y _) (et_const0 M0 (dc_integerZero M0) _))))
    (or_congr
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
        ?_)
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 1) _))
        (ev_faf_eq M0 (et_bvar1 M0 y _)
          (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
            (et_comp1 M0 (ev_succ M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ y u _)))))))
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_isω M0) _)]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 m (vnOmegaV M0) y u _))
      (et_comp1 M0 (ev_succ M0) (et_bvar2 M0 _ m _)))
    (ev_faf_eq M0 (et_bvar3 M0 m (vnOmegaV M0) y _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 1) _) (et_bvar2 M0 _ m _)))

lemma exists_intNegV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ y : M0.V, M0.mem y (intSetV M0) ∧ ∀ w : M0.V, mEv M0 ![w, u] intNegFormula ↔ w = y := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 0, encodeIntV_mem M0 0, fun w => ?_⟩
      rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          emptyV M0 = insertV M0 m m ∧ w = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        exact not_mem_emptyV M0 m (hm ▸ (mem_insertV M0).mpr (Or.inl rfl))
      have h0eq : (emptyV M0 = vnNatV M0 0) ↔ True := iff_true_intro rfl
      simp only [eq_false h01, h0eq, false_and, true_and, hno, or_false]
    · refine ⟨kpairV M0 (vnNatV M0 1) m,
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩, fun w => ?_⟩
      rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
      have hne0 : insertV M0 m m ≠ vnNatV M0 0 := fun h => by
        change insertV M0 m m = emptyV M0 at h
        exact not_mem_emptyV M0 m (h ▸ (mem_insertV M0).mpr (Or.inl rfl))
      simp only [h01, hne0, false_and, false_or, or_false, true_and]
      constructor
      · rintro ⟨m', _, hsucc, rfl⟩
        have hmm : m = m' := succV_inj M0 hsucc
        subst hmm; rfl
      · rintro rfl
        exact ⟨m, hm, rfl, rfl⟩
  · refine ⟨kpairV M0 (vnNatV M0 0) (insertV M0 r r),
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩,
      fun w => ?_⟩
    rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
    simp [h01.symm]

noncomputable def intNegV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intNegV M0 hu).choose else emptyV M0

lemma intNegV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intNegV M0 u) (intSetV M0) := by
  unfold intNegV; rw [dif_pos hu]; exact (exists_intNegV M0 hu).choose_spec.1

lemma ev_intNeg_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] intNegFormula ↔ w = intNegV M0 u := by
  unfold intNegV; rw [dif_pos hu]; exact (exists_intNegV M0 hu).choose_spec.2 w

lemma intNegV_zero : intNegV M0 (encodeIntV M0 0) = encodeIntV M0 0 := by
  symm
  rw [← ev_intNeg_iff M0 (encodeIntV_mem M0 0), ev_intNegFormula]
  left; simp [encodeIntV, pi1V_kpairV, pi2V_kpairV]

lemma intNegV_invol {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intNegV M0 u) = u := by
  have h1 := (ev_intNeg_iff M0 hu (intNegV M0 u)).mpr rfl
  rw [ev_intNegFormula] at h1
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at h1
  rcases h1 with ⟨rfl, rfl, heq⟩ | ⟨rfl, m, hm, rfl, heq⟩ | ⟨rfl, heq⟩
  · rw [heq, intNegV_zero]; rfl
  · rw [heq]
    symm
    have hmem : M0.mem (kpairV M0 (vnNatV M0 1) m) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩
    rw [← ev_intNeg_iff M0 hmem, ev_intNegFormula]
    right; right; simp [pi1V_kpairV, pi2V_kpairV]
  · rw [heq]
    symm
    have hmem : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 r r)) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩
    rw [← ev_intNeg_iff M0 hmem, ev_intNegFormula]
    right; left
    exact ⟨pi1V_kpairV M0 _ _, r, hr, pi2V_kpairV M0 _ _, rfl⟩

lemma intNegV_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intSuccV M0 u) = intPredV M0 (intNegV M0 u) := by
  have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
  rw [ev_integerSucc_of_mem M0 hu] at hs
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at hs
  rcases hs with ⟨rfl, hsu⟩ | ⟨rfl, ⟨rfl, hsu⟩ | ⟨m, hm, rfl, hsu⟩⟩
  · have hneg_s : intNegV M0 (intSuccV M0 (kpairV M0 (vnNatV M0 0) r)) =
        kpairV M0 (vnNatV M0 1) r := by
      rw [hsu]; symm
      have hm' : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 r r)) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩
      rw [← ev_intNeg_iff M0 hm', ev_intNegFormula]
      right; left; exact ⟨pi1V_kpairV M0 _ _, r, hr, pi2V_kpairV M0 _ _, rfl⟩
    rw [hneg_s]
    rw [← ev_integerPred_iff M0 (intNegV_mem M0 hu)]
    have hnu := (ev_intNeg_iff M0 hu (intNegV M0 (kpairV M0 (vnNatV M0 0) r))).mpr rfl
    rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV] at hnu
    have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
    rcases hnu with ⟨_, rfl, hneq⟩ | ⟨_, m, hm, rfl, hneq⟩ | ⟨h1, _⟩
    · rw [hneq, ev_integerPred_encode]; rfl
    · rw [hneq, ev_integerPred_iff M0
        ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩)]
      symm
      apply intSuccV_inj M0
        (intPredV_mem M0 ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩))
        ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 m hm⟩)
      rw [intSuccV_intPredV M0 ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩)]
      have hm2 : M0.mem (kpairV M0 (vnNatV M0 1) (insertV M0 m m)) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 m hm⟩
      rw [← ev_integerSucc_iff M0 hm2, ev_integerSucc_of_mem M0 hm2]
      right; exact ⟨pi1V_kpairV M0 _ _, Or.inr ⟨m, hm, pi2V_kpairV M0 _ _, rfl⟩⟩
    · exact (h01 h1).elim
  · rw [hsu, intNegV_zero]
    have hneg_u : intNegV M0 (kpairV M0 (vnNatV M0 1) (vnNatV M0 0)) = encodeIntV M0 1 := by
      symm; rw [← ev_intNeg_iff M0 hu, ev_intNegFormula]
      right; right; simp [encodeIntV, vnNatV, pi1V_kpairV, pi2V_kpairV]
    rw [hneg_u]
    rw [← ev_integerPred_iff M0 (encodeIntV_mem M0 1), ev_integerPred_encode]
    rfl
  · have hneg_s : intNegV M0 (intSuccV M0 (kpairV M0 (vnNatV M0 1) (insertV M0 m m))) =
        kpairV M0 (vnNatV M0 0) (insertV M0 m m) := by
      rw [hsu]; symm
      have hm1 : M0.mem (kpairV M0 (vnNatV M0 1) m) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩
      rw [← ev_intNeg_iff M0 hm1, ev_intNegFormula]
      right; right; simp [pi1V_kpairV, pi2V_kpairV]
    have hneg_u : intNegV M0 (kpairV M0 (vnNatV M0 1) (insertV M0 m m)) =
        kpairV M0 (vnNatV M0 0) (insertV M0 (insertV M0 m m) (insertV M0 m m)) := by
      symm; rw [← ev_intNeg_iff M0 hu, ev_intNegFormula]
      right; right; simp [pi1V_kpairV, pi2V_kpairV]
    rw [hneg_s, hneg_u]
    have hm1 : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 m m)) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 m hm⟩
    have hm2 : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 (insertV M0 m m) (insertV M0 m m))) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2),
        (vnOmegaV_inductive M0).2 _ ((vnOmegaV_inductive M0).2 m hm)⟩
    apply intSuccV_inj M0 hm1 (intPredV_mem M0 hm2)
    rw [intSuccV_intPredV M0 hm2]
    symm
    rw [← ev_integerSucc_iff M0 hm1, ev_integerSucc_of_mem M0 hm1]
    left; simp [pi1V_kpairV, pi2V_kpairV]

lemma intNegV_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intPredV M0 u) = intSuccV M0 (intNegV M0 u) := by
  have h1 := intNegV_intSuccV M0 (intPredV_mem M0 hu)
  rw [intSuccV_intPredV M0 hu] at h1
  have h2 := congrArg (intSuccV M0) h1
  rw [intSuccV_intPredV M0 (intNegV_mem M0 (intPredV_mem M0 hu))] at h2
  exact h2.symm

lemma exists_flipTapeV (g : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∃ u : M0.V, M0.mem u (intSetV M0) ∧
        ∃ v : M0.V, M0.mem v (vnNatV M0 2) ∧
          p = kpairV M0 u v ∧ M0.mem (kpairV M0 (intNegV M0 u) v) g := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&1)
      (Semiformula.bexsMem (&2)
        ((Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          (∃¹ ((Rew.subst ![#0, #2] ▹ Rewriting.emb intNegFormula) ⋏
            (∃¹ ((Rew.subst ![#0, #1, #2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
              Semiformula.rel Language.Set.Rel.mem ![#0, &0]))))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then intSetV M0 else vnNatV M0 2
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_bexsMem]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [evalM_bexsMem]
  refine exists_congr fun v => and_congr Iff.rfl ?_
  rw [evalM_and]
  refine and_congr ?_ ?_
  · change evalM M0.mem (v :> u :> p :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u v)
    funext i; fin_cases i <;> rfl
  · rw [evalM_exs]
    constructor
    · rintro ⟨u', hu', q, hq, hqmem⟩
      change evalM M0.mem (u' :> v :> u :> p :> ![]) ε
        ((Rewriting.emb intNegFormula) ⇜ ![#0, #2]) at hu'
      rw [evalM_subst, evalM_emb] at hu'
      have hu'_eq : u' = intNegV M0 u := (ev_intNeg_iff M0 hu u').mp (by
        refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hu'
        funext i; fin_cases i <;> rfl)
      subst hu'_eq
      change evalM M0.mem (q :> intNegV M0 u :> v :> u :> p :> ![]) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2]) at hq
      rw [evalM_subst, evalM_emb] at hq
      have hq_eq : q = kpairV M0 (intNegV M0 u) v := (ev_kpair M0 q _ v).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hq
        funext i; fin_cases i <;> rfl)
      subst hq_eq
      exact hqmem
    · intro hmem
      refine ⟨intNegV M0 u, ?_, kpairV M0 (intNegV M0 u) v, ?_, hmem⟩
      · change evalM M0.mem (intNegV M0 u :> v :> u :> p :> ![]) ε
          ((Rewriting.emb intNegFormula) ⇜ ![#0, #2])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hu _).mpr rfl)
        funext i; fin_cases i <;> rfl
      · change evalM M0.mem (kpairV M0 (intNegV M0 u) v :> intNegV M0 u :> v :> u :> p :> ![]) ε
          ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
          ((ev_kpair M0 (kpairV M0 (intNegV M0 u) v) (intNegV M0 u) v).mpr rfl)
        funext i; fin_cases i <;> rfl

noncomputable def flipTapeV (g : M0.V) : M0.V := (exists_flipTapeV M0 g).choose

lemma mem_flipTapeV {g p : M0.V} :
    M0.mem p (flipTapeV M0 g) ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∃ u : M0.V, M0.mem u (intSetV M0) ∧
        ∃ v : M0.V, M0.mem v (vnNatV M0 2) ∧
          p = kpairV M0 u v ∧ M0.mem (kpairV M0 (intNegV M0 u) v) g :=
  (exists_flipTapeV M0 g).choose_spec p

lemma flipTapeV_mem_funs {g : M0.V} (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2))) :
    M0.mem (flipTapeV M0 g) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_flipTapeV M0).mp hp).1, fun u hu => ?_⟩
  obtain ⟨v, hv, hvuniq⟩ := huniq (intNegV M0 u) (intNegV_mem M0 hu)
  have hv2 : M0.mem v (vnNatV M0 2) := ((kpairV_mem_prodV M0).mp (hsub _ hv)).2
  refine ⟨v, (mem_flipTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hv2⟩, u, hu, v, hv2, rfl, hv⟩, ?_⟩
  intro y hy
  obtain ⟨_, u', _, v', _, heq, hmem⟩ := (mem_flipTapeV M0).mp hy
  obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
  exact hvuniq y hmem

lemma flipTapeV_app {g u : M0.V} (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (flipTapeV M0 g) u = zfcAppV M0 g (intNegV M0 u) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  obtain ⟨v, hv, _⟩ := huniq (intNegV M0 u) (intNegV_mem M0 hu)
  have hv2 : M0.mem v (vnNatV M0 2) := ((kpairV_mem_prodV M0).mp (hsub _ hv)).2
  rw [zfcAppV_of_mem_funs M0 hg (intNegV_mem M0 hu) hv]
  exact zfcAppV_of_mem_funs M0 (flipTapeV_mem_funs M0 hg) hu
    ((mem_flipTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hv2⟩, u, hu, v, hv2, rfl, hv⟩)

/- Total `nextStepV` on ALL of `cfgSetV M0 (n + 1)` and `not_halts_of_invariant` -/

lemma ev_nextConfig_total {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode)
    (z' : M0.V) :
    let z0 := kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    mEv M0 ![z', z0] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z' = kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g') := by
  intro z0 o pos' g'
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  have hz0 : M0.mem z0 (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  have hpos' : M0.mem pos' (intSetV M0) := by
    dsimp only [pos']; split_ifs
    · exact intPredV_mem M0 hpos
    · exact hpos
    · exact intSuccV_mem M0 hpos
  have hg' : M0.mem g' (funsV M0 (intSetV M0) (vnNatV M0 2)) :=
    updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
  have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')) (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨hpos', hg'⟩⟩
  let tVal := kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2))
  have htVal_eq : zfcAppV M0 (instrTableV M0 M)
      (kpairV M0 (pi1V M0 z0) (zfcAppV M0 (pi2V M0 (pi2V M0 z0)) (pi1V M0 (pi2V M0 z0)))) = tVal := by
    dsimp only [z0, tVal]
    rw [pi1V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, hsym]
    exact instrTableV_app M0 M qCode symCode hq hs
  unfold Constant14.nextConfig
  rw [mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 z' z0 _) (et_const0 M0 (dc_configSet M0 (n + 1)) _),
      ev_faf_mem M0 (et_bvar1 M0 z' _) (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  simp only [hz0, true_and]
  rw [mEv_exs]
  refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
      (t = tVal ∧
       pi1V M0 z' = pi1V M0 t ∧
       ((pi2V M0 (pi2V M0 t) = vnNatV M0 0 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerPred.dfn) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 1 ∧ pi1V M0 (pi2V M0 z') = pi1V M0 (pi2V M0 z0)) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 2 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerSucc.dfn)) ∧
       zfcAppV M0 (pi2V M0 (pi2V M0 z')) (pi1V M0 (pi2V M0 z0)) = pi1V M0 (pi2V M0 t) ∧
       ∀ u : M0.V, M0.mem u (intSetV M0) → u ≠ pi1V M0 (pi2V M0 z0) →
         zfcAppV M0 (pi2V M0 (pi2V M0 z')) u = zfcAppV M0 (pi2V M0 (pi2V M0 z0)) u)))).trans ?_
  · rw [mEv_and, mEv_and, mEv_and, mEv_and]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [ev_faf_eq M0 (et_bvar1 M0 t _)
        (et_comp2 M0 (ev_value M0) (et_const0 M0 (dc_instructionTable M0 M) _)
          (et_comp2 M0 (ev_kpair M0)
            (et_comp1 M0 (ev_pi1 M0) (et_bvar4 M0 _ t z' z0 _))
            (et_comp2 M0 (ev_value M0)
              (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))),
        htVal_eq]
    · exact ev_faf_eq M0
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 t z' _))
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 _ t _))
    · rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and]
      refine or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
            (et_const0 M0 (dc_numeral M0 0) _))
          (ev_nest2 M0 Constant14.integerPred.dfn
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _)))))
        (or_congr
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 1) _))
            (ev_faf_eq M0
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 2) _))
            (ev_nest2 M0 Constant14.integerSucc.dfn
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))))
    · exact ev_faf_eq M0
        (et_comp2 M0 (ev_value M0)
          (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))
        (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ t _)))
    · rw [ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
      refine forall₂_congr fun u _ => ?_
      rw [mEv_imp]
      exact imp_congr
        (ev_faf_ne M0 (et_bvar1 M0 u _)
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _))))
        (ev_faf_eq M0
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 u (intSetV M0) t z' _)))
            (et_bvar1 M0 u _))
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _)))
            (et_bvar2 M0 _ u _)))
  · constructor
    · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
      obtain ⟨s2, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz'
      obtain ⟨p2, _, g2, hg2, rfl⟩ := (mem_prodV M0).mp hp_tail
      dsimp only [z0, tVal] at hq_eq hdir hwr hrest
      rw [pi1V_kpairV, pi1V_kpairV] at hq_eq
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hdir
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hwr
      simp only [pi2V_kpairV, pi1V_kpairV] at hrest
      rw [hq_eq]
      congr 1; congr 1
      · have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h02 : vnNatV M0 0 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h01, h02, false_and, or_false] at hdir
          rw [ev_integerPred_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
        · have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h12 : vnNatV M0 1 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
          simpa [pos', hdv] using hdir
        · have h20 : vnNatV M0 2 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h21 : vnNatV M0 2 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h20, h21, false_and, false_or] at hdir
          rw [ev_integerSucc_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
      · refine funsV_ext M0 hg2 hg' fun u hu => ?_
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu]
        by_cases hup : u = pos
        · subst hup; rw [if_pos rfl, hwr]
        · rw [if_neg hup, hrest u hu hup]
    · rintro rfl
      refine ⟨hz1, tVal, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [tVal]; rw [pi1V_kpairV, pi1V_kpairV]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · left; refine ⟨rfl, ?_⟩
          rw [ev_integerPred_iff M0 hpos]; simp [pos', hdv]
        · right; left; refine ⟨rfl, ?_⟩
          simp [pos', hdv]
        · right; right; refine ⟨rfl, ?_⟩
          rw [ev_integerSucc_iff M0 hpos]; simp [pos', hdv]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hpos, if_pos rfl]
      · intro u hu hne
        dsimp only [z0] at hne ⊢
        rw [pi2V_kpairV, pi1V_kpairV] at hne
        simp only [pi2V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu, if_neg hne]

lemma nextStepV_mem_funs {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    M0.mem (nextStepV M0 M) (funsV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, z', hz', rfl, _⟩ := (mem_nextStepV M0 M).mp he
    exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩
  · intro z hz
    obtain ⟨s, hs, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz
    obtain ⟨qCode, hq, rfl⟩ := (mem_vnNatV_iff M0).mp hs
    obtain ⟨pos, hpos, g, hg, rfl⟩ := (mem_prodV M0).mp hp_tail
    obtain ⟨symCode, hsym_lt, hsym⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hsym_lt]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hsym_lt⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hsym_lt, by decide⟩
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    let z' := kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')
    have hz' : M0.mem z' (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    refine ⟨z', ?_, ?_⟩
    · exact (mem_nextStepV M0 M).mpr ⟨_, hz, z', hz', rfl,
        (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym z').mpr rfl⟩
    · intro y hy
      obtain ⟨z1, _, z2, _, heq, hnc⟩ := (mem_nextStepV M0 M).mp hy
      obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
      exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym y).mp hnc

lemma zfcAppV_nextStepV_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode) :
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    zfcAppV M0 (nextStepV M0 M) (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) =
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))) := by
  intro o pos'
  apply zfcAppV_of_unique M0
  intro y
  rw [mem_nextStepV]
  constructor
  · rintro ⟨z, _, z', _, heq, hnc⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym y).mp hnc
  · rintro rfl
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    have hz0 : M0.mem (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) (cfgSetV M0 (n + 1)) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
    have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))))
        (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    exact ⟨_, hz0, _, hz1, rfl,
      (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym _).mpr rfl⟩

lemma ev_IsFunction (f : M0.V) :
    mEv M0 ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : M0.V, M0.mem f (funsV M0 X Y) := by
  unfold SetTheory.IsFunction.dfn
  change mEv M0 ![f] (∃¹ ∃¹ _) ↔ _
  rw [mEv_exs]
  refine exists_congr fun X => ?_
  rw [mEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem M0 (et_bvar3 M0 Y X f _)
    (et_comp2 M0 (ev_function M0) (et_bvar2 M0 _ Y _) (et_bvar3 M0 _ Y X _))

def HasNonHaltingInvariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : Prop :=
  ∃ A : M0.V,
    M0.mem (simCfgV M0 M 0) A ∧
    (∀ y : M0.V, M0.mem y A → M0.mem (zfcAppV M0 (nextStepV M0 M) y) A) ∧
    (∀ y : M0.V, M0.mem y A → pi1V M0 y ≠ vnNatV M0 n)

lemma not_halts_of_invariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hInv : HasNonHaltingInvariant M0 M) :
    ¬ evalM M0.mem Fin.elim0 Empty.elim (Constant14.halts M) := by
  obtain ⟨A, hA0, hAstep, hAnohalt⟩ := hInv
  let Fstep := nextStepV M0 M
  let x0 := simCfgV M0 M 0
  -- Construct `O` by separation on `A`
  let φO : SetTheorySemiproposition 1 :=
    ∀¹ ((Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋏
         Semiformula.ballMem (#0)
           (∃¹ ((Rew.subst ![#0, &0, #1] ▹ Rewriting.emb SetTheory.value.dfn) ⋏
             Semiformula.rel Language.Set.Rel.mem ![#0, #2]))) 🡒
        Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then Fstep else x0
  obtain ⟨O, hO⟩ := sepV M0 A φO ε
  have hO_iff : ∀ z : M0.V, M0.mem z O ↔
      ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
        M0.mem z B := by
    intro z
    rw [hO z]
    have hφ : evalM M0.mem ![z] ε φO ↔
        ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
          M0.mem z B := by
      dsimp only [φO]
      rw [evalM_all]
      refine forall_congr' fun B => ?_
      rw [evalM_imp, evalM_and, evalM_ballMem]
      refine imp_congr (and_congr Iff.rfl (forall₂_congr fun y _ => ?_)) Iff.rfl
      rw [evalM_exs]
      constructor
      · rintro ⟨v, hv1, hv2⟩
        change evalM M0.mem (v :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1]) at hv1
        rw [evalM_subst, evalM_emb] at hv1
        have hveq : v = zfcAppV M0 Fstep y := (ev_value M0 v Fstep y).mp (by
          refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hv1
          funext i; fin_cases i <;> rfl)
        rwa [hveq] at hv2
      · intro hmem
        refine ⟨zfcAppV M0 Fstep y, ?_, hmem⟩
        change evalM M0.mem (zfcAppV M0 Fstep y :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr ((ev_value M0 _ Fstep y).mpr rfl)
        funext i; fin_cases i <;> rfl
    rw [hφ]
    exact ⟨And.right, fun hall => ⟨hall A ⟨hA0, hAstep⟩, hall⟩⟩
  have hO_orbit : mEv M0 ![O, Fstep, x0] Constant14.orbit := by
    unfold Constant14.orbit
    rw [mEv_and]
    refine ⟨?_, ?_⟩
    · rw [ev_nest1 M0 SetTheory.IsFunction.dfn (et_bvar2 M0 O Fstep _), ev_IsFunction]
      exact ⟨cfgSetV M0 (n + 1), cfgSetV M0 (n + 1), nextStepV_mem_funs M0 M⟩
    · rw [mEv_all]
      intro z
      rw [mEv_iff, ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z O _), mEv_all, hO_iff z]
      refine forall_congr' fun B => ?_
      rw [mEv_imp, mEv_and]
      refine imp_congr (and_congr ?_ ?_) (ev_faf_mem M0 (et_bvar2 M0 B z _) (et_bvar2 M0 _ B _)).symm
      · exact (ev_faf_mem M0 (et_bvar5 M0 B z O Fstep x0 _) (et_bvar2 M0 _ B _)).symm
      · rw [ev_faf_ball M0 (et_bvar1 M0 B _)]
        refine forall₂_congr fun y _ => ?_
        exact (ev_faf_mem M0
          (et_comp2 M0 (ev_value M0) (et_bvar6 M0 y B B z O Fstep _) (et_bvar1 M0 y _))
          (et_bvar4 M0 _ y B B _)).symm
  intro hhalts
  change mEv M0 (Fin.elim0 : Fin 0 → M0.V) (Constant14.halts M) at hhalts
  rw [mEv_e0 M0 (Fin.elim0 : Fin 0 → M0.V) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_integers M0) ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs M0
    (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := kpairV M0 (vnNatV M0 n) (kpairV M0 m g)
  have htarget : EvalTermAt M0 (g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 n) _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar3 M0 g _ m _) (et_bvar1 M0 g _))
  rw [mEv_all] at hg_body
  have hv1 := (mEv_imp M0 _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [mEv_all] at hv1
  have hO_nest : mEv M0 (O :> target :> g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw M0 Constant14.orbit
      (et_const0 M0 (dc_nextStep M0 M) _) (et_const0 M0 (dc_initialConfig M0 M) _) O]
    exact hO_orbit
  have hmem_O : M0.mem target O := (mEv_imp M0 _ _ _).mp (hv1 O) hO_nest
  have hmem_A : M0.mem target A := ((hO target).mp hmem_O).1
  exact hAnohalt target hmem_A (pi1V_kpairV M0 _ _)

end ModelBridge

end C14H2

namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound
open scoped Classical

/- ## Part 5: Formula Helpers and the 4 `BeaverBound` ZFC-Invariant Bridges -/

def bvarEqNum {m : ℕ} (qIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  Rew.subst ![#qIdx] ▹ Rewriting.emb (Constant14.numeral k)

def appEqNum {m : ℕ} (fIdx uIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  ∃¹ ((Rew.subst ![#0] ▹ Rewriting.emb (Constant14.numeral k)) ⋏
      (Rew.subst ![#0, #(fIdx.succ), #(uIdx.succ)] ▹ Rewriting.emb SetTheory.value.dfn))

def numMemApp {m : ℕ} (fIdx uIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  ∃¹ ((Rew.subst ![#0] ▹ Rewriting.emb (Constant14.numeral k)) ⋏
      (∃¹ ((Rew.subst ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)] ▹ Rewriting.emb SetTheory.value.dfn) ⋏
           Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

section Bridges

variable (M0 : ZFCModel)

lemma evalM_bvarEqNum {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (qIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (bvarEqNum qIdx k) ↔ e qIdx = vnNatV M0 k := by
  change evalM M0.mem e ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#qIdx]) ↔ _
  rw [evalM_subst, evalM_emb]
  refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).trans (dc_numeral M0 k (e qIdx))
  funext i; fin_cases i; rfl

lemma evalM_appEqNum {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (fIdx uIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (appEqNum fIdx uIdx k) ↔ zfcAppV M0 (e fIdx) (e uIdx) = vnNatV M0 k := by
  unfold appEqNum
  rw [evalM_exs]
  constructor
  · rintro ⟨v, hv1, hv2⟩
    change evalM M0.mem (v :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0]) at hv1
    rw [evalM_subst, evalM_emb] at hv1
    have hvk : v = vnNatV M0 k := (dc_numeral M0 k v).mp (by
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mp hv1
      funext i; fin_cases i; rfl)
    change evalM M0.mem (v :> e) ε
      ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ), #(uIdx.succ)]) at hv2
    rw [evalM_subst, evalM_emb] at hv2
    have hva : v = zfcAppV M0 (e fIdx) (e uIdx) := (ev_value M0 v (e fIdx) (e uIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hv2
      funext i; fin_cases i <;> rfl)
    exact hva.symm.trans hvk
  · intro heq
    refine ⟨vnNatV M0 k, ?_, ?_⟩
    · change evalM M0.mem (vnNatV M0 k :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mpr ((dc_numeral M0 k _).mpr rfl)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (vnNatV M0 k :> e) ε
        ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ), #(uIdx.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr
        ((ev_value M0 _ (e fIdx) (e uIdx)).mpr heq.symm)
      funext i; fin_cases i <;> rfl

lemma evalM_numMemApp {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (fIdx uIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (numMemApp fIdx uIdx k) ↔
      M0.mem (vnNatV M0 k) (zfcAppV M0 (e fIdx) (e uIdx)) := by
  unfold numMemApp
  rw [evalM_exs]
  constructor
  · rintro ⟨c, hc1, hc2⟩
    change evalM M0.mem (c :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0]) at hc1
    rw [evalM_subst, evalM_emb] at hc1
    have hck : c = vnNatV M0 k := (dc_numeral M0 k c).mp (by
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mp hc1
      funext i; fin_cases i; rfl)
    subst hck
    change evalM M0.mem (vnNatV M0 k :> e) ε _ at hc2
    rw [evalM_exs] at hc2
    rcases hc2 with ⟨val, hval1, hval2⟩
    change evalM M0.mem (val :> vnNatV M0 k :> e) ε
      ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)]) at hval1
    rw [evalM_subst, evalM_emb] at hval1
    have hva : val = zfcAppV M0 (e fIdx) (e uIdx) := (ev_value M0 val (e fIdx) (e uIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hval1
      funext i; fin_cases i <;> rfl)
    subst hva
    exact hval2
  · intro hmem
    refine ⟨vnNatV M0 k, ?_, ?_⟩
    · change evalM M0.mem (vnNatV M0 k :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mpr ((dc_numeral M0 k _).mpr rfl)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (vnNatV M0 k :> e) ε _
      rw [evalM_exs]
      refine ⟨zfcAppV M0 (e fIdx) (e uIdx), ?_, hmem⟩
      change evalM M0.mem (zfcAppV M0 (e fIdx) (e uIdx) :> vnNatV M0 k :> e) ε
        ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr
        ((ev_value M0 _ (e fIdx) (e uIdx)).mpr rfl)
      funext i; fin_cases i <;> rfl

lemma evalM_kpair3 {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (zIdx qIdx posIdx gIdx : Fin m) :
    evalM M0.mem e ε
      (∃¹ ((Rew.subst ![#0, #(posIdx.succ), #(gIdx.succ)] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
           (Rew.subst ![#(zIdx.succ), #(qIdx.succ), #0] ▹ Rewriting.emb SetTheory.kpair.dfn))) ↔
      e zIdx = kpairV M0 (e qIdx) (kpairV M0 (e posIdx) (e gIdx)) := by
  rw [evalM_exs]
  constructor
  · rintro ⟨pg, h1, h2⟩
    change evalM M0.mem (pg :> e) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #(posIdx.succ), #(gIdx.succ)]) at h1
    rw [evalM_subst, evalM_emb] at h1
    have hpg : pg = kpairV M0 (e posIdx) (e gIdx) := (ev_kpair M0 pg (e posIdx) (e gIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp h1
      funext i; fin_cases i <;> rfl)
    subst hpg
    change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#(zIdx.succ), #(qIdx.succ), #0]) at h2
    rw [evalM_subst, evalM_emb] at h2
    exact (ev_kpair M0 (e zIdx) (e qIdx) _).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp h2
      funext i; fin_cases i <;> rfl)
  · intro heq
    refine ⟨kpairV M0 (e posIdx) (e gIdx), ?_, ?_⟩
    · change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #(posIdx.succ), #(gIdx.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
        ((ev_kpair M0 (kpairV M0 (e posIdx) (e gIdx)) (e posIdx) (e gIdx)).mpr rfl)
      funext i; fin_cases i <;> rfl
    · change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#(zIdx.succ), #(qIdx.succ), #0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
        ((ev_kpair M0 (e zIdx) (e qIdx) (kpairV M0 (e posIdx) (e gIdx))).mpr heq)
      funext i; fin_cases i <;> rfl

lemma transLookup_of_ongoing {n : ℕ} [NeZero n] {M : Machine (Fin 2) (Fin n)}
    {q : Fin n} {a : Fin 2} {m : Move n} (h : ongoing M (q, a) = some m) :
    transLookup M q.val a.val = (m.state.val, m.write.val, if m.left then 0 else 2) := by
  have hc := ongoing_command M (q, a) m h
  dsimp only [transLookup, Constant14.transitionCode]
  rw [dif_pos q.isLt, dif_pos a.isLt]
  change (match M q a with
    | some (q', stmt) => (Constant14.stateCode q', stmt.symbol.val, Constant14.directionCode (some stmt.dir))
    | none => (n, a.val, Constant14.directionCode none)) = _
  rw [hc]
  rcases m with ⟨qm, wm, dm⟩
  cases dm <;> rfl

/- Bridge 1: No holes -/

lemma no_holes_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (h0 : (holes tb).card = 0) :
    HasNonHaltingInvariant M0 M := by
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb SetTheory.kpair.π₁.dfn) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#0, &0])
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ (fun _ => vnNatV M0 n)
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      M0.mem z (cfgSetV M0 (n + 1)) ∧ M0.mem (pi1V M0 z) (vnNatV M0 n) := by
    intro z
    rw [hA z]
    refine and_congr Iff.rfl ?_
    dsimp only [φ]
    rw [evalM_exs]
    constructor
    · rintro ⟨s, hs1, hs2⟩
      change evalM M0.mem (s :> z :> ![]) _
        ((Rewriting.emb SetTheory.kpair.π₁.dfn) ⇜ ![#0, #1]) at hs1
      rw [evalM_subst, evalM_emb] at hs1
      have hseq : s = pi1V M0 z := (ev_pi1 M0 s z).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.π₁.dfn ?_ rfl).mp hs1
        funext i; fin_cases i <;> rfl)
      rwa [hseq] at hs2
    · intro hmem
      refine ⟨pi1V M0 z, ?_, hmem⟩
      change evalM M0.mem (pi1V M0 z :> z :> ![]) _
        ((Rewriting.emb SetTheory.kpair.π₁.dfn) ⇜ ![#0, #1])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.π₁.dfn ?_ rfl).mpr ((ev_pi1 M0 _ z).mpr rfl)
      funext i; fin_cases i <;> rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hA_iff]
    refine ⟨simCfgV_mem M0 M 0, ?_⟩
    dsimp only [simCfgV, Function.iterate_zero, id_eq, extInit, Constant14.stateCode]
    rw [pi1V_kpairV]
    exact vnNatV_lt_mem M0 (Nat.pos_of_ne_zero (NeZero.ne n))
  · intro y hy
    obtain ⟨hycfg, hypi⟩ := (hA_iff y).mp hy
    obtain ⟨s, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hycfg
    obtain ⟨pos, hpos, g, hg, rfl⟩ := (mem_prodV M0).mp hp_tail
    rw [pi1V_kpairV] at hypi
    obtain ⟨qCode, hq, rfl⟩ := (mem_vnNatV_iff M0).mp hypi
    obtain ⟨symCode, hsym_lt, hsym⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    have hget_ne : tb.get (⟨qCode, hq⟩, ⟨symCode, hsym_lt⟩) ≠ none := by
      intro hnone
      have hmem : (⟨qCode, hq⟩, ⟨symCode, hsym_lt⟩) ∈ holes tb := by simp [holes, hnone]
      have hpos_card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    obtain ⟨m, hm_get⟩ := Option.ne_none_iff_exists'.mp hget_ne
    have hong := hm _ _ hm_get
    have hlu := transLookup_of_ongoing hong
    rw [zfcAppV_nextStepV_cfg M0 M qCode (Nat.lt_succ_of_lt hq) pos g hpos hg symCode hsym_lt hsym]
    rw [hlu, hA_iff]
    refine ⟨?_, ?_⟩
    · refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt m.state.isLt),
        (kpairV_mem_prodV M0).mpr ⟨?_, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt)⟩⟩
      cases m.left <;> simp [intPredV_mem M0 hpos, intSuccV_mem M0 hpos]
    · rw [pi1V_kpairV]
      exact vnNatV_lt_mem M0 m.state.isLt
  · intro y hy heq
    have hmem := ((hA_iff y).mp hy).2
    rw [heq] at hmem
    exact irreflV M0 _ hmem

/- Bridge 2: `BeaverBound.Certificate` (non-mirrored) -/

lemma cert_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} {cert : Certificate n}
    (hm : Matches M tb) (hb : checkBlank cert = true) (hchk : checkMachine tb cert = true) :
    HasNonHaltingInvariant M0 M := by
  let D := cert.dfa
  let W := n * D.size + 1
  let P_W := powersetV M0 (vnNatV M0 W)
  let F_L := funsV M0 (intSetV M0) (vnNatV M0 D.size)
  let F_S := funsV M0 (intSetV M0) P_W
  let F_g := funsV M0 (intSetV M0) (vnNatV M0 2)
  let φLeft : SetTheorySemiproposition 6 :=
    Semiformula.ballMem (&0)
      ((Rew.subst ![#0, #4] ▹ Rewriting.emb intLtFormula) 🡒
        (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb Constant14.integerSucc.dfn) 🡒
          bigAnd ((List.finRange 2).flatMap fun a => (List.finRange D.size).map fun l =>
            ((appEqNum 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒 appEqNum 3 0 (D.next a l).val)))))
  let φRight : SetTheorySemiproposition 6 :=
    Semiformula.ballMem (&0)
      ((Semiformula.rel Language.Set.Rel.eq ![#4, #0] ⋎
          (Rew.subst ![#4, #0] ▹ Rewriting.emb intLtFormula)) 🡒
        (∼(numMemApp 1 0 (n * D.size)) ⋏
          (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb Constant14.integerSucc.dfn) 🡒
            bigAnd ((List.finRange 2).flatMap fun a => (nodes cert).flatMap fun p =>
              ((nodes cert).filter fun r => cert.edge p a r).map fun r =>
                ((appEqNum 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
                  numMemApp 2 0 (nodeId cert r)))))))
  let φHead : SetTheorySemiproposition 6 :=
    bigAnd ((List.finRange n).flatMap fun qf => (List.finRange D.size).map fun l =>
      ((bvarEqNum 4 qf.val ⋏ appEqNum 1 3 l.val) 🡒 numMemApp 0 3 (nodeId cert (some (qf, l)))))
  let φPair : SetTheorySemiproposition 6 :=
    ∃¹ ((Rew.subst ![#0, #4, #3] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
        (Rew.subst ![#6, #5, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&4)
      (Semiformula.bexsMem (&0)
        (Semiformula.bexsMem (&1)
          (Semiformula.bexsMem (&2)
            (Semiformula.bexsMem (&3)
              (φPair ⋏ φLeft ⋏ φRight ⋏ φHead)))))
  let ε : ℕ → M0.V := fun k =>
    if k = 0 then intSetV M0 else if k = 1 then F_g else if k = 2 then F_L else if k = 3 then F_S else vnNatV M0 n
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ ε
  -- Helper characterization of `z ∈ A`
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      ∃ (q : Fin n) (pos g L S : M0.V),
        M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧ M0.mem L F_L ∧ M0.mem S F_S ∧
        z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
        (∀ u : M0.V, M0.mem u (intSetV M0) → intLtV M0 u pos →
          ∀ (a : Fin 2) (l : Fin D.size),
            zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 L u = vnNatV M0 l.val →
              zfcAppV M0 L (intSuccV M0 u) = vnNatV M0 (D.next a l).val) ∧
        (∀ u : M0.V, M0.mem u (intSetV M0) → intLeV M0 pos u →
          ¬ M0.mem (vnNatV M0 (n * D.size)) (zfcAppV M0 S u) ∧
          ∀ (a : Fin 2) (p r : Node cert), cert.edge p a r = true →
            zfcAppV M0 g u = vnNatV M0 a.val →
            M0.mem (vnNatV M0 (nodeId cert p)) (zfcAppV M0 S u) →
              M0.mem (vnNatV M0 (nodeId cert r)) (zfcAppV M0 S (intSuccV M0 u))) ∧
        (∀ (l : Fin D.size), zfcAppV M0 L pos = vnNatV M0 l.val →
          M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos)) := by
    intro z
    rw [hA z]
    have hφ_iff : evalM M0.mem ![z] ε φ ↔
        ∃ (q : Fin n) (pos g L S : M0.V),
          M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧ M0.mem L F_L ∧ M0.mem S F_S ∧
          z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
          (∀ u : M0.V, M0.mem u (intSetV M0) → intLtV M0 u pos →
            ∀ (a : Fin 2) (l : Fin D.size),
              zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 L u = vnNatV M0 l.val →
                zfcAppV M0 L (intSuccV M0 u) = vnNatV M0 (D.next a l).val) ∧
          (∀ u : M0.V, M0.mem u (intSetV M0) → intLeV M0 pos u →
            ¬ M0.mem (vnNatV M0 (n * D.size)) (zfcAppV M0 S u) ∧
            ∀ (a : Fin 2) (p r : Node cert), cert.edge p a r = true →
              zfcAppV M0 g u = vnNatV M0 a.val →
              M0.mem (vnNatV M0 (nodeId cert p)) (zfcAppV M0 S u) →
                M0.mem (vnNatV M0 (nodeId cert r)) (zfcAppV M0 S (intSuccV M0 u))) ∧
          (∀ (l : Fin D.size), zfcAppV M0 L pos = vnNatV M0 l.val →
            M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos)) := by
      dsimp only [φ]
      rw [evalM_bexsMem]
      let φAfterQ : SetTheorySemiproposition 2 :=
        Semiformula.bexsMem (&0)
          (Semiformula.bexsMem (&1)
            (Semiformula.bexsMem (&2)
              (Semiformula.bexsMem (&3)
                (φPair ⋏ φLeft ⋏ φRight ⋏ φHead))))
      have hq_step : (∃ qv : M0.V, M0.mem qv (vnNatV M0 n) ∧
            evalM M0.mem (qv :> z :> ![]) ε φAfterQ) ↔
          ∃ q : Fin n, evalM M0.mem (vnNatV M0 q.val :> z :> ![]) ε φAfterQ := by
        constructor
        · rintro ⟨qv, hqv, h⟩
          obtain ⟨k, hk, rfl⟩ := (mem_vnNatV_iff M0).mp hqv
          exact ⟨⟨k, hk⟩, h⟩
        · rintro ⟨q, h⟩
          exact ⟨vnNatV M0 q.val, vnNatV_lt_mem M0 q.isLt, h⟩
      refine hq_step.trans (exists_congr fun q => ?_)
      dsimp only [φAfterQ]
      rw [evalM_bexsMem]; refine exists_congr fun pos => ?_
      change (M0.mem pos (intSetV M0) ∧ _) ↔ _
      refine ⟨fun ⟨hpos, h⟩ => ?_, fun ⟨g, L, S, hpos, hg, hL, hS, rest⟩ => ⟨hpos, ?_⟩⟩
      · rw [evalM_bexsMem] at h; obtain ⟨g, hg, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨L, hL, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨S, hS, h⟩ := h
        rw [evalM_and, evalM_and, evalM_and] at h
        rcases h with ⟨h1, h2, h3, h4⟩
        refine ⟨g, L, S, hpos, hg, hL, hS, ?_, ?_, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 5 4 3 2).mp h1
        · intro u hu hlt a l hgu hLu
          dsimp only [φLeft] at h2
          rw [evalM_ballMem] at h2
          have hu2 := h2 u hu
          rw [evalM_imp] at hu2
          have hlt' : evalM M0.mem (u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb intLtFormula) ⇜ ![#0, #4]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mpr ((ev_intLt M0 u pos).mpr hlt)
            funext i; fin_cases i <;> rfl
          have hu3 := hu2 hlt'
          rw [evalM_all] at hu3
          have hu4 := hu3 (intSuccV M0 u)
          rw [evalM_imp] at hu4
          have hsucc' : evalM M0.mem (intSuccV M0 u :> u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mpr
              ((ev_integerSucc_iff M0 hu _).mpr rfl)
            funext i; fin_cases i <;> rfl
          have hu5 := hu4 hsucc'
          rw [evalM_bigAnd] at hu5
          have hmem_list : (((appEqNum (m := 8) 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒
              appEqNum 3 0 (D.next a l).val)) ∈
              ((List.finRange 2).flatMap fun a => (List.finRange D.size).map fun l =>
                ((appEqNum (m := 8) 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒
                  appEqNum 3 0 (D.next a l).val)) := by
            rw [List.mem_flatMap]; exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
          have hitem := hu5 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_appEqNum, evalM_appEqNum] at hitem
          exact hitem ⟨hgu, hLu⟩
        · intro u hu hle
          dsimp only [φRight] at h3
          rw [evalM_ballMem] at h3
          have hu2 := h3 u hu
          rw [evalM_imp] at hu2
          have hle' : evalM M0.mem (u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              (Semiformula.rel Language.Set.Rel.eq ![#4, #0] ⋎
                (Rew.subst ![#4, #0] ▹ Rewriting.emb intLtFormula)) := by
            rw [evalM_or]
            rcases hle with rfl | hlt
            · exact Or.inl rfl
            · right
              change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#4, #0])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mpr ((ev_intLt M0 pos u).mpr hlt)
              funext i; fin_cases i <;> rfl
          have ⟨hno, hu3⟩ := (evalM_and _ _ _ _).mp (hu2 hle')
          rw [evalM_not, evalM_numMemApp] at hno
          refine ⟨hno, fun a p r hedge hgu hpS => ?_⟩
          rw [evalM_all] at hu3
          have hu4 := hu3 (intSuccV M0 u)
          rw [evalM_imp] at hu4
          have hsucc' : evalM M0.mem (intSuccV M0 u :> u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mpr
              ((ev_integerSucc_iff M0 hu _).mpr rfl)
            funext i; fin_cases i <;> rfl
          have hu5 := hu4 hsucc'
          rw [evalM_bigAnd] at hu5
          have hmem_p : p ∈ nodes cert := by
            rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
          have hmem_r : r ∈ nodes cert := by
            rcases r with _ | ⟨rq, rl⟩ <;> simp [nodes]
          have hmem_list : (((appEqNum (m := 8) 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
              numMemApp 2 0 (nodeId cert r))) ∈
              ((List.finRange 2).flatMap fun a => (nodes cert).flatMap fun p =>
                ((nodes cert).filter fun r => cert.edge p a r).map fun r =>
                  ((appEqNum (m := 8) 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
                    numMemApp 2 0 (nodeId cert r))) := by
            rw [List.mem_flatMap]; refine ⟨a, List.mem_finRange a, ?_⟩
            rw [List.mem_flatMap]; refine ⟨p, hmem_p, ?_⟩
            rw [List.mem_map]; exact ⟨r, List.mem_filter.mpr ⟨hmem_r, hedge⟩, rfl⟩
          have hitem := hu5 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_numMemApp, evalM_numMemApp] at hitem
          exact hitem ⟨hgu, hpS⟩
        · intro l hLp
          dsimp only [φHead] at h4
          rw [evalM_bigAnd] at h4
          have hmem_list : (((bvarEqNum (m := 6) 4 q.val ⋏ appEqNum 1 3 l.val) 🡒
              numMemApp 0 3 (nodeId cert (some (q, l))))) ∈
              ((List.finRange n).flatMap fun qf => (List.finRange D.size).map fun l =>
                ((bvarEqNum (m := 6) 4 qf.val ⋏ appEqNum 1 3 l.val) 🡒
                  numMemApp 0 3 (nodeId cert (some (qf, l))))) := by
            rw [List.mem_flatMap]; exact ⟨q, List.mem_finRange q, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
          have hitem := h4 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_bvarEqNum, evalM_appEqNum, evalM_numMemApp] at hitem
          exact hitem ⟨rfl, hLp⟩
      · rcases rest with ⟨hz_eq, hleft, hright, hhead⟩
        rw [evalM_bexsMem]; refine ⟨g, hg, ?_⟩
        rw [evalM_bexsMem]; refine ⟨L, hL, ?_⟩
        rw [evalM_bexsMem]; refine ⟨S, hS, ?_⟩
        rw [evalM_and, evalM_and, evalM_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 5 4 3 2).mpr hz_eq
        · dsimp only [φLeft]
          rw [evalM_ballMem]; intro u hu
          rw [evalM_imp]; intro hlt_raw
          have hlt : intLtV M0 u pos := (ev_intLt M0 u pos).mp (by
            change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#0, #4]) at hlt_raw
            rw [evalM_subst, evalM_emb] at hlt_raw
            refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mp hlt_raw
            funext i; fin_cases i <;> rfl)
          rw [evalM_all]; intro u'
          rw [evalM_imp]; intro hsucc_raw
          have hu' : u' = intSuccV M0 u := (ev_integerSucc_iff M0 hu u').mp (by
            change evalM M0.mem _ ε ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) at hsucc_raw
            rw [evalM_subst, evalM_emb] at hsucc_raw
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mp hsucc_raw
            funext i; fin_cases i <;> rfl)
          subst hu'
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨a, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨l, _, rfl⟩ := hitem
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_appEqNum, evalM_appEqNum]
          rintro ⟨hgu, hLu⟩
          exact hleft u hu hlt a l hgu hLu
        · dsimp only [φRight]
          rw [evalM_ballMem]; intro u hu
          rw [evalM_imp]; intro hle_raw
          have hle : intLeV M0 pos u := by
            rw [evalM_or] at hle_raw
            rcases hle_raw with heq | hlt_raw
            · exact Or.inl heq
            · right
              change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#4, #0]) at hlt_raw
              rw [evalM_subst, evalM_emb] at hlt_raw
              exact (ev_intLt M0 pos u).mp (by
                refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mp hlt_raw
                funext i; fin_cases i <;> rfl)
          obtain ⟨hno, hstep⟩ := hright u hu hle
          rw [evalM_and, evalM_not, evalM_numMemApp]
          refine ⟨hno, ?_⟩
          rw [evalM_all]; intro u'
          rw [evalM_imp]; intro hsucc_raw
          have hu' : u' = intSuccV M0 u := (ev_integerSucc_iff M0 hu u').mp (by
            change evalM M0.mem _ ε ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) at hsucc_raw
            rw [evalM_subst, evalM_emb] at hsucc_raw
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mp hsucc_raw
            funext i; fin_cases i <;> rfl)
          subst hu'
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨a, _, hitem⟩ := hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨p, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨r, hr_filt, rfl⟩ := hitem
          have hedge : cert.edge p a r = true := (List.mem_filter.mp hr_filt).2
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_numMemApp, evalM_numMemApp]
          rintro ⟨hgu, hpS⟩
          exact hstep a p r hedge hgu hpS
        · dsimp only [φHead]
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨qf, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨l, _, rfl⟩ := hitem
          rw [evalM_imp, evalM_and, evalM_bvarEqNum, evalM_appEqNum, evalM_numMemApp]
          rintro ⟨hqeq, hLp⟩
          have hqf : q = qf := Fin.ext (vnNatV_inj M0 hqeq)
          subst hqf
          exact hhead l hLp
    rw [hφ_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨q, pos, g, _, _, hpos, hg, _, _, rfl, _, _, _⟩
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  -- Helper: `nodeId cert p < W`
  have hnodeId_lt : ∀ p : Node cert, nodeId cert p < W := by
    intro p
    rcases p with _ | ⟨pq, pl⟩
    · dsimp only [nodeId, W, D]; omega
    · dsimp only [nodeId, W, D]
      have h1 : pq.val + 1 ≤ n := pq.isLt
      have h2 : (pq.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ h1
      have h3 : pq.val * cert.dfa.size + pl.val < pq.val * cert.dfa.size + cert.dfa.size :=
        Nat.add_lt_add_left pl.isLt _
      have h4 : pq.val * cert.dfa.size + cert.dfa.size = (pq.val + 1) * cert.dfa.size := by ring
      omega
  have hnodeId_inj : Function.Injective (nodeId cert) := by
    intro p1 p2 heq
    rcases p1 with _ | ⟨q1, l1⟩ <;> rcases p2 with _ | ⟨q2, l2⟩
    · rfl
    · dsimp only [nodeId] at heq
      have h1 : q2.val * cert.dfa.size + l2.val < n * cert.dfa.size := by
        have hlt := Nat.add_lt_add_left l2.isLt (q2.val * cert.dfa.size)
        have hle : (q2.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ q2.isLt
        have hmul : q2.val * cert.dfa.size + cert.dfa.size = (q2.val + 1) * cert.dfa.size := by ring
        omega
      omega
    · dsimp only [nodeId] at heq
      have h1 : q1.val * cert.dfa.size + l1.val < n * cert.dfa.size := by
        have hlt := Nat.add_lt_add_left l1.isLt (q1.val * cert.dfa.size)
        have hle : (q1.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ q1.isLt
        have hmul : q1.val * cert.dfa.size + cert.dfa.size = (q1.val + 1) * cert.dfa.size := by ring
        omega
      omega
    · dsimp only [nodeId] at heq
      have hdiv : q1.val = q2.val := by
        have h1 := congrArg (· / cert.dfa.size) heq
        rw [Nat.mul_comm q1.val _, Nat.mul_comm q2.val _,
          Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
          Nat.div_eq_of_lt l1.isLt, Nat.div_eq_of_lt l2.isLt, add_zero, add_zero] at h1
        exact h1
      have hmod : l1.val = l2.val := by
        have h1 := congrArg (· % cert.dfa.size) heq
        rw [Nat.mul_comm q1.val _, Nat.mul_comm q2.val _,
          Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt l1.isLt, Nat.mod_eq_of_lt l2.isLt] at h1
        exact h1
      rw [Fin.ext hdiv, Fin.ext hmod]
  -- Unpack `checkBlank cert = true`
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hblank_start, hblank_sink⟩, hblank_closure⟩ := hb
  refine ⟨A, ?_, ?_, ?_⟩
  · -- Initial configuration `simCfgV M0 M 0 ∈ A`
    rw [hA_iff]
    let L0 := constFunV M0 (intSetV M0) (vnNatV M0 D.size) (vnNatV M0 0)
      (vnNatV_lt_mem M0 (Nat.succ_pos _))
    let blankSet := listToV M0 (((nodes cert).filter cert.onBlank).map fun p => vnNatV M0 (nodeId cert p))
    have hblankSet_mem : M0.mem blankSet P_W := by
      rw [mem_powersetV]
      intro w hw
      rw [mem_listToV, List.mem_map] at hw
      obtain ⟨p, _, rfl⟩ := hw
      exact vnNatV_lt_mem M0 (hnodeId_lt p)
    let S0 := constFunV M0 (intSetV M0) P_W blankSet hblankSet_mem
    have hmem_blankSet : ∀ p : Node cert, M0.mem (vnNatV M0 (nodeId cert p)) blankSet ↔ cert.onBlank p = true := by
      intro p
      rw [mem_listToV, List.mem_map]
      constructor
      · rintro ⟨p', hp', heq⟩
        have hp_eq : p' = p := hnodeId_inj (vnNatV_inj M0 heq)
        subst hp_eq
        exact (List.mem_filter.mp hp').2
      · intro hon
        have hp_nodes : p ∈ nodes cert := by rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
        exact ⟨p, List.mem_filter.mpr ⟨hp_nodes, hon⟩, rfl⟩
    refine ⟨0, encodeIntV M0 0, emptyTapeV M0, L0, S0,
      encodeIntV_mem M0 0, emptyTapeV_mem_funs M0,
      constFunV_mem_funs M0 _, constFunV_mem_funs M0 _, rfl, ?_, ?_, ?_⟩
    · intro u hu _ a l hgu hLu
      rw [emptyTapeV_app M0 hu] at hgu
      rw [constFunV_app M0 _ hu] at hLu
      have ha : a = 0 := Fin.ext (vnNatV_inj M0 hgu).symm
      have hl : l = 0 := Fin.ext (vnNatV_inj M0 hLu).symm
      subst ha hl
      rw [constFunV_app M0 _ (intSuccV_mem M0 hu), D.blank]
      rfl
    · intro u hu _
      refine ⟨?_, ?_⟩
      · rw [constFunV_app M0 _ hu]
        change ¬ M0.mem (vnNatV M0 (nodeId cert none)) blankSet
        rw [hmem_blankSet none, hblank_sink]
        decide
      · intro a p r hedge hgu hpS
        rw [emptyTapeV_app M0 hu] at hgu
        have ha : a = 0 := Fin.ext (vnNatV_inj M0 hgu).symm
        subst ha
        rw [constFunV_app M0 _ hu, hmem_blankSet] at hpS
        rw [constFunV_app M0 _ (intSuccV_mem M0 hu), hmem_blankSet]
        have ht := allNodes hblank_closure p
        simp only [hpS, if_true] at ht
        have hn := allNodes ht r
        simp [hedge] at hn
        exact hn
    · intro l hL0
      rw [constFunV_app M0 _ (encodeIntV_mem M0 0)] at hL0
      have hl : l = 0 := Fin.ext (vnNatV_inj M0 hL0).symm
      subst hl
      rw [constFunV_app M0 _ (encodeIntV_mem M0 0), hmem_blankSet]
      exact hblank_start
  · -- Closure under `nextStepV M0 M`
    intro y hy
    obtain ⟨q, pos, g, L, S, hpos, hg, hL, hS, rfl, hleft, hright, hhead⟩ := (hA_iff y).mp hy
    obtain ⟨aCode, ha_lt, ha_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    obtain ⟨lCode, hl_lt, hl_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hL hpos)
    let a : Fin 2 := ⟨aCode, ha_lt⟩
    let l : Fin D.size := ⟨lCode, hl_lt⟩
    have hq_in_S : M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos) := hhead l hl_eq
    have hchk_at := allFin (allFin (allFin hchk q) a) l
    unfold checkAt at hchk_at
    cases hget : tb.get (q, a) with
    | none =>
      rw [hget] at hchk_at
      have hnone_in := (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) none hchk_at ha_eq hq_in_S
      have hnone_out := (hright (intSuccV M0 pos) (intSuccV_mem M0 hpos)
        (Or.inr (intLtV_self_intSuccV M0 hpos))).1
      exact (hnone_out hnone_in).elim
    | some m =>
      rw [hget] at hchk_at
      have hong := hm (q, a) m hget
      have hlu := transLookup_of_ongoing hong
      rw [zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) pos g hpos hg a.val a.isLt ha_eq]
      rw [hlu, hA_iff]
      let g' := updateTapeV M0 g pos (vnNatV M0 m.write.val)
      have hg' : M0.mem g' F_g := updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt)
      cases hdir : m.left with
      | false =>
        -- Move right to `pos' = intSuccV M0 pos`
        simp only [Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        let pos' := intSuccV M0 pos
        have hpos' : M0.mem pos' (intSetV M0) := intSuccV_mem M0 hpos
        let lNext : Fin D.size := D.next m.write l
        let L' := updateFunV M0 (intSetV M0) (vnNatV M0 D.size) L pos' (vnNatV M0 lNext.val)
        have hL' : M0.mem L' F_L := updateFunV_mem_funs M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt)
        refine ⟨m.state, pos', g', L', S, hpos', hg', hL', hS, rfl, ?_, ?_, ?_⟩
        · intro u hu hlt a_u l_u hgu hLu
          have hle_pos : intLeV M0 u pos := by
            have h1 := (intLtV_iff_intLeV_intSuccV M0 hu hpos').mp hlt
            rcases h1 with heq | hlt2
            · exact Or.inl (intSuccV_inj M0 hu hpos heq)
            · right
              rcases intLtV_trichotomy M0 hu hpos with h | rfl | hgt
              · exact h
              · exact (intLtV_irrefl M0 _ hlt2).elim
              · have hge := (intLtV_iff_intLeV_intSuccV M0 hpos hu).mp hgt
                rcases hge with heq2 | hlt3
                · rw [← heq2] at hlt
                  exact (intLtV_irrefl M0 _ hlt).elim
                · exact (intLtV_asymm M0 hlt hlt3).elim
          have hu_ne_pos' : u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hlt)
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) hu, if_neg hu_ne_pos'] at hLu
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) (intSuccV_mem M0 hu)]
          rcases hle_pos with rfl | hlt_pos
          · rw [if_pos rfl]
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos, if_pos rfl] at hgu
            have ha_w : a_u = m.write := Fin.ext (vnNatV_inj M0 hgu).symm
            have hl_w : l_u = l := Fin.ext (vnNatV_inj M0 (hLu.symm.trans hl_eq))
            subst ha_w hl_w; rfl
          · have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
            have hsu_ne_pos' : intSuccV M0 u ≠ pos' := fun h => hu_ne_pos (intSuccV_inj M0 hu hpos h)
            rw [if_neg hsu_ne_pos']
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
            exact hleft u hu hlt_pos a_u l_u hgu hLu
        · intro u hu hle_pos'
          have hlt_pos : intLtV M0 pos u := (intLtV_iff_intLeV_intSuccV M0 hpos hu).mpr hle_pos'
          have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
          obtain ⟨hno, hstep⟩ := hright u hu (Or.inr hlt_pos)
          refine ⟨hno, fun a_u p r hedge hgu hpS => ?_⟩
          rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
          exact hstep a_u p r hedge hgu hpS
        · intro l_u hLu
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) hpos', if_pos rfl] at hLu
          have hl_eq' : l_u = lNext := Fin.ext (vnNatV_inj M0 hLu).symm
          subst hl_eq'
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hchk_at
          exact (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) (some (m.state, lNext)) hchk_at ha_eq hq_in_S
      | true =>
        -- Move left to `pos' = intPredV M0 pos`
        simp only [↓reduceIte]
        let pos' := intPredV M0 pos
        have hpos' : M0.mem pos' (intSetV M0) := intPredV_mem M0 hpos
        have hpos'_lt : intLtV M0 pos' pos := intLtV_intPredV_self M0 hpos
        have hpos_ne_pos' : pos ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hpos'_lt)
        have hsucc_pos' : intSuccV M0 pos' = pos := intSuccV_intPredV M0 hpos
        obtain ⟨a'Code, ha'_lt, ha'_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos')
        let a' : Fin 2 := ⟨a'Code, ha'_lt⟩
        let Sp := listToV M0 (((nodes cert).filter fun s =>
            decide (∀ t : Node cert, cert.edge s m.write t = true →
              M0.mem (vnNatV M0 (nodeId cert t)) (zfcAppV M0 S (intSuccV M0 pos)))).map
            fun s => vnNatV M0 (nodeId cert s))
        have hSp_mem : M0.mem Sp P_W := by
          rw [mem_powersetV]; intro w hw
          rw [mem_listToV, List.mem_map] at hw
          obtain ⟨s, _, rfl⟩ := hw; exact vnNatV_lt_mem M0 (hnodeId_lt s)
        have hmem_Sp : ∀ s : Node cert, M0.mem (vnNatV M0 (nodeId cert s)) Sp ↔
            ∀ t : Node cert, cert.edge s m.write t = true →
              M0.mem (vnNatV M0 (nodeId cert t)) (zfcAppV M0 S (intSuccV M0 pos)) := by
          intro s
          rw [mem_listToV, List.mem_map]
          constructor
          · rintro ⟨s', hs', heq⟩
            have hs_eq : s' = s := hnodeId_inj (vnNatV_inj M0 heq)
            subst hs_eq
            exact of_decide_eq_true (List.mem_filter.mp hs').2
          · intro hall
            have hs_nodes : s ∈ nodes cert := by rcases s with _ | ⟨sq, sl⟩ <;> simp [nodes]
            exact ⟨s, List.mem_filter.mpr ⟨hs_nodes, decide_eq_true hall⟩, rfl⟩
        let Spm := listToV M0 (((nodes cert).filter fun p =>
            decide (∀ s : Node cert, cert.edge p a' s = true →
              M0.mem (vnNatV M0 (nodeId cert s)) Sp)).map
            fun p => vnNatV M0 (nodeId cert p))
        have hSpm_mem : M0.mem Spm P_W := by
          rw [mem_powersetV]; intro w hw
          rw [mem_listToV, List.mem_map] at hw
          obtain ⟨p, _, rfl⟩ := hw; exact vnNatV_lt_mem M0 (hnodeId_lt p)
        have hmem_Spm : ∀ p : Node cert, M0.mem (vnNatV M0 (nodeId cert p)) Spm ↔
            ∀ s : Node cert, cert.edge p a' s = true →
              M0.mem (vnNatV M0 (nodeId cert s)) Sp := by
          intro p
          rw [mem_listToV, List.mem_map]
          constructor
          · rintro ⟨p', hp', heq⟩
            have hp_eq : p' = p := hnodeId_inj (vnNatV_inj M0 heq)
            subst hp_eq
            exact of_decide_eq_true (List.mem_filter.mp hp').2
          · intro hall
            have hp_nodes : p ∈ nodes cert := by rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
            exact ⟨p, List.mem_filter.mpr ⟨hp_nodes, decide_eq_true hall⟩, rfl⟩
        let S1 := updateFunV M0 (intSetV M0) P_W S pos Sp
        have hS1 : M0.mem S1 F_S := updateFunV_mem_funs M0 hS hpos hSp_mem
        let S' := updateFunV M0 (intSetV M0) P_W S1 pos' Spm
        have hS' : M0.mem S' F_S := updateFunV_mem_funs M0 hS1 hpos' hSpm_mem
        have hS'_app : ∀ u : M0.V, M0.mem u (intSetV M0) →
            zfcAppV M0 S' u = if u = pos' then Spm else if u = pos then Sp else zfcAppV M0 S u := by
          intro u hu
          rw [updateFunV_app M0 hS1 hpos' hSpm_mem hu]
          by_cases h1 : u = pos'
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1, updateFunV_app M0 hS hpos hSp_mem hu]
        have hnone_not_Sp : ¬ M0.mem (vnNatV M0 (n * D.size)) Sp := by
          change ¬ M0.mem (vnNatV M0 (nodeId cert none)) Sp
          rw [hmem_Sp]
          intro hall
          have h1 := hall none rfl
          exact (hright (intSuccV M0 pos) (intSuccV_mem M0 hpos)
            (Or.inr (intLtV_self_intSuccV M0 hpos))).1 h1
        have hnone_not_Spm : ¬ M0.mem (vnNatV M0 (n * D.size)) Spm := by
          change ¬ M0.mem (vnNatV M0 (nodeId cert none)) Spm
          rw [hmem_Spm]
          intro hall
          exact hnone_not_Sp (hall none rfl)
        refine ⟨m.state, pos', g', L, S', hpos', hg', hL, hS', rfl, ?_, ?_, ?_⟩
        · intro u hu hlt a_u l_u hgu hLu
          have hlt_pos : intLtV M0 u pos := intLtV_trans M0 hu hpos' hpos hlt hpos'_lt
          have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
          rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
          exact hleft u hu hlt_pos a_u l_u hgu hLu
        · intro u hu hle_pos'
          have hsu_mem : M0.mem (intSuccV M0 u) (intSetV M0) := intSuccV_mem M0 hu
          rw [hS'_app u hu, hS'_app (intSuccV M0 u) hsu_mem]
          rcases hle_pos' with rfl | hlt_pos'
          · rw [if_pos rfl, hsucc_pos', if_neg hpos_ne_pos', if_pos rfl]
            refine ⟨hnone_not_Spm, fun a_u p s hedge hgu hpSpm => ?_⟩
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos',
              if_neg hpos_ne_pos'.symm] at hgu
            have ha_eq' : a_u = a' := Fin.ext (vnNatV_inj M0 (hgu.symm.trans ha'_eq))
            subst ha_eq'
            exact ((hmem_Spm p).mp hpSpm) s hedge
          · have hle_pos : intLeV M0 pos u := by
              have h1 := (intLtV_iff_intLeV_intSuccV M0 hpos' hu).mp hlt_pos'
              rwa [hsucc_pos'] at h1
            have hu_ne_pos' : u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos')
            rw [if_neg hu_ne_pos']
            rcases hle_pos with rfl | hlt_pos
            · have hsp_ne_pos' : intSuccV M0 pos ≠ pos' := fun h =>
                intLtV_asymm M0 (intLtV_self_intSuccV M0 hpos) (h ▸ hpos'_lt)
              have hsp_ne_pos : intSuccV M0 pos ≠ pos := fun h =>
                intLtV_irrefl M0 _ (h ▸ intLtV_self_intSuccV M0 hpos)
              rw [if_pos rfl, if_neg hsp_ne_pos', if_neg hsp_ne_pos]
              refine ⟨hnone_not_Sp, fun a_u s t hedge hgu hsSp => ?_⟩
              rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos, if_pos rfl] at hgu
              have ha_w : a_u = m.write := Fin.ext (vnNatV_inj M0 hgu).symm
              subst ha_w
              exact ((hmem_Sp s).mp hsSp) t hedge
            · have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
              have hsu_gt_pos : intLtV M0 pos (intSuccV M0 u) :=
                intLtV_trans M0 hpos hu hsu_mem hlt_pos (intLtV_self_intSuccV M0 hu)
              have hsu_gt_pos' : intLtV M0 pos' (intSuccV M0 u) :=
                intLtV_trans M0 hpos' hpos hsu_mem hpos'_lt hsu_gt_pos
              have hsu_ne_pos' : intSuccV M0 u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hsu_gt_pos')
              have hsu_ne_pos : intSuccV M0 u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hsu_gt_pos)
              rw [if_neg hu_ne_pos, if_neg hsu_ne_pos', if_neg hsu_ne_pos]
              obtain ⟨hno, hstep⟩ := hright u hu (Or.inr hlt_pos)
              refine ⟨hno, fun a_u p r hedge hgu hpS => ?_⟩
              rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
              exact hstep a_u p r hedge hgu hpS
        · intro l' hLl'
          rw [hS'_app pos' hpos', if_pos rfl, hmem_Spm]
          have hstepL := hleft pos' hpos' hpos'_lt a' l' ha'_eq hLl'
          rw [hsucc_pos', hl_eq] at hstepL
          have hnext_eq : cert.dfa.next a' l' = l := Fin.ext (vnNatV_inj M0 hstepL).symm
          intro s hs_edge
          rw [hmem_Sp]
          intro t ht_edge
          simp only [hdir, ↓reduceIte] at hchk_at
          have h1 := allFin (allFin hchk_at l') a'
          simp only [hnext_eq, ↓reduceIte] at h1
          have h2 := allNodes h1 s
          simp only [hs_edge, ↓reduceIte] at h2
          have h3 := allNodes h2 t
          simp only [ht_edge, Bool.not_true, Bool.false_or] at h3
          exact (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) t h3 ha_eq hq_in_S
  · -- Non-halting
    intro y hy heq
    obtain ⟨q, pos, g, _, _, _, _, _, _, rfl, _, _, _⟩ := (hA_iff y).mp hy
    rw [pi1V_kpairV] at heq
    exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

/- Bridge 3: `reindex` pullback -/

lemma reindex_invariant {n : ℕ} [NeZero n] {M : MachineOf n}
    (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool)
    (hInv : HasNonHaltingInvariant M0 (reindex M e mirror)) :
    HasNonHaltingInvariant M0 M := by
  obtain ⟨A', hA'0, hA'step, hA'nohalt⟩ := hInv
  let F_g := funsV M0 (intSetV M0) (vnNatV M0 2)
  let φState : SetTheorySemiproposition 7 :=
    bigAnd ((List.finRange n).map fun qf => bvarEqNum 5 qf.val 🡒 bvarEqNum 2 (e qf).val)
  let φPos : SetTheorySemiproposition 7 :=
    if mirror then Rew.subst ![#1, #4] ▹ Rewriting.emb intNegFormula
    else Semiformula.rel Language.Set.Rel.eq ![#1, #4]
  let φTape : SetTheorySemiproposition 7 :=
    if mirror then
      Semiformula.ballMem (&2)
        (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb intNegFormula) 🡒
          bigAnd ((List.finRange 2).map fun a => appEqNum 2 1 a.val 🡘 appEqNum 5 0 a.val)))
    else Semiformula.rel Language.Set.Rel.eq ![#0, #3]
  let φInA' : SetTheorySemiproposition 7 :=
    ∃¹ ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
        (∃¹ ((Rew.subst ![#0, #4, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
             Semiformula.rel Language.Set.Rel.mem ![#0, &0])))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&1)
      (Semiformula.bexsMem (&2)
        (Semiformula.bexsMem (&3)
          ((∃¹ ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
                (Rew.subst ![#4, #3, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))) ⋏
           Semiformula.bexsMem (&1)
             (Semiformula.bexsMem (&2)
               (Semiformula.bexsMem (&3)
                 (φState ⋏ φPos ⋏ φTape ⋏ φInA'))))))
  let ε : ℕ → M0.V := fun k =>
    if k = 0 then A' else if k = 1 then vnNatV M0 n else if k = 2 then intSetV M0 else F_g
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ ε
  let mapCfg : Fin n → M0.V → M0.V → M0.V := fun q pos g =>
    kpairV M0 (vnNatV M0 (e q).val)
      (kpairV M0 (if mirror then intNegV M0 pos else pos) (if mirror then flipTapeV M0 g else g))
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      ∃ (q : Fin n) (pos g : M0.V),
        M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧
        z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
        M0.mem (mapCfg q pos g) A' := by
    intro z
    rw [hA z]
    have hφ_iff : evalM M0.mem ![z] ε φ ↔
        ∃ (q : Fin n) (pos g : M0.V),
          M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧
          z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
          M0.mem (mapCfg q pos g) A' := by
      dsimp only [φ]
      rw [evalM_bexsMem]
      constructor
      · rintro ⟨qv, hqv, h⟩
        obtain ⟨qk, hqk, rfl⟩ := (mem_vnNatV_iff M0).mp hqv
        let q : Fin n := ⟨qk, hqk⟩
        rw [evalM_bexsMem] at h; obtain ⟨pos, hpos, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨g, hg, hpair, h⟩ := h
        have hz_eq := (evalM_kpair3 M0 (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 3 2 1 0).mp hpair
        change evalM M0.mem (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε _ at h
        rw [evalM_bexsMem] at h; obtain ⟨q', hq', h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨pos', hpos', h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨g', hg', h⟩ := h
        rw [evalM_and, evalM_and, evalM_and] at h
        rcases h with ⟨hst, hpo, hta, hin⟩
        have hq'_eq : q' = vnNatV M0 (e q).val := by
          dsimp only [φState] at hst
          rw [evalM_bigAnd] at hst
          have hmem : (bvarEqNum (m := 7) 5 q.val 🡒 bvarEqNum 2 (e q).val) ∈
              ((List.finRange n).map fun qf => bvarEqNum (m := 7) 5 qf.val 🡒 bvarEqNum 2 (e qf).val) :=
            List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
          have hitem := hst _ hmem
          rw [evalM_imp, evalM_bvarEqNum, evalM_bvarEqNum] at hitem
          exact hitem rfl
        have hpos'_eq : pos' = if mirror then intNegV M0 pos else pos := by
          cases mirror
          · exact hpo
          · dsimp only [φPos] at hpo
            change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#1, #4]) at hpo
            rw [evalM_subst, evalM_emb] at hpo
            exact (ev_intNeg_iff M0 hpos pos').mp (by
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hpo
              funext i; fin_cases i <;> rfl)
        have hg'_eq : g' = if mirror then flipTapeV M0 g else g := by
          cases mirror
          · exact hta
          · dsimp only [φTape] at hta
            simp only [↓reduceIte] at hta ⊢
            rw [evalM_ballMem] at hta
            refine funsV_ext M0 hg' (flipTapeV_mem_funs M0 hg) fun u hu => ?_
            rw [flipTapeV_app M0 hg hu]
            have hu1 := hta u hu
            rw [evalM_all] at hu1
            have hu2 := hu1 (intNegV M0 u)
            rw [evalM_imp] at hu2
            have hneg' : evalM M0.mem (intNegV M0 u :> u :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
                ((Rewriting.emb intNegFormula) ⇜ ![#0, #1]) := by
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hu _).mpr rfl)
              funext i; fin_cases i <;> rfl
            have hu3 := hu2 hneg'
            rw [evalM_bigAnd] at hu3
            obtain ⟨ac, hac_lt, hac_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg (intNegV_mem M0 hu))
            let a : Fin 2 := ⟨ac, hac_lt⟩
            have hmem : (appEqNum (m := 9) 2 1 a.val 🡘 appEqNum 5 0 a.val) ∈
                ((List.finRange 2).map fun a => appEqNum (m := 9) 2 1 a.val 🡘 appEqNum 5 0 a.val) :=
              List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
            have hitem := hu3 _ hmem
            rw [evalM_iff, evalM_appEqNum, evalM_appEqNum] at hitem
            rw [hac_eq]
            exact hitem.mpr hac_eq
        have hinA' : M0.mem (kpairV M0 q' (kpairV M0 pos' g')) A' := by
          dsimp only [φInA'] at hin
          rw [evalM_exs] at hin
          rcases hin with ⟨pg', hpg', h2⟩
          change evalM M0.mem (pg' :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
            ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1]) at hpg'
          rw [evalM_subst, evalM_emb] at hpg'
          have hpg'_eq : pg' = kpairV M0 pos' g' := (ev_kpair M0 pg' pos' g').mp (by
            refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hpg'
            funext i; fin_cases i <;> rfl)
          subst hpg'_eq
          change evalM M0.mem _ ε _ at h2
          rw [evalM_exs] at h2
          rcases h2 with ⟨z', hz', hz'mem⟩
          change evalM M0.mem (z' :> kpairV M0 pos' g' :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
            ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #4, #1]) at hz'
          rw [evalM_subst, evalM_emb] at hz'
          have hz'_eq : z' = kpairV M0 q' (kpairV M0 pos' g') := (ev_kpair M0 z' q' _).mp (by
            refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hz'
            funext i; fin_cases i <;> rfl)
          rwa [hz'_eq] at hz'mem
        subst hq'_eq hpos'_eq hg'_eq
        exact ⟨q, pos, g, hpos, hg, hz_eq, hinA'⟩
      · rintro ⟨q, pos, g, hpos, hg, hz_eq, hinA'⟩
        refine ⟨vnNatV M0 q.val, vnNatV_lt_mem M0 q.isLt, ?_⟩
        rw [evalM_bexsMem]; refine ⟨pos, hpos, ?_⟩
        rw [evalM_bexsMem]; refine ⟨g, hg, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 3 2 1 0).mpr hz_eq
        · let pos' := if mirror then intNegV M0 pos else pos
          let g' := if mirror then flipTapeV M0 g else g
          have hpos' : M0.mem pos' (intSetV M0) := by
            dsimp only [pos']; cases mirror; exact hpos; exact intNegV_mem M0 hpos
          have hg' : M0.mem g' F_g := by
            dsimp only [g']; cases mirror; exact hg; exact flipTapeV_mem_funs M0 hg
          change evalM M0.mem (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε _
          rw [evalM_bexsMem]; refine ⟨vnNatV M0 (e q).val, vnNatV_lt_mem M0 (e q).isLt, ?_⟩
          rw [evalM_bexsMem]; refine ⟨pos', hpos', ?_⟩
          rw [evalM_bexsMem]; refine ⟨g', hg', ?_⟩
          rw [evalM_and, evalM_and, evalM_and]
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [φState]
            rw [evalM_bigAnd]; intro item hitem
            rw [List.mem_map] at hitem; obtain ⟨qf, _, rfl⟩ := hitem
            rw [evalM_imp, evalM_bvarEqNum, evalM_bvarEqNum]
            intro hqeq
            have : q = qf := Fin.ext (vnNatV_inj M0 hqeq)
            subst this; rfl
          · cases mirror
            · rfl
            · dsimp only [φPos, pos']
              change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#1, #4])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hpos _).mpr rfl)
              funext i; fin_cases i <;> rfl
          · cases mirror
            · rfl
            · dsimp only [φTape, g']
              simp only [↓reduceIte]
              rw [evalM_ballMem]; intro u hu
              rw [evalM_all]; intro u'
              rw [evalM_imp]; intro hneg_raw
              have hu' : u' = intNegV M0 u := (ev_intNeg_iff M0 hu u').mp (by
                change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#0, #1]) at hneg_raw
                rw [evalM_subst, evalM_emb] at hneg_raw
                refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hneg_raw
                funext i; fin_cases i <;> rfl)
              subst hu'
              rw [evalM_bigAnd]; intro item hitem
              rw [List.mem_map] at hitem; obtain ⟨a, _, rfl⟩ := hitem
              rw [evalM_iff, evalM_appEqNum, evalM_appEqNum]
              change zfcAppV M0 (flipTapeV M0 g) u = vnNatV M0 a.val ↔
                zfcAppV M0 g (intNegV M0 u) = vnNatV M0 a.val
              rw [flipTapeV_app M0 hg hu]
          · dsimp only [φInA']
            rw [evalM_exs]
            refine ⟨kpairV M0 pos' g', ?_, ?_⟩
            · change evalM M0.mem _ ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
                ((ev_kpair M0 (kpairV M0 pos' g') pos' g').mpr rfl)
              funext i; fin_cases i <;> rfl
            · change evalM M0.mem _ ε _
              rw [evalM_exs]
              refine ⟨mapCfg q pos g, ?_, hinA'⟩
              change evalM M0.mem _ ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #4, #1])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
                ((ev_kpair M0 (mapCfg q pos g) (vnNatV M0 (e q).val) (kpairV M0 pos' g')).mpr rfl)
              funext i; fin_cases i <;> rfl
    rw [hφ_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨q, pos, g, hpos, hg, rfl, _⟩
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · -- `simCfgV M0 M 0 ∈ A`
    rw [hA_iff]
    refine ⟨0, encodeIntV M0 0, emptyTapeV M0, encodeIntV_mem M0 0, emptyTapeV_mem_funs M0, rfl, ?_⟩
    have hmap0 : mapCfg 0 (encodeIntV M0 0) (emptyTapeV M0) = simCfgV M0 (reindex M e mirror) 0 := by
      dsimp only [mapCfg, simCfgV, Function.iterate_zero, id_eq, extInit, Constant14.stateCode]
      rw [h0]
      cases mirror
      · rfl
      · rw [intNegV_zero]
        have hfl : flipTapeV M0 (emptyTapeV M0) = emptyTapeV M0 := by
          refine funsV_ext M0 (flipTapeV_mem_funs M0 (emptyTapeV_mem_funs M0)) (emptyTapeV_mem_funs M0) fun u hu => ?_
          rw [flipTapeV_app M0 (emptyTapeV_mem_funs M0) hu, emptyTapeV_app M0 (intNegV_mem M0 hu), emptyTapeV_app M0 hu]
        rw [hfl]
        rfl
    rw [hmap0]
    exact hA'0
  · -- Closure under `nextStepV M0 M`
    intro y hy
    obtain ⟨q, pos, g, hpos, hg, rfl, hinA'⟩ := (hA_iff y).mp hy
    obtain ⟨ac, hac_lt, hac_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    let a : Fin 2 := ⟨ac, hac_lt⟩
    let pos' := if mirror then intNegV M0 pos else pos
    let g' := if mirror then flipTapeV M0 g else g
    have hpos' : M0.mem pos' (intSetV M0) := by
      dsimp only [pos']; cases mirror; exact hpos; exact intNegV_mem M0 hpos
    have hg' : M0.mem g' F_g := by
      dsimp only [g']; cases mirror; exact hg; exact flipTapeV_mem_funs M0 hg
    have ha'_eq : zfcAppV M0 g' pos' = vnNatV M0 a.val := by
      dsimp only [pos', g']
      cases mirror
      · exact hac_eq
      · simp only [↓reduceIte]
        rw [flipTapeV_app M0 hg (intNegV_mem M0 hpos), intNegV_invol M0 hpos]
        exact hac_eq
    have hstepA' := hA'step _ hinA'
    dsimp only [mapCfg] at hstepA'
    rw [zfcAppV_nextStepV_cfg M0 (reindex M e mirror) (e q).val (Nat.lt_succ_of_lt (e q).isLt)
        pos' g' hpos' hg' a.val a.isLt ha'_eq] at hstepA'
    rw [zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) pos g hpos hg a.val a.isLt hac_eq]
    have hlu_M : transLookup M q.val a.val = Constant14.transitionCode M q a := by
      dsimp only [transLookup]; rw [dif_pos q.isLt, dif_pos a.isLt]
    have hlu_M' : transLookup (reindex M e mirror) (e q).val a.val =
        Constant14.transitionCode (reindex M e mirror) (e q) a := by
      dsimp only [transLookup]; rw [dif_pos (e q).isLt, dif_pos a.isLt]
    rw [hlu_M]
    rw [hlu_M'] at hstepA'
    cases hMqa : M q a with
    | none =>
      have htc' : Constant14.transitionCode (reindex M e mirror) (e q) a =
          (n, a.val, Constant14.directionCode none) := by
        rw [Constant14.transitionCode, reindex, Equiv.symm_apply_apply, hMqa]; rfl
      rw [htc'] at hstepA'
      exact (hA'nohalt _ hstepA' (pi1V_kpairV M0 _ _)).elim
    | some out =>
      rcases out with ⟨qNext, ⟨sym, d⟩⟩
      have htc : Constant14.transitionCode M q a =
          (Constant14.stateCode qNext, sym.val, Constant14.directionCode (some d)) := by
        rw [Constant14.transitionCode, hMqa]
      have htc' : Constant14.transitionCode (reindex M e mirror) (e q) a =
          (Constant14.stateCode (qNext.map e), sym.val, Constant14.directionCode (some (orient mirror d))) := by
        rw [Constant14.transitionCode, reindex, Equiv.symm_apply_apply, hMqa]; rfl
      rw [htc]
      rw [htc'] at hstepA'
      cases qNext with
      | none =>
        exact (hA'nohalt _ hstepA' (pi1V_kpairV M0 _ _)).elim
      | some qN =>
        rw [hA_iff]
        have hfl_upd : flipTapeV M0 (updateTapeV M0 g pos (vnNatV M0 sym.val)) =
            updateTapeV M0 (flipTapeV M0 g) (intNegV M0 pos) (vnNatV M0 sym.val) := by
          have hg1 := updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt)
          have hg2 := updateTapeV_mem_funs M0 (flipTapeV_mem_funs M0 hg) (intNegV_mem M0 hpos) (vnNatV_lt_mem M0 sym.isLt)
          refine funsV_ext M0 (flipTapeV_mem_funs M0 hg1) hg2 fun u hu => ?_
          rw [flipTapeV_app M0 hg1 hu,
              updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 sym.isLt) (intNegV_mem M0 hu),
              updateTapeV_app M0 (flipTapeV_mem_funs M0 hg) (intNegV_mem M0 hpos) (vnNatV_lt_mem M0 sym.isLt) hu,
              flipTapeV_app M0 hg hu]
          by_cases h1 : u = intNegV M0 pos
          · have h2 : intNegV M0 u = pos := by rw [h1, intNegV_invol M0 hpos]
            rw [if_pos h2, if_pos h1]
          · have h2 : intNegV M0 u ≠ pos := fun h => h1 (by rw [← h, intNegV_invol M0 hu])
            rw [if_neg h2, if_neg h1]
        cases mirror <;> cases d
        · refine ⟨qN, intPredV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intPredV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          simpa [mapCfg, orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intSuccV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intSuccV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          simpa [mapCfg, orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intPredV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intPredV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          dsimp only [mapCfg]
          rw [intNegV_intPredV M0 hpos, hfl_upd]
          simpa [orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intSuccV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intSuccV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          dsimp only [mapCfg]
          rw [intNegV_intSuccV M0 hpos, hfl_upd]
          simpa [orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
  · intro y hy heq
    obtain ⟨q, _, _, _, _, rfl, _⟩ := (hA_iff y).mp hy
    rw [pi1V_kpairV] at heq
    exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

lemma matches_flip_reindex {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) : Matches (reindex M (Equiv.refl (Fin n)) true) tb.flip := by
  intro k m hk
  rw [get_flip] at hk
  cases hget : tb.get k with
  | none => rw [hget] at hk; simp at hk
  | some m0 =>
    rw [hget, Option.map_some, Option.some.injEq] at hk
    subst hk
    have hong := hm k m0 hget
    have hc := ongoing_command M k m0 hong
    change ongoing (reindex M (Equiv.refl (Fin n)) true) k = some m0.flip
    have hre : reindex M (Equiv.refl (Fin n)) true k.1 k.2 = m0.flip.command := by
      unfold reindex
      rw [Equiv.refl_symm, Equiv.refl_apply, hc]
      rcases m0 with ⟨qm, wm, dm⟩
      cases dm <;> rfl
    unfold ongoing
    rw [hre]
    rcases m0 with ⟨qm, wm, dm⟩
    cases dm <;> rfl

end Bridges

end C14H2

namespace BeaverBound
variable {n : ℕ}

open Turing Turing.BusyBeaver

def Upper [NeZero n] (M : MachineOf n) (limit : ℕ) : Prop :=
  M.HaltsAfter (Machine.init []) limit ∨ ∀ M0 : StageTwo.ZFCModel, C14H2.HasNonHaltingInvariant M0 M

abbrev TreeBound [NeZero n] (limit : ℕ) (tb : Program n) : Prop :=
  ∀ M : MachineOf n, Matches M tb → Upper M limit

theorem branch_bound [NeZero n] {limit : ℕ} {tb : Program n} {k : Key n}
    (h : firstMissing tb limit (start n) = some k)
    (children : ∀ m, TreeBound limit ((k, m) :: tb)) : TreeBound limit tb := by
  intro M hm
  cases hs : ongoing M k with
  | none =>
    left
    simpa only [view_start] using firstMissing_stops hm limit (start n) h hs
  | some m => exact children m M (matches_add hm hs)

theorem upper_of_reindex {n : ℕ} [NeZero n] {M : MachineOf n} (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) {limit : ℕ} (h : Upper (reindex M e mirror) limit) : Upper M limit := by
  rcases h with h | h
  · exact Or.inl ((reindex_haltsAfter M e h0 mirror limit).mp h)
  · exact Or.inr fun M0 => C14H2.reindex_invariant M0 e h0 mirror (h M0)

theorem canonical_start {n : ℕ} (hn : 1 < n) [NeZero n] {limit : ℕ} (hl : 1 ≤ limit)
    (same : ∀ a, TreeBound (n := n) limit [((0, 0), ⟨0, a, false⟩)])
    (other : ∀ a, TreeBound (n := n) limit [((0, 0), ⟨1, a, false⟩)]) :
    TreeBound (n := n) limit [] := by
  intro M _
  cases h : ongoing M (0, 0) with
  | none =>
    left
    rw [← view_start n]
    exact Machine.multiStep_eq_none_mono (step_stop M (start n) h) (by omega)
  | some m =>
    by_cases hs : m.state = 0
    · apply upper_of_reindex (Equiv.refl (Fin n)) rfl m.left
      apply same m.write
      apply matches_add (matches_empty _)
      simpa [hs] using first_reindex (Equiv.refl (Fin n)) rfl m h
    · let e := Equiv.swap m.state (1 : Fin n)
      have h1 : (0 : Fin n) ≠ 1 := by
        intro he
        have hval := congrArg Fin.val he
        change 0 = 1 % n at hval
        rw [Nat.mod_eq_of_lt hn] at hval
        omega
      have h0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hs) h1
      have he : e m.state = 1 := Equiv.swap_apply_left _ _
      apply upper_of_reindex e h0 m.left
      apply other m.write
      apply matches_add (matches_empty _)
      simpa [he] using first_reindex e h0 m h

end BeaverBound

/- A finite-automaton checker for four-state transition tables. The supplied DFA
reads the left tape. Saturation constructs the right-side NFA. The semantic
certificate checks are independent of the construction algorithm. -/

namespace BB4.Search
open BeaverBound
abbrev Reader := Bool × TapeDFA

def bits (count : Nat) : Nat := 2^count - 1

def row (width edges p a : Nat) : Nat :=
  edges / 2^((p*2+a)*width) % 2^width

def digit (D : TapeDFA) (l a : Nat) : Nat :=
  ((D.code * D.size) / D.size ^ (2*l+a)) % D.size

end BB4.Search


namespace BB4.Search
open BeaverBound

def edgeRow (c : Certificate 4) (p : Node c) (a : Symbol) : Nat :=
  match p with
  | none => 2^(4*c.dfa.size)
  | some _ => row (4*c.dfa.size+1) c.edges (nodeId c p) a.val

theorem nodeBound (c : Certificate 4) (p : Node c) : nodeId c p < 4*c.dfa.size+1 := by
  rcases p with _ | ⟨q,l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := by omega
    have h := Nat.mul_le_mul_right c.dfa.size hq
    simp only [nodeId]
    have := l.isLt
    omega

theorem edgeRow_bit (c : Certificate 4) (p : Node c) (a : Symbol) (t : Node c) :
    (edgeRow c p a).testBit (nodeId c t) = c.edge p a t := by
  cases p with
  | none =>
    rcases t with _ | ⟨q,l⟩
    · simp [edgeRow, nodeId, Certificate.edge]
    · have hq : q.val ≤ 3 := by omega
      have h := Nat.mul_le_mul_right c.dfa.size hq
      have hne : 4*c.dfa.size ≠ q.val*c.dfa.size+l.val := by have := l.isLt; omega
      simp [edgeRow, nodeId, Certificate.edge, hne]
  | some z =>
    have h : nodeId c t ≤ 4*c.dfa.size := by have := nodeBound c t; omega
    simp [edgeRow, row, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, h, Certificate.edge, Nat.mul_comm 2]

theorem bit_subset {x y : Nat} (h : (x &&& y) == x) {i : Nat} (hx : x.testBit i = true) :
    y.testBit i = true := by
  have e := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and, hx] using e

def rowBlank (c : Certificate 4) : Bool :=
  c.onBlank (some (0,0)) && !c.onBlank none &&
    (nodes c).all fun p => if c.onBlank p then
      let r := edgeRow c p 0
      (r &&& c.blankReach) == r
    else true

theorem rowBlank_sound {c : Certificate 4} (h : rowBlank c = true) : checkBlank c = true := by
  unfold rowBlank at h
  unfold checkBlank
  rw [Bool.and_eq_true_iff] at h ⊢
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro p _
  cases hp : c.onBlank p with
  | false => simp
  | true =>
    simp only [if_true]
    have hr := allNodes h.2 p
    simp only [hp, if_true] at hr
    apply List.all_eq_true.mpr
    intro t _
    cases ht : c.edge p 0 t with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      simpa only [Certificate.onBlank,Nat.testBit_eq_decide_div_mod_eq] using bit_subset hr ((edgeRow_bit c p 0 t).trans ht)

def rowAt (tb : Program 4) (c : Certificate 4) (q : Fin 4) (a : Symbol) : Bool :=
  match tb.get (q,a) with
  | none => (List.finRange c.dfa.size).all fun l => c.edge (some (q,l)) a none
  | some m => if m.left then
      (List.finRange c.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        let pRow := edgeRow c (some (q,c.dfa.next a' l')) a
        (nodes c).all fun s =>
          if c.edge (some (m.state,l')) a' s then
            let sRow := edgeRow c s m.write
            (sRow &&& pRow) == sRow
          else true
    else (List.finRange c.dfa.size).all fun l =>
      c.edge (some (q,l)) a (some (m.state,c.dfa.next m.write l))

theorem rowAt_sound {tb : Program 4} {c : Certificate 4} {q : Fin 4} {a : Symbol}
    (h : rowAt tb c q a = true) (l : Fin c.dfa.size) : checkAt tb c q a l = true := by
  unfold rowAt at h
  unfold checkAt
  cases hm : tb.get (q,a) with
  | none =>
    rw [hm] at h
    exact allFin h l
  | some m =>
    rw [hm] at h
    cases hd : m.left with
    | false =>
      simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      exact allFin h l
    | true =>
      simp only [hd, if_true] at h ⊢
      apply List.all_eq_true.mpr
      intro l' _
      apply List.all_eq_true.mpr
      intro a' _
      split
      · rename_i hl
        subst l
        apply List.all_eq_true.mpr
        intro s _
        split
        · rename_i hs
          have inc := allNodes (allFin (allFin h l') a') s
          simp only [hs, if_true] at inc
          apply List.all_eq_true.mpr
          intro t _
          cases ht : c.edge s m.write t with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_or]
            rw [← edgeRow_bit]
            exact bit_subset inc ((edgeRow_bit c s m.write t).trans ht)
        · rfl
      · rfl

end BB4.Search

/- One certificate may prove nonhalting for many transition tables. -/
namespace BB4.Search
open BeaverBound

def entryId : Option (Move 4) → Nat
  | none => 16
  | some m => 4*m.state.val+2*m.write.val+(if m.left then 1 else 0)

structure Family where
  allowed : Nat
  cert : Certificate 4

def permits (b : Family) (k : Key 4) (cmd : Option (Move 4)) : Bool :=
  decide (b.allowed / 2^(17*(2*k.1.val+k.2.val)+entryId cmd) % 2 = 1)

def singletonTable (k : Key 4) : Option (Move 4) → Program 4
  | none => []
  | some cmd => [(k,cmd)]

def allowedCheck (b : Family) (q : Fin 4) (a : Symbol) (cmd : Option (Move 4)) : Bool :=
  let tb := singletonTable (q,a) cmd
  !permits b (q,a) cmd ||
    rowAt (if b.cert.mirror then tb.flip else tb) b.cert q a

def validFamily (b : Family) : Bool :=
  rowBlank b.cert &&
    (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
      allowedCheck b q a none && (moves 4).all fun m => allowedCheck b q a (some m)

def tableCovered (b : Family) (tb : Program 4) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    permits b (q,a) (tb.get (q,a))

theorem family_sound {b : Family} (valid : validFamily b = true) {tb : Program 4}
    (covered : tableCovered b tb = true) : TreeBound 107 tb := by
  rw [validFamily, Bool.and_eq_true_iff] at valid
  have rows (q : Fin 4) (a : Symbol) :
      rowAt (if b.cert.mirror then tb.flip else tb) b.cert q a = true := by
    let k : Key 4 := (q,a)
    have hh := Bool.and_eq_true_iff.mp (allFin (allFin valid.2 q) a)
    have good : allowedCheck b q a (tb.get k) = true := by
      cases h : tb.get k with
      | none => exact hh.1
      | some m => exact List.all_eq_true.mp hh.2 m (mem_moves m)
    have can := allFin (allFin covered q) a
    change permits b k (tb.get k) = true at can
    unfold allowedCheck at good
    simp only [show (q,a) = k from rfl, can, Bool.not_true, Bool.false_or] at good
    have entry : (singletonTable k (tb.get k)).get k = tb.get k := by
      cases h : tb.get k <;> simp [singletonTable, Program.get]
    unfold rowAt at good ⊢
    cases hd : b.cert.mirror with
    | false =>
      simp only [hd, Bool.false_eq_true, if_false] at good ⊢
      simpa only [show (q,a) = k from rfl, entry] using good
    | true =>
      simp only [hd, if_true, get_flip] at good ⊢
      simpa only [show (q,a) = k from rfl, entry] using good
  have hmach : checkMachine (if b.cert.mirror then tb.flip else tb) b.cert = true := by
    unfold checkMachine
    refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ =>
      List.all_eq_true.mpr fun l _ => rowAt_sound (rows q a) l
  have blank := rowBlank_sound valid.1
  intro M hm
  right
  intro M0
  cases hd : b.cert.mirror with
  | false =>
    rw [hd] at hmach
    exact C14H2.cert_invariant M0 hm blank hmach
  | true =>
    rw [hd] at hmach
    exact C14H2.reindex_invariant M0 (Equiv.refl (Fin 4)) rfl true
      (C14H2.cert_invariant M0 (C14H2.matches_flip_reindex hm) blank hmach)

end BB4.Search

/- Shared certificate families for common nonhalting cases. -/
namespace BB4.Search
open BeaverBound
def batch0 : List Family := [⟨0x7ff83ffc1ffe0fff07ff83ffc3fffefff5,unpack 4 0xe739ce77def0⟩, ⟨0x5d7daebeffffebafb5055282a975f6bafb,unpack 4 0xf7fdeb5bdef1⟩, ⟨0x7f813fc09fe04ff02ffffbfc09fea4ff52,unpack 4 0xc6319f639cf0⟩, ⟨0x787fbc3ffffffffff787fbc3fde1fef0ff,unpack 4 0xb5ffeb5ad6b0⟩, ⟨0xffffffffc1ffe0fff07ff83ffc1ffe0fff,unpack 4 0x1ff9ce739ce70⟩, ⟨0x5dfd2efe977f4bbfa55502aa83fffebbfa,unpack 4 0xf7bdee77def1⟩, ⟨0xffffaafed57f6abfb055502aa957f6abfb,unpack 4 0x1f7bde73bdef1⟩, ⟨0x3abf9d5fffffe757f3abf9d5fca0aa5055,unpack 4 0xf7fdef7ad6f0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch0_valid : batch0.all validFamily = true := by decide +kernel
def batch1 : List Family := [⟨0x2aa815541eeeaf7757bbabddd7fffef775,unpack 4 0xe73def7fdef0⟩, ⟨0xffff95dfcaefe577f2bbf95dfc0aaa0555,unpack 4 0x1f7bdef79cef0⟩, ⟨0x6e83b741dba0edd07ffffb741caa005550,unpack 4 0xd6b5bf6b1cf0⟩, ⟨0x7f803fc01fe00ff00ffffbfd57fffeff55,unpack 4 0xc6319f7fdef0⟩, ⟨0x2a8295415eeaef757ffffbdd5deeaef757,unpack 4 0xd6bdff7bdef0⟩, ⟨0x7a7ffffc1e9e0f4f07a7abfbc1e9e0f4f,unpack 4 0x5f94a5794a51⟩, ⟨0x7827bc13de09fffff7d27be93de09ef04f,unpack 4 0x94a7ed6a5291⟩, ⟨0x257f92bfc81ffffff207f903fc81fe40ff,unpack 4 0x738fe318c631⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch1_valid : batch1.all validFamily = true := by decide +kernel
def batch2 : List Family := [⟨0x787c3c3e1e1f1ffff787c3c3e1ebf0f0f8,unpack 4 0xa52bea5394b0⟩, ⟨0x7827bc13de0bfffff7827be3bde09ef04f,unpack 4 0x65b2d96cb67ffd9fff65b2d97cf65b2d96cb65d2⟩, ⟨0x3fab9fd5caa0a5505ffff9fd5cfeae7f57,unpack 4 0xf7b5bf7bdef0⟩, ⟨0x7f803fc01fe00ff00ffffbfc3dfe02ff41,unpack 4 0x783c1e0f0783c1e0f0ffbe7ffff78bd5e2f97c92⟩, ⟨0x6e82b7415ba0add05ffffbfd5dba0aff57,unpack 4 0xd6b5bf7b5ef0⟩, ⟨0x17fa8bfd45fe02ff017f80bfc3fffe2ff0,unpack 4 0x7398c637cc70⟩, ⟨0x79783cbc1e5eaf2f579783cbc3fffef2f0,unpack 4 0xa52d6a57d4b0⟩, ⟨0xffff97dfc1aba0d5d06ae97dfc1aba0d5d,unpack 4 0x1f79ce779cef0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch2_valid : batch2.all validFamily = true := by decide +kernel
def batch3 : List Family := [⟨0xffff80bfca5fe52ff017f80bfc05fe02ff,unpack 4 0x1f1ad6318c630⟩, ⟨0x47fffffc11fe5dff047f823fc11fe08ff,unpack 4 0x3f8de318c630⟩, ⟨0x407fb57fd01ffffff407fa03fd01fe80ff,unpack 4 0x378fe318c630⟩, ⟨0x6e8037c1dba00dd00ffffb7c1dba00dd50,unpack 4 0xc6b19f6b1cf0⟩, ⟨0xffffaaffc15dcabff057702bb815dc0aee,unpack 4 0x1f79de739cef1⟩, ⟨0x780fbc07ffffef01f7d0fbe87de03ef01f,unpack 4 0x94fd2d6a5291⟩, ⟨0x55002aa97dc0bee05f702fb83fffebee0,unpack 4 0x63b9ce77dcf1⟩, ⟨0xd7f86bfffffe10ff087f843fc21fe10ff,unpack 4 0x73fc6318c631⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch3_valid : batch3.all validFamily = true := by decide +kernel
def batch4 : List Family := [⟨0xffff83c7c1e3e0f1f578fabc7c1e3e0f1f,unpack 4 0x1f294ad694a51⟩, ⟨0x55502aa81f774fbba7ddd3eeebfffefbba,unpack 4 0xe73def7fdef1⟩, ⟨0x5fdd2fee95540aaa05fdd2feebfffebfba,unpack 4 0xf7b9cf7fdef1⟩, ⟨0xffffabeec15540aaa57ddabeed5f76afbb,unpack 4 0x1f79cef7bdef1⟩, ⟨0x7fc7fffc1ff00ff807fc03fe0bff00ff8,unpack 4 0x6f98c6338c70⟩, ⟨0x27fffffc09feaeff027f813fc09fe04ff,unpack 4 0x3f8de318c631⟩, ⟨0x282a94157fffef5777abbbd5ddeaeef577,unpack 4 0xb5fdef7bdef0⟩, ⟨0x7a7ffffc1e9e0f4f57a7abd3c1e9e0f4f,unpack 4 0x5f94ad694a51⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch4_valid : batch4.all validFamily = true := by decide +kernel
def batch5 : List Family := [⟨0x47fffffcb1fe58ff047f823fc11fe08ff,unpack 4 0x3fad6318c630⟩, ⟨0x5055282abfffefabb7d5dbeaedf576fabb,unpack 4 0xb5fdef7bdef1⟩, ⟨0x78f83c7c1e3f4f1fa78f83c7c3fffef1f0,unpack 4 0xa52d6a57d4b1⟩, ⟨0x75f03af814140a0aa75f03af83fffeebe0,unpack 4 0xe7296e77dcf1⟩, ⟨0x7c003e001f00af805ffffbfd5df000ff57,unpack 4 0x84253f7a1ef0⟩, ⟨0xffff807fd43fea1ff00ff807fc03fe01ff,unpack 4 0x1f1ad6318c631⟩, ⟨0x42ffa17fd01ffffff407fa03fd01fe80ff,unpack 4 0x738fe318c630⟩, ⟨0x682eb4177fffef57f682ebd5fda0bad05d,unpack 4 0xb5fdeb7ad6f0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch5_valid : batch5.all validFamily = true := by decide +kernel
def batch6 : List Family := [⟨0x227ffffc089eae4f5727ab93c089e044f,unpack 4 0x1f85ad684211⟩, ⟨0x787a3c3d1e1e9ffff787a3c3d1f5e8f0f4,unpack 4 0xa52bea5394b1⟩, ⟨0x27813bc289e044f02ffffbbc289e044f42,unpack 4 0x582c161ff582c160b0ffac3ffff582e160b85cd2⟩, ⟨0x57702ffe95dc0aee057702bb83fffebffa,unpack 4 0xe7b9ce77def1⟩, ⟨0x7a013d009e814f40affffbd009e804f452,unpack 4 0x70381c0e070383ffffffb83fee0703b1c0ec76d2⟩, ⟨0x3fba9fdd4aaa055503fba9fdd7fffe7f75,unpack 4 0xf7b9cf7fdef0⟩, ⟨0x50772ebfffffebaff5077283b941dca0ee,unpack 4 0xb7fdeb5ad6f1⟩, ⟨0x12ff897fffffe20ff107f883fc41fe20ff,unpack 4 0x73fc6318c630⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch6_valid : batch6.all validFamily = true := by decide +kernel
def batch7 : List Family := [⟨0x27fffffd49fea4ff027f813fc09fe04ff,unpack 4 0x3fad6318c631⟩, ⟨0x7f883fc41fe20ff107f8d3fc6bfffeff10,unpack 4 0xc6318d6fd8d1⟩, ⟨0x286e9d7fffffe75ff286e94374a1ba50dd,unpack 4 0xb7fdeb5ad6f0⟩, ⟨0x5ffd07fc03fe01ff00ff807fc3fffe1ff0,unpack 4 0xf318c637cc71⟩, ⟨0x78143c0a3fffef02878153d4a9e050f068,unpack 4 0x6030180c0ffb03fec0603c1e0f06032180c87cd2⟩, ⟨0x383e9c1f4e0fbffff383e9c1f4aaa05050,unpack 4 0xb5afeb5b94b0⟩, ⟨0xffff97ddc0aaa05552fbb97ddcbeee5f77,unpack 4 0x1f79cef7bdef0⟩, ⟨0x7fa7fffc1fe80ff407fa03fd15fe80ff4,unpack 4 0x6f98c6338c71⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch7_valid : batch7.all validFamily = true := by decide +kernel
def batch8 : List Family := [⟨0x3aff883fffffe20ff107f883fc41fe20ff,unpack 4 0xf1fc6318c630⟩, ⟨0x780fbc07ffffef01f7d5fbc07de03ef01f,unpack 4 0x94fd2f4a5291⟩, ⟨0xffff83c7c1e3e0f1f57df83c7c1e3e0f1f,unpack 4 0x1f294af294a51⟩, ⟨0xffff95ffc0bba57ff02ee817740bba05dd,unpack 4 0x1f79de739cef0⟩, ⟨0x4782a3c151e008f00ffffbfd5d1e00ff57,unpack 4 0x52909f791ef0⟩, ⟨0x3afb9d7dffffe75f7282a94154ebee75f7,unpack 4 0xf7fdeb5bdef0⟩, ⟨0x6ac7fffc1ab00d5806ac03df4bbb00d58,unpack 4 0x6f98c63b8c70⟩, ⟨0xffff83fc81fe40ff207f903fc8bfe45ff2,unpack 4 0x1f318c6339cf0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch8_valid : batch8.all validFamily = true := by decide +kernel
def batch9 : List Family := [⟨0x78793c3cbfffef0f278793c3c9ebeef0f2,unpack 4 0xa57d4a53d4b0⟩, ⟨0xffff95fdcafee57f702aa81554afee57f7,unpack 4 0x1f7bde73bdef0⟩, ⟨0x282e9d1fffffef4ff282e9d1fca0ba505d,unpack 4 0x67bbd9eefffbbfffff67bbd9eef67b3d9ecf77d2⟩, ⟨0xffff83ca01e500f28079417ca81ef00f78,unpack 4 0x1f21084618cf0⟩, ⟨0xffff87dfc0aaa05550fbb87ddc3eee0555,unpack 4 0xffffffe7f1f8fc7e3f3f9fcfe7f3f8fcfe3f3fd2⟩, ⟨0xffff83fc41fe20ff107f883fc55fe2aff1,unpack 4 0x1f318c6339cf1⟩, ⟨0x77503ba81dd40eea077503feebfffeffba,unpack 4 0xe739ce7fdef1⟩, ⟨0x227ffffd49dea4ef0227a93bc089e044f,unpack 4 0x1fad61584211⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem batch9_valid : batch9.all validFamily = true := by decide +kernel
def families : List Family := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9
theorem all_valid : families.all validFamily = true := by
  simp only [families, List.all_append, batch0_valid, batch1_valid, batch2_valid, batch3_valid, batch4_valid, batch5_valid, batch6_valid, batch7_valid, batch8_valid, batch9_valid, Bool.and_self]
def column (k : Nat) : Nat := match k with
  | 0 => 0x6112125ade4e6c5b596f47b276369e42285fdd8d613312fa1e4e607f596f47b27e3a9646e85f5daf68d4ca2c1b9f5abc2877fafccb3d10fd48bc3f156a94ca2c1a9f517c39777afcca2c3cdf08bc3f7563a98dca6f3ed761807bbff9fdfffdf0dfffffff6ba1d9ea6f7ed761817b7fffefbaf77faff59fffcc4f15c9e3bfb783e07a963fc5e3f1e1b796fb99c3b741dd73efb716f07eb63f45a1f3e9a79efbdb
  | 1 => 0x40000a280c064060092161129a7ade4e6c7b596f47e27e3e9e56687fddad61239afa1e4e606f596f57e27e3a9e56e87f5daf78d4ca2e1f9f5afc2977fbfceb3d0cff48fd3f357a94ca2e0e9f516c39777bfcea2c2cdf48fd3f7563e98fea6f3ed761897bffe9efebedf6d7e7fbff7ba1dbea6f7ed761897b7fefefaaef7fe7e59bffcc4f1fe9efbff7e3e97bd72fcfebede7f7f6fbb9d3a74bfd6feff766f97ff72f4fa9efefe7fefbfb
  | 2 => 0xc112125fdecf6c5b7d2f4d3276369e4228dfdf8dc51332ff9ecf607f79af5d327e329646e8df5f8d78d4ca2d1b9f7abe6c75fedcdb3d90fd48bc3f9578d4ca2d1a9f79fc7b757adcda24bcdf08bc3f95e1898dca6f3ed763a07bb7f9edebfdf0d7f7fb99fdc1f9eaef7ed7e3a3fb77ffefa2f77fa7f59b99cc4f37c5e3bfb78be2da967fe5e3f1e1bf9eff98dd9753d5f3efbf9ef6deb67f65a1f3e9af9eff98
  | 3 => 0x1000141000081c1c044116125fdecf6c5f5d2f453276369e42285fdf8d411732ff1ecf687f5daf15327e369646e85f5f8d78d6ca3d1b9f7abc7c75fadccb3d10fd48bc3f957896ca3d1a9f797c7f753adcca343cdf08bc3f95619f8dde7f3edf7d9c7fb7f9edfffdf0dfffff9d7997f9fe7f7edf7d9fff37ffefb6f77faffd9f9d8c5f37d5f3bfbf9ffede963fe5f7f1e1bf9eff9c919753d573efbf1efedeb63f65b5f3e9af9eff9c
  | 4 => 0x200240000403c008c512335bfe667c5bdd6f472a3636d7422f5fdf8dc52337dbfe66746bd9ef072a3e72d742ef5fdfaf68d4aa4f53bf5ebbec7ffefcef3fc0f14ebfff9d6a9caa4f42bf556bfb7f3afcee26e4d31ebffffde7a9adca6f3ed763c07bb7e9edebe5f0d7e3f3fbefa9bdcaef7ed763c3fb37efefe2e773b7e3d3fb8c4f35d3efbbb783e2fa962fe5c3f1e1b7d7f79887af25d7efebb703f6feb62f65c3f3e1b7d7f7da
  | 5 => 0x52314c08240a000008ac53317dafe46ec5b5def472336f69742a95fdf8fc52337dabe46e06b59ef07233ef29742e95f5faf6df79ecc93dffab82cffffffdffd82f1e8bc3f9f6fb79ecc82dff1683bff3fffdee4a6d3a8bc3fffe7ab9dcaef7ef76180fbb7ebfdebe7f0f7e3f3fbefa3bdcaef7ef76183fb37efffe2e773a7e393fb8d6f35d1e7fbb783e2fa972ff5c3f3e1b7d6f79a87a715d5e7ebb702f6feb72f75c1f3e1a7d6f7da
  | 6 => 0x8040810101b002002010c152935fdfbe3e5b6c7fc76af7379df02edfff9dc563b7ff1fbe326f68ff976aff7b95f4aedf7fbff8d4cb6d19bfdabcac77fefccfbd41bd0ebc3f95fadccb6d09bfdbecaa77bafccfad6dbd1ebc3ff5e3e98dcb6fbed761a07bb7e9edebedf097e7e3fbffe9fdeb6fbed7e1a2fbb7efefebe5fdb7e5a3fb9c4fb5cde3bdf783e2fa967fe5e3e1f1bfb6f69897efc5dd63bdff86e6feb67fe5e1e1f9bfb6f6da
  | _ => 0x3a8c40002009118002507b9e5a5afe0f3ddb4e7f7faf7636bc4939dfdfdd7baf7afa3e0f31ef4aff3faf7e32b44db9df5fff7adcca2c399fdbbcae77fafdcbbd60bd19bc3fd57a9cca2c289fd1ecaa773afdcaa46c9d19bc3ff57badcdca6f3fd7e1827bbfededebedf997e7e3fb7badf9ea6f3fd7e182fb3fefefa2e57db7e583fbbecf7dc1e3bdb783e2fabebfe5e3e1e9b7b6f6d8bbaf49d563adb786e6febebf65a1e1e9b7b6f6da
end BB4.Search


namespace BB4.Shared
open BeaverBound BB4.Search

def opts (k : Key 4) (t : Option (Move 4)) : Nat :=
  column (2*k.1.val+k.2.val) / 2^(entryId t*80)

def aligned (b : Family) (i : Nat) (k : Key 4) (t : Option (Move 4)) : Bool :=
  !(opts k t).testBit i || permits b k t

def alignedFamily (i : Fin 80) : Bool :=
  match families[i.val]? with
  | none => false
  | some b => (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
      aligned b i.val (q,a) none && (moves 4).all fun m => aligned b i.val (q,a) (some m)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem alignment : (List.finRange 80).all alignedFamily = true := by decide +kernel

def goals : List (Key 4) := (List.finRange 4).flatMap fun q => (List.finRange 2).map fun a => (q,a)

theorem all_goals (k : Key 4) : k ∈ goals := by
  obtain ⟨q,a⟩ := k
  simp [goals]

def intersect (f : Key 4 → Nat) : List (Key 4) → Nat → Nat
  | [], b => b
  | k::ks, b => if b=0 then 0 else intersect f ks (b &&& f k)

theorem bit_intersect {f : Key 4 → Nat} {ks : List (Key 4)} {b i : Nat}
    (h : (intersect f ks b).testBit i = true) :
    b.testBit i = true ∧ ∀ k ∈ ks, (f k).testBit i = true := by
  induction ks generalizing b with
  | nil => exact ⟨h,by simp⟩
  | cons k ks ih =>
    by_cases hb : b=0
    · simp [intersect,hb] at h
    · obtain ⟨hh,tail⟩ := ih (by simpa only [intersect,hb,if_false] using h : (intersect f ks (b &&& f k)).testBit i = true)
      rw [Nat.testBit_and,Bool.and_eq_true_iff] at hh
      refine ⟨hh.1,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hh.2
      · exact tail j hj

def mask (tb : Program 4) : Nat := intersect (fun k => opts k (tb.get k)) goals (bits 80)

theorem mask_sound {tb : Program 4} (h : mask tb ≠ 0) : TreeBound 107 tb := by
  let i := (mask tb).log2
  have selected : (mask tb).testBit i = true := Nat.testBit_log2 h
  obtain ⟨hi,cols⟩ := bit_intersect selected
  have hi' : i<80 := by
    change (2^80-1 : Nat).testBit i = true at hi
    rw [Nat.testBit_two_pow_sub_one] at hi
    exact of_decide_eq_true hi
  have alignedAll := allFin alignment (⟨i,hi'⟩ : Fin 80)
  unfold alignedFamily at alignedAll
  cases hb : families[i]? with
  | none => simp [hb] at alignedAll
  | some b =>
    rw [hb] at alignedAll
    apply family_sound (List.all_eq_true.mp all_valid b (List.mem_of_getElem? hb))
    refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => ?_
    have ab := Bool.and_eq_true_iff.mp (allFin (allFin alignedAll q) a)
    have ha : aligned b i (q,a) (tb.get (q,a)) = true := by
      cases hm : tb.get (q,a) with
      | none => exact ab.1
      | some m => exact List.all_eq_true.mp ab.2 m (mem_moves m)
    have hc := cols (q,a) (all_goals _)
    simpa [aligned,hc] using ha

end BB4.Shared

/- Bit-packed, finite simulation for selecting a branching instruction. -/
namespace BB4.Packed
open BeaverBound

def side : List Symbol → Nat
  | [] => 0
  | a::xs => 2*side xs+a.val

theorem push_side (a : Symbol) (xs : List Symbol) :
    side (push a xs) = 2*side xs+a.val := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    rfl
  · rfl

theorem tail_side (xs : List Symbol) : side xs.tail = side xs / 2 := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [List.tail_cons, side]; have := a.isLt; omega

theorem head_side (xs : List Symbol) : xs.headI.val = side xs % 2 := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [List.headI_cons, side]; have := a.isLt; omega

def run (tb : Program 4) : Nat → Fin 4 → Nat → Symbol → Nat → Option (Key 4)
  | 0, _, _, _, _ => none
  | t+1, q, l, a, r =>
    match tb.get (q,a) with
    | none => some (q,a)
    | some m =>
      if m.left then
        run tb t m.state (l/2) ⟨l%2,Nat.mod_lt _ (by decide)⟩ (2*r+m.write.val)
      else
        run tb t m.state (2*l+m.write.val) ⟨r%2,Nat.mod_lt _ (by decide)⟩ (r/2)

theorem agrees (tb : Program 4) (fuel : Nat) (c : Position 4) :
    run tb fuel c.state (side c.ls) c.head (side c.rs) = firstMissing tb fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, firstMissing]
    cases h : tb.get (c.state,c.head) with
    | none => rfl
    | some m =>
      simp only

      rw [← ih]
      have hl : (⟨side c.ls%2,Nat.mod_lt _ (by decide)⟩ : Fin 2) = c.ls.headI :=
        Fin.ext (head_side c.ls).symm
      have hr : (⟨side c.rs%2,Nat.mod_lt _ (by decide)⟩ : Fin 2) = c.rs.headI :=
        Fin.ext (head_side c.rs).symm
      cases d : m.left <;> simp [Position.move,d,hl,hr,push_side,tail_side]

def missing (tb : Program 4) : Option (Key 4) := run tb 107 0 0 0 0

theorem missing_eq (tb : Program 4) : missing tb = firstMissing tb 107 (start 4) :=
  agrees tb 107 (start 4)

end BB4.Packed

/- Interchanging the two unnamed states transports every certificate. -/
namespace BB4.Sym
open BeaverBound

def label : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
def key (k : Key 4) : Key 4 := (label k.1,k.2)
def move (m : Move 4) : Move 4 := ⟨label m.state,m.write,m.left⟩
def program (tb : Program 4) : Program 4 := tb.map fun (k,v) => (key k,move v)

theorem key_inj {x y : Key 4} (h : key x = key y) : x = y := by
  have h₁ := congrArg (fun z : Key 4 => z.1) h
  have h₂ := congrArg (fun z : Key 4 => z.2) h
  exact Prod.ext (label.injective h₁) h₂

theorem get_program (tb : Program 4) (k : Key 4) :
    (program tb).get (key k) = (tb.get k).map move := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,m⟩ := x
    by_cases e : k = j
    · subst j
      simp [program,Program.get]
    · have h : key k ≠ key j := fun h => e (key_inj h)
      simpa [program,Program.get,e,h] using ih

theorem transport {M : MachineOf 4} {k : Key 4} {m : Move 4}
    (h : ongoing M k = some m) :
    ongoing (reindex M label false) (key k) = some (move m) := by
  have command := ongoing_command M k m h
  obtain ⟨q,a⟩ := k
  obtain ⟨s,w,d⟩ := m
  change M q a = (Move.mk s w d).command at command
  cases d <;> simp [ongoing, reindex, key, command, move, Move.command, orient]

theorem matchesReindexed {M : MachineOf 4} {tb : Program 4} (hm : Matches M tb) :
    Matches (reindex M label false) (program tb) := by
  rintro ⟨q,a⟩ m h
  let k : Key 4 := (label.symm q,a)
  have hk : key k = (q,a) := by simp [k,key]
  rw [← hk, get_program] at h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← hk]
  exact transport (hm _ _ hv)

theorem swapBound {tb : Program 4} (h : TreeBound 107 (program tb)) : TreeBound 107 tb := by
  intro M hm
  exact upper_of_reindex label (by decide) false (h _ (matchesReindexed hm))

theorem second (b w : Symbol) (d : Bool)
    (h : TreeBound (n := 4) 107 [((1,0),⟨2,w,d⟩),((0,0),⟨1,b,false⟩)]) :
    TreeBound (n := 4) 107 [((1,0),⟨3,w,d⟩),((0,0),⟨1,b,false⟩)] := by
  apply swapBound
  exact h

end BB4.Sym

/- Pack eight transition codes into a natural number for finite simulation. -/


namespace BB4.Matrix
open BeaverBound BB4.Search

abbrev Pair := Nat × Nat

def portion (w mat p : Nat) : Nat := mat / 2^(p*w) % 2^w

def unionRow (w p entries mat : Nat) : Nat := mat ||| (entries * 2^(p*w))

def choose (m : Pair) (a : Nat) : Nat := if a=0 then m.1 else m.2

def add (m : Pair) (w p a v : Nat) : Pair :=
  if a=0 then (unionRow w p v m.1,m.2) else (m.1,unionRow w p v m.2)

def product (w x y : Nat) : Nat :=
  let every := bits (w*w) / bits w
  (List.range w).foldl (fun acc k =>
    acc ||| (((x / 2^k) &&& every) * portion w y k)) 0

def initial (tb : Program 4) (d : TapeDFA) : Pair := Id.run do
  let halt := 4*d.size
  let w := halt+1
  let loop := unionRow w halt (1 <<< halt) 0
  let mut mat := (loop,loop)
  for q in List.finRange 4 do
    for a in List.finRange 2 do
      for l in List.range d.size do
        let p := q.val*d.size+l
        match tb.get (q,a) with
        | none => mat := add mat w p a.val (1 <<< halt)
        | some m =>
          if !m.left then
            let r := m.state.val*d.size+digit d l m.write.val
            mat := add mat w p a.val (1 <<< r)
  return mat

def extend (tb : Program 4) (d : TapeDFA) (prev : Pair) : Pair := Id.run do
  let w := 4*d.size+1
  let p00 := product w prev.1 prev.1
  let p01 := product w prev.1 prev.2
  let p10 := product w prev.2 prev.1
  let p11 := product w prev.2 prev.2
  let mut mat := prev
  for q in List.finRange 4 do
    for a in List.finRange 2 do
      if let some m := tb.get (q,a) then
        if m.left then
          let onZero := if m.write.val=0 then p00 else p01
          let one := if m.write.val=0 then p10 else p11
          for l in List.range d.size do
            let s := m.state.val*d.size+l
            let lo := q.val*d.size+digit d l 0
            let hi := q.val*d.size+digit d l 1
            mat := add mat w lo a.val (portion w onZero s)
            mat := add mat w hi a.val (portion w one s)
  return mat

def follow (w mat : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, s, acc =>
    if s=0 then acc else
      let i := s.log2
      follow w mat fuel (s - 2^i) (acc ||| portion w mat i)

def blank (w mat : Nat) : Nat → Nat → Nat → Nat
  | 0, _, seen => seen
  | fuel+1, fresh, seen =>
    if fresh=0 || decide (seen / 2^(w-1) % 2 = 1) then seen else
      let more := follow w mat w fresh 0
      let next := more ||| seen
      blank w mat fuel (next - seen) next

def close (tb : Program 4) (d : TapeDFA) : Nat → Pair → Pair × Nat
  | 0, m => (m,blank (4*d.size+1) m.1 (4*d.size+1) 1 1)
  | n+1, m =>
    let w := 4*d.size+1
    let b := blank w m.1 w 1 1
    if decide (b / 2^(w-1) % 2 = 1) then (m,b) else
      let next := extend tb d m
      if next.1 == m.1 && next.2 == m.2 then (m,b) else close tb d n next

def interleave (w : Nat) (m : Pair) : Nat :=
  (List.range w).foldl (fun out p =>
    out + (portion w m.1 p + portion w m.2 p * 2^w) * 2^(2*p*w)) 0

def certificate (tb : Program 4) (r : Reader) : Certificate 4 :=
  let table := if r.1 then tb.flip else tb
  let d := r.2
  let w := 4*d.size+1
  let (mat,b) := close table d (2*w*w) (initial table d)
  ⟨r.1,d,interleave w mat,b⟩

end BB4.Matrix


namespace BB4.Sparse
open BeaverBound BB4.Search

def selected (get : Nat → Nat) (allowed : Nat) : Nat → Nat → Bool
  | 0, sources => sources == 0
  | n+1, sources =>
    if sources = 0 then true else
      let i := sources.log2
      let r := get i
      (r &&& allowed) == r && selected get allowed n (sources ^^^ (1 <<< i))

theorem selected_sound {get : Nat → Nat} {allowed n sources : Nat}
    (h : selected get allowed n sources = true) {i : Nat}
    (hi : sources.testBit i = true) : ((get i &&& allowed) == get i) = true := by
  induction n generalizing sources with
  | zero =>
    have hs : sources = 0 := beq_iff_eq.mp h
    simp [hs] at hi
  | succ n ih =>
    by_cases hs : sources = 0
    · simp [hs] at hi
    · simp only [selected,hs,if_false,Bool.and_eq_true_iff] at h
      by_cases e : sources.log2 = i
      · simpa [e] using h.1
      · apply ih h.2
        simp [Nat.testBit_xor,Nat.one_shiftLeft,e,hi]

def raw (c : Certificate 4) (a : Symbol) (p : Nat) : Nat :=
  let stop := 4*c.dfa.size
  if p = stop then 1 <<< stop else row (stop+1) c.edges p a.val

theorem raw_node (c : Certificate 4) (a : Symbol) (p : Node c) :
    raw c a (nodeId c p) = edgeRow c p a := by
  cases p with
  | none => simp [raw,nodeId,edgeRow,Nat.one_shiftLeft]
  | some x =>
    obtain ⟨q,l⟩ := x
    have hq : q.val ≤ 3 := by omega
    have hd := Nat.mul_le_mul_right c.dfa.size hq
    have h : q.val*c.dfa.size+l.val ≠ 4*c.dfa.size := by have := l.isLt; omega
    simp [raw,edgeRow,nodeId,h]

def blank (c : Certificate 4) : Bool :=
  c.onBlank (some (0,0)) && !c.onBlank none &&
    selected (raw c 0) c.blankReach (4*c.dfa.size+1) c.blankReach

theorem blank_sound {c : Certificate 4} (h : blank c = true) : rowBlank c = true := by
  obtain ⟨ab,cl⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ab,List.all_eq_true.mpr fun p _ => ?_⟩
  split
  · rename_i hp
    rw [← raw_node]
    exact selected_sound cl (by simpa only [Certificate.onBlank, Nat.testBit_eq_decide_div_mod_eq] using hp)
  · rfl

def atCmd (tb : Program 4) (c : Certificate 4) (q : Fin 4) (a : Symbol) : Bool :=
  match tb.get (q,a) with
  | none => (List.finRange c.dfa.size).all fun l => c.edge (some (q,l)) a none
  | some m => if m.left then
      (List.finRange c.dfa.size).all fun l => (List.finRange 2).all fun b =>
        let pRow := edgeRow c (some (q,c.dfa.next b l)) a
        let sRow := edgeRow c (some (m.state,l)) b
        selected (raw c m.write) pRow (4*c.dfa.size+1) sRow
    else (List.finRange c.dfa.size).all fun l =>
      c.edge (some (q,l)) a (some (m.state,c.dfa.next m.write l))

theorem atCmd_sound {tb : Program 4} {c : Certificate 4} {q : Fin 4} {a : Symbol}
    (h : atCmd tb c q a = true) : rowAt tb c q a = true := by
  unfold atCmd at h
  unfold rowAt
  cases hm : tb.get (q,a) with
  | none => simpa [hm] using h
  | some m =>
    rw [hm] at h
    cases hd : m.left with
    | false => simpa [hd] using h
    | true =>
      simp only [hd,if_true] at h ⊢
      refine List.all_eq_true.mpr fun l _ => List.all_eq_true.mpr fun b _ =>
        List.all_eq_true.mpr fun s _ => ?_
      split
      · rename_i hs
        have hb := (edgeRow_bit c (some (m.state,l)) b s).trans hs
        have hh := selected_sound (allFin (allFin h l) b) hb
        simpa only [raw_node] using hh
      · rfl

end BB4.Sparse


namespace BB4.Search
open BeaverBound

def swapLabel (q : Fin 4) : Fin 4 := if q = 2 then 3 else if q = 3 then 2 else q

def machineKey (tb : Program 4) (swap : Bool) : Nat := Id.run do
  let mut key := 0
  let f := fun q => if swap then swapLabel q else q
  for q in List.finRange 4 do
    for a in List.finRange 2 do
      let entry := match tb.get (f q,a) with
        | none => 16
        | some m => 4*(f m.state).val+2*m.write.val+(if m.left then 1 else 0)
      key := 17*key+entry
  return key

def mix64 (z : Nat) : Nat :=
  let x := z % 2^64
  let y := ((x ^^^ (x / 2^30))*0xbf58476d1ce4e5b9) % 2^64
  let w := ((y ^^^ (y / 2^27))*0x94d049bb133111eb) % 2^64
  w ^^^ (w / 2^31)
end BB4.Search
namespace BB4.Search
open BeaverBound
theorem packed_branch {tb : Program 4} {k : Key 4} (h : BB4.Packed.missing tb = some k)
    (children : ∀ m, TreeBound 107 ((k,m)::tb)) : TreeBound 107 tb :=
  branch_bound ((BB4.Packed.missing_eq tb).symm.trans h) children

end BB4.Search


namespace BB4.Sym
open BeaverBound

end BB4.Sym

/- Normalize the branching key before applying the recursively checked claims. -/

/- A finite tape prefix with an arbitrary left tail and a blank right tail.
The guarded-period criterion is adapted from @hyprspacecoyote's BB4.R2 checker. -/
namespace BB4.Guard
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo C14H2 BeaverBound

structure Block where
  state : Fin 4
  near : List Symbol
  head : Symbol
  fixed : List Symbol
  deriving DecidableEq

def step (tb : Program 4) (c : Block) : Option Block := do
  let m ← tb.get (c.state,c.head)
  if m.left then
    let b::bs := c.near | none
    return ⟨m.state,bs,b,push m.write c.fixed⟩
  else return ⟨m.state,m.write::c.near,c.fixed.headI,c.fixed.tail⟩

section
variable (M0 : ZFCModel)

def I (p : M0.V) := M0.mem p (intSetV M0)
def TapeOK (g : M0.V) := M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2))
def cell (g p : M0.V) (b : Symbol) := zfcAppV M0 g p = vnNatV M0 b.val

def leftAt (g : M0.V) : List Symbol → M0.V → Prop
  | [], _ => True
  | b::xs, p => cell M0 g p b ∧ leftAt g xs (intPredV M0 p)

def rightAt (g : M0.V) : List Symbol → M0.V → Prop
  | [], p => ∀ u, I M0 u → intLeV M0 p u → cell M0 g u 0
  | b::xs, p => cell M0 g p b ∧ rightAt g xs (intSuccV M0 p)

theorem empty_pop {g p : M0.V} (hp : I M0 p) :
    rightAt M0 g [] p ↔ cell M0 g p 0 ∧ rightAt M0 g [] (intSuccV M0 p) := by
  constructor
  · intro h
    refine ⟨h p hp (Or.inl rfl),?_⟩
    intro u hu hsu
    exact h u hu (Or.inr ((intLtV_iff_intLeV_intSuccV M0 hp hu).mpr hsu))
  · rintro ⟨h0,h⟩ u hu (rfl|hlt)
    · exact h0
    · exact h u hu ((intLtV_iff_intLeV_intSuccV M0 hp hu).mp hlt)

theorem right_pop {g p : M0.V} (hp : I M0 p) (rs : List Symbol) :
    rightAt M0 g rs p ↔ cell M0 g p rs.headI ∧ rightAt M0 g rs.tail (intSuccV M0 p) := by
  cases rs with
  | nil => exact empty_pop M0 hp
  | cons b rs => rfl

theorem right_push {g p : M0.V} (hp : I M0 p) (w : Symbol) (rs : List Symbol) :
    rightAt M0 g (push w rs) p ↔ cell M0 g p w ∧ rightAt M0 g rs (intSuccV M0 p) := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    exact empty_pop M0 hp
  · rfl

theorem left_congr {g t p : M0.V} (hp : I M0 p) (xs : List Symbol)
    (hg : ∀ u, I M0 u → intLeV M0 u p → zfcAppV M0 g u = zfcAppV M0 t u) :
    leftAt M0 g xs p → leftAt M0 t xs p := by
  induction xs generalizing p with
  | nil => exact id
  | cons b xs ih =>
    rintro ⟨hc,ht⟩
    refine ⟨(hg p hp (Or.inl rfl)).symm.trans hc,ih (intPredV_mem M0 hp) ?_ ht⟩
    intro u hu h
    rcases h with rfl|hl
    · exact hg _ hu (Or.inr (intLtV_intPredV_self M0 hp))
    · exact hg _ hu (Or.inr (intLtV_trans M0 hu (intPredV_mem M0 hp) hp hl (intLtV_intPredV_self M0 hp)))

theorem right_congr {g t p : M0.V} (hp : I M0 p) (xs : List Symbol)
    (hg : ∀ u, I M0 u → intLeV M0 p u → zfcAppV M0 g u = zfcAppV M0 t u) :
    rightAt M0 g xs p → rightAt M0 t xs p := by
  induction xs generalizing p with
  | nil =>
    intro h u hu le
    exact (hg u hu le).symm.trans (h u hu le)
  | cons b xs ih =>
    rintro ⟨hc,ht⟩
    refine ⟨(hg p hp (Or.inl rfl)).symm.trans hc,ih (intSuccV_mem M0 hp) ?_ ht⟩
    intro u hu h
    exact hg _ hu (Or.inr ((intLtV_iff_intLeV_intSuccV M0 hp hu).mpr h))

def describes (c : Block) (z : M0.V) : Prop :=
  ∃ p g, I M0 p ∧ TapeOK M0 g ∧
    z = kpairV M0 (vnNatV M0 c.state.val) (kpairV M0 p g) ∧
    cell M0 g p c.head ∧ leftAt M0 g c.near (intPredV M0 p) ∧ rightAt M0 g c.fixed (intSuccV M0 p)

theorem describes_step {M : MachineOf 4} {tb : Program 4} (hm : Matches M tb)
    {c d : Block} {z : M0.V} (he : step tb c = some d) (hc : describes M0 c z) :
    describes M0 d (zfcAppV M0 (nextStepV M0 M) z) := by
  obtain ⟨p,g,hp,hg,rfl,hread,hl,hr⟩ := hc
  cases hcmd : tb.get (c.state,c.head) with
  | none => simp [step,hcmd] at he
  | some m =>
    let fn := updateTapeV M0 g p (vnNatV M0 m.write.val)
    have vf := vnNatV_lt_mem M0 m.write.isLt
    have funOK : TapeOK M0 fn := updateTapeV_mem_funs M0 hg hp vf
    have wr : cell M0 fn p m.write := by
      unfold cell fn
      rw [updateTapeV_app M0 hg hp vf hp,if_pos rfl]
    have unchanged {u : M0.V} (hu : I M0 u) (ne : u ≠ p) : zfcAppV M0 g u = zfcAppV M0 fn u := by
      simp [fn,updateTapeV_app M0 hg hp vf hu,ne]
    have leftSafe : leftAt M0 fn c.near (intPredV M0 p) := by
      apply left_congr M0 (intPredV_mem M0 hp) _ _ hl
      intro u hu le
      apply unchanged hu
      rintro rfl
      rcases le with eq|lt
      · have hlt := intLtV_intPredV_self M0 hu
        rw [← eq] at hlt
        exact intLtV_irrefl M0 u hlt
      · exact intLtV_asymm M0 lt (intLtV_intPredV_self M0 hu)
    have rightSafe : rightAt M0 fn c.fixed (intSuccV M0 p) := by
      apply right_congr M0 (intSuccV_mem M0 hp) _ _ hr
      intro u hu le
      apply unchanged hu
      rintro rfl
      exact intLtV_irrefl M0 u ((intLtV_iff_intLeV_intSuccV M0 hu hu).mpr le)
    rw [zfcAppV_nextStepV_cfg M0 M c.state.val (Nat.lt_succ_of_lt c.state.isLt) p g hp hg c.head.val c.head.isLt hread,
      transLookup_of_ongoing (hm _ _ hcmd)]
    cases hd : m.left with
    | false =>
      have eq : d = ⟨m.state,m.write::c.near,c.fixed.headI,c.fixed.tail⟩ := by simpa [step,hcmd,hd] using he.symm
      subst d
      obtain ⟨hhead,htail⟩ := (right_pop M0 (intSuccV_mem M0 hp) c.fixed).mp rightSafe
      refine ⟨intSuccV M0 p,fn,intSuccV_mem M0 hp,funOK,by simp [fn],hhead,?_,htail⟩
      rw [intPredV_intSuccV M0 hp]
      exact ⟨wr,leftSafe⟩
    | true =>
      cases es : c.near with
      | nil => simp [step,hcmd,hd,es] at he
      | cons b bs =>
        have eq : d = ⟨m.state,bs,b,push m.write c.fixed⟩ := by simpa [step,hcmd,hd,es] using he.symm
        subst d
        rw [es] at leftSafe
        obtain ⟨hhead,htail⟩ := leftSafe
        refine ⟨intPredV M0 p,fn,intPredV_mem M0 hp,funOK,by simp [fn],hhead,htail,?_⟩
        rw [intSuccV_intPredV M0 hp]
        exact (right_push M0 hp m.write c.fixed).mpr ⟨wr,rightSafe⟩

end
end BB4.Guard

/- Represent guarded tape patterns as sets in each model of ZFC. -/
namespace BB4.Guard
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo C14H2 BeaverBound
open scoped Classical

def rel2 {n : Nat} (p : SetTheorySemisentence 2) (x y : Fin n) : SetTheorySemiproposition n :=
  Rew.subst ![#x,#y] ▹ Rewriting.emb p

theorem eval_rel2 (M0 : ZFCModel) {n : Nat} (e : Fin n → M0.V) (v : Nat → M0.V)
    (p : SetTheorySemisentence 2) (x y : Fin n) :
    evalM M0.mem e v (rel2 p x y) ↔ mEv M0 ![e x,e y] p := by
  change evalM M0.mem e v ((Rewriting.emb p) ⇜ ![#x,#y]) ↔ _
  rw [evalM_subst,evalM_emb]
  apply evalRaw_congr Eq M0.mem p _ rfl
  funext i
  fin_cases i <;> rfl

def nextF {n : Nat} (left : Bool) (p u : Fin n) : SetTheorySemiproposition n :=
  if left then rel2 Constant14.integerSucc.dfn p u else rel2 Constant14.integerSucc.dfn u p

noncomputable def neighbor (M0 : ZFCModel) (left : Bool) (p : M0.V) :=
  if left then intPredV M0 p else intSuccV M0 p

theorem neighbor_int (M0 : ZFCModel) {p : M0.V} (hp : I M0 p) (b : Bool) : I M0 (neighbor M0 b p) := by
  cases b
  · exact intSuccV_mem M0 hp
  · exact intPredV_mem M0 hp

theorem eval_nextF (M0 : ZFCModel) {n : Nat} (e : Fin n → M0.V) (v : Nat → M0.V)
    (b : Bool) (p u : Fin n) (hp : I M0 (e p)) (hu : I M0 (e u)) :
    evalM M0.mem e v (nextF b p u) ↔ e u = neighbor M0 b (e p) := by
  cases b with
  | false => exact (eval_rel2 M0 e v _ u p).trans (ev_integerSucc_iff M0 hp _)
  | true =>
    rw [nextF,if_pos rfl,eval_rel2,ev_integerSucc_iff M0 hu]
    constructor
    · intro h
      rw [h]
      exact (intPredV_intSuccV M0 hu).symm
    · intro h
      simp only [neighbor,if_true] at h
      rw [h,intSuccV_intPredV M0 hp]

def sideF (left : Bool) : List Symbol → {n : Nat} → Fin n → Fin n → SetTheorySemiproposition n
  | [], _, p, g =>
    if left then ⊤ else Semiformula.ballMem (&0)
      ((Semiformula.rel Language.Set.Rel.eq ![#(p.succ),#0] ⋎ rel2 intLtFormula p.succ 0) 🡒 appEqNum g.succ 0 0)
  | b::xs, _, p,g =>
    appEqNum g p b.val ⋏ Semiformula.bexsMem (&0)
      (nextF left p.succ 0 ⋏ sideF left xs 0 g.succ)

def fromF {n : Nat} (left : Bool) (xs : List Symbol) (p g : Fin n) : SetTheorySemiproposition n :=
  Semiformula.bexsMem (&0) (nextF left p.succ 0 ⋏ sideF left xs 0 g.succ)

def sideAt (M0 : ZFCModel) (b : Bool) (g : M0.V) (xs : List Symbol) (p : M0.V) : Prop :=
  if b then leftAt M0 g xs p else rightAt M0 g xs p

theorem eval_side (M0 : ZFCModel) (left : Bool) (xs : List Symbol) {n : Nat} (e : Fin n → M0.V)
    (v : Nat → M0.V) (v0 : v 0 = intSetV M0) (p g : Fin n) (hp : I M0 (e p)) :
    evalM M0.mem e v (sideF left xs p g) ↔ sideAt M0 left (e g) xs (e p) := by
  induction xs generalizing n with
  | nil =>
    cases left with
    | true => exact evalM_top e v
    | false =>
      simp only [sideF,Bool.false_eq_true,if_false]
      rw [evalM_ballMem]
      change (∀ u, M0.mem u (v 0) → _) ↔ _
      rw [v0]
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rw [evalM_imp,evalM_or,eval_rel2,ev_intLt,evalM_appEqNum]
      rfl
  | cons b xs ih =>
    simp only [sideF]
    rw [evalM_and,evalM_appEqNum,evalM_bexsMem]
    have inner : (∃ u, M0.mem u (v 0) ∧ evalM M0.mem (u :> e) v (nextF left p.succ 0 ⋏ sideF left xs 0 g.succ)) ↔
        sideAt M0 left (e g) xs (neighbor M0 left (e p)) := by
      rw [v0]
      constructor
      · rintro ⟨u,hu,h⟩
        obtain ⟨hn,hs⟩ := (evalM_and _ _ _ _).mp h
        have hnu := (eval_nextF M0 (u :> e) v left p.succ 0 hp hu).mp hn
        change u = neighbor M0 left (e p) at hnu
        subst u
        exact (ih (_ :> e) 0 g.succ hu).mp hs
      · intro h
        let u := neighbor M0 left (e p)
        have hu := neighbor_int M0 hp left
        refine ⟨u,hu,(evalM_and _ _ _ _).mpr ⟨(eval_nextF M0 (u :> e) v left p.succ 0 hp hu).mpr rfl,?_⟩⟩
        exact (ih (u :> e) 0 g.succ hu).mpr h
    refine (and_congr Iff.rfl inner).trans ?_
    cases left <;> rfl

theorem eval_from (M0 : ZFCModel) {n : Nat} (e : Fin n → M0.V) (v : Nat → M0.V)
    (v0 : v 0 = intSetV M0) (b : Bool) (xs : List Symbol) (p g : Fin n) (hp : I M0 (e p)) :
    evalM M0.mem e v (fromF b xs p g) ↔ sideAt M0 b (e g) xs (neighbor M0 b (e p)) := by
  unfold fromF
  rw [evalM_bexsMem]
  change (∃ u, M0.mem u (v 0) ∧ _) ↔ _
  rw [v0]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨hn,hs⟩ := (evalM_and _ _ _ _).mp h
    have hnu := (eval_nextF M0 (u :> e) v b p.succ 0 hp hu).mp hn
    change u = neighbor M0 b (e p) at hnu
    subst u
    exact (eval_side M0 b xs (_ :> e) v v0 0 g.succ hu).mp hs
  · intro h
    let u := neighbor M0 b (e p)
    have hu := neighbor_int M0 hp b
    refine ⟨u,hu,(evalM_and _ _ _ _).mpr ⟨(eval_nextF M0 (u :> e) v b p.succ 0 hp hu).mpr rfl,?_⟩⟩
    exact (eval_side M0 b xs (u :> e) v v0 0 g.succ hu).mpr h

def tupleF {m : Nat} (z q p g : Fin m) : SetTheorySemiproposition m :=
  ∃¹ ((Rew.subst ![#0,#(p.succ),#(g.succ)] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
      (Rew.subst ![#(z.succ),#(q.succ),#0] ▹ Rewriting.emb SetTheory.kpair.dfn))

theorem eval_tupleF (M0 : ZFCModel) {m : Nat} (e : Fin m → M0.V) (v : Nat → M0.V) (z q p g : Fin m) :
    evalM M0.mem e v (tupleF z q p g) ↔ e z = kpairV M0 (e q) (kpairV M0 (e p) (e g)) :=
  evalM_kpair3 M0 e v z q p g

def form (c : Block) : SetTheorySemiproposition 1 :=
  ∃¹ (Semiformula.bexsMem (&0) (Semiformula.bexsMem (&1)
    (tupleF 3 2 1 0 ⋏
     bvarEqNum 2 c.state.val ⋏ appEqNum 0 1 c.head.val ⋏
     fromF true c.near 1 0 ⋏ fromF false c.fixed 1 0)))

theorem modelSet (M0 : ZFCModel) (c : Block) : ∃ A : M0.V, ∀ z, M0.mem z A ↔ describes M0 c z := by
  let F := funsV M0 (intSetV M0) (vnNatV M0 2)
  let v : Nat → M0.V := fun i => if i=0 then intSetV M0 else F
  obtain ⟨A,hA⟩ := sepV M0 (cfgSetV M0 5) (form c) v
  refine ⟨A,fun z => ?_⟩
  rw [hA]
  have sem : evalM M0.mem ![z] v (form c) ↔ describes M0 c z := by
    unfold form
    rw [evalM_exs]
    constructor
    · rintro ⟨q,h⟩
      obtain ⟨p,hp,h⟩ := (evalM_bexsMem _ _ _ _).mp h
      obtain ⟨g,hg,h⟩ := (evalM_bexsMem _ _ _ _).mp h
      let e := g :> p :> q :> ![z]
      rw [evalM_and,eval_tupleF,evalM_and,evalM_bvarEqNum,evalM_and,evalM_appEqNum,evalM_and,
        eval_from M0 e v rfl _ _ 1 0 hp,eval_from M0 e v rfl _ _ 1 0 hp] at h
      change z = kpairV M0 q (kpairV M0 p g) ∧ q = vnNatV M0 c.state.val ∧ _ at h
      obtain ⟨eq,rfl,ha,hl,hr⟩ := h
      exact ⟨p,g,hp,hg,eq,ha,hl,hr⟩
    · rintro ⟨p,g,hp,hg,eq,ha,hl,hr⟩
      let q := vnNatV M0 c.state.val
      let e := g :> p :> q :> ![z]
      refine ⟨q,(evalM_bexsMem _ _ _ _).mpr ⟨p,hp,(evalM_bexsMem _ _ _ _).mpr ⟨g,hg,?_⟩⟩⟩
      rw [evalM_and,eval_tupleF,evalM_and,evalM_bvarEqNum,evalM_and,evalM_appEqNum,evalM_and,
        eval_from M0 e v rfl _ _ 1 0 hp,eval_from M0 e v rfl _ _ 1 0 hp]
      exact ⟨eq,rfl,ha,hl,hr⟩
  rw [sem]
  refine and_iff_right_of_imp ?_
  rintro ⟨p,g,hp,hg,rfl,_⟩
  exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt c.state.isLt),
    (kpairV_mem_prodV M0).mpr ⟨hp,hg⟩⟩

end BB4.Guard

/- Join a finite initial run to a guarded segment whose final pattern implies its initial pattern. -/
namespace BB4.Guard
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo C14H2 BeaverBound
open scoped Classical

def iterate (tb : Program 4) : Nat → Block → Option Block
  | 0,c => some c
  | n+1,c => (step tb c).bind (iterate tb n)

def initial (n : Nat) : Block := ⟨0,List.replicate n 0,0,[]⟩

def weaken (c : Block) (k : Nat) : Block := {c with near := c.near.take k}

def returns (tb : Program 4) (i p k : Nat) : Bool :=
  if p=0 then false else
  match iterate tb i (initial (i+p)) with
  | none => false
  | some reached =>
    let base := weaken reached k
    match iterate tb p base with
    | none => false
    | some dst => decide (weaken dst base.near.length = base)

section
variable (M0 : ZFCModel)

theorem startOK (M : MachineOf 4) (n : Nat) : describes M0 (initial n) (simCfgV M0 M 0) := by
  let p := encodeIntV M0 0
  have hp : I M0 p := encodeIntV_mem M0 0
  have leftBlank (u : M0.V) (hu : I M0 u) (k : Nat) : leftAt M0 (emptyTapeV M0) (List.replicate k 0) u := by
    induction k generalizing u with
    | zero => trivial
    | succ k ih =>
      rw [List.replicate_succ]
      exact ⟨emptyTapeV_app M0 hu, ih _ (intPredV_mem M0 hu)⟩
  refine ⟨p,emptyTapeV M0,hp,emptyTapeV_mem_funs M0,rfl,emptyTapeV_app M0 hp,
    leftBlank _ (intPredV_mem M0 hp) n,?_⟩
  intro u hu _
  exact emptyTapeV_app M0 hu

theorem weaker {c : Block} {z : M0.V} (h : describes M0 c z) (n : Nat) :
    describes M0 (weaken c n) z := by
  obtain ⟨p,g,hp,hg,eq,ha,hl,hr⟩ := h
  refine ⟨p,g,hp,hg,eq,ha,?_,hr⟩
  have take (xs : List Symbol) (u : M0.V) (k : Nat) (hxs : leftAt M0 g xs u) :
      leftAt M0 g (xs.take k) u := by
    induction k generalizing xs u with
    | zero => trivial
    | succ k ih =>
      cases xs with
      | nil => trivial
      | cons b bs => exact ⟨hxs.1,ih _ _ hxs.2⟩
  exact take _ _ _ hl

theorem alive {c : Block} {z : M0.V} (h : describes M0 c z) :
    pi1V M0 z ≠ vnNatV M0 4 := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  rw [pi1V_kpairV]
  exact fun eq => (Nat.ne_of_lt c.state.isLt) (vnNatV_inj M0 eq)

def Segment (M : MachineOf 4) (c d : Block) (s : M0.V) : Prop :=
  (∀ z, describes M0 c z → M0.mem z s) ∧
  (∀ z, M0.mem z s → M0.mem (zfcAppV M0 (nextStepV M0 M) z) s ∨ describes M0 d (zfcAppV M0 (nextStepV M0 M) z)) ∧
  (∀ z, M0.mem z s → pi1V M0 z ≠ vnNatV M0 4)

theorem segment_of_run {M : MachineOf 4} {tb : Program 4} (hm : Matches M tb)
    {c d : Block} (p : Nat) (h : iterate tb (p+1) c = some d) :
    ∃ s, Segment M0 M c d s := by
  induction p generalizing c with
  | zero =>
    obtain ⟨A,hA⟩ := modelSet M0 c
    have ht : step tb c = some d := by simpa [iterate] using h
    exact ⟨A,fun z hz => (hA z).mpr hz,fun z hz => Or.inr (describes_step M0 hm ht ((hA z).mp hz)),fun z hz => alive M0 ((hA z).mp hz)⟩
  | succ p ih =>
    obtain ⟨A,hA⟩ := modelSet M0 c
    cases e : step tb c with
    | none => simp [iterate,e] at h
    | some next =>
      have ht : iterate tb (p+1) next = some d := by simpa only [iterate,e,Option.bind_some] using h
      obtain ⟨T,h0,hstep,halive⟩ := ih ht
      refine ⟨unionV M0 A T,fun z hz => (mem_unionV M0).mpr (Or.inl ((hA z).mpr hz)),?_,?_⟩
      · intro z hz
        rcases (mem_unionV M0).mp hz with ha|ht
        · exact Or.inl ((mem_unionV M0).mpr (Or.inr (h0 _ (describes_step M0 hm e ((hA z).mp ha)))))
        · exact (hstep _ ht).imp_left fun h => (mem_unionV M0).mpr (Or.inr h)
      · intro z hz
        rcases (mem_unionV M0).mp hz with ha|ht
        · exact alive M0 ((hA z).mp ha)
        · exact halive _ ht

theorem loopInvariant {M : MachineOf 4} {tb : Program 4} (hm : Matches M tb) {i p k : Nat}
    (h : returns tb i p k = true) : HasNonHaltingInvariant M0 M := by
  cases p with
  | zero => simp [returns] at h
  | succ p =>
    cases hc : iterate tb i (initial (i+(p+1))) with
    | none => simp [returns,hc] at h
    | some c =>
      let base := weaken c k
      cases hd : iterate tb (p+1) base with
      | none =>
        dsimp only [base] at hd
        simp [returns,hc,hd] at h
      | some d =>
        dsimp only [base] at hd
        have eq : weaken d base.near.length = base := by simpa [returns,hc,hd,base] using h
        obtain ⟨T,t0,ts,ta⟩ := segment_of_run M0 hm p hd
        have tclosed z (hz : M0.mem z T) : M0.mem (zfcAppV M0 (nextStepV M0 M) z) T := by
          rcases ts _ hz with he|he
          · exact he
          · apply t0
            change describes M0 base _
            rw [← eq]
            exact weaker M0 he _
        cases i with
        | zero =>
          have hi : initial (p+1) = c := by simpa [iterate] using hc
          refine ⟨T,t0 _ (weaker M0 (hi ▸ startOK M0 M (p+1)) k),tclosed,ta⟩
        | succ i =>
          obtain ⟨P,p0,ps,pa⟩ := segment_of_run M0 hm i hc
          refine ⟨unionV M0 P T,(mem_unionV M0).mpr (Or.inl (p0 _ (startOK M0 M _))),?_,?_⟩
          · intro z hz
            rcases (mem_unionV M0).mp hz with hp|ht
            · rcases ps _ hp with hx|hx
              · exact (mem_unionV M0).mpr (Or.inl hx)
              · exact (mem_unionV M0).mpr (Or.inr (t0 _ (weaker M0 hx k)))
            · exact (mem_unionV M0).mpr (Or.inr (tclosed _ ht))
          · intro z hz
            exact ((mem_unionV M0).mp hz).elim (pa _) (ta _)

end
end BB4.Guard

/- Explicit certified automata for machines with large tape readers. -/
namespace BB4.EfficientFamily
open BeaverBound BB4.Search
def allowed (b : Family) (q : Fin 4) (a : Symbol) (v : Option (Move 4)) :=
  let t := singletonTable (q,a) v
  !permits b (q,a) v || BB4.Sparse.atCmd (if b.cert.mirror then t.flip else t) b.cert q a
def valid (b : Family) :=
  BB4.Sparse.blank b.cert && (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    allowed b q a none && (moves 4).all fun m => allowed b q a (some m)
theorem allowed_ok {b : Family} {q : Fin 4} {a : Symbol} {v : Option (Move 4)} (h : allowed b q a v = true) :
    allowedCheck b q a v = true := by
  rcases Bool.or_eq_true_iff.mp h with left | right
  · exact Bool.or_eq_true_iff.mpr (Or.inl left)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (BB4.Sparse.atCmd_sound right))
theorem sound {b : Family} (h : valid b = true) : validFamily b = true := by
  obtain ⟨blank,valid⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨BB4.Sparse.blank_sound blank,List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun a ha => ?_⟩
  obtain ⟨zero,more⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp valid q hq) a ha)
  exact Bool.and_eq_true_iff.mpr ⟨allowed_ok zero,List.all_eq_true.mpr fun m hm => allowed_ok (List.all_eq_true.mp more m hm)⟩
end BB4.EfficientFamily
namespace BB4.GuardWide
open BeaverBound BB4.Search
def unfoldRows : Nat → Nat → Nat → Nat
  | 0, _, out => out
  | fuel+1, stream, out =>
    let tag := stream % 4
    let width := 8*(stream/4%256+1)
    let base := 2^width
    let tail := stream / 1024
    if tag=0 then unfoldRows fuel (tail/base) (out*base + tail%base)
    else if tag=1 then
      let offset := 8*((tail%8192)-(stream/4%256+1))
      unfoldRows fuel (tail/8192) (out*base + out/2^offset%base)
    else unfoldRows fuel tail (out*base + (if tag=3 then base-1 else 0))

def large0 : Family := ⟨0x2200020000100000100100001000040,⟨false,⟨19,0x177ec123802e122435d6e3f96602ed3e36677185e99⟩,unfoldRows 133 0x18800013388a2330940cc18829c4100e01a0510840a0168474490e20820a20d41463a87144100801a0a21b43701883941903a8620510f40260882f41501c8620420a47d01287301d02f05a1230f407c0683443d02f81a04a08422c1c86542d0330ca0b20547f21c8dd02d0ad03a0350740a01a80dc1103d8ca0a21a46b01a834c5101b03235d0d43061c82883107985a0e008403614804c1d03903a1010a403e148084290b501a2b50f459e1881cc1514a8620e10740840e80843dd000042000600004440803d6108acc2d0330420a21e40181283ccc910804a05128428c2682884d0289920a31d40a23a811c250660a200a0941ea2881484905b05200a0940cc1282b42900584a0510a41321084742502805a0280940f622823c2905185209912414620818035010002605105202808406a1e818035010001e200001200982a170200003d07401412844040000a42109840000b80400049000009a00000882000089a000084000c0000888200181000 0,0x20020040084000208001⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem large0_ok : validFamily large0 = true := by
  apply BB4.EfficientFamily.sound
  decide +kernel
def large1 : Family := ⟨0x8000000100020000820000100004000040,⟨false,⟨32,0xec7cb045ac02dd1661954d2e4786cdd996ba4c8ddcaaae076d9a32dd1a59dbaddd19758f270885bddf⟩,unfoldRows 214 0xd84507009a36414408a188118812288da81b1c41301889984950a11202b204274188ff8750110aa1d40c42163e8198510851120660a41262882148901c04a75c15410a42808c2902386a0852940f4148324450a008283f1f43722487d88d01b8628a32041082683702d15f90a0e914406a16896c5106e85a0501443a64280d82d47710210c1343082cc0545080291412001840018500301c5a081010b3d408a428118990418ea31e2145e61094885918f1124f40847f22a88590512c90a0852240cc3c8214890858fa0852240463e8214850a710a18f2042de42818c7d04310204221414c3e86d4310f10a208521414e1682c04d01a86a12313406e2088703901b06a0b41440b81681c45108686205c0744fc288c44710338aa27613410a408e98210db89231e3140ea1a80d44d0d88ba0220643a82a80802d10287a0e00f42aa2486104104306a13f12408a2a81484511303a01b10410a4484f43905d08a1b31542141481184d02e85a2f0214290858b209707448c348214290490820d90b405830900000521840c82081b03d042882033174086108214710ac8a20960c44c61e8e7c410ac85a0191443bc208f843d06a022041084071682000101514200a45048006100043c0383bc068298210850fa08000fc01040202147d00010102143c80780d18f1f2040000c2993e6000002810a3a820000851f480000184283c80800085404010004042a020020020215010400010a7e85380d0c79ea16f03410a3a818c0d0428e208603410a3882040d0428ea0a603410a3c900000853e40c00682147103804001b8080001810001c8200002840001b8800002900001ba0000 0,0x1000040440500101101400000401⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem large1_ok : validFamily large1 = true := by
  apply BB4.EfficientFamily.sound
  decide +kernel
def largeCases : List Family := [large0, large1]
theorem largeOK : largeCases.all validFamily = true := by
  simp only [largeCases, List.all_cons, List.all_nil, large0_ok, large1_ok, Bool.and_self]
def largeId (k : Nat) : Nat := if k<2694653968 then (if k=2645675033 then 0 else 2) else (if k=2694653968 then 1 else 2)
def wideEasy (tb : Program 4) : Bool :=
  match largeCases[largeId (min (machineKey tb false) (machineKey tb true))]? with
  | none => false
  | some b => tableCovered b tb || tableCovered b (BB4.Sym.program tb)

theorem wideEasy_sound {tb : Program 4} (h : wideEasy tb = true) : TreeBound 107 tb := by
  unfold wideEasy at h
  split at h
  · contradiction
  · rename_i b hb
    have valid := List.all_eq_true.mp largeOK b (List.mem_of_getElem? hb)
    rcases Bool.or_eq_true_iff.mp h with direct | swapped
    · exact family_sound valid direct
    · exact BB4.Sym.swapBound (family_sound valid swapped)

end BB4.GuardWide

namespace BB4.GuardAdvice
open BeaverBound BB4.Search
def payload0 (n : Nat) : Nat := match n with
  | 0 => 0xb7296a000a6653fa8405820f250000000bf231366700010000bf74f0cb0000e20a1aca4e00e721dd92a95bb80f37000a000008e862965100470671002f74dac4cb0b1500000d0000e8d59c312700b80038ce4b24e2a1f9120e1e1eaa003926b3045d5004bf4159003f65ab0097364d0200f4f6a25bb2fa40e74e0100003c7200
  | 1 => 0x9340fa6d03edec2d001d5000001504d142cf001b98432e000e00011e1f007f390500730000d28c00701f0033041e511115af11130539fed6005900a96de60000007e0f041800005b7c39012c002bcfe5cb6f4cfa0001843600009bd50700dc19201d620d260100010004d3d9060ed21e078c73dd9e0b7209f14b0a0086677819
  | 2 => 0xc00531e1900a0679806002a7f02e5007c63320000571d000aba280c00710c671b24007ada1cd1c625748c0020ce04044a01dcc7700034ce2b0600b0938d00f5005417083456000040101bbb0000d442045e781b5fe663003700004d000a8000004275d2041a6a010152670000005900022c4000673d6304199e040000f65901
  | 3 => 0x64007f643b00d2016318046c921c4a00663304000fb5ca74006ce5a9118ace1b246a79e1f13100491d280f1e13f01e3ed8007c05dc55141014dc17abbacca7bd435d815d00341c00000459c62804030a5a7d35106a506919bf621653480926bf01bb046a055d70c804e96f05db8b44718f00143800000528862a130029011456
  | 4 => 0xf8011203046300548a01005e6a00000700440077002e2f4db14f6fc900880205000174a7eb01407e3ca71304583a00f22fb174af0a2bce6f00760000ce233248416b7f6748002549d34988005401e7560079160c00aa22cc0218cae3d24a0bd8c3433045042958de0000efea02801646270000988f0000040020cd0007009c
  | 5 => 0x3839002d5a350e050963000000005b770103014321781a2e496f62a2ba9ed837023704150993040038006a00b90b003b00055f0000151f00630b0304045812006d017f00371012b200b11faa000015b88a01ba34e67c39053615e589fa01c827ae22123b6c0c0a1f1871a87c020e0500000161e4000037010edca3175d75008b
  | 6 => 0x4e2c5f232ed8b5a307002307d42ff989000002c61101009c0b05007817b96211f37d00a3008a941d8416005e1a001b674e006300a700240025ff00ccaf179905730ba42f2300b5872ba6009f9a984657000008494469da46c00b0318071205990a0000450033006633a00000060098009a1d00100204004a4c00001d04000067
  | 7 => 0xd08e00147060001c0398001464010089400e5905002c804400351ea4ef04031b96d2675601017e17dd670f001a0204f5f41f91dda94b52710029bff60900005a5f143d002ce212126da90083337800cd090000b6002e7209f5680166e66300ac82003e005e1e94003915000d370c00000000ba1c3e03000053017840efcada00
  | 8 => 0xea2cad1eaf008a14420c00650084f06011400000ba00a6616af43f01484d3900ee4544c4301f0033fabb02010c04a5748e2100d1006f071b000e46e6f6b73d00e9009a000000df37d385002c00003231ef050a112ad61f7f006005ae3c2ba829926603d61136c9b82e032b0000b2007d624becf1e0d40f42b4fe005a520200
  | 9 => 0xed2095e700ce1a0072a0ac2d0486c6811200b8771101347d8d62c5000003c91c8b580000c0536800001c0000cf0000000c0075100002660000000041aac3b904111a9b7843069b8c4dc420b30010c32140ab42087201ed00aa618e001805de0020003adc000012500800a771ba0005d9941d506f01c98bbfa815450000006106
  | 10 => 0x7c3a3087d30195c70e33630e072639054c120a85297ac12b4780cd63070e5600a601d6bb44abca3e3879b005000200d100110000002e1ffc0ed05b581a9cff3279345300c7620087e668000a0e001e066c170000010096008becc2ef00e55d5d103a2575139b00ff7300a71cc4a22800019d190300051100f1007d36006995
  | 11 => 0xd0003f035000250000cb4f2d7f000164709f35492edc5500aa9062a4f801155dc9001c5800f603afeb8f0a000041009c564a00002c19edd155311500390a1c006f6e2f8502d7fb5d6700d2c7063b57841b000f7295dd2e05440003f291f09d1ce5047200399f6483f712007900004e012a2e00f2a0026a391f11c400a900bcf0
  | 12 => 0xb05621004405010402d80300bb6d14d2c504a3147f04c5046c087c03f8fd01d400311f0f00631ac4c43c7f006d3d101ea7003c00000050eb048b07e6c7000000f4430000cd249025004675b512381b219b7d660d9e75e83a0057003bbb001200004a680000c38e000084f8bac9c537b5c4c0f105f0001b7eb2d46d57f21c0076
  | 13 => 0x57ebb4a3e00045756000034e7d3044256eea11caa00aa6411008a8f343d3c2bf254860000dd1b042b00c91d01057100e40031000b1b4000430053f5ad001a43224e8c00006607410000019172011c6049362d08000037ef1228ec005ad7e0af00d1584ccc0c1b6700d65ab600b17e001c950000d1ae0000001d9b00004a6ca1
  | 14 => 0xe32d04050004b4005f6c00000033a687229400000e763300010cebfa6a00ae00adf00000efba07fa00008fd5073f7bd843422910ee02001800002000411f0007c54002360087ba001ab6e3670f8611002600c00500f043002d691601bd4e5220de7a010400741417f09505005a0e6d0a0a00004112203032001505c8e9d000
  | _ => 0x5b13000f3d4f0f75680700c800c82c2400054b57120070060057cc043425fa00044348ad00f743598600560653002719214c00bdc1c9eb01004e04070077b0365a00ccd9b700ddf5700021860004007400200d045600300f71780a1c724b00001e1e8e00c65600530083d734010c670500784214bd63f42d001000c200326c2b
def payload1 (n : Nat) : Nat := match n-16 with
  | 0 => 0x8200a504170000bec50c03000001269810392e040a540061324162fd9ae7006200001e6b01c7b31200423318555305627299e05d08104e018f058a3a00f964154b02ddd8870071fb0600400400a0603600e5020770005d870500a50a9950b7c2a93a786604bc0010e304dab7681927b94f00187dfd00d16b044a4d3bf1004efb
  | 1 => 0x3ffd002000b53f008c00f7502c7d07740600ad1716156800004e0df71e001b400e7f005c6e01c80e0860cb410013001a08481004009ca9813c5029452f00b84a9600d500673100001612b4001a4d2ee3701400261b00001700df4100bbbe110280bb03bb1a03004e88bf00bc4d4deb05bdad006f00b7b3007f007600013e0048
  | 2 => 0xc8600c71800030004bd65323f7c424d006d4f165f386550003e0100200213e5ca646d023a04860079fd00007200581c316c89b202bc242261065f252a4517200009746400df49b90b00006b00003251320468d915b10069c7dbde1600db622a1075e665f797007b8cd85e0043030b004b7bb6b800f17ede6d2dda6e05d83d00
  | 3 => 0x4300d000010094f93b61f0f0a18e02a85504005492003500738f6f1b80443c00001106003ac441b3bd000004001e7645151b2188bf1901059cc86d4d2239a08d005b00fa0b00b816358e74f52e9e00a3000009006b00f5979aef000000e6001d0e017504ff11001a0501010400336f0059ded2a300d7f9007a1c5f440259b16f
  | 4 => 0x19536c3a1e390004320c0000008a6a0002eb9b2602000000452f68ca04001e18121251fb00ce280000003b00ef2184006d003e5b1e14a2f8adb7a50b51d9616e169452000087e0000000e5164a0af17a6551287fbf6475009fa540b60adb0b740500357c0000d1006c0006fb975c00005d50c582010dd2b48b040f3c3a1e8b
  | 5 => 0x9400ab0027ece0ed00511d8e001d052738b0000001e9f001b70100b4208a4ed08f0773003825fd00ef1e3a75c63bcd0000004700024e6421007b01006c7000040500810000d0037600925e010494c90115002228050b866400a392bf1e0ac6f7b7e72d0000267b00010000001581040000010097aa0026000000c200c5df0407
  | 6 => 0x513400b70f0031040000004fdf00002b2c00a7e9f3231fa4ea04f99f9354f100e5c3000e699505000000700002e31bf6ce4476c41932bedbf31e040a00018804d4574b00050b001fb60015a26923fa3c00d8004200001f008b31002b002a2800e39900eb00597400bbb80f010073050015057d00003f14b200e9009b5052
  | 7 => 0x919b03008d7ce972d7360f000e49e56f193ad900855c00060190b51ea82500082a007399175427e0048e56ba0038ca008c000012aec719e400ad4a1f000d049e05d36aa457d1550f1a45300042530400c40201d558430004fcfbcfaf011f006ef67e00a200907fdf0000f301b9004e007504c03d58657c9aa3877701296125ca
  | 8 => 0x45600d000531f19de29040c830084a9f20e6d000954557d052f03000001362705611a33861bec70f00527e70a4308b53a6f000018fb364c960004a21e4178000f7148b1000dd1010006c201040e000163d700002d131f07009e349ee665370e000fe459234a912d62315b0a2fd201f90000470b002700a38f75010f0f5a74
  | 9 => 0x9119c1000000f436ec002e7852050000e45f05000f6f48d7d200c1000229b9461c04db5f000c4e4100070507894f46b68e00d306003205bbca001703508c5c0058edea1a0a5600002fb0330300025e9a1e1f1e1100cea000004b230733004b443f3a000a050055043f9d626cd90a00301c0300e30776040066066e050094
  | 10 => 0x47ae00000500690200d8810736003ec900125b003b0bba00aee00b3700750a0031fe04110e2900727e1c1b7c315bafbda558e33a94e5590fc40ea1000023d304c400005f002b2c2b3d51df05044ba808ce00002d2b003d0045000067071b8900040000983e00c5630278d11bf47e007a2700002462e93a92497a66ac69a056
  | 11 => 0x79043b00aa69040028c7e0b20a0048d201893ee98f920800407400000070d8001e58771b291a00a454b300011fab51d3425a000000857e6370d03449004b0704958159ddad007748018dc29ceccf00de00000d00d0205354699100026117ad6f0011a60000080a3fd30003013e1e0f150fa85b0300b10300a800ff0be5ef00d4
  | 12 => 0xf74f04206600005062584512190000c47a3e00001c20c3006e12711f3a537e6f2900a8b8001204531e01043a0088a2000007d8a762000000538200052c1be40019006fd8ba0d67fca100872f000000000013b48e00660b71008426fb004a002634f09d19dd006f005b135b00be8c2c31b4050005400000e6360000f77ad50150
  | 13 => 0x5b1a8946b401f87a00ec00e7711a9300a9000435f77c010000a1f37e1d5660f85ee93a73337e4a960504000001270075a300951c00003b000034b44521fc8d007dc874882cef000004ea00c7ea0f00f7005b6beb95f0b0172b0100f93a00c6202800009083061e00580000b7004901328e6800725c3c21360b33f6c5036c0d
  | 14 => 0xcd1e17edcf6b5d196e00a7d71b28366b5704000000db9af0006000241a0078dc003c6b7b00000017009d0047e36cb9ab511ed90006010de3f70000be057c5400851912cba700a6261500000d0013000a000100000dffbc1e1ed700007f50160cc527c0a300cd11d7b0d21e1f0a387dc6a13815003350015dbe00203d0c9495
  | _ => 0x5700054406ae11fe42b50d581f78000000774f2e00f600ca17db8eb8b7e5eb8436017f4300005a63c100d70020006625bd7004004762a90000ae0000476cfd5b1c000081044700046900059f004d32e6004b58dc005ddd6e00330021757c0004050a00a325cacb385600014f1200779468394800270004730e19001800013100
def payload2 (n : Nat) : Nat := match n-32 with
  | 0 => 0x6011d000072140400745400e470004411001b29fb00001b05430009451700c162e6450070008f04b0004700e39d40b900009600c303fd6501063f37930000782b5e54ba00eded30652d635b380403001ca03b9e00b51957910414003d002b0079036b0013000025d98300041d0093c500f1c656a4003dc79bf600154100e400
  | 1 => 0x1e00aa001b7f0031050000a6c71000fe0500000080e614090023002dc3d22400041c2dca482800390500618306000567fe8309d600ccd33d0024a42dab0000040421000db26d98e100033d0900060700d18d0004e6c600b32f08031da59b00018910000eb643004a00251e00e200107805e4b6052218630bae223f0afd0b00af
  | 2 => 0x2f6bbdf6360061ce00a1e4f340bde40d5d2e4f1a15440589530bd64ead6a43196b00524d9e354d5000470000520004667db8a5006c1a009c1dee3500c30000522c000070372bb050afb13fc10025e3002c96d166410001f119a95554001013006700000902765a0100ccc3d00000e536767a049c00002fce0c0bbbb6a39202
  | 3 => 0x3f360000533ce8000006140300010070000000a7721e0000b53621790200c00061000000005f007a5000fc00430c00527876215e352700cb2f298a402ac7774e0000001b002e30de8b0a0000fa400092d4625867631c0814de703a3a000000652cc500001e35e300016292ba00be0400d400e904a0e100391a188f10
  | 4 => 0xeb2c3ca0086d6147b089691fc517d2886ad40b25000000b87604851049810ff50d63c1d329810f00ef1db42700160900e664aa14c9e687c9d0c9bf000b0659000018391c66e9ff299d004e01006d003967a11e0400062667c0f50066626c6e3c00134b232644c53d1c35c80000379f732b3e0017510021152e3b00d20074be00
  | 5 => 0x632a92a42001c8f1a006b179284001e0600716154000000c93500000ef9d100501b6c007b0730659600fa009bab116d4e3a00001a780a000014000b591b00de05064308ccd4b600001be3e9c0c6566655c5030000000000b04d00af0002000023768a002f0000ada3851f05a320009600890000c075f3f1180048eb01000078
  | 6 => 0x2c2043c90028001807bcd319b5e6000300009172e20174fec7bc0046b03300d285a4274a0400616ec4085af7a615194900bf00916f6912092f73040000c000e80000160870140029050022eb1ce5317a8400b2150522054f0000710000bf00006080005300040000110204086e728d77635d01736800b0dc000a5a0866001e00
  | 7 => 0x1489351d2920af20003f731e5e01a75e32e35ebe1b4afb44051c240001341f5c96fc693f920002dcac7e00d2b50e760000eb007c1f00c59414009200000500c60032d600000033bf6d201e3c000521500b1b054700079b0058394b00bc0737001120d55c1f68655752e40000a3017a70396a0046000e0a0014fa0045925300
  | 8 => 0x370009f287001421d737a2b45f0c0540006f4f0b4731414160dc012c301a5e001001186c4a9a0100002d43862ae100cfc80b1fbb7b1900bc254d4c010494307c019205c966006b41029800d33f000a1c7ee9058845540034007414a30f1d300000ff481b010020007ae6855500004860e1001d030e4100069300040416440044
  | 9 => 0x54a83d113677407c0bf7ba3258f50227003c00007f001d02ddee0001ab8a00ca0005ab1f7493ca1e006000000000c3005a9e000d16170000500086dfc400f13f003abbc80032004c00017295e400e1242700b40b00001153274000dcf61d357cf9000030047d02600622b708f52e9100f9730000640067001525d69c05761161
  | 10 => 0x494eaa4f00eb4200057f34006eb50001000447019770ff0429d9467f655316ee242604247639a30766001e94e204bf7bfa85a9ea34b4001f950001af7bc991d20042b736db0ba800053f5a7f73a040f5901a00ac0000dc37581bee0b0034002d182540af68006200b56d4d000c0000005f900051be08d1001100587f1e310000
  | 11 => 0x40032005381c3850525f28e0069ad4cb61b73631f06247c0001005c0099911f01731515c50029388b6f752800c171a13b0562040470000002bbc400001b07249101006efd5c0000284800a56800cd5ab528290000f55e7aaff50092000d6803134029005300e60e8801eb049211000005af0d90081e0000007c2d8872e8042d
  | 12 => 0xc040021d4000616451e00002a2e7baed63013d513ddd7b8258b1c2101bf762900a04b4d017719e200c12c130400e0d9f40000000294af0175760000caa2b100c4016400270062281b00051900d6000645001c7700e200b56f8fb20409341905000afa0429690a000001560410625d00a01e63004668c61a0b003af0c1007165
  | 13 => 0x97da5e2a5d763b64002500262bd30435006f900144060000193c0006005b0036ec3e03000800af5d7a050400840007c3bd0000a504007e4a27637008bf7b05000a00b9480900a800fa75830000007df7008c4c0560000227cb0193bd006500652700004046000072001a0037ae1fcf002f1300cb96df230d66d86d0c29ecaf
  | 14 => 0x33b2050e84ee4300073d00009a7686190070c2a05bec003f67000c0087f4953204a034003f00313401108e1e20009300389b49d0e8811f003f00002b0268006729039a0700003d521cc6000e680000be004d00000100dc004b7d07b6fd502f5600623b83f6056500ef4b2e64227d00a927044ee7006700003a5204006617
  | _ => 0x680011042f004ec70dcccb1600040054720005b41c24017c059ea8e100bd30b30000d1293c0200999c62003152001eafb23e000bd300110100756a00015e04041e01fc757700cba1e141006cdb81470500010024001100e20d82000000651fdb053e631700e60000905151263486b505f0b2660f874000985bf8474805530001
def payload3 (n : Nat) : Nat := match n-48 with
  | 0 => 0x1cb405157d0000260000d2001a0d2562007817007db5c4007fc200265e050050003428f7d800b93b96677c00470032128693000000031901a2025b12de91010502c898005b56a55fdc04c58c0005d09000d800676a1e0000dfa0000044887e4669000103478e5200bb9f6f040000ab04f871000014ab005c2c916c00f51e1700
  | 1 => 0x1eb825f44f04fc05d1a0881264000637e590381e00535b0573b100074700a600000b282b0b5f29001ec72226002c5b1e6800005e000053e3003e263252770638003628d0047fea8fc2790006fa38c7c0ff0a0ef000ce400000196e03000100c9b5a7a15c3a000065322c003702920e2b000000210b0000ca1c75b7c28b0077
  | 2 => 0xd300003f2202717518fffa0fc1f01f6c4900afb92800e9ae36000004001a3ee6000b00a20a140a8b5200580038c5102104ac43006b094e00a80001860c18cc0400000400b4970000650071f01bef00b601453c000f4c005817221b3f160007160004f800e7b4dc752d5a4d75c5000100133f4d315e0000057e3673001825bf86
  | 3 => 0xa41a6574810068bb55712b0029003c849108167801b382ddbd019b00003b6a00f4246a2c9f45b360012c0a0000c4bd8b36048d132000ed5b2113bf000b2d004988006b008496005d410a002195ed41dcffd56d0174007f12005b7cab39f600bb00c41008250401f059e500621e7300003c85ae00006625843c0049009400ee92
  | 4 => 0xc80503340a006407c8047f18e80034250004d57255300b127300330587ee3901000043000073dc4f670043520ec0a6005aca00458a00ddd4190c04280000a34018076e9bdc005f045c3f0100910005c374e1020400002f0511b9e610620100c5183ba1f1006c7c7b078a00b6c0a41a00000000e9b7000bcedb00283200648804
  | 5 => 0x8500047b00006888004000000004bebf3f701e0c0000003437011f000000a7b7a80076131f0752891ee86bcb5b3f550f006ba604c8306b042a0a9404439b70bbd3520db3008e7fad1a575905fb1f217c5001cb1d4d93004102d700b1d6fc01001700580020000050641f661a009c1121003e0530041c0027bc518316546d71
  | 6 => 0x4944000001aa3600000000038f0000c77f3f6759279486042c38183411237e45265e000071004f3a380e00cb6636142d6c00654a590053008b01d000f4a55227dc01029441001a4c632d7fb301b4559911473bb9007b07000000d3ad0ae7006f00354f6c1c9ef50093d96f77001f00001a3a2e00700000ac0c1700642c3b1f
  | 7 => 0xe400ea0f0e0e000001c804140001009e4e0e1f08006b39c407cc0300025d00000d00321ceb5dba6712047465004200040000006897c5bb3d876800b10e69000040720304153f0004fc3c1b063b003b1323601e02aecb005b0937741fcb2da033d210044900008c00000000a115700000a40060711700000099000000117d1a13
  | 8 => 0x5a2e197a00005397e90fe66bcc8a000000000066a3cb0000c01e00c7ba000494608aaf002b046d4b13150082003a05ac00b35900002500060062a0000000749214007450a900bf00cb6200041f321de8005ceb005284001e00007b784d56c500030000015b15a9830d33c13d4bb03b0059116c6a2d00000000d9490319055d23
  | 9 => 0xb3c0077000056e0170030b00008f77f00460b0033001d00b16501b00000aa000016da4083c25f746c5c00541a03dc64c0f0000043787600332a054807d33efd12ca31beb041b9b2ea4500ca0948ef52b7794c98121049007a02002f93014454fc7f00007a00e934f4000430105133008148002c4c303b54fd3a220b00000067
  | 10 => 0x24021300a7670137260c007c006c001e1a701a18bd6a1c959b005a00002951171f004c22ef73048713d5005ea4561668050089888f00171c2b00f8e0f90d2600ec683100b624f20089596b000069b784002f0c00c261003a12a868030504008e0005442fdc003e1000bb1f755c0000e15801001bcb009392007e944f916c674d
  | 11 => 0xb12b0570480007ea00000f447f06015f53a6847971060765551fd23d00d7003858c5703300c20050cceb00fb030001000455450daa129c51310000706b675500d02aa6fc13004804e50500971a043b720038422816000004da2a755b44781500758ee7370781002b3b93000400bda04d1b001b0311990300d00001a516180047
  | 12 => 0xbad182900410c2800010420040f541c87003404e3d62e104c1200002ed8590001c60000b82200f98a74000000684be20044b2004e00f3000004000400171b59000d096e092700ffd17200007000245700210035011000bb00a3f552000219e94d0001940004ff900e30438a6bfc00b3012104d6c9bb0005b09300fb5322816b
  | 13 => 0x2e00ba008bae7f7c67b64d4961c62deebecde57f240473374c5ab4000500000200d568032e059e8284fa5a0019764f00f900fe9c0dfb010b74a91f61f6443c563579090021b1b2a70649a2005d0000b001f330009b740b007f011abb7000ac741e624b90ba00004660ed004f0004d4000711080031b40047be0100b47717
  | 14 => 0xa03520a00a9006f6e5cf40bb0007a003f00006e00b6021d80010477a2fb00322e8501000005a31c691500590a00430052ea000e1d7a5a08cd69000077001b00d42b1700001108357d0096260000dace03decaf0003e000001ebfd35cd2b36a8000001c7c9192e9a6f1100004e8d09006721d4ef15be47b9de00e000fd
  | _ => 0xf241dd400b6797ee300be62e430573a2f16a4001c9c4500007a004a00133adc769e0000000000fc062b0b006f5f220003a077ff004500465f004da90f130103c710e500ec054e820000d261ffdf000a1f004b662f1f6a210af80565f7f01f000e5a7d2100009adac40204beceba61c300002aa1000000003ae8fcd37fdf0000
def payload4 (n : Nat) : Nat := match n-64 with
  | 0 => 0xc7001c1ce60000a7606c00445d5b2f007e94bc020428007501e7e55c7b420026001f5c1b000065170097048d2c00160061ad07252500f1272927006572d23bd41c08710000000084060000560001e674001331c2005105c7576d56a76b76a8059604001b25cbd52b41d38b697e001a860186d01c0000cb18f61e0f2e00000005
  | 1 => 0x14b000b005c0b3e1ea7000058008e00394c05860f00799c9b045100af020000f6640e48dd2c0ef100d90000005be0ff394c00c900000021009dca006c8f7700000000000760758f00b000bfa32f0000fa0031c8000056011158668433e4006e732100364f6f000017aa373d237a0e11271d430004040000760900002f2d3e
  | 2 => 0x8a0f04e5449a005b19230b660044600006a9005e1e1c09b80a1c04530066060070110100be0011c401af1c004b784a04003f08221a00ee00000000ba0973cd5a001d6408dbf21022340d73d500011d5c3d7b9d2517a1d242374100706a4902008116020000c200000051007b000000002c00be3f332c4e70e98301e5fd6c00a5
  | 3 => 0x656521d01b017c5500049d535719a0000552ead5000100e515557a5d4b0b5b3a006c00df000000c6002d0b1cde00c807720adb9695baa7a1310f0077e706d001021b8c00835f252dcb004b045b00000000962d00004366082f00714a6806ce002b2512ce6c5d22c92900471e73001f39009d035c018852090400141c0005cd
  | 4 => 0xbd8f000d00d4c49600ccad4100b93466003100e8698f4d070000e300df070016c70200729d2be9cf966fdff44ffe3d055f6d00cd0000bd2c4e6f84044a78201204a966410012eb211e0000000088755f5001320580210ecc6fb2bc33c721044c3312d43600d400ab0ab65bf1003a0038073ad3411a59d2c3000000012b071388
  | 5 => 0xf45d6b4506071f007330d69e63605c00008ede000000f86bbb0001473f5d00677aa6000e59001e0f86fc46d10006f86d66e53f3b000e0009291700a6d701250316991ae30001ac0f0401120500281a00c986a3aee900040004e6150019531a4a730064004d701e2319260300640f00007c00749e17bd90ac577dc7004eb83e42
  | 6 => 0x11e300fa63f029cf5500440ce70078650a0500000015003597e4009b0400682a000000ce7a00000000002f002c400e9d6a004100005100633205000000c600578e0081002d017f1e043a23bb0400798b1300043400a004460f161f06000691320e003f00008209003d870bfc004e000000c100d8ea12008809005d3ae0000973
  | 7 => 0xf200130143429c4c9dd71ed9f27d0404d6002f1a00b300a43b1e0876ad52a941d90063a1567d794a0004020aa500e600210b19f62f005e2e00af4a00001c0006014d2400a90000006e24ea0770f29d001c7000d6d9007001103300b5000e5f546891002500004dfde6524a599954006c0000001ea5300015cf7f008b00780519
  | 8 => 0x97ea1b6a9e000446dc1236c69aa100197d0000002c432171385c00863f000400cc87e3010104637d000018cf0008ef5e00004e00d6674108450000832c50c20024064acab708c100c05b00ad011b6b4922002722000700af0000045a0457076d2f00c6eb69ff64bb000000792ddd2618f7ee0e04a24a0063000004710015a800
  | 9 => 0x3f00ea150200940ebe95ef060018541200c93b6500260a8d000ab5070cb53a0411bb28ef08001c003c0002000000000666f34a1e0000fd467f0c1400bacc8015bb0c7850b60400001085280000001eb70100000439000f31b9005100b4630528f02f000000cc004f3d004896c36600390006aa5acded0000d1df1f01080001
  | 10 => 0x31c21002b50006c231d3c4fe8cf4c0905720a00285a35010000045f6eb565148804000087001200687db8000000a400b2be53004a001a0e003dc8006cfe860a7566bf656f275478be000062da00bd56c66600982300045400515e13006b1cb800d4299dee00003b59058569010a0312ead5000070691e4f45669e2df7fd0adf
  | 11 => 0xd70000001a000f7a82810001df0009018cb23afc00a0a32526003c1e1e000094b4004917240000007a00c206340b642c002f00236600ab009e8dc114966a11003b0ee67400161e0000fe052900b01f1a003e03248f7e003d04c2b589ce97b1c20004fd1d00a4009c28050e000e01af040806003a13f600ac6fb5057d6f03198a
  | 12 => 0x372b8c00f07b8b01000d0000dfba000f590919005b003d970035ce158e58ef00b6004fb9680012c50ee248008504f805008592c920046f71090a000089d5a55b460901973700d500bf000000004d0108000000ad10e20005110c00064e3e6145450024000b008f08f900004c97cb9dea08520c9014744200fe00003b00000009
  | 13 => 0xd8ee00ba49c26200c30500af7cde04773e003429dc593a0900210006c665040f0ba0be31007499a30049057e00d9650001007cbf0004017311d90d01770000a1003f000a000421f22f9400b30000400b02004316fb04ec00633c5cd439d6001e5892ff65a91027dffe005e00720af5b3009c87005cc14873541199353ee13200
  | 14 => 0x930074ba0fc1063787a5499b477e000004078325040058ee050ae47211250500000004074800003b130f27e5062400a858b944210510011f184a1e492a6d0900b204006cf4047429471f00001f041e2129314cca00c25e39b5008500adfc00000158348dc2960e6d0013685c127a8e783f76be4866c8c100005c00f47048dd00
  | _ => 0x80b751f10b95365759b3aeae273600637c1e007201007100000401000000261249005b00f0000a2d0f631b98aa6b000000d755000000d6d459000005a40037bb9afc67fcbe4c9e006f49000581e8a58b004f11d0ca2c5c385801865b1ea102052463e6e94e1b248bd2f66c0018da007503400000750200315e43a30000000b00
def payload5 (n : Nat) : Nat := match n-80 with
  | 0 => 0x7c0000015e7b00bf0128090050490c5fa47875550900122402ca37ae0400fee815deb5f60063511d0000000be61900000ac8f7c6004400434e0507ba5d7c0105580051e70000e68d94de5d48000a00564eca80d30473b80000172df7a1ad340000c500730d2d01dcc4190600e90096000000ba630b002800a300040030007a5a
  | 1 => 0x2000262d04702100162fdcdfd25000025c00f17ac9571d0031be006a00be630000313ae58b000044f0962f32cf412ecb565ac91356147f0000000019000035b969bba400eaa578f7156f3b0426a2f5a22b000000641133023a150d014d00007e9a008e00e26adb050023002b1ef262b6c6b95e0067a36ed9ef00000050564159
  | 2 => 0x200041237006c59d30000000000003e00c6006a042209b00094e31b8812b4f4008a00755dba9658460495047a63b972f500d84e161c176942090fc81f007e014f673c01cfc8f1d97800000089df165f7b660000226704004d018f0002eef2441f75ae032f00000000f76d97115b01004cc2f5f40004a279abdcc42f00143800
  | 3 => 0x1478628a7ff7901e0c203e1030300001400940059d213bb0000009a1f05170d4b0a1f4a9f7cb60000ba00c200481cf514a500450ff85965e01700009209870038e851900a1a00002d00e00000000a4de41e047a633fc49f1e746710003c6e56ee00c90a6919cb000000000057654a00dc7a9a00b0cb00b42acf1e38c1040000
  | 4 => 0x552930d9584ad500d2f68901316b00c90010010004fc9300f267008e5266a75c4e00043d0050224100002530cfa10fadf61408a3a4ab7d070050601b0ab7ca3145328b5ee30000000400076f043c046d180863a66a018248000063017b05bf7b4e0000d005002b00b27c102b5700cd1971d5001500ad5b9f00580029000002bb
  | 5 => 0x16330073fb1dcbc20100ce39c60000ae603d6c012b00420401fe9f00860000471c004c8344d8040098000e272600de070000567805b77d06000006d2376c00f40000003972161edf5800007f15000005981d0e0014c3000070f2845c004a6f00036fbf89365f86941400257a3d00f005550081ef0058155714000d00f021004b
  | 6 => 0x6b0cc0535fb353e100946300e400000008311e03755b00411a004aead704001648982d1f57c13fc1000d1ba849003c00040eab090000fd5101004700150000001d08006469561004bb81000024fa0000573923c993e9401c006404f1ae4b195d00043460403e277205d01b05a3006606217ec10015001936e798a57f4bac6db5
  | 7 => 0x1100328e0004034b332b2d00b3000d4d03dc1d03030017e9df0057166000001271c76e4605306b0001f30f3b49123ec935c1142f5fb3657b8be7b38427050009003f4f00b81131e6566f008908448fe20006b46be7bd6fd9032900bceb00010439da00274d00344f8e2e00cc3d00ab990017007400a3077ac700a94eec020000
  | 8 => 0x66e043c001b0736d1b3b87800f8001f1e00001a0023e3c0044a6f02d90d880084140f0023ffe56e6b49f9017d000000ce3d0c6a8e3022a704010000a11d7bd947bf005b23000100b5876a00727712000c366a019e79010600a6001fdd6b547cbf005074000000048a552f00047fd5c785cb7b6300000041f98324ac2a0000f7
  | 9 => 0x1f5c00a0b66d86411332e154711bbd2a4b0000dc4a58ecb70000c000dc126fb50abeec2361cbd904044f65d1c8195e00001a414e945f6a42010011c30037006ee1004274002489481c0042b244937c00242900031c0d51fa0062000000000000bb001e7a000215ad04010029006d46e2010000203e0097211f325c2800894e00
  | 10 => 0xba4d00291100730b001832003417000052009e1a1e124200d961f3000001001928ec003145000d008eef23001e040000001baa810025500000abd24361f4002620de004000c02a38630069d500666e74b3007d7300063100e0ed00760000c80000e8ff0100af7004ea041f2ec6008800ce3e000477d47372000000c3c7000900
  | 11 => 0x6406007bd53800001000de72002137000135a6d11c2d147639408f0424866f06f800049a00941039aa364265a2008dca008493398600ba446c68fec9fb1d2c007d13245a636400d4ec1600221e486158c400005100010692793146070000340000772610eb0b6f130732650001002900616300000000524141e300da000000f9
  | 12 => 0x3700fbc1ea04ba027d006f10c7e58a993d00c452041547250000284a79431ecd004d51030600190600ed1b7804208608cacc05b05d412f20f300e1000100559700d33a1e142b91567d27070410fe880000061d0443008700309e00003106822cd7003f3b03010e0137000000009918fe61faba430010a7000c3e00720719c603
  | 13 => 0x5c4e00850000d4000d8600261a00710910bb540f1f2a93310200a93b0b001e10340b04000c40482f5350604957c30000f932642675712b72550200130b8d7a00000ac401100cbe0400016e0037c50000f3bfb2af0018040000a5113a9601155c3ec096c2cb00fde00cb8764c11a60c6e2c000c5732040079f900665de4760704
  | 14 => 0x151b0104000003fa6dc4870029d70004e3007293a8010063052fb3c798bc00017b00c8625056059013b300600006002700e700068f0b00002d0b0500000000001601090578561844c95ddf40eb341ee1025f0101007a01e365ae4500e5011e65f200001c1400300005ac590000001c036b0400005300fa5de7ac01530e79
  | _ => 0xc32d62001271fc023ac10100000000010009001400163c73a5000041640ee3001c000400006f32224f0028068f7a000027d33b8d003ae8be8872ad54cc055f68a8001b34710105a4a400c8ab05050056d5016d3bc100362f001206db1ba8005500f50300dc7b000079657b3637f70100878a8500a1c1320074677cce1e156e46
def payload (n : Nat) : Nat := if n<48 then (if n<16 then (payload0 n) else (if n<32 then (payload1 n) else (payload2 n))) else (if n<64 then (payload3 n) else (if n<80 then (payload4 n) else (payload5 n)))
def witness0 (n : Nat) : Nat := match n with
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x22
  | 3 => 0x23
  | 4 => 0xa2
  | 5 => 0xa3
  | 6 => 0x264
  | 7 => 0x265
  | 8 => 0xc84
  | 9 => 0xc85
  | 10 => 0x16a4
  | 11 => 0x16a5
  | 12 => 0xfe4
  | 13 => 0xfe5
  | 14 => 0x1a04
  | _ => 0x1a05
def witness1 (n : Nat) : Nat := match n-16 with
  | 0 => 0x1344
  | 1 => 0x1d64
  | 2 => 0x1d65
  | 3 => 0x1044
  | 4 => 0x1045
  | 5 => 0x1a64
  | 6 => 0x1a65
  | 7 => 0x1dc4
  | 8 => 0x1dc5
  | 9 => 0xb04
  | 10 => 0xb05
  | 11 => 0x1524
  | 12 => 0xe64
  | 13 => 0xe65
  | 14 => 0x1be4
  | _ => 0x1be5
def witness2 (n : Nat) : Nat := match n-32 with
  | 0 => 0x205
  | 1 => 0xc24
  | 2 => 0xc25
  | 3 => 0x565
  | 4 => 0xf84
  | 5 => 0x1d04
  | 6 => 0x1d05
  | 7 => 0x324
  | 8 => 0xd44
  | 9 => 0xd45
  | 10 => 0x1405
  | 11 => 0x7e427
  | 12 => 0x7f426
  | 13 => 0x79c26
  | 14 => 0x79c27
  | _ => 0x7bc26
def witness3 (n : Nat) : Nat := match n-48 with
  | 0 => 0x7bc27
  | 1 => 0x25c27
  | 2 => 0x45c26
  | 3 => 0x45c27
  | 4 => 0x35c26
  | 5 => 0x3dc26
  | 6 => 0x27c27
  | 7 => 0x7fc26
  | 8 => 0x7fc27
  | 9 => 0x7eca6
  | 10 => 0x7f4a6
  | 11 => 0x56126
  | 12 => 0x16926
  | 13 => 0x7e926
  | 14 => 0x79926
  | _ => 0x79927
def witness4 (n : Nat) : Nat := match n-64 with
  | 0 => 0x7d926
  | 1 => 0x7d927
  | 2 => 0x7f926
  | 3 => 0x7f927
  | 4 => 0x36326
  | 5 => 0x76326
  | 6 => 0x7e326
  | 7 => 0x7e327
  | 8 => 0x36b26
  | 9 => 0x36b27
  | 10 => 0x7eb26
  | 11 => 0x7eb27
  | 12 => 0x37327
  | 13 => 0x7f326
  | 14 => 0x7bb26
  | _ => 0x7bb27
def witness5 (n : Nat) : Nat := match n-80 with
  | 0 => 0x37b26
  | 1 => 0x7fb26
  | 2 => 0x7fb27
  | 3 => 0x76526
  | 4 => 0x76527
  | 5 => 0x79d26
  | 6 => 0x7bd26
  | 7 => 0x7bd27
  | 8 => 0x2726
  | 9 => 0x2727
  | 10 => 0x22726
  | 11 => 0x22727
  | 12 => 0x62726
  | 13 => 0x62727
  | 14 => 0x6a726
  | _ => 0x6a727
def witness6 (n : Nat) : Nat := match n-96 with
  | 0 => 0x52726
  | 1 => 0x52727
  | 2 => 0x72727
  | 3 => 0x7a726
  | 4 => 0x7a727
  | 5 => 0x7e726
  | 6 => 0x7e727
  | 7 => 0x7af26
  | 8 => 0x7af27
  | 9 => 0x7ef26
  | 10 => 0x79726
  | 11 => 0x5726
  | 12 => 0x5727
  | 13 => 0x25726
  | 14 => 0x25727
  | _ => 0x45726
def witness7 (n : Nat) : Nat := match n-112 with
  | 0 => 0x45727
  | 1 => 0xd726
  | 2 => 0xd727
  | 3 => 0x2d727
  | 4 => 0x15726
  | 5 => 0x15727
  | 6 => 0x35726
  | 7 => 0x35727
  | 8 => 0x79f26
  | 9 => 0x79f27
  | 10 => 0x7bf26
  | 11 => 0x7bf27
  | 12 => 0xc7cb08
  | 13 => 0xc7cb09
  | 14 => 0x3767048
  | _ => 0xdba128
def witness8 (n : Nat) : Nat := match n-128 with
  | 0 => 0x20cc928
  | 1 => 0x1141469
  | 2 => 0x39c9408
  | 3 => 0x39c9409
  | 4 => 0x27f3d28
  | 5 => 0x27f3d29
  | 6 => 0x1e6a6a8
  | 7 => 0x1e6a6a9
  | 8 => 0x14e1028
  | 9 => 0x14e1029
  | 10 => 0x2cb8869
  | 11 => 0x1e6a9c8
  | 12 => 0x1e6a9c9
  | 13 => 0x14e1349
  | 14 => 0x3a2b1a8
  | _ => 0x3a2b1a9
def witness9 (n : Nat) : Nat := match n-144 with
  | 0 => 0x2a75d08
  | 1 => 0x2a75d09
  | 2 => 0x2d08fe9
  | 3 => 0x3b87ee9
  | 4 => 0x2a53a28
  | 5 => 0x2a53a29
  | 6 => 0x2cb5fc8
  | 7 => 0x2cb5fc9
  | 8 => 0x3b84068
  | 9 => 0x3b978e8
  | 10 => 0x3b85008
  | 11 => 0xde06e8
  | 12 => 0x1e90e49
  | 13 => 0x2a7ca68
  | 14 => 0x2a7ca69
  | _ => 0xe11428
def witness10 (n : Nat) : Nat := match n-160 with
  | 0 => 0xe11429
  | 1 => 0x6ea348
  | 2 => 0x12d5f68
  | 3 => 0x12d5f69
  | 4 => 0x1d84569
  | 5 => 0xd4df29
  | 6 => 0x1212a68
  | 7 => 0x1212a69
  | 8 => 0x3b419e8
  | 9 => 0x3b419e9
  | 10 => 0x3b8adc8
  | 11 => 0x3b8adc9
  | 12 => 0x2591dc8
  | 13 => 0x2591dc9
  | 14 => 0x14e1669
  | _ => 0x39b7168
def witness11 (n : Nat) : Nat := match n-176 with
  | 0 => 0x39b7169
  | 1 => 0x2ca65c9
  | 2 => 0x3b86f48
  | 3 => 0x3b86f49
  | 4 => 0x27e68a8
  | 5 => 0x27e68a9
  | 6 => 0x1e5d228
  | 7 => 0x1e5d229
  | 8 => 0x2a48e48
  | 9 => 0x2a48e49
  | 10 => 0x3a1da08
  | 11 => 0x3a1da09
  | 12 => 0x3b11c48
  | 13 => 0x3b11c49
  | 14 => 0x127b248
  | _ => 0x127b249
def witness12 (n : Nat) : Nat := match n-192 with
  | 0 => 0x39ca9e8
  | 1 => 0x14e2608
  | 2 => 0x39b2348
  | 3 => 0x39b2349
  | 4 => 0x2b3f9cb2a
  | 5 => 0x2b3f9cb2b
  | 6 => 0x2a72a592a
  | 7 => 0x2a72a592b
  | 8 => 0x2b3e1a42a
  | 9 => 0x2b3e1a42b
  | 10 => 0x2b3e7562a
  | 11 => 0x2abf8022a
  | 12 => 0x2abf8022b
  | 13 => 0x2b385402a
  | 14 => 0x2a726a82a
  | _ => 0x2a726a82b
def witness13 (n : Nat) : Nat := match n-208 with
  | 0 => 0x2b3f4732b
  | 1 => 0x2b39acd2b
  | 2 => 0x2a7256d2a
  | 3 => 0x2b39ac1eb
  | 4 => 0x2a71265ea
  | 5 => 0x2a71265eb
  | 6 => 0x2d1e06448ac
  | 7 => 0x2d1e06448ad
  | 8 => 0x2ca5c7c40cc
  | 9 => 0x2ceebb708ad
  | 10 => 0x2d1dac486ad
  | 11 => 0x2c5826906cc
  | 12 => 0x3fff8dffb1a2f
  | 13 => 0x3f3feffdf1a2e
  | 14 => 0x3f6b0fecfda2e
  | _ => 0x3f3fefecfda2e
def witness14 (n : Nat) : Nat := match n-224 with
  | 0 => 0x3f3febfcfda2e
  | 1 => 0x767d0a453367d30
  | 2 => 0x113b23240c1a9b1932
  | 3 => 0x1158ab64d5b3447732
  | 4 => 0x31ccd278b2bf7fee90d4
  | 5 => 0x31ccd278b2bf7fee90d5
  | _ => 0x2d99c11ebc6299f34c4bb93d8
def witness (n : Nat) : Nat := if n<112 then (if n<48 then (if n<16 then (witness0 n) else (if n<32 then (witness1 n) else (witness2 n))) else (if n<80 then (if n<64 then (witness3 n) else (witness4 n)) else (if n<96 then (witness5 n) else (witness6 n)))) else (if n<176 then (if n<144 then (if n<128 then (witness7 n) else (witness8 n)) else (if n<160 then (witness9 n) else (witness10 n))) else (if n<208 then (if n<192 then (witness11 n) else (witness12 n)) else (if n<224 then (witness13 n) else (witness14 n))))
def slot (n : Nat) := payload (n/128) / 2^(8*(n%128)) % 256
end BB4.GuardAdvice



/- Maintain the eight command digits when a branch fills a new instruction. -/
namespace BB4.TableCode
open BeaverBound BB4.Search
structure Code where
  a0 : Nat
  a1 : Nat
  b0 : Nat
  b1 : Nat
  c0 : Nat
  c1 : Nat
  d0 : Nat
  d1 : Nat

def ofTable (tb : Program 4) : Code :=
  ⟨entryId (tb.get (0,0)),entryId (tb.get (0,1)),entryId (tb.get (1,0)),entryId (tb.get (1,1)),
   entryId (tb.get (2,0)),entryId (tb.get (2,1)),entryId (tb.get (3,0)),entryId (tb.get (3,1))⟩

def put (t : Code) (k : Key 4) (m : Move 4) : Code :=
  let v := entryId (some m)
  match k.1.val,k.2.val with
  | 0,0 => { t with a0 := v }
  | 0,_ => { t with a1 := v }
  | 1,0 => { t with b0 := v }
  | 1,_ => { t with b1 := v }
  | 2,0 => { t with c0 := v }
  | 2,_ => { t with c1 := v }
  | _,0 => { t with d0 := v }
  | _,_ => { t with d1 := v }

def value (t : Code) (q a : Nat) : Nat :=
  match q,a with
  | 0,0 => t.a0
  | 0,_ => t.a1
  | 1,0 => t.b0
  | 1,_ => t.b1
  | 2,0 => t.c0
  | 2,_ => t.c1
  | _,0 => t.d0
  | _,_ => t.d1

theorem get_code (tb : Program 4) (q : Fin 4) (a : Symbol) :
    value (ofTable tb) q.val a.val = entryId (tb.get (q,a)) := by
  fin_cases q <;> fin_cases a <;> rfl

theorem put_code (tb : Program 4) (k : Key 4) (m : Move 4) :
    put (ofTable tb) k m = ofTable ((k,m)::tb) := by
  obtain ⟨q,a⟩ := k
  fin_cases q <;> fin_cases a <;> simp [put,ofTable,Program.get]

end BB4.TableCode
/- Replay guarded segments using binary digits for the two tape halves. -/
namespace BB4.GuardDigits
open BeaverBound BB4.Search BB4.Guard BB4.TableCode

structure Digits where
  state : Fin 4
  nearLen : Nat
  near : Nat
  head : Symbol
  restLen : Nat
  rest : Nat
  deriving DecidableEq

def pack (c : Block) : Digits :=
  ⟨c.state,c.near.length,BB4.Packed.side c.near,c.head,c.fixed.length,BB4.Packed.side c.fixed⟩

theorem same_list (xs ys : List Symbol) (n : xs.length = ys.length)
    (h : BB4.Packed.side xs = BB4.Packed.side ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at n
    | cons b ys =>
      have ea : a = b := by
        apply Fin.ext
        have eq := congrArg (fun v => v%2) h
        simpa only [← BB4.Packed.head_side,List.headI_cons] using eq
      have es : xs = ys := ih ys (by simpa using n) (by
        have eq := congrArg (fun v => v/2) h
        simpa only [← BB4.Packed.tail_side,List.tail_cons] using eq)
      rw [ea,es]

theorem injective : Function.Injective pack := by
  rintro ⟨q,l,a,r⟩ ⟨u,v,b,w⟩ h
  have hq := congrArg Digits.state h
  have ha := congrArg Digits.head h
  have hl := same_list l v (congrArg Digits.nearLen h) (congrArg Digits.near h)
  have hr := same_list r w (congrArg Digits.restLen h) (congrArg Digits.rest h)
  change q = u at hq
  change a = b at ha
  rw [hq,ha,hl,hr]

theorem read_take (xs : List Symbol) (k : Nat) :
    BB4.Packed.side (xs.take k) = BB4.Packed.side xs % (2^k) := by
  induction k generalizing xs with
  | zero => change 0 = BB4.Packed.side xs % 1; omega
  | succ k ih =>
    cases xs with
    | nil => simp [BB4.Packed.side]
    | cons a xs =>
      simp only [List.take_succ_cons,BB4.Packed.side,ih,Nat.pow_succ]
      let x := BB4.Packed.side xs
      let y := 2^k
      have hy : 0<y := Nat.two_pow_pos k
      have hx := Nat.mod_add_div x y
      have hm := Nat.mod_lt x hy
      have bound : 2*(x%y)+a.val < y*2 := by have := a.isLt; omega
      have split : 2*x+a.val = (2*(x%y)+a.val) + (y*2)*(x/y) := by
        calc
          2*x+a.val = 2*(x%y+y*(x/y))+a.val := by rw [hx]
          _ = _ := by ring
      change 2*(x%y)+a.val = (2*x+a.val)%(y*2)
      rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

def shrink (s : Digits) (k : Nat) : Digits := {s with nearLen := min k s.nearLen, near := s.near%(2^k)}

theorem shrink_eq (c : Block) (k : Nat) : shrink (pack c) k = pack (weaken c k) := by
  simp [shrink,pack,weaken,List.length_take,read_take]

def digit2 (v : Nat) : Symbol := ⟨v%2,Nat.mod_lt _ (by decide)⟩

def stepDigits (code : Code) (s : Digits) : Option Digits :=
  let m := value code s.state.val s.head.val
  if m=16 then none else
    let q := Fin.ofNat 4 (m/4)
    let written := m/2%2
    if m%2=1 then
      if s.nearLen=0 then none else
        some ⟨q,s.nearLen-1,s.near/2,digit2 s.near,
          if written=0 ∧ s.restLen=0 then 0 else s.restLen+1,2*s.rest+written⟩
    else some ⟨q,s.nearLen+1,2*s.near+written,digit2 s.rest,s.restLen-1,s.rest/2⟩

theorem fields (m : Move 4) :
    let v := entryId (some m)
    v ≠ 16 ∧ Fin.ofNat 4 (v/4) = m.state ∧ v/2%2=m.write.val ∧ (v%2=1 ↔ m.left=true) := by
  obtain ⟨q,w,d⟩ := m
  fin_cases q <;> fin_cases w <;> cases d <;> decide

theorem digit_head (xs : List Symbol) : digit2 (BB4.Packed.side xs) = xs.headI :=
  Fin.ext (BB4.Packed.head_side xs).symm

theorem push_length (v : Symbol) (xs : List Symbol) :
    (push v xs).length = if v.val=0 ∧ xs.length=0 then 0 else xs.length+1 := by
  unfold push
  have hv : v=0 ↔ v.val=0 := ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  simp only [hv,List.length_eq_zero_iff]
  split <;> simp_all

theorem step_eq (tb : Program 4) (c : Block) :
    stepDigits (ofTable tb) (pack c) = (step tb c).map pack := by
  unfold stepDigits
  simp only [pack,get_code]
  cases hm : tb.get (c.state,c.head) with
  | none => simp [step,hm,entryId]
  | some m =>
    obtain ⟨hne,hq,hw,hd⟩ := fields m
    simp only [hne,if_false,hq,hw,hd]
    cases d : m.left with
    | false => simp [step,hm,d,pack,digit_head,BB4.Packed.tail_side,BB4.Packed.side]
    | true =>
      cases hl : c.near with
      | nil => simp [step,hm,d,hl]
      | cons a xs =>
        have es : step tb c = some ⟨m.state,xs,a,push m.write c.fixed⟩ := by simp [step,hm,d,hl]
        rw [es]
        simp only [Option.map_some,pack,List.length_cons,
          Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,digit_head,List.headI_cons,BB4.Packed.push_side,push_length]
        rw [← BB4.Packed.tail_side]
        rfl

def runDigits (code : Code) : Nat → Digits → Option Digits
  | 0,s => some s
  | n+1,s => (stepDigits code s).bind (runDigits code n)

theorem run_eq (tb : Program 4) (n : Nat) (c : Block) :
    runDigits (ofTable tb) n (pack c) = (iterate tb n c).map pack := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [runDigits,iterate,step_eq]
    cases h : step tb c with
    | none => rfl
    | some d => exact ih d

def origin (n : Nat) : Digits := ⟨0,n,0,0,0,0⟩

theorem origin_eq (n : Nat) : origin n = pack (initial n) := by
  have zero (k : Nat) : BB4.Packed.side (List.replicate k (0 : Symbol)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,BB4.Packed.side,ih]
  simp [origin,pack,initial,zero,BB4.Packed.side]

def certify (code : Code) (i p k : Nat) : Bool :=
  if p=0 then false else
  match runDigits code i (origin (i+p)) with
  | none => false
  | some reached =>
    let base := shrink reached k
    match runDigits code p base with
    | none => false
    | some dst => decide (shrink dst base.nearLen = base)

theorem certify_eq (tb : Program 4) (i p k : Nat) : certify (ofTable tb) i p k = returns tb i p k := by
  unfold certify returns
  by_cases hp : p=0
  · simp [hp]
  · simp only [hp,if_false,origin_eq,run_eq]
    cases h : iterate tb i (initial (i+p)) with
    | none => rfl
    | some c =>
      simp only [Option.map_some,shrink_eq,run_eq]
      cases e : iterate tb p (weaken c k) with
      | none => rfl
      | some d =>
        simp only [Option.map_some,shrink_eq]
        simp only [injective.eq_iff]
        rfl

end BB4.GuardDigits
/- Locate a guarded period by comparing the observations made during finite simulation. -/
namespace BB4.Guard
open BeaverBound BB4.Search

structure Snap where
  state : Nat
  left : Nat
  head : Nat
  right : Nat
  pos : Nat
  time : Nat

structure Period where
  mirror : Bool
  start : Nat
  length : Nat
  width : Nat

def sameNear (u v width : Nat) : Bool := u % 2^width == v % 2^width

def checkpoint (n : Nat) := n == 6 || n == 12 || n == 24 || n == 48 || n == 107

def advance (v : Nat) (s : Snap) : Snap :=
  let w := v/2%2
  let state := v/4%4
  if v%2=1 then ⟨state,s.left/2,s.left%2,2*s.right+w,s.pos-1,s.time+1⟩
  else ⟨state,2*s.left+w,s.right%2,s.right/2,s.pos+1,s.time+1⟩

end BB4.Guard
namespace BB4.GuardDirect
open BeaverBound BB4.Search BB4.Guard
def certify (tb : Program 4) (p : Period) : Bool :=
  returns (if p.mirror then tb.flip else tb) p.start p.length p.width

theorem certify_sound {tb : Program 4} {p : Period} (h : certify tb p = true) : TreeBound 107 tb := by
  intro M hm
  right
  intro M0
  cases hd : p.mirror with
  | false =>
    simp only [certify,hd,Bool.false_eq_true,if_false] at h
    exact loopInvariant M0 hm h
  | true =>
    simp only [certify,hd,if_true] at h
    exact C14H2.reindex_invariant M0 (Equiv.refl (Fin 4)) rfl true
      (loopInvariant M0 (C14H2.matches_flip_reindex hm) h)

end BB4.GuardDirect
/- Carry the simulated prefix to each choice of the first missing command. -/

/- Use a packed guarded certificate while continuing each child from the saved simulation prefix. -/
namespace BB4.GuardFast
open BeaverBound BB4.Search BB4.Guard BB4.TableCode

def flipDigit (n : Nat) : Nat := if n=16 then 16 else n ^^^ 1
def flip (t : Code) : Code :=
  ⟨flipDigit t.a0,flipDigit t.a1,flipDigit t.b0,flipDigit t.b1,
   flipDigit t.c0,flipDigit t.c1,flipDigit t.d0,flipDigit t.d1⟩

theorem flip_entry (m : Option (Move 4)) : flipDigit (entryId m) = entryId (m.map Move.flip) := by
  rcases m with _ | ⟨q,w,d⟩
  · rfl
  · fin_cases q <;> fin_cases w <;> cases d <;> decide

theorem flip_code (tb : Program 4) : flip (ofTable tb) = ofTable tb.flip := by
  simp only [flip,ofTable,get_flip,flip_entry]

def periodCheck (code : Code) (p : Period) :=
  BB4.GuardDigits.certify (if p.mirror then flip code else code) p.start p.length p.width

theorem period_eq (tb : Program 4) (p : Period) :
    periodCheck (ofTable tb) p = BB4.GuardDirect.certify tb p := by
  cases h : p.mirror <;> simp [periodCheck,BB4.GuardDirect.certify,h,flip_code,BB4.GuardDigits.certify_eq]

end BB4.GuardFast

/- The simulation before the first missing command still holds after that command is filled. -/
namespace BB4.GuardReach
open BeaverBound BB4.Search BB4.Guard BB4.TableCode

def initial : Snap := ⟨0,0,0,0,108,0⟩
def key (s : Snap) : Key 4 := (Fin.ofNat 4 s.state,Fin.ofNat 2 s.head)
def command (tb : Program 4) (s : Snap) := entryId (tb.get (key s))

inductive Reach (tb : Program 4) : Nat → Snap → Prop
  | start : Reach tb 0 initial
  | next {t : Nat} {s : Snap} (prior : Reach tb t s) (live : command tb s ≠ 16) :
      Reach tb (t+1) (advance (command tb s) s)

theorem bounds {tb : Program 4} {t : Nat} {s : Snap} (h : Reach tb t s) :
    s.state < 4 ∧ s.head < 2 := by
  cases h with
  | start => decide
  | next prior live =>
    unfold advance
    split <;> exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem lookups {tb : Program 4} {t : Nat} {s : Snap} (h : Reach tb t s) :
    value (ofTable tb) s.state s.head = command tb s := by
  obtain ⟨hq,ha⟩ := bounds h
  let q := Fin.ofNat 4 s.state
  let a := Fin.ofNat 2 s.head
  have qs : q.val = s.state := by change s.state % 4 = _; exact Nat.mod_eq_of_lt hq
  have ah : a.val = s.head := by change s.head % 2 = _; exact Nat.mod_eq_of_lt ha
  simpa only [qs,ah,command,key,q,a] using get_code tb q a

theorem fill {tb : Program 4} {k : Key 4} (hole : tb.get k = none) (m : Move 4)
    {t : Nat} {s : Snap} (h : Reach tb t s) : Reach ((k,m)::tb) t s := by
  induction h with
  | start => exact .start
  | @next t s prior live ih =>
    have ne : key s ≠ k := by
      intro eq
      apply live
      simp [command,eq,hole,entryId]
    have same : command ((k,m)::tb) s = command tb s := by simp [command,Program.get,ne]
    rw [← same]
    exact .next ih (same ▸ live)

def suffixRun (tb : Program 4) (n : Nat) (s : Snap) :=
  BB4.Packed.run tb n (key s).1 s.left (key s).2 s.right

theorem suffix_next {tb : Program 4} {s : Snap} {n : Nat} (live : command tb s≠16) :
    suffixRun tb (n+1) s = suffixRun tb n (advance (command tb s) s) := by
  unfold suffixRun
  rw [BB4.Packed.run]
  cases eq : tb.get (key s) with
  | none => exact (live (by simp [command,eq,entryId])).elim
  | some m =>
    simp only [eq,command,advance]
    obtain ⟨hn,hq,hw,hd⟩ := BB4.GuardDigits.fields m
    cases e : m.left <;> simp [key,hd,e,hw,Fin.ofNat] at *
    all_goals
      congr 1
      apply Fin.ext
      simpa [Fin.ofNat] using congrArg Fin.val hq.symm

theorem suffix_after {tb : Program 4} {t : Nat} {s : Snap} (h : Reach tb t s) (n : Nat) :
    BB4.Packed.run tb (t+n) 0 0 0 0 = suffixRun tb n s := by
  induction h generalizing n with
  | start => rw [Nat.zero_add]; rfl
  | @next t s prior live ih =>
    rw [show t+1+n=t+(n+1) by omega,ih (n+1),suffix_next live]

theorem genuine {tb : Program 4} {u r : Nat} {s : Snap} {k : Key 4}
    (path : Reach tb u s) (sum : u+r=107) (pos : 0<r) (hk : key s = k) (hole : tb.get k = none) :
    firstMissing tb 107 (start 4) = some k := by
  rw [← BB4.Packed.missing_eq, BB4.Packed.missing,← sum,suffix_after path]
  cases r with
  | zero => omega
  | succ n => simp [suffixRun,BB4.Packed.run,hk,hole]
end BB4.GuardReach

namespace BB4.HoleAtlas
open BeaverBound BB4.Search
def sectionMask (i : Nat) : Nat := match i with
  | 0 => 0x80000000000000000000000001000141000081c1c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000a280c064060092100000000000000000000ffffffffffffffffffff
  | 1 => 0x200240000403c008
  | 2 => 0x52314c08240a000008a
  | 3 => 0x8
  | 4 => 0x8040810101b002002010
  | 5 => 0x0
  | 6 => 0x0
  | 7 => 0x0
  | 8 => 0x3a8c4000200911800250
  | 9 => 0x0
  | 10 => 0x0
  | 11 => 0x0
  | 12 => 0x10
  | 13 => 0x0
  | 14 => 0x0
  | _ => 0x0
def atlas (h : Nat) := sectionMask (h/16) / 2^(80*(h%16)) % 2^80

def valid (h : Fin 256) : Bool :=
  (List.finRange 8).all fun n =>
    !h.val.testBit n.val || ((atlas h.val &&& (column n.val >>> (16*80))) == atlas h.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem valid_all : (List.finRange 256).all valid = true := by decide +kernel

theorem member {h : Fin 256} {n : Fin 8} {i : Nat}
    (set : h.val.testBit n.val = true) (active : (atlas h.val).testBit i = true) :
    (column n.val >>> (16*80)).testBit i = true := by
  have validHere := allFin (allFin valid_all h) n
  simp only [set,Bool.not_true,Bool.false_or] at validHere
  exact bit_subset validHere active

end BB4.HoleAtlas

/- Maintain shared-certificate column intersections across a branching simulation. -/
namespace BB4.FamilyHint
open BeaverBound BB4.Search BB4.Shared BB4.TableCode

def index (k : Key 4) : Nat := 2*k.1.val+k.2.val

theorem index_lt (k : Key 4) : index k < 8 := by
  have := k.1.isLt
  have := k.2.isLt
  unfold index
  omega

theorem index_inj : Function.Injective index := by
  rintro ⟨q,a⟩ ⟨q',a'⟩ h
  change 2*q.val+a.val=2*q'.val+a'.val at h
  have := a.isLt
  have := a'.isLt
  apply Prod.ext
  · apply Fin.ext
    change q.val = q'.val
    omega
  · apply Fin.ext
    change a.val = a'.val
    omega

def atHole (j value : Nat) : Nat := if value=16 then 1 <<< j else 0

theorem hole_bit (j v i : Nat) : (atHole j v).testBit i = (decide (v=16) && decide (j=i)) := by
  by_cases h : v=16 <;> simp [atHole,h,Nat.one_shiftLeft,Nat.testBit_two_pow]

def holeMask (c : Code) : Nat :=
  atHole 0 c.a0 ||| atHole 1 c.a1 ||| atHole 2 c.b0 ||| atHole 3 c.b1 |||
  atHole 4 c.c0 ||| atHole 5 c.c1 ||| atHole 6 c.d0 ||| atHole 7 c.d1

theorem mask_digit (c : Code) (q : Fin 4) (a : Symbol) :
    (holeMask c).testBit (index (q,a)) = decide (value c q.val a.val = 16) := by
  fin_cases q <;> fin_cases a <;> simp only [holeMask,Nat.testBit_or,hole_bit] <;> simp [index,value]

theorem mask_hole (tb : Program 4) (k : Key 4) (h : tb.get k = none) :
    (holeMask (ofTable tb)).testBit (index k) = true := by
  obtain ⟨q,a⟩ := k
  rw [mask_digit,get_code,h]
  rfl

structure Hints where
  fixed : Nat
  holes : Nat

def known (tb : Program 4) (k : Key 4) := match tb.get k with
  | none => bits 80
  | some m => opts k (some m)

def initial (tb : Program 4) : Hints :=
  ⟨intersect (known tb) goals (bits 80),holeMask (ofTable tb)⟩

def update (h : Hints) (k : Key 4) (m : Move 4) : Hints :=
  ⟨h.fixed &&& opts k (some m),h.holes ^^^ (1 <<< index k)⟩

def Good (tb : Program 4) (h : Hints) : Prop :=
  (∀ i, h.fixed.testBit i = true → (bits 80).testBit i = true) ∧
  (∀ k m i, tb.get k = some m → h.fixed.testBit i = true → (opts k (some m)).testBit i = true) ∧
  (∀ k, tb.get k = none → h.holes.testBit (index k) = true)

theorem initial_good (tb : Program 4) : Good tb (initial tb) := by
  refine ⟨fun _ hi => (bit_intersect hi).1,?_,mask_hole tb⟩
  intro k m i hm h
  have := (bit_intersect h).2 k (all_goals k)
  simpa [known,hm] using this

theorem update_good {tb : Program 4} {h : Hints} (sound : Good tb h) (k : Key 4) (m : Move 4) :
    Good ((k,m)::tb) (update h k m) := by
  obtain ⟨caps,moved,absent⟩ := sound
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact caps i ((Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans hi)).1)
  · intro j v i get hi
    change (h.fixed &&& opts k (some m)).testBit i = true at hi
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at hi
    by_cases eq : j=k
    · subst j
      have e : m=v := by simpa [Program.get] using get
      simpa [← e] using hi.2
    · exact moved j v i (by simpa [Program.get,eq] using get) hi.1
  · intro j g
    have ne : j ≠ k := by rintro rfl; simp [Program.get] at g
    have ni : index k ≠ index j := fun e => ne (index_inj e).symm
    have p := absent j (by simpa [Program.get,ne] using g)
    simp [update,Nat.testBit_xor,Nat.one_shiftLeft,ni,p]

def hit (h : Hints) : Nat := h.fixed &&& BB4.HoleAtlas.atlas (h.holes%256)

theorem bit_of_all {f : Key 4 → Nat} {ks : List (Key 4)} {b i : Nat}
    (hb : b.testBit i = true) (hs : ∀ k ∈ ks, (f k).testBit i = true) : (intersect f ks b).testBit i = true := by
  induction ks generalizing b with
  | nil => exact hb
  | cons k ks ih =>
    have ne : b≠0 := by rintro rfl; simp at hb
    simp only [intersect,ne,if_false]
    apply ih
    · simp [Nat.testBit_and,hb,hs k (by simp)]
    · intro j hj
      exact hs j (List.mem_cons_of_mem k hj)

theorem hit_sound {tb : Program 4} {h : Hints} (good : Good tb h) (yes : hit h ≠ 0) :
    TreeBound 107 tb := by
  let i := (hit h).log2
  have hi := Nat.testBit_log2 yes
  change (h.fixed &&& BB4.HoleAtlas.atlas (h.holes%256)).testBit i = true at hi
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hi
  apply BB4.Shared.mask_sound
  have nonempty : (BB4.Shared.mask tb).testBit i = true := by
    apply bit_of_all (good.1 i hi.1)
    intro k _
    cases e : tb.get k with
    | some m => exact good.2.1 k m i e hi.1
    | none =>
      let n : Fin 8 := ⟨index k,index_lt k⟩
      let u : Fin 256 := ⟨h.holes%256,Nat.mod_lt _ (by decide)⟩
      have set : u.val.testBit n.val = true := by
        change (h.holes%(2^8)).testBit (index k) = true
        exact (Nat.testBit_mod_two_pow h.holes 8 (index k)).trans (by simp [index_lt k,good.2.2 k e])
      rw [opts,entryId,← Nat.shiftRight_eq_div_pow]
      exact BB4.HoleAtlas.member (h := u) (n := n) (i := i) set hi.2
  rintro eq
  simp [eq] at nonempty

end BB4.FamilyHint

/- Stored saturated rows for the longer tape automata. -/
namespace BB4.Stored
open BeaverBound BB4.Search
def valid (tb : Program 4) (c : Certificate 4) : Bool :=
  BB4.Sparse.blank c && (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    BB4.Sparse.atCmd (if c.mirror then tb.flip else tb) c q a

theorem valid_sound {tb : Program 4} {c : Certificate 4} (v : valid tb c = true) : TreeBound 107 tb := by
  have ok := Bool.and_eq_true_iff.mp v
  have hm : checkMachine (if c.mirror then tb.flip else tb) c = true := by
    refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => List.all_eq_true.mpr fun l _ =>
      rowAt_sound (BB4.Sparse.atCmd_sound (allFin (allFin ok.2 q) a)) l
  have hb := rowBlank_sound (BB4.Sparse.blank_sound ok.1)
  intro M conforms
  right
  intro M0
  cases hr : c.mirror with
  | false =>
    rw [hr] at hm
    exact C14H2.cert_invariant M0 conforms hb hm
  | true =>
    rw [hr] at hm
    exact C14H2.reindex_invariant M0 (Equiv.refl (Fin 4)) rfl true
      (C14H2.cert_invariant M0 (C14H2.matches_flip_reindex conforms) hb hm)

end BB4.Stored


namespace BB4.GuardSnapshot
open BeaverBound BB4.Search BB4.Guard BB4.GuardDigits BB4.GuardReach BB4.TableCode

def span (n : Nat) : Nat := if n=0 then 0 else n.log2+1

theorem span_zero (n : Nat) : span n=0 ↔ n=0 := by
  by_cases e : n=0 <;> simp [span,e]

theorem span_push (n w : Nat) (hw : w<2) :
    span (2*n+w) = if w=0 ∧ span n=0 then 0 else span n+1 := by
  by_cases hn : n=0
  · subst n
    interval_cases w <;> decide
  · have hp : 2≤2*n+w := by omega
    have div : (2*n+w)/2=n := by omega
    rw [span,if_neg (by omega),Nat.log2_def (2*n+w),if_pos hp,div]
    simp [span,hn]

theorem span_pop (n : Nat) : span (n/2) = span n-1 := by
  by_cases h : 2≤n
  · have ne : n≠0 := by omega
    have nd : n/2≠0 := by omega
    simp only [span,ne,nd,if_false]
    rw [Nat.log2_def n,if_pos h]
    omega
  · interval_cases n <;> decide

def digitsAt (mir : Bool) (N : Nat) (s : Snap) : Digits :=
  let trail := if mir then s.right else s.left
  let fixed := if mir then s.left else s.right
  let capacity := if mir then N+108-s.pos else N+s.pos-108
  ⟨Fin.ofNat 4 s.state,capacity,trail,Fin.ofNat 2 s.head,span fixed,fixed⟩

theorem time_pos {tb : Program 4} {t : Nat} {s : Snap} (h : Reach tb t s) :
    s.time=t ∧ 108 ≤ s.pos+t ∧ s.pos ≤ 108+t := by
  induction h with
  | start => decide
  | next prior live ih =>
    unfold advance
    split <;> dsimp only <;> omega

def transition (m : Nat) (s : Digits) : Option Digits :=
  if m=16 then none else
    let q := Fin.ofNat 4 (m/4)
    let written := m/2%2
    if m%2=1 then
      if s.nearLen=0 then none else
        some ⟨q,s.nearLen-1,s.near/2,digit2 s.near,
          if written=0 ∧ s.restLen=0 then 0 else s.restLen+1,2*s.rest+written⟩
    else some ⟨q,s.nearLen+1,2*s.near+written,digit2 s.rest,s.restLen-1,s.rest/2⟩

theorem transition_eq (c : Code) (s : Digits) :
    stepDigits c s = transition (value c s.state.val s.head.val) s := rfl

theorem flipped_fields (v : Nat) (bound : v<16) :
    BB4.GuardFast.flipDigit v≠16 ∧
    BB4.GuardFast.flipDigit v/4=v/4 ∧ BB4.GuardFast.flipDigit v/2%2=v/2%2 ∧
    (BB4.GuardFast.flipDigit v%2=1 ↔ v%2≠1) := by interval_cases v <;> decide

theorem digit_after (x : Nat) : Fin.ofNat 2 (x%2) = digit2 x := by
  apply Fin.ext
  change x%2%2 = x%2
  exact Nat.mod_mod .. 

theorem state_after (x : Nat) : Fin.ofNat 4 (x%4) = Fin.ofNat 4 x := by
  apply Fin.ext
  change x%4%4 = x%4
  exact Nat.mod_mod ..

theorem real_transition (v N t : Nat) (s : Snap) (mir : Bool) (hv : v<16) (ht : t<107) (budget : t<N)
    (low : 108 ≤ s.pos+t) (high : s.pos ≤ 108+t) :
    transition (if mir then BB4.GuardFast.flipDigit v else v) (digitsAt mir N s) =
      some (digitsAt mir N (advance v s)) := by
  have vn : v≠16 := by omega
  obtain ⟨fn,fq,fw,fd⟩ := flipped_fields v hv
  have hp : 0 < s.pos := by omega
  have norm : N+s.pos-108≠0 := by omega
  have rev : N+108-s.pos≠0 := by omega
  have written : v/2%2<2 := Nat.mod_lt _ (by decide)
  have nl : N+s.pos-108-1 = N+(s.pos-1)-108 := by omega
  have nr : N+s.pos-108+1 = N+(s.pos+1)-108 := by omega
  have ml : N+108-s.pos+1 = N+108-(s.pos-1) := by omega
  have mr : N+108-s.pos-1 = N+108-(s.pos+1) := by omega
  cases mir <;> by_cases dir : v%2=1 <;>
    simp only [transition,digitsAt,advance,Bool.false_eq_true,if_false,if_true,vn,fn,fq,fw,fd,dir,not_true_eq_false,
      not_false_eq_true,norm,rev,state_after,digit_after,span_pop,span_push _ _ written,nl,nr,ml,mr,ne_eq,eq_self]

theorem command_bounded {tb : Program 4} {s : Snap} (live : command tb s ≠16) : command tb s<16 := by
  cases e : tb.get (key s) with
  | none => simp [command,e,entryId] at live
  | some m =>
    change entryId (tb.get (key s))<16
    rw [e]
    obtain ⟨q,w,d⟩ := m
    fin_cases q <;> fin_cases w <;> cases d <;> decide

theorem digit_command {tb : Program 4} {t : Nat} {s : Snap} (_path : Reach tb t s) (mir : Bool) (N : Nat) :
    let c := if mir then BB4.GuardFast.flip (ofTable tb) else ofTable tb
    let z := digitsAt mir N s
    value c z.state.val z.head.val = if mir then BB4.GuardFast.flipDigit (command tb s) else command tb s := by
  cases mir with
  | false => exact get_code tb (key s).1 (key s).2
  | true =>
    simp only [if_true,BB4.GuardFast.flip_code,digitsAt,get_code,get_flip,command,key,BB4.GuardFast.flip_entry]

theorem run_back (c : Code) (t : Nat) (s : Digits) :
    runDigits c (t+1) s = (runDigits c t s).bind (stepDigits c) := by
  induction t generalizing s with
  | zero => simp [runDigits]
  | succ t ih =>
    change ((stepDigits c s).bind (runDigits c (t+1))) = (((stepDigits c s).bind (runDigits c t)).bind (stepDigits c))
    cases e : stepDigits c s with
    | none => rfl
    | some d => exact ih d

theorem saved {tb : Program 4} {t : Nat} {s : Snap} (path : Reach tb t s) (mir : Bool) (N : Nat)
    (within : t≤107) (budget : t≤N) :
    runDigits (if mir then BB4.GuardFast.flip (ofTable tb) else ofTable tb) t (origin N) =
      some (digitsAt mir N s) := by
  induction path with
  | start =>
    cases mir <;> simp [runDigits,origin,digitsAt,BB4.GuardReach.initial,span]
  | @next t s prior live ih =>
    have tt := time_pos prior
    rw [run_back,ih (by omega) (by omega),Option.bind_some,transition_eq,digit_command prior]
    exact real_transition _ _ _ _ _ (command_bounded live) (by omega) (by omega) tt.2.1 tt.2.2

end BB4.GuardSnapshot
namespace BB4.GuardWitness
open BeaverBound BB4.Search BB4.Guard BB4.GuardReach BB4.GuardSnapshot BB4.GuardDigits BB4.TableCode

structure Witness where
  source : Snap
  mirror : Bool
  steps : Nat
  width : Nat

def potential (cur old : Snap) (lo hi : Nat) : Option Witness :=
  if cur.state == old.state && cur.head == old.head then
    let bound := old.pos-lo
    if old.pos ≤ cur.pos && old.right == cur.right && sameNear old.left cur.left bound then
      some ⟨old,false,cur.time-old.time,bound⟩
    else
      let bound := hi-old.pos
      if cur.pos ≤ old.pos && old.left == cur.left && sameNear old.right cur.right bound then
        some ⟨old,true,cur.time-old.time,bound⟩
      else none
  else none

def validate (code : Code) (w : Witness) : Bool :=
  if w.steps=0 then false else
    let d := digitsAt w.mirror (w.source.time+w.steps) w.source
    let base := shrink d w.width
    let c := if w.mirror then BB4.GuardFast.flip code else code
    match runDigits c w.steps base with
    | none => false
    | some dst => decide (shrink dst base.nearLen = base)

theorem validate_sound {tb : Program 4} {w : Witness} (path : Reach tb w.source.time w.source)
    (hp : w.source.time ≤ 107) (h : validate (ofTable tb) w = true) : TreeBound 107 tb := by
  let p : Period := ⟨w.mirror,w.source.time,w.steps,w.width⟩
  apply BB4.GuardDirect.certify_sound (p := p)
  rw [← BB4.GuardFast.period_eq]
  simp only [p,BB4.GuardFast.periodCheck,BB4.GuardDigits.certify,
    saved path w.mirror (w.source.time+w.steps) hp (by omega)]
  exact h

end BB4.GuardWitness
namespace BB4.Window
open BeaverBound BB4.Search BB4.Guard BB4.GuardDigits BB4.GuardSnapshot BB4.GuardReach BB4.TableCode BB4.GuardWitness

def depth (mir : Bool) (anchor pos : Nat) := if mir then anchor-pos else pos-anchor

def window (mir : Bool) (anchor : Nat) (s : Snap) : Digits :=
  let k := depth mir anchor s.pos
  let t := if mir then s.right else s.left
  let z := if mir then s.left else s.right
  ⟨Fin.ofNat 4 s.state,k,t%2^k,Fin.ofNat 2 s.head,span z,z⟩

theorem pushMod (x w k : Nat) (hw : w<2) :
    (2*x+w)%2^(k+1)=2*(x%2^k)+w := by
  rw [pow_succ]
  have hb := Nat.mod_lt x (Nat.two_pow_pos k)
  have h := Nat.mod_add_div x (2^k)
  have e : 2*x+w = 2*(x%2^k)+w+(2^k*2)*(x/2^k) := by
    conv_lhs => rw [← h]
    ring
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem popMod (x k : Nat) : x%2^(k+1)/2=x/2%2^k := by
  rw [pow_succ,Nat.mul_comm (2^k) 2,Nat.mod_mul_right_div_self]

theorem headMod (x k : Nat) : digit2 (x%2^(k+1))=digit2 x := by
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (by exact dvd_pow_self 2 (by omega))

def safe (mir : Bool) (anchor : Nat) (s : Snap) : Prop :=
  if mir then s.pos ≤ anchor else anchor ≤ s.pos

theorem nextWindow (mir : Bool) (anchor v : Nat) (s : Snap) (hv : v<16) (hp : 0<s.pos)
    (ha : safe mir anchor s) (hb : safe mir anchor (advance v s)) :
    transition (if mir then BB4.GuardFast.flipDigit v else v) (window mir anchor s) =
      some (window mir anchor (advance v s)) := by
  have vn : v ≠ 16 := by omega
  obtain ⟨fn,fq,fw,fd⟩ := flipped_fields v hv
  have hw : v/2%2<2 := Nat.mod_lt _ (by decide)
  cases mir <;> by_cases dir : v%2=1 <;>
    simp only [safe,advance,dir,if_true,if_false,Bool.false_eq_true] at ha hb <;>
    simp only [window,depth,transition,advance,Bool.false_eq_true,if_true,if_false,vn,fn,fq,fw,fd,dir,
      state_after,digit_after,span_pop,span_push _ _ hw] <;>
    first
    | rw [show s.pos-anchor = (s.pos-1-anchor)+1 by omega]
      simp [headMod,popMod]
    | rw [show s.pos+1-anchor = (s.pos-anchor)+1 by omega,pushMod _ _ _ hw]
    | rw [show anchor-(s.pos-1) = (anchor-s.pos)+1 by omega,pushMod _ _ _ hw]
    | rw [show anchor-s.pos = (anchor-(s.pos+1))+1 by omega]
      simp [headMod,popMod]

  all_goals simp_all

def oriented (tb : Program 4) (mir : Bool) :=
  if mir then BB4.GuardFast.flip (ofTable tb) else ofTable tb

theorem frameStep {tb : Program 4} {s : Snap} (h : Reach tb s.time s) (small : s.time<107)
    (live : command tb s ≠ 16) (mir : Bool) (anchor : Nat)
    (hs : safe mir anchor s) (hn : safe mir anchor (advance (command tb s) s)) :
    stepDigits (oriented tb mir) (window mir anchor s) =
      some (window mir anchor (advance (command tb s) s)) := by
  have hc := digit_command h mir 107
  change value (oriented tb mir) (Fin.ofNat 4 s.state).val (Fin.ofNat 2 s.head).val = _ at hc
  rw [transition_eq]
  change transition (value (oriented tb mir) (Fin.ofNat 4 s.state).val (Fin.ofNat 2 s.head).val) _ = _
  rw [hc]
  exact nextWindow mir anchor _ s (command_bounded live) (by have := (time_pos h).2.1; omega) hs hn

def Past (tb : Program 4) : Snap → List Snap → Prop
  | _,[] => True
  | dst,s::ss => Reach tb s.time s ∧ s.time<107 ∧ command tb s≠16 ∧
    advance (command tb s) s=dst ∧ Past tb s ss

theorem past_fill {tb : Program 4} {k : Key 4} (hole : tb.get k=none) (m : Move 4)
    {s : Snap} {ss : List Snap} (hh : Past tb s ss) : Past ((k,m)::tb) s ss := by
  induction ss generalizing s with
  | nil => trivial
  | cons old ss ih =>
    obtain ⟨path,small,live,e,prev⟩ := hh
    have ne : key old ≠ k := by
      intro he
      apply live
      simp [command,he,hole,entryId]
    have hc : command ((k,m)::tb) old=command tb old := by simp [command,Program.get,ne]
    exact ⟨fill hole m path,small,hc.symm ▸ live,hc.symm ▸ e,ih prev⟩

def Carry (tb : Program 4) (s cur : Snap) (lo hi : Nat) : Prop :=
  s.time ≤ cur.time ∧ lo ≤ s.pos ∧ s.pos ≤ hi ∧ 108 ≤ lo+cur.time ∧ hi ≤ 108+cur.time ∧
  ∀ (mir : Bool) (anchor : Nat), (if mir then hi ≤ anchor else anchor ≤ lo) →
    runDigits (oriented tb mir) (cur.time-s.time) (window mir anchor s) = some (window mir anchor cur)

theorem carry_step {tb : Program 4} {s cur old : Snap} {lo hi : Nat}
    (h : Carry tb s cur lo hi) (path : Reach tb old.time old) (small : old.time<107)
    (live : command tb old≠16) (step : advance (command tb old) old=s) :
    old.time < cur.time ∧ Carry tb old cur (min lo old.pos) (max hi old.pos) := by
  obtain ⟨time,hl,hh,lb,ub,run⟩ := h
  have he : s.time=old.time+1 := by
    rw [← step]
    unfold advance
    split <;> rfl
  obtain ⟨_,low,high⟩ := time_pos path
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro mir anchor ha
  have hs : safe mir anchor old := by cases mir <;> simp_all [safe]
  have hn : safe mir anchor s := by cases mir <;> simp_all [safe] <;> omega
  have hrun := run mir anchor (by cases mir <;> simp_all)
  rw [show cur.time-old.time=(cur.time-s.time)+1 by omega,runDigits,frameStep path small live mir anchor hs (step.symm ▸ hn),step,Option.bind_some]
  exact hrun

theorem base_eq (mir : Bool) (anchor N : Nat) (s : Snap) (hl : 108 ≤ anchor+N) (hr : anchor ≤ 108+N) :
    shrink (digitsAt mir N s) (depth mir anchor s.pos) = window mir anchor s := by
  cases mir <;> simp [shrink,digitsAt,window,depth] <;> omega

theorem finish {tb : Program 4} {old cur : Snap} {lo hi : Nat} (path : Reach tb old.time old)
    (small : old.time<107) (later : old.time<cur.time) (carry : Carry tb old cur lo hi)
    {w : Witness} (found : potential cur old lo hi=some w) : TreeBound 107 tb := by
  obtain ⟨_,hl,hh,lb,ub,run⟩ := carry
  have ll : lo ≤ hi := by omega
  unfold potential at found
  split at found
  next eq =>
    obtain ⟨q,a⟩ := Bool.and_eq_true_iff.mp eq
    have eqQ := beq_iff_eq.mp q
    have eqA := beq_iff_eq.mp a
    dsimp only at found
    split at found
    next cond =>
      obtain ⟨c,near⟩ := Bool.and_eq_true_iff.mp cond
      obtain ⟨pos,side⟩ := Bool.and_eq_true_iff.mp c
      have same := beq_iff_eq.mp side
      have hpos := of_decide_eq_true pos
      have hnear := beq_iff_eq.mp near
      apply validate_sound (w := ⟨old,false,cur.time-old.time,old.pos-lo⟩) path (Nat.le_of_lt small)
      simp only [validate,if_neg (show cur.time-old.time≠0 by omega),show old.time+(cur.time-old.time)=cur.time by omega]
      rw [show old.pos-lo=depth false lo old.pos from rfl,base_eq false lo cur.time old lb (by omega)]
      have traced := run false lo (by simp)
      simp only [oriented,Bool.false_eq_true,if_false] at traced
      simp only [Bool.false_eq_true,if_false]
      rw [traced]
      simp [shrink,window,depth,eqQ,eqA,same,min_eq_left (show old.pos-lo ≤ cur.pos-lo by omega),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show old.pos-lo ≤ cur.pos-lo by omega)), hnear]
    next neg =>
      split at found
      next cond =>
        obtain ⟨c,near⟩ := Bool.and_eq_true_iff.mp cond
        obtain ⟨pos,side⟩ := Bool.and_eq_true_iff.mp c
        have same := beq_iff_eq.mp side
        have hpos := of_decide_eq_true pos
        have hnear := beq_iff_eq.mp near
        apply validate_sound (w := ⟨old,true,cur.time-old.time,hi-old.pos⟩) path (Nat.le_of_lt small)
        simp only [validate,if_neg (show cur.time-old.time≠0 by omega),show old.time+(cur.time-old.time)=cur.time by omega]
        rw [show hi-old.pos=depth true hi old.pos from rfl,base_eq true hi cur.time old (by omega) ub]
        have traced := run true hi (by simp)
        simp only [oriented,if_true] at traced
        simp only [if_true]
        rw [traced]
        simp [shrink,window,depth,eqQ,eqA,same,min_eq_left (show hi-old.pos ≤ hi-cur.pos by omega),
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show hi-old.pos ≤ hi-cur.pos by omega)), hnear]
      next => contradiction
  next => contradiction

end BB4.Window
namespace BB4.FarFast
open BeaverBound BB4.Search BB4.TableCode
def codeKey (c : Code) :=
  (((((((c.a0*17+c.a1)*17+c.b0)*17+c.b1)*17+c.c0)*17+c.c1)*17+c.d0)*17+c.d1)
def swap (v : Nat) := if 8 ≤ v && v<16 then v ^^^ 4 else v
def swapped (c : Code) : Code :=
  ⟨swap c.a0,swap c.a1,swap c.b0,swap c.b1,swap c.d0,swap c.d1,swap c.c0,swap c.c1⟩
def reader (k : Nat) : Reader :=
  let lane := fun i => BB4.GuardAdvice.slot (i*4096+mix64 (k+(1+i)*0x9e3779b97f4a7c15)%4096)
  let v := BB4.GuardAdvice.witness (lane 0 ^^^ lane 1 ^^^ lane 2)
  (decide (v%2=1),⟨v/2%16,v/32⟩)
end BB4.FarFast
namespace BB4.BoolBench
open BeaverBound BB4.Search BB4.Guard BB4.GuardReach BB4.TableCode
def okPair (cur b : Snap) (l h : Nat) :=
  Nat.beq b.state cur.state && Nat.beq b.head cur.head &&
  ((Nat.ble b.pos cur.pos && Nat.beq b.right cur.right &&
     Nat.beq (Nat.mod b.left (Nat.shiftLeft 1 (Nat.sub b.pos l))) (Nat.mod cur.left (Nat.shiftLeft 1 (Nat.sub b.pos l)))) ||
   (Nat.ble cur.pos b.pos && Nat.beq b.left cur.left &&
     Nat.beq (Nat.mod b.right (Nat.shiftLeft 1 (Nat.sub h b.pos))) (Nat.mod cur.right (Nat.shiftLeft 1 (Nat.sub h b.pos)))))
def searchB (cur : Snap) : List Snap → Nat → Nat → Bool
  | [],_,_ => false
  | b::bs,lo,hi =>
    let l := Nat.min lo b.pos
    let h := Nat.max hi b.pos
    okPair cur b l h ||
     searchB cur bs l h
def next (v : Nat) (s : Snap) : Snap :=
  let w := Nat.mod (Nat.div v 2) 2
  let q := Nat.div v 4
  bif Nat.beq (Nat.mod v 2) 1 then
    ⟨q,Nat.div s.left 2,Nat.mod s.left 2,Nat.add (Nat.mul 2 s.right) w,Nat.sub s.pos 1,Nat.add s.time 1⟩
  else ⟨q,Nat.add (Nat.mul 2 s.left) w,Nat.mod s.right 2,Nat.div s.right 2,Nat.add s.pos 1,Nat.add s.time 1⟩
end BB4.BoolBench
namespace BB4.BoolBench
open BeaverBound BB4.Search BB4.Guard BB4.GuardReach BB4.TableCode BB4.Window
open BB4.GuardWitness (potential)
theorem hasPair (cur b : Snap) (l h : Nat) (hit : okPair cur b l h=true) :
    ∃ w, potential cur b l h=some w := by
  unfold okPair at hit
  obtain ⟨matchQ,side⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨q,a⟩ := Bool.and_eq_true_iff.mp matchQ
  have eqQ := Nat.eq_of_beq_eq_true q
  have eqA := Nat.eq_of_beq_eq_true a
  unfold potential
  simp only [eqQ,eqA,beq_self_eq_true,Bool.and_self,if_true]
  rcases Bool.or_eq_true_iff.mp side with lhs | rhs
  · obtain ⟨both,bits⟩ := Bool.and_eq_true_iff.mp lhs
    obtain ⟨pos,eq⟩ := Bool.and_eq_true_iff.mp both
    have val := Nat.eq_of_beq_eq_true bits
    change b.left % (1 <<< (b.pos-l)) = cur.left % (1 <<< (b.pos-l)) at val
    have near : sameNear b.left cur.left (b.pos-l) = true := by
      simpa only [sameNear,Nat.one_shiftLeft,beq_iff_eq] using val
    simp [Nat.le_of_ble_eq_true pos,Nat.eq_of_beq_eq_true eq,near]
  · obtain ⟨both,bits⟩ := Bool.and_eq_true_iff.mp rhs
    obtain ⟨pos,eq⟩ := Bool.and_eq_true_iff.mp both
    have val := Nat.eq_of_beq_eq_true bits
    change b.right % (1 <<< (h-b.pos)) = cur.right % (1 <<< (h-b.pos)) at val
    have near : sameNear b.right cur.right (h-b.pos) = true := by
      simpa only [sameNear,Nat.one_shiftLeft,beq_iff_eq] using val
    split
    · exact ⟨_,rfl⟩
    · simp [Nat.le_of_ble_eq_true pos,Nat.eq_of_beq_eq_true eq,near]

theorem search_ok {tb : Program 4} (cur : Snap) (ss : List Snap) {s : Snap} {lo hi : Nat}
    (trail : Past tb s ss) (carry : Carry tb s cur lo hi)
    (found : searchB cur ss lo hi=true) : TreeBound 107 tb := by
  induction ss generalizing s lo hi with
  | nil => contradiction
  | cons old ss ih =>
    obtain ⟨path,small,live,step,prev⟩ := trail
    obtain ⟨later,carried⟩ := carry_step carry path small live step
    change (okPair cur old (min lo old.pos) (max hi old.pos) || _) = true at found
    rcases Bool.or_eq_true_iff.mp found with hit|other
    · obtain ⟨w,ok⟩ := hasPair _ _ _ _ hit
      exact finish path small later carried ok
    · exact ih prev carried other

theorem next_ok (v : Nat) (s : Snap) (bound : v<16) : next v s=advance v s := by
  have q : v/4%4=v/4 := Nat.mod_eq_of_lt (by omega)
  by_cases dir : v%2=1
  · have h : Nat.mod v 2=1 := dir
    simp [next,advance,Bool.cond_eq_ite,h,dir,q]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · have h : Nat.mod v 2≠1 := dir
    simp [next,advance,Bool.cond_eq_ite,h,dir,q]
    exact ⟨rfl,rfl,rfl,rfl⟩
end BB4.BoolBench
namespace BB4.GuardHistory
open BeaverBound BB4.Search BB4.Guard BB4.TableCode BB4.GuardReach
open BB4.BoolBench

def farBlock : Nat → Nat
  | 0 => 0x45227d5ad49b4146422842a3000124c8d814034a1450894e2e3e4a379431218001b71790090330a410b0b0de4020224ea9c9533020644a68b8a918407c8402bfb881800067b7432d62452080024e97b052014d0a00902b6e96200ad5194d404a3031cb723459808c2952e4802c900810561c04c1830e62b83ab9e000120ca792
  | 1 => 0x51201594111804dbc91269258d16d8d07d14f5c0e0aca8a8a256113b6c3734c12b55258160664d01a691a0533a7482167c2b2b0aee38e6c8363d0414c9430708c8ea0d8e20025e1104912802893c0505585d42b3912280214be1bf031c28e291a3218141043238b0194412a674e644451a2f47756eda8e0a8d6182a246661133
  | 2 => 0x60a380d54611441b5ba08d21664490c4912748e05b4ca7fe0a6efe12bd414bea06108b0706ed9831129c990934228020abeb422291401b6adc344390b958b6aac398c111314b4602b8539204a7d81215d44d2c80188e487b2244e006b8489799d2b12df1a5e9e428f7ea998451b4bd1b8036b5870f057cabb12704d23adb5008
  | 3 => 0x9ef22090ab03010e50a566aaa58b24ab83f5c0c81c1e5115870931452d863b231412c660d2e4cd04f0d0c2462bc0c114e46257b310d026f5048409d93844d00348f0620b235602e411f5d4a14855807d228a212b20ef1d2c5568ab751f442a800860aa01e412a7b4846ac34ca42208890e9405ca38a565558c0eb1e141f27946
  | 4 => 0x22d572280bcd35c9e83a927b4d83064e85c1413e2296bef003a1edf8f0a486881307290fe01f0055e6ff121403a7e5d9d5e98b0501a59a822794310c0d220307025a508ae207630a440352384f2049e1facdda431262e0470e41b81e23416d423ec1912b61ac1022d4b217d690903b8c180484fa06bf917807f0ea9b46aeb3e4
  | 5 => 0x380310c4ac50b471145f81a99090132c1eccd264a50a1803404cc48d0218136f005860423a1051c214434c0820524e18611966aa1001f9883f625ad26826000089540014874aa4ee24b0d908d45201a14cdc1ae6c69cc9f40c0498848c81c4193d92016424c90e34d910a8a208bdcb8661f9327233ac0250dc08a11def1aeb9a
  | 6 => 0xceb8486093f0ac21061403a53cc6419682e1456b522b220845a615080023fc14e70b40f9c39449b10c968701e9ec040a08d51724c125508a830278698e036688c036b004c0d561157991fc1222440612573d202c11997245d908932917b224cb114b4cb801343897f664ca7c0330955c0228e58a12aa61d4209c8145a008d042
  | 7 => 0x1783b8c45f20260f22700024473a0225813bf05a80a5584401407700f44d4161aa49c310535970c1cc04508102a5511daa0b195b50423861ef8684004304d86231263b1a112106124065b8c631c4585e0d4490b3a91f441193e5f0851d8754af2862255194da9a6112e54346b32cb26348aa8c401298a43e22e2279880927cc0
  | 8 => 0x8a8d71a619902022c4e5402f913c33a65824a2fec0016a42d2c41ba685302888e5e1506b02394309661c42a41b8d102a312111c03580a0ba13047c1a10b0102d2049d098ce05982b10268384301a2128896e3e562140180b68c389a0351274c2db42c01d728183328c2c4580ca20208205bd3048250e8bf615a0bf031c30d1
  | 9 => 0x25f2218ba4a4750a1f90bc21a3502f04c13e3012014d8858948178c015896b46b70aaf3c2144aa33e7d502272043a262081cd6c188100608a99641b30c682416647110300151e2050514a0ed881284427b61856d5821a13a2961e8a8c6c04a3110c04c4442fa82d68823305c831c480542cb0430aa7a600bc584012a16060095
  | 10 => 0x7e058d440a84280a518f6c6fff118144438593a86a804e80d890562c2f3024dc06880c5a2cb2a2a4e10414388480140100414c2d00b4bd2ad53e268c630016520d04ca5261e1d04eb04c81c0b106693b9f201c28c012946b0838cf319181514f09046850eb83f23681505014a64605d41b450790f2acc2860c2a899141315e1
  | 11 => 0x2e281028a7a08a20884e3003954bcc6101290640205c0e74a57116a0256d4ccbf80b81040012357b0c88659348aad6dd56ccc20067043e4de07c20b102895bd8c185aa0c5440b2206240ed3025790220304c12ce1439012854342343018a8ddd1f4151480a580afb88761874c4a95412584c9eb1d44a5b0c22000b18b0d10c92
  | 12 => 0x1209471b0aaccb007a9431d981c081084d41ea35760384f4439d358c969f02acaca6e40132e018013057b3f7e563c0410ac8b9b56451cd288af098986a935e40193d192384870235094a15583946d02884129021d090403107461002001b4c1100e446ad6e111c0732e27211082e9950e1603a85916305198810a02044194317
  | 13 => 0x47c837431a11d5068a800900614800181409d3306ce110586c011ccc9801910852a6de02694e5462012d824464b84055a0e740c104314870b06f6daea2b86c391ae589b2e4953b9209c4b8a20600e686fc2093fe8a7685160bc3072c701eaed06448628040362e85490043848f0da30952442c83aec1a50842240f914a085717
  | 14 => 0x9d8c5809bf44d78830b111d851997e547c1645104d443de1ad5c3466c0060a95808870699828e38460003643a800617a40756e6c8950a6aa415909cfa02614c9018d783a5049608a70467701b732da0814ac0002812018e50ac5d008324d00aa0d190ba70b08e12c290c214c968732b0211aa59841838a8178b10cafa8bc3c73
  | 15 => 0x49041805c407a0a4918510f1cc059f025634bda14ed0e5a1260913cd929c321c01a0b03a95a1ce0a4a640991562b0d02211cf2e0b6c570046298c4c2221510bfb400179a0410fa04d945475d003040424081ca05435c3e421b4d5dec880b698b397ad810002ed60300148c1c929b4bdc2833457908d32292804b031204606a05
  | 16 => 0x81400964a002019c05cba3e121b10308272c143979866f4dc4090130421f1500398327bb3212360e3c0203413ed25568b3d4e210610439bd81062b01e90ec494638d27c19ad29c82142817e5b520054cd102822388638b090ca507d6e358c840733810104d141531e56a06893a243344466410d68522284800021ef8894040c9
  | 17 => 0x5ca94e625d849a97de5aab0d8812a1822d441a09199ac650c74286c1247e494a168831018083d9b22b71245312d052450c404c7185c20910cac865114acdcca443f6460e6683003d86911a1102230826ba4b28e33ac6d828039276903097e41380839e160050145640a184116c8b6999273c900352400531190047e3956c1057
  | 18 => 0x1c62004032c8e084714fd258a0a583574504ac67cb8a5869926a6044200c3a078404a4c64343b29487d0f12f2a2ed2c10bc80e2026a292a0cd0c10ca1f8dd023028014f88058101a410000ca3ac016509024b2808856c845c43129f876ce5100467b79102ce84df0800c84c2d0540266aa5e314d1e669c1e388382f028a8bb26
  | 19 => 0x830b0c1014e40960059045c0ccd099a0a23d889f636f04041a098358b800621829a9a514a158108411b5a1c659001609f4bc248a5f3b43596fd02420caa14e5454e54e44a818885080524008e40a164323f50b6cf5c0c0098213d00a1c4e966010d7560c0412b8e13c804da0220908350c0550654419d22266cc9437e562151a
  | 20 => 0x5580e514c1e2672e429495edc49214e0ed940167a2c3402b36182c93a02069323495088b91b5c2913d81d3a0129432d380c800ce007c057d16c236a48035f8c4d412440921a28c520838b1a328f403215dda0000dc612480410088a4a8a0c10b4c9308eb35c618c331818a612d5228c041c740c0149880557110100e741040d4
  | 21 => 0x445a0c0f0c4c541437493862180a58e6509c4014008940c742d767ca60b418030a291671f4496a2366441538803c67604310b480158e2040230c021a079ccadf126c222440f0ae1101c40ee31bd26420d49118005097a613a10041645b55614adcf06d00c03812515804629334516e10c080a3661831b11ae5429d4308680623
  | 22 => 0xc651d800671a008485cb2a441691c8949dd43589800d1213299ca00082496894864a839388c347553070433662045452d90bca0af2d8475d1008a8acd118832424413a04616181d4c0249ef6872103903adef8326c80890f0f050742db6390405cba39050c60e40c8822b042408e3a0154d4469d832b30c90c9425646d85b25c
  | 23 => 0x91898740659081470011d8c577a74cc514d0103c801b8139f9d681120111586112224e7d25088795960a0f0201688a83303c34c01057014c01c4516a38420e80d00b102901098a2395e802513c85221b011134b652793c59d6513b8500c664741b7b3e7f7400b0282024213e5010af0a4d349620d41e610010040b38374c00eb
  | 24 => 0x547fb031a8c98a0c9f272024b87086000504602c28891a352992e441452584aa179cc54a9c0119720a0129183afec41832eccc810919038eab8e8a318b6447121364d0c08c40213c8c659001ec442d789e72020e644997580692e1128cc7fc85973252825075e59002879e27ac701004428048ec304834059321b020e0713158
  | _ => 0x3124606

def farHint (c : Code) : Bool :=
  let k := (17*(17*(17*(17*(17*(17*(17*c.a0+c.a1)+c.b0)+c.b1)+c.c0)+c.c1)+c.d0)+c.d1)
  let slot := fun i =>
    let j := i*8543+mix64 (k+(1+i)*0x9e3779b97f4a7c15)%8543
    (farBlock (j/1024)).testBit (j%1024)
  xor (xor (slot 0) (slot 1)) (slot 2)

end BB4.GuardHistory

namespace BB4.Replay
open BeaverBound BB4.Search BB4.TableCode BB4.Guard BB4.GuardReach BB4.BoolBench
open BB4.Window BB4.GuardSnapshot BB4.FamilyHint

abbrev MatrixData := Bool × Bool × Nat × Nat × Nat × Nat
/-- A sixteen-way tree of 16-bit directives, plus literal automata for exceptional leaves.
Zero requests a family check, one requests a wide automaton, and the top bit selects a
matrix. Other directives give a run length and, for a loop, an index into its history. -/
abbrev Advice := Nat × List MatrixData

def matrixOK (tb : Program 4) (m : MatrixData) : Bool :=
  let (swap, mirror, extra, delta, edges, blank) := m
  BB4.Stored.valid (if swap then BB4.Sym.program tb else tb)
    ⟨mirror,⟨extra,delta⟩,edges,blank⟩

theorem matrix_sound {tb : Program 4} {m : MatrixData} (h : matrixOK tb m = true) :
    TreeBound 107 tb := by
  rcases m with ⟨b,mi,d,c,e,a⟩
  cases b
  · exact BB4.Stored.valid_sound h
  · exact BB4.Sym.swapBound (BB4.Stored.valid_sound h)

/-- Materialize a natural number before passing it on. The next lemma proves this preserves its value. -/
def forceNat.{u} {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (Nat.add 1 n) (k 0) k
theorem forceNat_eq.{u} {α : Sort u} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  simp [forceNat, Nat.add_comm]
/-- Each five-bit digit is an instruction, or 16 for a missing instruction. -/
def encode (c : Code) :=
  c.a0+32*c.a1+1024*c.b0+32768*c.b1+1048576*c.c0+33554432*c.c1+1073741824*c.d0+34359738368*c.d1
def read (c k : Nat) := (c >>> (5*k)) % 32
def filled (c k v : Nat) := c - ((16-v) <<< (5*k))
theorem entry_le (x : Option (Move 4)) : entryId x ≤ 16 := by
  cases x with
  | none => decide
  | some m => have := (BB4.GuardDigits.fields m); rcases m with ⟨q,w,d⟩; cases d <;> simp [entryId] <;> omega
theorem read_encode (tb : Program 4) (q : Fin 4) (a : Symbol) :
    read (encode (ofTable tb)) (2*q.val+a.val) = entryId (tb.get (q,a)) := by
  have h00 := entry_le (tb.get (0,0))
  have h01 := entry_le (tb.get (0,1))
  have h10 := entry_le (tb.get (1,0))
  have h11 := entry_le (tb.get (1,1))
  have h20 := entry_le (tb.get (2,0))
  have h21 := entry_le (tb.get (2,1))
  have h30 := entry_le (tb.get (3,0))
  have h31 := entry_le (tb.get (3,1))
  have two : (⟨2,by decide⟩ : Fin 4) = 2 := rfl
  have three : (⟨3,by decide⟩ : Fin 4) = 3 := rfl
  fin_cases q <;> fin_cases a <;>
    norm_num [read,encode,ofTable,Nat.shiftRight_eq_div_pow, Fin.isValue,two,three] <;> omega
theorem read_current {tb : Program 4} {t : Nat} {s : Snap} (p : Reach tb t s) :
    read (encode (ofTable tb)) (Nat.add (Nat.mul 2 s.state) s.head) = command tb s := by
  obtain ⟨hs,ha⟩ := bounds p
  have x := read_encode tb (Fin.ofNat 4 s.state) (Fin.ofNat 2 s.head)
  change read _ (2*(s.state%4)+s.head%2) = command _ _ at x
  simpa only [Nat.mul_eq,Nat.add_eq,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] using x
theorem filled_encode (tb : Program 4) (k : Key 4) (hole : tb.get k=none) (m : Move 4) :
    filled (encode (ofTable tb)) (index k) (entryId (some m)) = encode (ofTable ((k,m)::tb)) := by
  have hv : value (ofTable tb) k.1.val k.2.val = 16 := by
    rcases k with ⟨q,a⟩
    rw [get_code,hole]
    rfl
  rw [← put_code]
  generalize ofTable tb = c at hv ⊢
  have bound := entry_le (some m)
  rcases k with ⟨q,a⟩
  fin_cases q <;> fin_cases a <;>
    norm_num [filled,encode,index,put,value,Nat.shiftLeft_eq,Fin.isValue] at hv ⊢ <;> omega

def atPair (cur : Snap) : Nat → List Snap → Nat → Nat → Bool
  | _,[],_,_ => false
  | i,b::bs,lo,hi =>
    let l := Nat.min lo b.pos
    let h := Nat.max hi b.pos
    match i with
    | 0 => okPair cur b l h
    | j+1 => atPair cur j bs l h

theorem pair_search {cur : Snap} {i : Nat} {ss : List Snap} {lo hi : Nat}
    (h : atPair cur i ss lo hi = true) : searchB cur ss lo hi = true := by
  induction ss generalizing i lo hi with
  | nil => cases i <;> contradiction
  | cons b bs ih =>
    apply Bool.or_eq_true_iff.mpr
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr (ih h)

def each (p : Nat → Move 4 → Bool) : Bool :=
  p 0 ⟨0,0,false⟩ &&
  p 1 ⟨0,0,true⟩ &&
  p 2 ⟨0,1,false⟩ &&
  p 3 ⟨0,1,true⟩ &&
  p 4 ⟨1,0,false⟩ &&
  p 5 ⟨1,0,true⟩ &&
  p 6 ⟨1,1,false⟩ &&
  p 7 ⟨1,1,true⟩ &&
  p 8 ⟨2,0,false⟩ &&
  p 9 ⟨2,0,true⟩ &&
  p 10 ⟨2,1,false⟩ &&
  p 11 ⟨2,1,true⟩ &&
  p 12 ⟨3,0,false⟩ &&
  p 13 ⟨3,0,true⟩ &&
  p 14 ⟨3,1,false⟩ &&
  p 15 ⟨3,1,true⟩ && true

theorem each_eq (p : Nat → Move 4 → Bool) :
    each p = (moves 4).all (fun m => p (entryId (some m)) m) := by
  simp only [each,moves,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.all_cons,List.all_nil]
  simp only [Bool.and_assoc]
  rfl
theorem opts_index (k : Key 4) (m : Move 4) :
    Nat.shiftRight (column (index k)) (Nat.mul 80 (entryId (some m))) = BB4.Shared.opts k (some m) := by
  simp [index,BB4.Shared.opts,Nat.shiftRight_eq_div_pow,Nat.mul_comm]
theorem cover_child (h : Hints) (k : Key 4) (m : Move 4) :
    Nat.land (Nat.land h.fixed (BB4.HoleAtlas.atlas ((h.holes ^^^ (1 <<< index k))%256)))
      (Nat.shiftRight (column (index k)) (Nat.mul 80 (entryId (some m)))) = hit (update h k m) := by
  rw [opts_index]
  change ((h.fixed &&& _) &&& _) = ((h.fixed &&& _) &&& _)
  ac_rfl

/-- With one open entry, reaching any open entry before the bound suffices. -/
def imminent (code : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,q,_,a,_ => Nat.beq (read code (2*q+a)) 16
  | n+1,q,l,a,r =>
    let v := read code (2*q+a)
    bif Nat.beq v 16 then true else
    let w := Nat.mod (Nat.div v 2) 2
    let t := Nat.div v 4
    bif Nat.beq (Nat.mod v 2) 1 then imminent code n t (Nat.div l 2) (Nat.mod l 2) (Nat.add (Nat.mul 2 r) w)
    else imminent code n t (Nat.add (Nat.mul 2 l) w) (Nat.mod r 2) (Nat.div r 2)

theorem finalHole {tb : Program 4} {t : Nat} {s : Snap} (path : Reach tb t s)
    (room : t<107) (cap : (holes tb).card ≤ 1) (hv : command tb s=16) : TreeBound 107 tb := by
  have hole : tb.get (key s) = none := by
    cases g : tb.get (key s) with
    | none => rfl
    | some m => exact ((BB4.GuardDigits.fields m).1 (by simpa only [command,g] using hv)).elim
  have first := genuine (r := 107-t) path (by omega) (by omega) rfl hole
  apply branch_bound first
  intro m M hm
  right
  intro M0
  apply C14H2.no_holes_invariant M0 hm
  rw [holes_add,Finset.card_erase_of_mem (missing_is_hole first)]
  omega

theorem imminent_sound {tb : Program 4} {t : Nat} {s : Snap} (path : Reach tb t s)
    (n : Nat) (room : t+n < 107) (cap : (holes tb).card ≤ 1)
    (h : imminent (encode (ofTable tb)) n s.state s.left s.head s.right = true) :
    TreeBound 107 tb := by
  induction n generalizing t s with
  | zero =>
    have hv : command tb s = 16 := by
      change Nat.beq (read _ _) 16 = true at h
      rw [← read_current path]
      exact Nat.eq_of_beq_eq_true h
    exact finalHole path (by omega) cap hv
  | succ n ih =>
    rw [imminent] at h
    have val := read_current path
    change read _ (2*s.state+s.head) = _ at val
    rw [val] at h
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at h
    split at h
    next hv =>
      exact finalHole path (by omega) cap hv
    next hc =>
      let v := command tb s
      have pn : Reach tb (t+1) (next v s) := by
        rw [next_ok _ _ (command_bounded hc)]
        exact .next path hc
      apply ih pn (by omega)
      by_cases dir : Nat.mod v 2 = 1 <;> simpa only [next, Bool.cond_eq_ite,Nat.beq_eq,dir,if_true,if_false,v] using h

/-- Bits occupied by a full sixteen-way subtree with this remaining depth. -/
def spanBits (f : Nat) := 16 * ((16^f - 1) / 15)
def subword (w f v : Nat) :=
  let width := spanBits f
  (w >>> (16+width*v)) % (1 <<< width)


/-- The runtime trace needs four numerical fields. Its proof recovers the step number from reachability. -/
structure TapeFrame where
  control : Nat
  leftSide : Nat
  rightSide : Nat
  position : Nat

def frameOf (s : Snap) : TapeFrame := ⟨2*s.state+s.head,s.left,s.right,s.pos⟩
def ctrl := TapeFrame.control
def pos := TapeFrame.position
def left := TapeFrame.leftSide
def right := TapeFrame.rightSide
abbrev FrameBounds (s : Snap) := s.state<4 ∧ s.head<2
theorem frameBounds {tb : Program 4} {t : Nat} {s : Snap} (p : Reach tb t s) (_ht : t≤107) : FrameBounds s := bounds p
theorem frameFields {s : Snap} (_h : FrameBounds s) :
    ctrl (frameOf s)=2*s.state+s.head ∧ pos (frameOf s)=s.pos ∧ left (frameOf s)=s.left ∧ right (frameOf s)=s.right :=
  ⟨rfl,rfl,rfl,rfl⟩
def advanceFrame (v : Nat) (s : TapeFrame) : TapeFrame :=
  let q := Nat.mul 2 (Nat.div v 4)
  let w := Nat.mod (Nat.div v 2) 2
  bif Nat.beq (Nat.mod v 2) 1 then
    ⟨Nat.add q (Nat.mod s.leftSide 2),Nat.div s.leftSide 2,Nat.add (Nat.mul 2 s.rightSide) w,Nat.sub s.position 1⟩
  else ⟨Nat.add q (Nat.mod s.rightSide 2),Nat.add (Nat.mul 2 s.leftSide) w,Nat.div s.rightSide 2,Nat.add s.position 1⟩

def forceFrame.{u} {α : Sort u} (s : TapeFrame) (k : TapeFrame → α) : α :=
  forceNat s.control fun c => forceNat s.leftSide fun l =>
  forceNat s.rightSide fun r => forceNat s.position fun p => k ⟨c,l,r,p⟩
theorem forceFrame_eq.{u} {α : Sort u} (s : TapeFrame) (k : TapeFrame → α) : forceFrame s k = k s := by
  simp only [forceFrame,forceNat_eq]
theorem advanceFrame_eq (v : Nat) {s : Snap} (_h : FrameBounds s) : advanceFrame v (frameOf s) = frameOf (next v s) := by
  cases hd : Nat.beq (Nat.mod v 2) 1 <;> simp only [advanceFrame,next,hd,Bool.cond_true,Bool.cond_false] <;> rfl

def runFrames (code : Nat) : Nat → TapeFrame → List TapeFrame → Option (TapeFrame × List TapeFrame)
  | 0,w,ss => some (w,ss)
  | n+1,w,ss =>
    let v := read code (ctrl w)
    bif Nat.beq v 16 then none else
    forceFrame (advanceFrame v w) fun z => runFrames code n z (w::ss)

theorem runFrames_sound {tb : Program 4} {t : Nat} {s : Snap} {ss : List Snap} {u : TapeFrame} {us : List TapeFrame}
    (p : Reach tb t s) (prev : Past tb s ss) (n : Nat) (small : t+n≤107)
    (e : runFrames (encode (ofTable tb)) n (frameOf s) (ss.map frameOf) = some (u,us)) :
    ∃ z hs, u=frameOf z ∧ us=hs.map frameOf ∧ Reach tb (t+n) z ∧ Past tb z hs := by
  induction n generalizing t s ss with
  | zero =>
    exact ⟨s,ss,(congrArg Prod.fst (Option.some.inj e)).symm,(congrArg Prod.snd (Option.some.inj e)).symm,p,prev⟩
  | succ n ih =>
    have fits := frameBounds p (by omega)
    rw [runFrames,(frameFields fits).1] at e
    have lookup := read_current p
    change read _ (2*s.state+s.head) = _ at lookup
    rw [lookup] at e
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at e
    split at e
    · contradiction
    next hc =>
      rw [forceFrame_eq,advanceFrame_eq _ fits,next_ok _ _ (command_bounded hc)] at e
      have pn := Reach.next p hc
      have ht := time_pos p
      have ph : Past tb _ (s::ss) := ⟨ht.1.symm ▸ p,by omega,hc,rfl,prev⟩
      have res := ih pn ph (by omega) e
      simpa only [Nat.succ_add,Nat.add_succ] using res

def sameWindow (cur b : TapeFrame) (l h : Nat) :=
  Nat.beq (ctrl cur) (ctrl b) &&
    ((Nat.ble (pos b) (pos cur) && Nat.beq (right b) (right cur) &&
      Nat.beq (Nat.mod (left b) (Nat.shiftLeft 1 (Nat.sub (pos b) l))) (Nat.mod (left cur) (Nat.shiftLeft 1 (Nat.sub (pos b) l)))) ||
     (Nat.ble (pos cur) (pos b) && Nat.beq (left b) (left cur) &&
      Nat.beq (Nat.mod (right b) (Nat.shiftLeft 1 (Nat.sub h (pos b)))) (Nat.mod (right cur) (Nat.shiftLeft 1 (Nat.sub h (pos b))))))
theorem sameWindow_eq {s b : Snap} (hs : FrameBounds s) (hb : FrameBounds b) (l h : Nat) :
    sameWindow (frameOf s) (frameOf b) l h = okPair s b l h := by
  obtain ⟨cs,ps,ls,rs⟩ := frameFields hs
  obtain ⟨cb,pb,lb,rb⟩ := frameFields hb
  have pair : Nat.beq (2*s.state+s.head) (2*b.state+b.head) = (Nat.beq b.state s.state && Nat.beq b.head s.head) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq,Bool.and_eq_true_iff]
    obtain ⟨_,a⟩ := hs
    obtain ⟨_,aa⟩ := hb
    omega
  simp only [sameWindow,okPair,cs,ps,ls,rs,cb,pb,lb,rb,pair]

def earlierFrame (cur : TapeFrame) : Nat → List TapeFrame → Nat → Nat → Bool
  | _,[],_,_ => false
  | i,b::bs,lo,hi =>
    let l := Nat.min lo (pos b)
    let h := Nat.max hi (pos b)
    match i with
    | 0 => sameWindow cur b l h
    | j+1 => earlierFrame cur j bs l h
theorem earlierFrame_eq {tb : Program 4} {z s : Snap} {ss : List Snap} (hs : FrameBounds s)
    (hist : Past tb z ss) (i lo hi : Nat) : earlierFrame (frameOf s) i (ss.map frameOf) lo hi = atPair s i ss lo hi := by
  induction ss generalizing z i lo hi with
  | nil => cases i <;> rfl
  | cons b bs ih =>
    obtain ⟨p,small,_,_,prev⟩ := hist
    have hb := frameBounds p (by omega)
    have posb := (frameFields hb).2.1
    cases i <;> simp only [List.map_cons,earlierFrame,atPair,posb,sameWindow_eq hs hb,ih prev]
theorem index_key (k : Key 4) : (Fin.ofNat 4 (index k/2),Fin.ofNat 2 (index k)) = k := by
  rcases k with ⟨q,a⟩
  fin_cases q <;> fin_cases a <;> rfl

def replay (mats : List MatrixData) : Nat → Nat → Program 4 → Nat → Hints → Nat → TapeFrame → List TapeFrame → Bool
  | 0,_,_,_,_,_,_,_ => true
  | f+1,i,tb,c,h,n,s,ss =>
    let tag := Nat.mod i 65536
    bif Nat.beq tag 0 then !(Nat.beq (hit h) 0) else
    bif Nat.beq tag 1 then BB4.GuardWide.wideEasy tb else
    bif Nat.ble 32768 tag then
      match mats[tag-32768]? with
      | none => false
      | some m => matrixOK tb m
    else
      let steps := (tag-2)%128
      bif Nat.beq f 0 && Nat.ble tag 129 then
        Nat.blt steps n && imminent c steps ((ctrl s)/2) (left s) ((ctrl s)%2) (right s)
      else bif Nat.ble steps n then
        match runFrames c steps s ss with
        | none => false
        | some (z,hs) =>
          bif Nat.ble 130 tag then earlierFrame z ((tag-130)/128) hs (pos z) (pos z)
          else
            Nat.blt steps n && Nat.beq (read c (ctrl z)) 16 &&
            (bif Nat.beq f 0 then true else
              forceNat (ctrl z) fun keyNum =>
              forceNat (h.holes ^^^ (1 <<< keyNum)) fun hh =>
              let col := column keyNum
              forceNat (Nat.land h.fixed (BB4.HoleAtlas.atlas (hh%256))) fun eligible =>
              each fun v m =>
                let opt := Nat.shiftRight col (Nat.mul 80 v)
                bif Nat.beq (Nat.land eligible opt) 0 then
                  forceNat (filled c keyNum v) fun packed =>
                  forceNat (Nat.land h.fixed opt) fun ff =>
                    forceNat (subword i f v) fun bits =>
                      replay mats f bits (((Fin.ofNat 4 (keyNum/2),Fin.ofNat 2 keyNum),m)::tb) packed ⟨ff,hh⟩ (n-steps) z hs
                else true)
      else false

theorem replay_sound {ad : Advice} {i f t n : Nat} {tb : Program 4} {h : Hints}
    {s : Snap} {ss : List Snap} (fam : Good tb h) (p : Reach tb t s) (sum : t+n=107)
    (prev : Past tb s ss) (cap : (holes tb).card ≤ f)
    (ok : replay ad.2 f i tb (encode (ofTable tb)) h n (frameOf s) (ss.map frameOf) = true) : TreeBound 107 tb := by
  induction f generalizing i tb h t n s ss with
  | zero =>
    intro M hm
    exact Or.inr fun M0 => C14H2.no_holes_invariant M0 hm (by omega)
  | succ f ih =>
    rw [replay] at ok
    generalize htag : Nat.mod i 65536 = tag at ok
    simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq] at ok
    split at ok
    · apply hit_sound fam
      intro hz
      rw [hz] at ok
      contradiction
    split at ok
    · exact BB4.GuardWide.wideEasy_sound ok
    split at ok
    · split at ok
      · contradiction
      · exact matrix_sound ok
    split at ok
    next leaf =>
      have ⟨depth,_⟩ := Bool.and_eq_true_iff.mp leaf
      have eq := Nat.eq_of_beq_eq_true depth
      have ⟨time,yes⟩ := Bool.and_eq_true_iff.mp ok
      rw [Nat.blt_eq] at time
      obtain ⟨sk,_,sl,sr⟩ := frameFields (frameBounds p (by omega))
      have ha := (bounds p).2
      rw [sk,sl,sr,show (2*s.state+s.head)/2=s.state by omega,show (2*s.state+s.head)%2=s.head by omega] at yes
      exact imminent_sound p _ (by omega) (by omega) yes
    split at ok
    next small =>
      split at ok
      · contradiction
      next u us e =>
        obtain ⟨z,hs,rfl,rfl,reached,hist⟩ := runFrames_sound p prev _ (by omega) e
        have smallZ := frameBounds reached (by omega)
        have ⟨ct,ps,_,_⟩ := frameFields smallZ
        have keyNum : ctrl (frameOf z) = index (key z) := by
          obtain ⟨q,a⟩ := bounds reached
          change ctrl (frameOf z) = 2*(z.state%4)+z.head%2
          simpa only [Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt a] using ct
        split at ok
        · rw [ps,earlierFrame_eq smallZ hist] at ok
          exact search_ok z _ hist
            ⟨le_rfl,le_rfl,le_rfl,by have := time_pos reached; omega,
              by have := time_pos reached; omega,by intro mir anchor _; rw [Nat.sub_self]; rfl⟩ (pair_search ok)
        · obtain ⟨⟨time,halt⟩,branches⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
          rw [Nat.blt_eq] at time
          have val := read_current reached
          change read _ (2*z.state+z.head) = _ at val
          rw [ct,val,Nat.beq_eq] at halt
          rw [keyNum] at branches
          have hole : tb.get (key z)=none := by
            cases g : tb.get (key z)
            · rfl
            · rename_i m
              have bound := (BB4.GuardDigits.fields m).1
              simp only [command,g] at halt
              omega
          let rest := n-((tag-2)%128)
          have total : t+((tag-2)%128)+rest = 107 := by dsimp only [rest]; omega
          have first := genuine (r := rest) reached total (by dsimp only [rest]; omega) rfl hole
          apply branch_bound first
          intro m
          by_cases easy : hit (update h (key z) m) ≠ 0
          · exact hit_sound (update_good fam _ m) easy
          have ez := Classical.not_not.mp easy
          apply ih (i := subword i f (entryId (some m))) (update_good fam _ m) (fill hole m reached) total
            (past_fill hole m hist)
          · rw [holes_add,Finset.card_erase_of_mem (missing_is_hole first)]
            omega
          · cases f with
            | zero => rfl
            | succ f =>
              simp only [Nat.succ_ne_zero,if_false,forceNat_eq,each_eq] at branches
              have here := List.all_eq_true.mp branches m (mem_moves m)
              rw [cover_child,ez] at here
              simpa only [Bool.cond_eq_ite,Nat.beq_eq,ez,if_true,
                filled_encode _ _ hole,index_key,opts_index,Nat.land_eq,rest,update] using here
    · contradiction

def verify (ad : Advice) (f : Nat) (tb : Program 4) :=
  replay ad.2 f ad.1 tb (encode (ofTable tb)) (BB4.FamilyHint.initial tb) 107 (frameOf BB4.GuardReach.initial) []
theorem verified {ad : Advice} {f : Nat} {tb : Program 4} (cap : (holes tb).card ≤ f)
    (ok : verify ad f tb = true) : TreeBound 107 tb :=
  replay_sound (ss := []) (BB4.FamilyHint.initial_good tb) .start rfl (by trivial) cap ok
end BB4.Replay
namespace BB4.Replay
open BeaverBound BB4.Search BB4.TableCode BB4.Guard BB4.GuardReach BB4.BoolBench
open BB4.GuardHistory BB4.FamilyHint BB4.FarFast

def firstPair (cur : Snap) : List Snap → Nat → Nat → Option Nat
  | [],_,_ => none
  | b::bs,lo,hi =>
    let l := min lo b.pos
    let h := max hi b.pos
    if okPair cur b l h then some 0 else (firstPair cur bs l h).map (·+1)

inductive Pick where
  | far | cycle (back : Nat) (s : Snap) | hole (s : Snap) (hs : List Snap)

def survey (stop : Bool) (code : Code) : Nat → Snap → List Snap → Pick
  | 0,_,_ => .far
  | n+1,s,ss =>
    if s.time ≥ 24 && stop then .far else
    let v := value code s.state s.head
    if v=16 then .hole s ss else
    let z := next v s
    let hs := s::ss
    match firstPair z hs z.pos z.pos with
    | some j => .cycle j z
    | none => survey stop code n z hs

def exportMatrix (tb : Program 4) (code : Code) : Option MatrixData :=
  let x := codeKey code
  let y := codeKey (swapped code)
  let k := min x y
  if k==2645675033 || k==2694653968 then none else
    let r := reader k
    let sw := decide (4 ≤ r.2.size ∧ y<x)
    let t := if sw then BB4.Sym.program tb else tb
    let c := BB4.Matrix.certificate t r
    some (sw,c.mirror,c.dfa.extraStates,c.dfa.code,c.edges,c.blankReach)

abbrev Record := Nat × Nat × Option MatrixData

def collect : Nat → Nat → Program 4 → Code → Hints → Nat → Snap → List Snap → List Record
  | 0,_,_,_,_,_,_,_ => []
  | f+1,i,tb,c,h,n,s,ss =>
    if hit h ≠ 0 then [] else
    match survey (farHint c) c n s ss with
    | .far => [(i,1,exportMatrix tb c)]
    | .cycle back z => [(i,130+128*back+(z.time-s.time),none)]
    | .hole z hs =>
      let dur := z.time-s.time
      (i,2+dur,none) :: (if f=0 then [] else
        let k := key z
        (moves 4).flatMap fun m =>
          collect f (i+16+spanBits f * entryId (some m)) ((k,m)::tb) (put c k m) (update h k m) (n-dur) z hs)

def advise (f : Nat) (tb : Program 4) : Advice := Id.run do
  let rows := collect f 0 tb (ofTable tb) (BB4.FamilyHint.initial tb) 107 BB4.GuardReach.initial []
  let mut word := 0
  let mut ms : Array MatrixData := #[]
  for (i,t,mat) in rows do
    if let some m := mat then
      word := word ||| ((32768+ms.size) <<< i)
      ms := ms.push m
    else word := word ||| (t <<< i)
  return (word,ms.toList)
end BB4.Replay

namespace BB4.Search
open BeaverBound BB4.Replay

abbrev InputAdvice (_f : Nat) (_tb : Program 4) := Advice
/-- The interpreter supplies data only. The kernel checks it against the given program. -/
def computed {f : Nat} {tb : Program 4} : InputAdvice f tb := advise f tb

theorem solved {tb : Program 4} (f : Nat)
    (ad : InputAdvice f tb := by exact eval% BB4.Search.computed)
    (cap : (holes tb).card ≤ f := by decide)
    (ok : verify ad f tb = true := by
      set_option maxRecDepth 16000 in decide +kernel) : TreeBound 107 tb :=
  verified cap ok

end BB4.Search

namespace BB4.Search
open BeaverBound

/-- Until either spare state is used, interchanging 2 and 3 fixes the parent table. -/
theorem firstUnused {k : Key 4} {tb : Program 4}
    (stable : BB4.Sym.program tb = tb) (fixed : BB4.Sym.key k = k)
    (bound : ∀ (q : Fin 3) (a : Symbol) (d : Bool),
      TreeBound 107 ((k,⟨q.castLE (by decide),a,d⟩)::tb)) :
    ∀ m, TreeBound 107 ((k,m)::tb) := by
  rintro ⟨q,a,d⟩
  fin_cases q
  · exact bound 0 a d
  · exact bound 1 a d
  · exact bound 2 a d
  · apply BB4.Sym.swapBound
    change TreeBound 107 ((BB4.Sym.key k, BB4.Sym.move ⟨3,a,d⟩)::BB4.Sym.program tb)
    rw [fixed,stable]
    exact bound 2 a d

end BB4.Search

namespace BB4.Search
open BeaverBound BB4.Replay

def numberedMove (v : Nat) : Move 4 :=
  ⟨Fin.ofNat 4 (v/4),Fin.ofNat 2 (v/2),Nat.beq (v%2) 1⟩

def third (r v : Nat) : Program 4 :=
  let k := (0xb2c618208000924000600 / 8^r) % 8
  [((Fin.ofNat 4 (k/2),Fin.ofNat 2 k),numberedMove v),
    ((1,0),numberedMove (r%16)),((0,0),⟨1,Fin.ofNat 2 (r/16),false⟩)]

def prepareRow (tb : Program 4) (k : Key 4) (count : Nat) : List Advice :=
  ((moves 4).take count).map fun m => advise 4 ((k,m)::tb)

def quadruple (tb : Program 4) (k : Key 4) (row : List Advice) (q : Fin 4) : Bool :=
  let test := fun (a : Symbol) (d : Bool) =>
    let m : Move 4 := ⟨q,a,d⟩
    verify (row[entryId (some m)]?.getD (0,[])) 4 ((k,m)::tb)
  (List.finRange 2).all fun a => test a false && test a true

theorem from_quad {tb : Program 4} {k : Key 4} {row : List Advice} {q : Fin 4}
    (cap : (holes tb).card ≤ 5) (hole : k ∈ holes tb)
    (ok : quadruple tb k row q = true) (a : Symbol) (d : Bool) :
    TreeBound 107 ((k,⟨q,a,d⟩)::tb) := by
  apply verified (ad := row[entryId (some ⟨q,a,d⟩)]?.getD (0,[])) (f := 4)
  · rw [holes_add,Finset.card_erase_of_mem hole]
    omega
  · have hh := Bool.and_eq_true_iff.mp (allFin ok a)
    cases d
    · exact hh.1
    · exact hh.2

theorem rowThree {tb : Program 4} (k : Key 4) (row : List Advice)
    (first : BB4.Packed.missing tb = some k := by decide +kernel)
    (cap : (holes tb).card ≤ 5 := by decide)
    (stable : BB4.Sym.program tb = tb := by rfl) (fixed : BB4.Sym.key k = k := by rfl)
    (h0 : quadruple tb k row 0 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    (h1 : quadruple tb k row 1 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    (h2 : quadruple tb k row 2 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    : TreeBound 107 tb := by
  have hole := missing_is_hole ((BB4.Packed.missing_eq tb).symm.trans first)
  apply packed_branch first
  apply firstUnused stable fixed
  intro q a d
  fin_cases q
  · exact from_quad cap hole h0 a d
  · exact from_quad cap hole h1 a d
  · exact from_quad cap hole h2 a d

theorem rowFour {tb : Program 4} (k : Key 4) (row : List Advice)
    (first : BB4.Packed.missing tb = some k := by decide +kernel)
    (cap : (holes tb).card ≤ 5 := by decide)
    (h0 : quadruple tb k row 0 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    (h1 : quadruple tb k row 1 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    (h2 : quadruple tb k row 2 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    (h3 : quadruple tb k row 3 = true := by set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel)
    : TreeBound 107 tb := by
  have hole := missing_is_hole ((BB4.Packed.missing_eq tb).symm.trans first)
  apply packed_branch first
  rintro ⟨q,a,d⟩
  fin_cases q
  · exact from_quad cap hole h0 a d
  · exact from_quad cap hole h1 a d
  · exact from_quad cap hole h2 a d
  · exact from_quad cap hole h3 a d

theorem branch0 : TreeBound 107 (third 3 0) := solved 5
theorem branch1 : TreeBound 107 (third 3 1) := solved 5
theorem branch2 : TreeBound 107 (third 3 2) := solved 5
theorem branch3 : TreeBound 107 (third 3 3) := solved 5
theorem branch4 : TreeBound 107 (third 3 4) := solved 5
theorem branch5 : TreeBound 107 (third 3 5) := solved 5
def hints7 : List Advice := eval% prepareRow (third 3 6) (0,1) 12
theorem branch6 : TreeBound 107 (third 3 6) := rowThree (0,1) hints7
theorem branch7 : TreeBound 107 (third 3 7) := solved 5
def hints9 : List Advice := eval% prepareRow (third 3 8) (2,0) 16
theorem branch8 : TreeBound 107 (third 3 8) := rowFour (2,0) hints9
def hints10 : List Advice := eval% prepareRow (third 3 9) (2,0) 16
theorem branch9 : TreeBound 107 (third 3 9) := rowFour (2,0) hints10
def hints11 : List Advice := eval% prepareRow (third 3 10) (2,0) 16
theorem branch10 : TreeBound 107 (third 3 10) := rowFour (2,0) hints11
def hints12 : List Advice := eval% prepareRow (third 3 11) (2,0) 16
theorem branch11 : TreeBound 107 (third 3 11) := rowFour (2,0) hints12
theorem branch12 : TreeBound 107 (third 8 0) := solved 5
theorem branch13 : TreeBound 107 (third 8 1) := solved 5
theorem branch14 : TreeBound 107 (third 8 2) := solved 5
def hints16 : List Advice := eval% prepareRow (third 8 3) (1,1) 16
theorem branch15 : TreeBound 107 (third 8 3) := rowFour (1,1) hints16
theorem branch16 : TreeBound 107 (third 8 4) := solved 5
theorem branch17 : TreeBound 107 (third 8 5) := solved 5
theorem branch18 : TreeBound 107 (third 8 6) := solved 5
def hints20 : List Advice := eval% prepareRow (third 8 7) (2,1) 16
theorem branch19 : TreeBound 107 (third 8 7) := rowFour (2,1) hints20
theorem branch20 : TreeBound 107 (third 8 8) := solved 5
theorem branch21 : TreeBound 107 (third 8 9) := solved 5
theorem branch22 : TreeBound 107 (third 8 10) := solved 5
theorem branch23 : TreeBound 107 (third 8 11) := solved 5
def hints25 : List Advice := eval% prepareRow (third 8 12) (3,0) 16
theorem branch24 : TreeBound 107 (third 8 12) := rowFour (3,0) hints25
def hints26 : List Advice := eval% prepareRow (third 8 13) (3,0) 16
theorem branch25 : TreeBound 107 (third 8 13) := rowFour (3,0) hints26
def hints27 : List Advice := eval% prepareRow (third 8 14) (3,0) 16
theorem branch26 : TreeBound 107 (third 8 14) := rowFour (3,0) hints27
def hints28 : List Advice := eval% prepareRow (third 8 15) (3,0) 16
theorem branch27 : TreeBound 107 (third 8 15) := rowFour (3,0) hints28
theorem branch28 : TreeBound 107 (third 9 0) := solved 5
theorem branch29 : TreeBound 107 (third 9 1) := solved 5
theorem branch30 : TreeBound 107 (third 9 2) := solved 5
def hints32 : List Advice := eval% prepareRow (third 9 3) (1,1) 16
theorem branch31 : TreeBound 107 (third 9 3) := rowFour (1,1) hints32
theorem branch32 : TreeBound 107 (third 9 4) := solved 5
theorem branch33 : TreeBound 107 (third 9 5) := solved 5
def hints35 : List Advice := eval% prepareRow (third 9 6) (2,1) 16
theorem branch34 : TreeBound 107 (third 9 6) := rowFour (2,1) hints35
theorem branch35 : TreeBound 107 (third 9 7) := solved 5
theorem branch36 : TreeBound 107 (third 9 8) := solved 5
theorem branch37 : TreeBound 107 (third 9 9) := solved 5
theorem branch38 : TreeBound 107 (third 9 10) := solved 5
theorem branch39 : TreeBound 107 (third 9 11) := solved 5
def hints41 : List Advice := eval% prepareRow (third 9 12) (3,0) 16
theorem branch40 : TreeBound 107 (third 9 12) := rowFour (3,0) hints41
def hints42 : List Advice := eval% prepareRow (third 9 13) (3,0) 16
theorem branch41 : TreeBound 107 (third 9 13) := rowFour (3,0) hints42
def hints43 : List Advice := eval% prepareRow (third 9 14) (3,0) 16
theorem branch42 : TreeBound 107 (third 9 14) := rowFour (3,0) hints43
def hints44 : List Advice := eval% prepareRow (third 9 15) (3,0) 16
theorem branch43 : TreeBound 107 (third 9 15) := rowFour (3,0) hints44
theorem branch44 : TreeBound 107 (third 10 0) := solved 5
def hints46 : List Advice := eval% prepareRow (third 10 1) (0,1) 16
theorem branch45 : TreeBound 107 (third 10 1) := rowFour (0,1) hints46
theorem branch46 : TreeBound 107 (third 10 2) := solved 5
def hints48 : List Advice := eval% prepareRow (third 10 3) (0,1) 16
theorem branch47 : TreeBound 107 (third 10 3) := rowFour (0,1) hints48
theorem branch48 : TreeBound 107 (third 10 4) := solved 5
def hints50 : List Advice := eval% prepareRow (third 10 5) (1,1) 16
theorem branch49 : TreeBound 107 (third 10 5) := rowFour (1,1) hints50
theorem branch50 : TreeBound 107 (third 10 6) := solved 5
def hints52 : List Advice := eval% prepareRow (third 10 7) (1,1) 16
theorem branch51 : TreeBound 107 (third 10 7) := rowFour (1,1) hints52
theorem branch52 : TreeBound 107 (third 10 8) := solved 5
def hints54 : List Advice := eval% prepareRow (third 10 9) (2,1) 16
theorem branch53 : TreeBound 107 (third 10 9) := rowFour (2,1) hints54
theorem branch54 : TreeBound 107 (third 10 10) := solved 5
def hints56 : List Advice := eval% prepareRow (third 10 11) (2,1) 16
theorem branch55 : TreeBound 107 (third 10 11) := rowFour (2,1) hints56
def hints57 : List Advice := eval% prepareRow (third 10 12) (3,0) 16
theorem branch56 : TreeBound 107 (third 10 12) := rowFour (3,0) hints57
def hints58 : List Advice := eval% prepareRow (third 10 13) (3,1) 16
theorem branch57 : TreeBound 107 (third 10 13) := rowFour (3,1) hints58
def hints59 : List Advice := eval% prepareRow (third 10 14) (3,0) 16
theorem branch58 : TreeBound 107 (third 10 14) := rowFour (3,0) hints59
def hints60 : List Advice := eval% prepareRow (third 10 15) (3,1) 16
theorem branch59 : TreeBound 107 (third 10 15) := rowFour (3,1) hints60
def hints61 : List Advice := eval% prepareRow (third 11 0) (0,1) 16
theorem branch60 : TreeBound 107 (third 11 0) := rowFour (0,1) hints61
theorem branch61 : TreeBound 107 (third 11 1) := solved 5
def hints63 : List Advice := eval% prepareRow (third 11 2) (0,1) 16
theorem branch62 : TreeBound 107 (third 11 2) := rowFour (0,1) hints63
def hints64 : List Advice := eval% prepareRow (third 11 3) (1,1) 16
theorem branch63 : TreeBound 107 (third 11 3) := rowFour (1,1) hints64
def hints65 : List Advice := eval% prepareRow (third 11 4) (1,1) 16
theorem branch64 : TreeBound 107 (third 11 4) := rowFour (1,1) hints65
theorem branch65 : TreeBound 107 (third 11 5) := solved 5
def hints67 : List Advice := eval% prepareRow (third 11 6) (1,1) 16
theorem branch66 : TreeBound 107 (third 11 6) := rowFour (1,1) hints67
theorem branch67 : TreeBound 107 (third 11 7) := solved 5
def hints69 : List Advice := eval% prepareRow (third 11 8) (2,1) 16
theorem branch68 : TreeBound 107 (third 11 8) := rowFour (2,1) hints69
theorem branch69 : TreeBound 107 (third 11 9) := solved 5
def hints71 : List Advice := eval% prepareRow (third 11 10) (2,1) 16
theorem branch70 : TreeBound 107 (third 11 10) := rowFour (2,1) hints71
theorem branch71 : TreeBound 107 (third 11 11) := solved 5
def hints73 : List Advice := eval% prepareRow (third 11 12) (3,1) 16
theorem branch72 : TreeBound 107 (third 11 12) := rowFour (3,1) hints73
def hints74 : List Advice := eval% prepareRow (third 11 13) (3,0) 16
theorem branch73 : TreeBound 107 (third 11 13) := rowFour (3,0) hints74
def hints75 : List Advice := eval% prepareRow (third 11 14) (3,1) 16
theorem branch74 : TreeBound 107 (third 11 14) := rowFour (3,1) hints75
def hints76 : List Advice := eval% prepareRow (third 11 15) (3,0) 16
theorem branch75 : TreeBound 107 (third 11 15) := rowFour (3,0) hints76
theorem branch76 : TreeBound 107 (third 17 0) := solved 5
theorem branch77 : TreeBound 107 (third 17 1) := solved 5
theorem branch78 : TreeBound 107 (third 17 2) := solved 5
def hints80 : List Advice := eval% prepareRow (third 17 3) (1,1) 12
theorem branch79 : TreeBound 107 (third 17 3) := rowThree (1,1) hints80
theorem branch80 : TreeBound 107 (third 17 4) := solved 5
theorem branch81 : TreeBound 107 (third 17 5) := solved 5
theorem branch82 : TreeBound 107 (third 17 6) := solved 5
theorem branch83 : TreeBound 107 (third 17 7) := solved 5
def hints85 : List Advice := eval% prepareRow (third 17 8) (2,0) 16
theorem branch84 : TreeBound 107 (third 17 8) := rowFour (2,0) hints85
def hints86 : List Advice := eval% prepareRow (third 17 9) (2,0) 16
theorem branch85 : TreeBound 107 (third 17 9) := rowFour (2,0) hints86
def hints87 : List Advice := eval% prepareRow (third 17 10) (2,0) 16
theorem branch86 : TreeBound 107 (third 17 10) := rowFour (2,0) hints87
def hints88 : List Advice := eval% prepareRow (third 17 11) (2,0) 16
theorem branch87 : TreeBound 107 (third 17 11) := rowFour (2,0) hints88
theorem branch88 : TreeBound 107 (third 19 0) := solved 5
theorem branch89 : TreeBound 107 (third 19 1) := solved 5
theorem branch90 : TreeBound 107 (third 19 2) := solved 5
def hints92 : List Advice := eval% prepareRow (third 19 3) (1,1) 12
theorem branch91 : TreeBound 107 (third 19 3) := rowThree (1,1) hints92
def hints93 : List Advice := eval% prepareRow (third 19 4) (1,1) 12
theorem branch92 : TreeBound 107 (third 19 4) := rowThree (1,1) hints93
def hints94 : List Advice := eval% prepareRow (third 19 5) (1,1) 12
theorem branch93 : TreeBound 107 (third 19 5) := rowThree (1,1) hints94
def hints95 : List Advice := eval% prepareRow (third 19 6) (1,1) 12
theorem branch94 : TreeBound 107 (third 19 6) := rowThree (1,1) hints95
def hints96 : List Advice := eval% prepareRow (third 19 7) (1,1) 12
theorem branch95 : TreeBound 107 (third 19 7) := rowThree (1,1) hints96
def hints97 : List Advice := eval% prepareRow (third 19 8) (2,1) 16
theorem branch96 : TreeBound 107 (third 19 8) := rowFour (2,1) hints97
def hints98 : List Advice := eval% prepareRow (third 19 9) (2,0) 16
theorem branch97 : TreeBound 107 (third 19 9) := rowFour (2,0) hints98
def hints99 : List Advice := eval% prepareRow (third 19 10) (2,1) 16
theorem branch98 : TreeBound 107 (third 19 10) := rowFour (2,1) hints99
def hints100 : List Advice := eval% prepareRow (third 19 11) (2,0) 16
theorem branch99 : TreeBound 107 (third 19 11) := rowFour (2,0) hints100
theorem branch100 : TreeBound 107 (third 21 0) := solved 5
theorem branch101 : TreeBound 107 (third 21 1) := solved 5
theorem branch102 : TreeBound 107 (third 21 2) := solved 5
def hints104 : List Advice := eval% prepareRow (third 21 3) (0,1) 12
theorem branch103 : TreeBound 107 (third 21 3) := rowThree (0,1) hints104
theorem branch104 : TreeBound 107 (third 21 4) := solved 5
theorem branch105 : TreeBound 107 (third 21 5) := solved 5
theorem branch106 : TreeBound 107 (third 21 6) := solved 5
theorem branch107 : TreeBound 107 (third 21 7) := solved 5
def hints109 : List Advice := eval% prepareRow (third 21 8) (2,0) 16
theorem branch108 : TreeBound 107 (third 21 8) := rowFour (2,0) hints109
def hints110 : List Advice := eval% prepareRow (third 21 9) (2,0) 16
theorem branch109 : TreeBound 107 (third 21 9) := rowFour (2,0) hints110
def hints111 : List Advice := eval% prepareRow (third 21 10) (2,0) 16
theorem branch110 : TreeBound 107 (third 21 10) := rowFour (2,0) hints111
def hints112 : List Advice := eval% prepareRow (third 21 11) (2,0) 16
theorem branch111 : TreeBound 107 (third 21 11) := rowFour (2,0) hints112
def hints113 : List Advice := eval% prepareRow (third 23 0) (0,1) 12
theorem branch112 : TreeBound 107 (third 23 0) := rowThree (0,1) hints113
theorem branch113 : TreeBound 107 (third 23 1) := solved 5
def hints115 : List Advice := eval% prepareRow (third 23 2) (0,1) 12
theorem branch114 : TreeBound 107 (third 23 2) := rowThree (0,1) hints115
def hints116 : List Advice := eval% prepareRow (third 23 3) (0,1) 12
theorem branch115 : TreeBound 107 (third 23 3) := rowThree (0,1) hints116
theorem branch116 : TreeBound 107 (third 23 4) := solved 5
theorem branch117 : TreeBound 107 (third 23 5) := solved 5
theorem branch118 : TreeBound 107 (third 23 6) := solved 5
theorem branch119 : TreeBound 107 (third 23 7) := solved 5
def hints121 : List Advice := eval% prepareRow (third 23 8) (2,1) 16
theorem branch120 : TreeBound 107 (third 23 8) := rowFour (2,1) hints121
def hints122 : List Advice := eval% prepareRow (third 23 9) (2,0) 16
theorem branch121 : TreeBound 107 (third 23 9) := rowFour (2,0) hints122
def hints123 : List Advice := eval% prepareRow (third 23 10) (2,1) 16
theorem branch122 : TreeBound 107 (third 23 10) := rowFour (2,1) hints123
def hints124 : List Advice := eval% prepareRow (third 23 11) (2,0) 16
theorem branch123 : TreeBound 107 (third 23 11) := rowFour (2,0) hints124
theorem branch124 : TreeBound 107 (third 24 0) := solved 5
theorem branch125 : TreeBound 107 (third 24 1) := solved 5
theorem branch126 : TreeBound 107 (third 24 2) := solved 5
def hints128 : List Advice := eval% prepareRow (third 24 3) (1,1) 16
theorem branch127 : TreeBound 107 (third 24 3) := rowFour (1,1) hints128
theorem branch128 : TreeBound 107 (third 24 4) := solved 5
theorem branch129 : TreeBound 107 (third 24 5) := solved 5
theorem branch130 : TreeBound 107 (third 24 6) := solved 5
def hints132 : List Advice := eval% prepareRow (third 24 7) (2,1) 16
theorem branch131 : TreeBound 107 (third 24 7) := rowFour (2,1) hints132
theorem branch132 : TreeBound 107 (third 24 8) := solved 5
def hints134 : List Advice := eval% prepareRow (third 24 9) (2,1) 16
theorem branch133 : TreeBound 107 (third 24 9) := rowFour (2,1) hints134
theorem branch134 : TreeBound 107 (third 24 10) := solved 5
def hints136 : List Advice := eval% prepareRow (third 24 11) (2,1) 16
theorem branch135 : TreeBound 107 (third 24 11) := rowFour (2,1) hints136
def hints137 : List Advice := eval% prepareRow (third 24 12) (3,0) 16
theorem branch136 : TreeBound 107 (third 24 12) := rowFour (3,0) hints137
def hints138 : List Advice := eval% prepareRow (third 24 13) (3,0) 16
theorem branch137 : TreeBound 107 (third 24 13) := rowFour (3,0) hints138
def hints139 : List Advice := eval% prepareRow (third 24 14) (3,0) 16
theorem branch138 : TreeBound 107 (third 24 14) := rowFour (3,0) hints139
def hints140 : List Advice := eval% prepareRow (third 24 15) (3,0) 16
theorem branch139 : TreeBound 107 (third 24 15) := rowFour (3,0) hints140
theorem branch140 : TreeBound 107 (third 25 0) := solved 5
theorem branch141 : TreeBound 107 (third 25 1) := solved 5
theorem branch142 : TreeBound 107 (third 25 2) := solved 5
def hints144 : List Advice := eval% prepareRow (third 25 3) (1,1) 16
theorem branch143 : TreeBound 107 (third 25 3) := rowFour (1,1) hints144
def hints145 : List Advice := eval% prepareRow (third 25 4) (2,0) 16
theorem branch144 : TreeBound 107 (third 25 4) := rowFour (2,0) hints145
def hints146 : List Advice := eval% prepareRow (third 25 5) (2,0) 16
theorem branch145 : TreeBound 107 (third 25 5) := rowFour (2,0) hints146
theorem branch146 : TreeBound 107 (third 25 6) := solved 5
def hints148 : List Advice := eval% prepareRow (third 25 7) (2,0) 16
theorem branch147 : TreeBound 107 (third 25 7) := rowFour (2,0) hints148
def hints149 : List Advice := eval% prepareRow (third 25 8) (2,0) 16
theorem branch148 : TreeBound 107 (third 25 8) := rowFour (2,0) hints149
def hints150 : List Advice := eval% prepareRow (third 25 9) (2,0) 16
theorem branch149 : TreeBound 107 (third 25 9) := rowFour (2,0) hints150
def hints151 : List Advice := eval% prepareRow (third 25 10) (2,0) 16
theorem branch150 : TreeBound 107 (third 25 10) := rowFour (2,0) hints151
def hints152 : List Advice := eval% prepareRow (third 25 11) (2,0) 16
theorem branch151 : TreeBound 107 (third 25 11) := rowFour (2,0) hints152
def hints153 : List Advice := eval% prepareRow (third 25 12) (3,0) 16
theorem branch152 : TreeBound 107 (third 25 12) := rowFour (3,0) hints153
def hints154 : List Advice := eval% prepareRow (third 25 13) (3,0) 16
theorem branch153 : TreeBound 107 (third 25 13) := rowFour (3,0) hints154
def hints155 : List Advice := eval% prepareRow (third 25 14) (3,0) 16
theorem branch154 : TreeBound 107 (third 25 14) := rowFour (3,0) hints155
def hints156 : List Advice := eval% prepareRow (third 25 15) (3,0) 16
theorem branch155 : TreeBound 107 (third 25 15) := rowFour (3,0) hints156
theorem branch156 : TreeBound 107 (third 26 0) := solved 5
def hints158 : List Advice := eval% prepareRow (third 26 1) (0,1) 16
theorem branch157 : TreeBound 107 (third 26 1) := rowFour (0,1) hints158
theorem branch158 : TreeBound 107 (third 26 2) := solved 5
def hints160 : List Advice := eval% prepareRow (third 26 3) (0,1) 16
theorem branch159 : TreeBound 107 (third 26 3) := rowFour (0,1) hints160
theorem branch160 : TreeBound 107 (third 26 4) := solved 5
def hints162 : List Advice := eval% prepareRow (third 26 5) (1,1) 16
theorem branch161 : TreeBound 107 (third 26 5) := rowFour (1,1) hints162
theorem branch162 : TreeBound 107 (third 26 6) := solved 5
def hints164 : List Advice := eval% prepareRow (third 26 7) (1,1) 16
theorem branch163 : TreeBound 107 (third 26 7) := rowFour (1,1) hints164
theorem branch164 : TreeBound 107 (third 26 8) := solved 5
def hints166 : List Advice := eval% prepareRow (third 26 9) (2,1) 16
theorem branch165 : TreeBound 107 (third 26 9) := rowFour (2,1) hints166
theorem branch166 : TreeBound 107 (third 26 10) := solved 5
def hints168 : List Advice := eval% prepareRow (third 26 11) (2,1) 16
theorem branch167 : TreeBound 107 (third 26 11) := rowFour (2,1) hints168
def hints169 : List Advice := eval% prepareRow (third 26 12) (3,0) 16
theorem branch168 : TreeBound 107 (third 26 12) := rowFour (3,0) hints169
def hints170 : List Advice := eval% prepareRow (third 26 13) (3,1) 16
theorem branch169 : TreeBound 107 (third 26 13) := rowFour (3,1) hints170
def hints171 : List Advice := eval% prepareRow (third 26 14) (3,0) 16
theorem branch170 : TreeBound 107 (third 26 14) := rowFour (3,0) hints171
def hints172 : List Advice := eval% prepareRow (third 26 15) (3,1) 16
theorem branch171 : TreeBound 107 (third 26 15) := rowFour (3,1) hints172
def hints173 : List Advice := eval% prepareRow (third 27 0) (0,1) 16
theorem branch172 : TreeBound 107 (third 27 0) := rowFour (0,1) hints173
theorem branch173 : TreeBound 107 (third 27 1) := solved 5
def hints175 : List Advice := eval% prepareRow (third 27 2) (0,1) 16
theorem branch174 : TreeBound 107 (third 27 2) := rowFour (0,1) hints175
def hints176 : List Advice := eval% prepareRow (third 27 3) (1,1) 16
theorem branch175 : TreeBound 107 (third 27 3) := rowFour (1,1) hints176
def hints177 : List Advice := eval% prepareRow (third 27 4) (1,1) 16
theorem branch176 : TreeBound 107 (third 27 4) := rowFour (1,1) hints177
def hints178 : List Advice := eval% prepareRow (third 27 5) (2,0) 16
theorem branch177 : TreeBound 107 (third 27 5) := rowFour (2,0) hints178
def hints179 : List Advice := eval% prepareRow (third 27 6) (1,1) 16
theorem branch178 : TreeBound 107 (third 27 6) := rowFour (1,1) hints179
def hints180 : List Advice := eval% prepareRow (third 27 7) (2,0) 16
theorem branch179 : TreeBound 107 (third 27 7) := rowFour (2,0) hints180
def hints181 : List Advice := eval% prepareRow (third 27 8) (2,0) 16
theorem branch180 : TreeBound 107 (third 27 8) := rowFour (2,0) hints181
def hints182 : List Advice := eval% prepareRow (third 27 9) (2,0) 16
theorem branch181 : TreeBound 107 (third 27 9) := rowFour (2,0) hints182
def hints183 : List Advice := eval% prepareRow (third 27 10) (2,0) 16
theorem branch182 : TreeBound 107 (third 27 10) := rowFour (2,0) hints183
def hints184 : List Advice := eval% prepareRow (third 27 11) (2,0) 16
theorem branch183 : TreeBound 107 (third 27 11) := rowFour (2,0) hints184
def hints185 : List Advice := eval% prepareRow (third 27 12) (3,1) 16
theorem branch184 : TreeBound 107 (third 27 12) := rowFour (3,1) hints185
def hints186 : List Advice := eval% prepareRow (third 27 13) (3,0) 16
theorem branch185 : TreeBound 107 (third 27 13) := rowFour (3,0) hints186
def hints187 : List Advice := eval% prepareRow (third 27 14) (3,1) 16
theorem branch186 : TreeBound 107 (third 27 14) := rowFour (3,1) hints187
def hints188 : List Advice := eval% prepareRow (third 27 15) (3,0) 16
theorem branch187 : TreeBound 107 (third 27 15) := rowFour (3,0) hints188
end BB4.Search

namespace BB4.Search
open BeaverBound
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bound00 : TreeBound (n := 4) 107 [((0,0), ⟨0,0,false⟩)] := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_0_0_false : TreeBound (n := 4) 107 (((1,0), ⟨0,0,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_0_0_true : TreeBound (n := 4) 107 (((1,0), ⟨0,0,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_0_1_false : TreeBound (n := 4) 107 (((1,0), ⟨0,1,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_0_1_true : TreeBound (n := 4) 107 (((1,0), ⟨0,1,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  apply branch_bound (k := (1,1)) (by rfl)
  apply firstUnused (by rfl) (by rfl)
  intro q w d
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch0
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_1_0_false : TreeBound (n := 4) 107 (((1,0), ⟨1,0,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_1_0_true : TreeBound (n := 4) 107 (((1,0), ⟨1,0,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_1_1_false : TreeBound (n := 4) 107 (((1,0), ⟨1,1,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_1_1_true : TreeBound (n := 4) 107 (((1,0), ⟨1,1,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_2_0_false : TreeBound (n := 4) 107 (((1,0), ⟨2,0,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17
  · exact branch18
  · exact branch19
  · exact branch20
  · exact branch21
  · exact branch22
  · exact branch23
  · exact branch24
  · exact branch25
  · exact branch26
  · exact branch27

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_2_0_true : TreeBound (n := 4) 107 (((1,0), ⟨2,0,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch28
  · exact branch29
  · exact branch30
  · exact branch31
  · exact branch32
  · exact branch33
  · exact branch34
  · exact branch35
  · exact branch36
  · exact branch37
  · exact branch38
  · exact branch39
  · exact branch40
  · exact branch41
  · exact branch42
  · exact branch43

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_2_1_false : TreeBound (n := 4) 107 (((1,0), ⟨2,1,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch44
  · exact branch45
  · exact branch46
  · exact branch47
  · exact branch48
  · exact branch49
  · exact branch50
  · exact branch51
  · exact branch52
  · exact branch53
  · exact branch54
  · exact branch55
  · exact branch56
  · exact branch57
  · exact branch58
  · exact branch59

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub0_2_1_true : TreeBound (n := 4) 107 (((1,0), ⟨2,1,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch60
  · exact branch61
  · exact branch62
  · exact branch63
  · exact branch64
  · exact branch65
  · exact branch66
  · exact branch67
  · exact branch68
  · exact branch69
  · exact branch70
  · exact branch71
  · exact branch72
  · exact branch73
  · exact branch74
  · exact branch75

theorem sub0_3_0_false : TreeBound (n := 4) 107 (((1,0), ⟨3,0,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact BB4.Sym.second 0 0 false sub0_2_0_false

theorem sub0_3_0_true : TreeBound (n := 4) 107 (((1,0), ⟨3,0,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact BB4.Sym.second 0 0 true sub0_2_0_true

theorem sub0_3_1_false : TreeBound (n := 4) 107 (((1,0), ⟨3,1,false⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact BB4.Sym.second 0 1 false sub0_2_1_false

theorem sub0_3_1_true : TreeBound (n := 4) 107 (((1,0), ⟨3,1,true⟩) :: [((0,0), ⟨1,0,false⟩)]) := by
  exact BB4.Sym.second 0 1 true sub0_2_1_true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bound10 : TreeBound (n := 4) 107 [((0,0), ⟨1,0,false⟩)] := by
  apply branch_bound (k := (1,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact sub0_0_0_false
  · exact sub0_0_0_true
  · exact sub0_0_1_false
  · exact sub0_0_1_true
  · exact sub0_1_0_false
  · exact sub0_1_0_true
  · exact sub0_1_1_false
  · exact sub0_1_1_true
  · exact sub0_2_0_false
  · exact sub0_2_0_true
  · exact sub0_2_1_false
  · exact sub0_2_1_true
  · exact sub0_3_0_false
  · exact sub0_3_0_true
  · exact sub0_3_1_false
  · exact sub0_3_1_true
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bound01 : TreeBound (n := 4) 107 [((0,0), ⟨0,1,false⟩)] := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_0_0_false : TreeBound (n := 4) 107 (((1,0), ⟨0,0,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_0_0_true : TreeBound (n := 4) 107 (((1,0), ⟨0,0,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (0,1)) (by rfl)
  apply firstUnused (by rfl) (by rfl)
  intro q w d
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch76
  · exact branch77
  · exact branch78
  · exact branch79
  · exact branch80
  · exact branch81
  · exact branch82
  · exact branch83
  · exact branch84
  · exact branch85
  · exact branch86
  · exact branch87

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_0_1_false : TreeBound (n := 4) 107 (((1,0), ⟨0,1,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_0_1_true : TreeBound (n := 4) 107 (((1,0), ⟨0,1,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (0,1)) (by rfl)
  apply firstUnused (by rfl) (by rfl)
  intro q w d
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch88
  · exact branch89
  · exact branch90
  · exact branch91
  · exact branch92
  · exact branch93
  · exact branch94
  · exact branch95
  · exact branch96
  · exact branch97
  · exact branch98
  · exact branch99

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_1_0_false : TreeBound (n := 4) 107 (((1,0), ⟨1,0,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_1_0_true : TreeBound (n := 4) 107 (((1,0), ⟨1,0,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (1,1)) (by rfl)
  apply firstUnused (by rfl) (by rfl)
  intro q w d
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch100
  · exact branch101
  · exact branch102
  · exact branch103
  · exact branch104
  · exact branch105
  · exact branch106
  · exact branch107
  · exact branch108
  · exact branch109
  · exact branch110
  · exact branch111

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_1_1_false : TreeBound (n := 4) 107 (((1,0), ⟨1,1,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact solved 8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_1_1_true : TreeBound (n := 4) 107 (((1,0), ⟨1,1,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (1,1)) (by rfl)
  apply firstUnused (by rfl) (by rfl)
  intro q w d
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch112
  · exact branch113
  · exact branch114
  · exact branch115
  · exact branch116
  · exact branch117
  · exact branch118
  · exact branch119
  · exact branch120
  · exact branch121
  · exact branch122
  · exact branch123

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_2_0_false : TreeBound (n := 4) 107 (((1,0), ⟨2,0,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch124
  · exact branch125
  · exact branch126
  · exact branch127
  · exact branch128
  · exact branch129
  · exact branch130
  · exact branch131
  · exact branch132
  · exact branch133
  · exact branch134
  · exact branch135
  · exact branch136
  · exact branch137
  · exact branch138
  · exact branch139

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_2_0_true : TreeBound (n := 4) 107 (((1,0), ⟨2,0,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (2,1)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch140
  · exact branch141
  · exact branch142
  · exact branch143
  · exact branch144
  · exact branch145
  · exact branch146
  · exact branch147
  · exact branch148
  · exact branch149
  · exact branch150
  · exact branch151
  · exact branch152
  · exact branch153
  · exact branch154
  · exact branch155

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_2_1_false : TreeBound (n := 4) 107 (((1,0), ⟨2,1,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (2,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch156
  · exact branch157
  · exact branch158
  · exact branch159
  · exact branch160
  · exact branch161
  · exact branch162
  · exact branch163
  · exact branch164
  · exact branch165
  · exact branch166
  · exact branch167
  · exact branch168
  · exact branch169
  · exact branch170
  · exact branch171

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sub1_2_1_true : TreeBound (n := 4) 107 (((1,0), ⟨2,1,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  apply branch_bound (k := (2,1)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact branch172
  · exact branch173
  · exact branch174
  · exact branch175
  · exact branch176
  · exact branch177
  · exact branch178
  · exact branch179
  · exact branch180
  · exact branch181
  · exact branch182
  · exact branch183
  · exact branch184
  · exact branch185
  · exact branch186
  · exact branch187

theorem sub1_3_0_false : TreeBound (n := 4) 107 (((1,0), ⟨3,0,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact BB4.Sym.second 1 0 false sub1_2_0_false

theorem sub1_3_0_true : TreeBound (n := 4) 107 (((1,0), ⟨3,0,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact BB4.Sym.second 1 0 true sub1_2_0_true

theorem sub1_3_1_false : TreeBound (n := 4) 107 (((1,0), ⟨3,1,false⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact BB4.Sym.second 1 1 false sub1_2_1_false

theorem sub1_3_1_true : TreeBound (n := 4) 107 (((1,0), ⟨3,1,true⟩) :: [((0,0), ⟨1,1,false⟩)]) := by
  exact BB4.Sym.second 1 1 true sub1_2_1_true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bound11 : TreeBound (n := 4) 107 [((0,0), ⟨1,1,false⟩)] := by
  apply branch_bound (k := (1,0)) (by rfl)
  rintro ⟨q,w,d⟩
  fin_cases q <;> fin_cases w <;> cases d
  · exact sub1_0_0_false
  · exact sub1_0_0_true
  · exact sub1_0_1_false
  · exact sub1_0_1_true
  · exact sub1_1_0_false
  · exact sub1_1_0_true
  · exact sub1_1_1_false
  · exact sub1_1_1_true
  · exact sub1_2_0_false
  · exact sub1_2_0_true
  · exact sub1_2_1_false
  · exact sub1_2_1_true
  · exact sub1_3_0_false
  · exact sub1_3_0_true
  · exact sub1_3_1_false
  · exact sub1_3_1_true

theorem bound : TreeBound (n := 4) 107 [] := by
  apply canonical_start (by decide) (by decide)
  · intro a
    fin_cases a
    · exact bound00
    · exact bound01
  · intro a
    fin_cases a
    · exact bound10
    · exact bound11
end BB4.Search

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_R3_H1_R1.H4 := by
  intro M live
  rcases BB4.Search.bound M (BeaverBound.matches_empty M) with halt | inv
  · exact (live halt).elim
  · apply Completeness14.zfc_complete _
    intro V mem hZFC
    rw [Completeness14.evalM, Completeness14.evalRaw_neg]
    let M0 : StageTwo.ZFCModel := ⟨V, mem, hZFC⟩
    exact C14H2.not_halts_of_invariant M0 M (inv M0)
