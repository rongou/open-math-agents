import OMAReductions.R_Constant14_c14_lower_bound_R3_H1_R1
-- Adapted from proofs/Constant14.c14_ge_5.R1.H1.R1.H2.lean (@Narden91)
import Mathlib.Computability.Partrec
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Tactic

-- Step Constant14.c14_ge_5.R1.H1.R1.H2: existence of a binary Turing machine whose halting is independent of ZFC
-- Credit: @Narden91
-- Credit: @nijv (ZFSet LK soundness & ZFC model from reductions/Constant14.c14_ge_4.R1.lean)
-- Credit: @mucoucah (ZFSet Turing-machine evaluation from proofs/Constant14.c14_ge_4.R1.H3.lean)

/-!
# Proof of `Constant14.c14_ge_5.R1.H1.R1.H2`

Proves the existence of a binary Turing machine whose halting sentence `Constant14.halts M` is
independent of `𝗭𝗙𝗖` (`𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M`) by combining:
1. Soundness of `FFL.FirstOrder.Derivation` and `ZFSet.{0} ⊨ 𝗭𝗙𝗖` (`C14ZFSetSound`).
2. Bidirectional semantic faithfulness of `Constant14.halts M` in `ZFSet.{0}` (`C14ZFSetFaithful`).
3. Primitive-recursive / `Nat.Partrec` enumerability of `𝗭𝗙𝗖`-provable non-halting (`C14H4R1H1`).
4. Productivity of binary Turing machine non-halting via Kleene diagonalization (`C14Ge4H4R1H2`).
-/

namespace C14ZFSetSound

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- Term evaluation in `ZFSet` (there are no function symbols). -/
lemma exTv : ∃ tv : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiterm ℒₛₑₜ ξ n → ZFSet.{0},
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_ξ} {_n} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A Tarski truth predicate for the structure `ZFSet`, for formulas with free variables in any
type `ξ : Type`. Obtained by recursion on formulas; used below through `exEv.choose`. -/
lemma exEv : ∃ ev : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (r : (ℒₛₑₜ).Rel k)
      (v : Fin k → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.nrel r v) ↔ ¬ ev e ε (Semiformula.rel r v))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.and φ ψ) ↔ ev e ε φ ∧ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.or φ ψ) ↔ ev e ε φ ∨ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.all φ) ↔ ∀ d, ev (Matrix.vecCons d e) ε φ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.exs φ) ↔ ∃ d, ev (Matrix.vecCons d e) ε φ)) :=
  ⟨fun {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → ZFSet.{0}) → Prop)
        (fun {_m} _ => True)
        (fun {_m} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {_m} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_m} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_m} _ ih e' => ∀ d, ih (Matrix.vecCons d e'))
        (fun {_m} _ ih e' => ∃ d, ih (Matrix.vecCons d e'))
        n φ e,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

lemma tv_bvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := exTv.choose_spec.1 e ε i

lemma tv_fvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := exTv.choose_spec.2 e ε x

lemma ev_verum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 e ε

lemma ev_falsum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 e ε

lemma ev_rel_eq_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 e ε v

lemma ev_rel_mem_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.1 e ε v

lemma ev_nrel_c {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.nrel r v) ↔ ¬ exEv.choose e ε (Semiformula.rel r v) :=
  exEv.choose_spec.2.2.2.2.1 e ε r v

lemma ev_and_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.and φ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.1 e ε φ ψ

lemma ev_or_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.or φ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 e ε φ ψ

lemma ev_all_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.all φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 e ε φ

lemma ev_exs_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.exs φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2 e ε φ

lemma ev_congr {ξ : Type} {n : ℕ} {e e' : Fin n → ZFSet.{0}} {ε ε' : ξ → ZFSet.{0}}
    (φ : Semiformula ℒₛₑₜ ξ n) (h1 : e = e') (h2 : ε = ε') :
    exEv.choose e ε φ ↔ exEv.choose e' ε' φ := by
  subst h1 h2
  exact Iff.rfl

lemma ev_neg {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.neg φ) ↔ ¬ exEv.choose e ε φ := by
  induction φ with
  | verum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | falsum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | rel r v => simp [Semiformula.neg, ev_nrel_c]
  | nrel r v => simp [Semiformula.neg, ev_nrel_c]
  | and φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | or φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | all φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_forall.symm
  | exs φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_exists.symm

lemma tval_rew {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) = exTv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) i).symm
  | fvar x =>
    exact (tv_fvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) x).symm
  | func f v => exact (f : Empty).elim

lemma tval_bShift {ξ : Type} {n : ℕ} (d : ZFSet.{0}) (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (Matrix.vecCons d e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (Matrix.vecCons d e) ε (Fin.succ i)).trans
      ((Matrix.cons_val_succ d e i).trans (tv_bvar e ε i).symm)
  | fvar x => exact (tv_fvar (Matrix.vecCons d e) ε x).trans (tv_fvar e ε x).symm
  | func f v => exact (f : Empty).elim

lemma tval_q {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (d : ZFSet.{0}) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) :
    (fun i => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.bvar i))) =
      Matrix.vecCons d (fun i => exTv.choose e ε (ω (Semiterm.bvar i))) ∧
    (fun x => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.fvar x))) =
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) := by
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (tv_bvar (Matrix.vecCons d e) ε 0).trans (Matrix.cons_val_zero d e)
    · exact tval_bShift d e ε (ω (Semiterm.bvar j))
  · funext x
    exact tval_bShift d e ε (ω (Semiterm.fvar x))

lemma ev_rel_congr {ξ₁ ξ₂ : Type} {n₁ n₂ k : ℕ} (r : (ℒₛₑₜ).Rel k)
    (e₁ : Fin n₁ → ZFSet.{0}) (ε₁ : ξ₁ → ZFSet.{0}) (e₂ : Fin n₂ → ZFSet.{0}) (ε₂ : ξ₂ → ZFSet.{0})
    (v₁ : Fin k → Semiterm ℒₛₑₜ ξ₁ n₁) (v₂ : Fin k → Semiterm ℒₛₑₜ ξ₂ n₂)
    (h : ∀ i, exTv.choose e₁ ε₁ (v₁ i) = exTv.choose e₂ ε₂ (v₂ i)) :
    exEv.choose e₁ ε₁ (Semiformula.rel r v₁) ↔ exEv.choose e₂ ε₂ (Semiformula.rel r v₂) := by
  cases r with
  | eq => rw [ev_rel_eq_c, ev_rel_eq_c, h 0, h 1]
  | mem => rw [ev_rel_mem_c, ev_rel_mem_c, h 0, h 1]

lemma ev_rew {ξ₁ ξ₂ : Type} {n₁ : ℕ} (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    ∀ {n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}),
    exEv.choose e ε (Semiformula.rewAux ω φ) ↔
      exEv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
        (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) φ := by
  induction φ with
  | verum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.verum ↔ _
    rw [ev_verum_c, ev_verum_c]
  | falsum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.falsum ↔ _
    rw [ev_falsum_c, ev_falsum_c]
  | rel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.rel r (fun i => ω (v i))) ↔ _
    exact ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i))
  | nrel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.nrel r (fun i => ω (v i))) ↔ _
    rw [ev_nrel_c, ev_nrel_c]
    exact not_congr (ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i)))
  | and φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.and (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_and_c, ev_and_c]
    exact and_congr (ih1 ω e ε) (ih2 ω e ε)
  | or φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.or (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_or_c, ev_or_c]
    exact or_congr (ih1 ω e ε) (ih2 ω e ε)
  | all φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.all (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_all_c, ev_all_c]
    refine forall_congr' fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)
  | exs φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.exs (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_exs_c, ev_exs_c]
    refine exists_congr fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)

lemma mem_atom {α : Type*} {a x : α} : x ∈ Multiset.atom a ↔ x = a := Multiset.mem_singleton

lemma ev_e0 {ξ : Type} (e e' : Fin 0 → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ 0) :
    exEv.choose e ε φ ↔ exEv.choose e' ε φ := by
  rw [Subsingleton.elim e e']

lemma ev_shift {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0})
    (φ : Semiproposition ℒₛₑₜ n) :
    exEv.choose e ε (Rewriting.shift φ) ↔ exEv.choose e (fun k => ε (k + 1)) φ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.shift φ) ↔ _
  exact (ev_rew φ Rew.shift e ε).trans
    (ev_congr φ (funext fun i => tv_bvar e ε i) (funext fun x => tv_fvar e ε (x + 1)))

lemma ev_free (e : Fin 0 → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (φ : Semiproposition ℒₛₑₜ (0 + 1)) :
    exEv.choose e ε (Rewriting.free φ) ↔
      exEv.choose (Matrix.vecCons (ε 0) e) (fun k => ε (k + 1)) φ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.free φ) ↔ _
  refine (ev_rew φ Rew.free e ε).trans (ev_congr φ ?_ (funext fun x => tv_fvar e ε (x + 1)))
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact tv_fvar e ε 0

lemma ev_subst_gen {ξ : Type} {n m : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ := by
  show exEv.choose e ε (Semiformula.rewAux (Rew.subst v) φ) ↔ _
  exact (ev_rew φ (Rew.subst v) e ε).trans (ev_congr φ rfl (funext fun x => tv_fvar e ε x))

lemma ev_subst1 (e : Fin 0 → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (φ : Semiproposition ℒₛₑₜ (0 + 1))
    (t : Semiterm ℒₛₑₜ ℕ 0) :
    exEv.choose e ε (φ ⇜ ![t]) ↔ exEv.choose (Matrix.vecCons (exTv.choose e ε t) e) ε φ := by
  refine (ev_subst_gen e ε φ ![t]).trans (ev_congr φ ?_ rfl)
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

/-- Soundness of the one-sided LK calculus for `ZFSet`. -/
theorem sound {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    ∀ ε : ℕ → ZFSet.{0}, ∃ φ ∈ Γ, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε φ := by
  induction d with
  | identity r v =>
    intro ε
    by_cases h : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε (Semiformula.rel r v)
    · exact ⟨_, Multiset.mem_add.2 (Or.inl (mem_atom.2 rfl)), h⟩
    · exact ⟨Semiformula.nrel r v, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)),
        (ev_nrel_c _ _ r v).2 h⟩
  | cut d1 d2 ih1 ih2 =>
    rename_i Γ φ Δ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inr h2), e2⟩
    rw [mem_atom] at h1 h2
    subst h1 h2
    exact absurd e1 ((ev_neg _ _ _).1 e2)
  | contraction d hsub ih =>
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    exact ⟨χ, hsub h, e⟩
  | verum =>
    intro ε
    exact ⟨_, mem_atom.2 rfl, (ev_verum_c _ _).2 trivial⟩
  | or d ih =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · refine ⟨φ ⋎ ψ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), ?_⟩
      rcases Multiset.mem_add.1 h with h | h
      · rw [mem_atom] at h; subst h; exact (ev_or_c _ _ _ _).2 (Or.inl e)
      · rw [mem_atom] at h; subst h; exact (ev_or_c _ _ _ _).2 (Or.inr e)
  | and d1 d2 ih1 ih2 =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inl h2), e2⟩
    rw [mem_atom] at h1 h2
    subst h1 h2
    exact ⟨_, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), (ev_and_c _ _ _ _).2 ⟨e1, e2⟩⟩
  | all d ih =>
    rename_i Γ φ
    intro ε
    by_cases hΓ : ∃ χ ∈ Γ, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε χ
    · obtain ⟨χ, h, e⟩ := hΓ
      exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    refine ⟨∀¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), ?_⟩
    refine (ev_all_c _ _ _).2 ?_
    intro x
    let ε' : ℕ → ZFSet.{0} := fun k => Nat.casesOn k x ε
    obtain ⟨χ, h, e⟩ := ih ε'
    rcases Multiset.mem_add.1 h with h | h
    · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h
      exact absurd ⟨ψ, hψ, (ev_shift _ ε' ψ).1 e⟩ hΓ
    · rw [mem_atom] at h
      subst h
      exact (ev_free _ ε' φ).1 e
  | exs d ih =>
    rename_i Γ φ t
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · rw [mem_atom] at h
      subst h
      exact ⟨∃¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)),
        (ev_exs_c _ _ _).2 ⟨exTv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε t,
          (ev_subst1 _ ε φ t).1 e⟩⟩

lemma ev_emb {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (σ : Semisentence ℒₛₑₜ n) :
    exEv.choose e ε (Rewriting.emb σ : Semiproposition ℒₛₑₜ n) ↔
      exEv.choose e (Empty.elim : Empty → ZFSet.{0}) σ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.emb σ) ↔ _
  exact (ev_rew σ Rew.emb e ε).trans
    (ev_congr σ (funext fun i => tv_bvar e ε i) (funext fun x => x.elim))

theorem sound_theory {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hT : ∀ ψ ∈ T, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) ψ)
    (h : FFL.Entailment.Provable T σ) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) σ := by
  obtain ⟨pf⟩ := h
  have hv := sound pf.derivation (fun _ => (∅ : ZFSet.{0}))
  obtain ⟨χ, hχ, he⟩ := hv
  obtain ⟨χ0, h0, rfl⟩ := Multiset.mem_map.1 hχ
  rw [ev_emb] at he
  rcases Multiset.mem_add.1 h0 with h0 | h0
  · rw [mem_atom] at h0
    subst h0
    exact (ev_e0 _ _ _ _).1 he
  · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h0
    have := (ev_neg _ _ ψ).1 he
    exact absurd ((ev_e0 _ _ _ _).1 (hT ψ (pf.axioms_mem ψ hψ))) this

lemma ev_eq {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_eq_c]
  exact Iff.rfl

lemma ev_mem {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_mem_c]
  exact Iff.rfl

section simpset
variable {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})

@[simp] lemma tval_bvar (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := tv_bvar e ε i
@[simp] lemma tval_fvar (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := tv_fvar e ε x
@[simp] lemma ev_and' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋏ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ := ev_and_c e ε φ ψ
@[simp] lemma ev_or' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋎ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ := ev_or_c e ε φ ψ
@[simp] lemma ev_not' (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (∼φ) ↔ ¬ exEv.choose e ε φ := ev_neg e ε φ
@[simp] lemma ev_imp' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡒 ψ) ↔ (exEv.choose e ε φ → exEv.choose e ε ψ) := by
  show exEv.choose e ε (Semiformula.or (Semiformula.neg φ) ψ) ↔ _
  rw [ev_or_c, ev_neg]; tauto
@[simp] lemma ev_iff' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡘 ψ) ↔ (exEv.choose e ε φ ↔ exEv.choose e ε ψ) := by
  show exEv.choose e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and', ev_imp', ev_imp']; tauto
@[simp] lemma ev_all' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∀¹ φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_all_c e ε φ
@[simp] lemma ev_exs' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∃¹ φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_exs_c e ε φ
@[simp] lemma ev_top' : exEv.choose e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := ev_verum_c e ε
@[simp] lemma ev_subst' {m : ℕ} (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ :=
  ev_subst_gen e ε φ v
@[simp] lemma ev_eq' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u :=
  ev_eq e ε t u
@[simp] lemma ev_mem' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u :=
  ev_mem e ε t u
@[simp] lemma ev_ballMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.ballMem t φ) ↔
      ∀ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∀¹ _) ↔ _
  rw [ev_all']
  refine forall_congr' fun d => ?_
  rw [ev_imp', ev_mem']
  simp [tval_bShift]
@[simp] lemma ev_bexsMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.bexsMem t φ) ↔
      ∃ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∃¹ _) ↔ _
  rw [ev_exs']
  refine exists_congr fun d => ?_
  show exEv.choose _ ε (Semiformula.and _ _) ↔ _
  rw [ev_and_c, ev_mem']
  simp [tval_bShift]
@[simp] lemma ev_rel_eq (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := ev_rel_eq_c e ε v
@[simp] lemma ev_rel_mem (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := ev_rel_mem_c e ε v
end simpset

lemma sat_empty : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.empty := by
  unfold Axiom.empty
  simp
  exact ⟨∅, fun y => ZFSet.notMem_empty y⟩

lemma sat_ext : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.extentionality := by
  unfold Axiom.extentionality
  simp
  intro x y
  exact ⟨fun h => by simp [h], fun h => ZFSet.ext fun z => h z⟩

lemma sat_pairing : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.pairing := by
  unfold Axiom.pairing
  simp
  intro x y
  exact ⟨{y, x}, fun w => by simp [or_comm]⟩

lemma sat_union : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.union := by
  unfold Axiom.union
  simp
  intro x
  exact ⟨ZFSet.sUnion x, fun z => by simp⟩

lemma sat_power : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.power := by
  unfold Axiom.power
  simp [isSubsetOf]
  intro x
  refine ⟨ZFSet.powerset x, fun z => ?_⟩
  rw [ZFSet.mem_powerset]
  exact ⟨fun h w hw => h hw, fun h w hw => h w hw⟩

lemma sat_infinity : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.infinity := by
  unfold Axiom.infinity
  simp [isEmpty, isSucc]
  refine ⟨ZFSet.omega, fun e he => ?_, fun x hx x' hx' => ?_⟩
  · have : e = ∅ := ZFSet.eq_empty e |>.2 he
    subst this
    exact ZFSet.omega_zero
  · have : x' = insert x x := ZFSet.ext fun z => by rw [hx' z, ZFSet.mem_insert_iff]
    subst this
    exact ZFSet.omega_succ hx

lemma sat_foundation : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0})
    (Empty.elim : Empty → ZFSet.{0}) Axiom.foundation := by
  unfold Axiom.foundation
  simp [isNonempty]
  intro x y hy
  have hne : x ≠ ∅ := fun h => by rw [h] at hy; exact ZFSet.notMem_empty y hy
  obtain ⟨w, hw, hint⟩ := ZFSet.regularity x hne
  refine ⟨w, hw, fun z hz hzw => ?_⟩
  have : z ∈ x ∩ w := ZFSet.mem_inter.2 ⟨hz, hzw⟩
  rw [hint] at this
  exact ZFSet.notMem_empty z this

lemma sat_eq_refl : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.refl ℒₛₑₜ) := by
  unfold Theory.Eq.refl
  simp

lemma sat_eq_symm : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.symm ℒₛₑₜ) := by
  unfold Theory.Eq.symm
  simp

lemma sat_eq_trans : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.trans ℒₛₑₜ) := by
  unfold Theory.Eq.trans
  simp

lemma sat_funcExt {k : ℕ} (f : (ℒₛₑₜ).Func k) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Theory.Eq.funcExt f) := (f : Empty).elim

lemma sat_relExt_eq : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq) := by
  unfold Theory.Eq.relExt
  simp [allClosure, Matrix.conj, Matrix.vecTail, Fin.addCast, Fin.addNat, Fin.castLE]

lemma sat_relExt_mem : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem) := by
  unfold Theory.Eq.relExt
  simp [allClosure, Matrix.conj, Matrix.vecTail, Fin.addCast, Fin.addNat, Fin.castLE]

lemma sat_eqAxiom : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ,
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) φ := by
  intro φ h
  cases h with
  | refl => exact sat_eq_refl
  | symm => exact sat_eq_symm
  | trans => exact sat_eq_trans
  | funcExt f => exact sat_funcExt f
  | relExt r =>
    cases r with
    | eq => exact sat_relExt_eq
    | mem => exact sat_relExt_mem

lemma sat_choice : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.choice := by
  unfold Axiom.choice
  simp [isNonempty, Semiformula.existsUnique]
  intro 𝓧 hne hdis
  refine ⟨ZFSet.sep (fun x => ∃ X ∈ 𝓧, x = Classical.epsilon (fun y => y ∈ X)) (ZFSet.sUnion 𝓧),
    fun X hX => ?_⟩
  have hchX : Classical.epsilon (fun y => y ∈ X) ∈ X := Classical.epsilon_spec (hne X hX)
  refine ⟨Classical.epsilon (fun y => y ∈ X),
    ⟨ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion.2 ⟨X, hX, hchX⟩, X, hX, rfl⟩, hchX⟩, ?_⟩
  intro z hzC hzX
  obtain ⟨_, X', hX', rfl⟩ := ZFSet.mem_sep.1 hzC
  have hX'mem : Classical.epsilon (fun y => y ∈ X') ∈ X' := Classical.epsilon_spec (hne X' hX')
  have := hdis X hX X' hX' (Classical.epsilon (fun y => y ∈ X')) hzX hX'mem
  subst this
  rfl

lemma tval_toEmpty {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (ε0 : Empty → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    exTv.choose e ε0 (t.toEmpty h) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar e ε0 i).trans (tv_bvar e ε i).symm
  | fvar x => exact absurd h (by simp [Semiterm.freeVariables])
  | func f v => exact (f : Empty).elim

lemma ev_toEmpty {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) :
    ∀ (h : φ.freeVariables = ∅) (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0})
      (ε0 : Empty → ZFSet.{0}),
    exEv.choose e ε0 (φ.toEmpty h) ↔ exEv.choose e ε φ := by
  induction φ with
  | verum =>
    intro h e ε ε0
    show exEv.choose e ε0 Semiformula.verum ↔ _
    rw [ev_verum_c, ev_verum_c]
  | falsum =>
    intro h e ε ε0
    show exEv.choose e ε0 Semiformula.falsum ↔ _
    rw [ev_falsum_c, ev_falsum_c]
  | rel r v =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.rel r _) ↔ _
    exact ev_rel_congr r _ _ _ _ _ _ (fun i => tval_toEmpty e ε ε0 (v i) _)
  | nrel r v =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.nrel r _) ↔ _
    rw [ev_nrel_c, ev_nrel_c]
    exact not_congr (ev_rel_congr r _ _ _ _ _ _ (fun i => tval_toEmpty e ε ε0 (v i) _))
  | and φ ψ ih1 ih2 =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.and (φ.toEmpty _) (ψ.toEmpty _)) ↔ _
    rw [ev_and_c, ev_and_c]
    exact and_congr (ih1 _ e ε ε0) (ih2 _ e ε ε0)
  | or φ ψ ih1 ih2 =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.or (φ.toEmpty _) (ψ.toEmpty _)) ↔ _
    rw [ev_or_c, ev_or_c]
    exact or_congr (ih1 _ e ε ε0) (ih2 _ e ε ε0)
  | all φ ih =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.all (φ.toEmpty _)) ↔ _
    rw [ev_all_c, ev_all_c]
    exact forall_congr' fun d => ih h _ ε ε0
  | exs φ ih =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.exs (φ.toEmpty _)) ↔ _
    rw [ev_exs_c, ev_exs_c]
    exact exists_congr fun d => ih h _ ε ε0

lemma ev_allClosure : ∀ {m : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ m) (ε : ℕ → ZFSet.{0}),
    (∀ w : Fin m → ZFSet.{0}, exEv.choose w ε ψ) →
      exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε (∀¹* ψ)
  | 0, _ψ, _ε, h => h _
  | m + 1, ψ, ε, h => ev_allClosure (m := m) (∀¹ ψ) ε
      (fun w => (ev_all_c w ε ψ).2 fun d => h (Matrix.vecCons d w))

lemma fixitr_fvar (n m x : ℕ) :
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

lemma ev_fixitr (m : ℕ) (φ : Semiproposition ℒₛₑₜ 0) (w : Fin (0 + m) → ZFSet.{0})
    (ε : ℕ → ZFSet.{0}) :
    exEv.choose w ε (Rew.fixitr 0 m ▹ φ) ↔
      exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0})
        (fun x => if h : x < m then w ⟨x, by omega⟩ else ε (x - m)) φ := by
  show exEv.choose w ε (Semiformula.rewAux (Rew.fixitr 0 m) φ) ↔ _
  have h1 : (fun x => exTv.choose w ε
      (Rew.fixitr 0 m (Semiterm.fvar x) : Semiterm ℒₛₑₜ ℕ (0 + m))) =
      (fun x => if h : x < m then w ⟨x, by omega⟩ else ε (x - m)) := by
    funext x
    rw [fixitr_fvar]
    by_cases hx : x < m
    · simp only [dif_pos hx, tv_bvar]
      congr 1
      exact Fin.ext (by simp)
    · simp only [dif_neg hx, tv_fvar]
  exact (ev_rew φ (Rew.fixitr 0 m) w ε).trans (ev_congr φ (Subsingleton.elim _ _) h1)

lemma sat_univCl (φ : Proposition ℒₛₑₜ)
    (h : ∀ ε : ℕ → ZFSet.{0}, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε φ) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Semiformula.univCl φ) := by
  unfold Semiformula.univCl
  rw [ev_toEmpty _ _ _ (fun _ => (∅ : ZFSet.{0}))]
  unfold Semiformula.univCl'
  apply ev_allClosure
  intro w
  rw [ev_fixitr]
  exact h _

lemma sat_sep (φ : SetTheorySemiproposition 1) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Axiom.separationSchema φ) := by
  unfold Axiom.separationSchema
  apply sat_univCl
  intro ε
  simp
  exact fun x => ⟨_, fun z => ZFSet.mem_sep⟩

lemma sat_rep (φ : SetTheorySemiproposition 2) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Axiom.replacementSchema φ) := by
  unfold Axiom.replacementSchema
  apply sat_univCl
  intro ε
  have key : ∀ (a b : ZFSet.{0}) (f : Fin 2 → ZFSet.{0}), f 0 = a → f 1 = b →
      (exEv.choose f ε φ ↔ exEv.choose ![a, b] ε φ) := by
    intro a b f h0 h1
    have : f = ![a, b] := by
      funext i; refine Fin.cases h0 (fun j => ?_) i
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj; exact h1
    rw [this]
  simp only [ev_imp', ev_all', ev_exs', ev_iff', ev_bexsMem, ev_mem', ev_subst', tval_bvar,
    Semiformula.existsUnique, ev_and', ev_eq']
  intro hfun X
  have hfun' : ∀ x, ∃ y, exEv.choose ![x, y] ε φ ∧ ∀ z, exEv.choose ![x, z] ε φ → z = y := by
    intro x
    obtain ⟨y, hy, huniq⟩ := hfun x
    exact ⟨y, (key x y _ (by simp) (by simp)).1 hy,
      fun z hz => huniq z ((key x z _ (by simp) (by simp)).2 hz)⟩
  let F : ZFSet.{0} → ZFSet.{0} := fun x => Classical.choose (hfun' x)
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  refine ⟨ZFSet.image F X, fun y => ?_⟩
  show y ∈ ZFSet.image F X ↔ ∃ d ∈ X, _
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (key x (F x) _ (by simp) (by simp)).2 (Classical.choose_spec (hfun' x)).1⟩
  · rintro ⟨x, hx, hP⟩
    refine ⟨x, hx, ?_⟩
    exact ((Classical.choose_spec (hfun' x)).2 y ((key x y _ (by simp) (by simp)).1 hP)).symm

/-- `ZFSet` satisfies every axiom of the formalized ZFC. -/
theorem zfsetModel : ∀ ψ ∈ 𝗭𝗙𝗖,
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) ψ := by
  intro ψ h
  rcases h with h | h
  · cases h with
    | axiom_of_equality _ hφ => exact sat_eqAxiom _ hφ
    | axiom_of_empty_set => exact sat_empty
    | axiom_of_extentionality => exact sat_ext
    | axiom_of_pairing => exact sat_pairing
    | axiom_of_union => exact sat_union
    | axiom_of_power_set => exact sat_power
    | axiom_of_infinity => exact sat_infinity
    | axiom_of_foundation => exact sat_foundation
    | axiom_of_separation φ => exact sat_sep φ
    | axiom_of_replacement φ => exact sat_rep φ
  · have h' : ψ = Axiom.choice := h
    subst h'
    exact sat_choice

end C14ZFSetSound

namespace C14ZFSetFaithful

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open C14ZFSetSound
open scoped Classical

/- ## Section 1: Uniqueness of Tarski Truth Valuations on Closed Set-Theory Formulas -/

private noncomputable def stdTv {m : ℕ} (e : Fin m → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ Empty m) : ZFSet.{0} :=
  exTv.choose e (Empty.elim : Empty → ZFSet.{0}) t

private def stdEv {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ m) : Prop :=
  exEv.choose e (Empty.elim : Empty → ZFSet.{0}) φ

private lemma stdEv_and {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋏ ψ) ↔ stdEv e φ ∧ stdEv e ψ :=
  ev_and' e Empty.elim φ ψ

private lemma stdEv_or {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋎ ψ) ↔ stdEv e φ ∨ stdEv e ψ :=
  ev_or' e Empty.elim φ ψ

private lemma stdEv_imp {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡒 ψ) ↔ (stdEv e φ → stdEv e ψ) :=
  ev_imp' e Empty.elim φ ψ

private lemma stdEv_iff {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡘 ψ) ↔ (stdEv e φ ↔ stdEv e ψ) :=
  ev_iff' e Empty.elim φ ψ

private lemma stdEv_all {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∀¹ φ) ↔ ∀ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_all' e Empty.elim φ

private lemma stdEv_exs {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∃¹ φ) ↔ ∃ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_exs' e Empty.elim φ

private lemma stdEv_eq {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (op(=).operator ![t₁, t₂]) ↔ stdTv e t₁ = stdTv e t₂ :=
  ev_eq' e Empty.elim t₁ t₂

private lemma stdEv_mem {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔ stdTv e t₁ ∈ stdTv e t₂ :=
  ev_mem' e Empty.elim t₁ t₂

private lemma stdEv_ballMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.ballMem t φ) ↔ ∀ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_ballMem e Empty.elim t φ

private lemma stdEv_bexsMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.bexsMem t φ) ↔ ∃ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_bexsMem e Empty.elim t φ

private lemma stdTv_bvar {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    stdTv e (#i) = e i :=
  tval_bvar e Empty.elim i

private lemma stdEv_subst1 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 1)
    (i₀ : Fin m) :
    stdEv e (φ ⇜ ![#i₀]) ↔ stdEv ![e i₀] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k; simp

private lemma stdEv_subst2 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 2)
    (i₀ i₁ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁]) ↔ stdEv ![e i₀, e i₁] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma stdEv_subst3 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 3)
    (i₀ i₁ i₂ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ stdEv ![e i₀, e i₁, e i₂] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma closed_term_eq_bvar {m : ℕ} (t : Semiterm ℒₛₑₜ Empty m) :
    ∃ i : Fin m, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i, rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact (f : Empty).elim

private lemma closed_vec2_eq_bvars {m : ℕ} (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) :
    ∃ i j : Fin m, v = ![Semiterm.bvar i, Semiterm.bvar j] := by
  obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
  obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
  refine ⟨i, j, ?_⟩
  funext k
  fin_cases k
  · exact hi
  · exact hj

private lemma tr_rel_iff_stdEv
    (tr : ∀ {m : ℕ}, (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (heq : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.eq ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i = e j)
    (hmem : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.mem ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i ∈ e j)
    {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
    (v : Fin k → Semiterm ℒₛₑₜ Empty m) :
    tr e (Semiformula.rel r v) ↔ stdEv e (Semiformula.rel r v) := by
  cases r with
  | eq =>
    obtain ⟨i, j, rfl⟩ := closed_vec2_eq_bvars v
    unfold stdEv
    rw [heq e i j, ev_rel_eq_c]
    simp
  | mem =>
    obtain ⟨i, j, rfl⟩ := closed_vec2_eq_bvars v
    unfold stdEv
    rw [hmem e i j, ev_rel_mem_c]
    simp

private lemma tr_iff_stdEv
    (tr : ∀ {m : ℕ}, (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (hverum : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}), tr e Semiformula.verum)
    (hfalsum : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}), ¬ tr e Semiformula.falsum)
    (heq : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.eq ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i = e j)
    (hmem : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.mem ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i ∈ e j)
    (hnrel : ∀ {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
      (v : Fin k → Semiterm ℒₛₑₜ Empty m),
      tr e (Semiformula.nrel r v) ↔ ¬ tr e (Semiformula.rel r v))
    (hand : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      tr e (Semiformula.and φ ψ) ↔ tr e φ ∧ tr e ψ)
    (hor : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      tr e (Semiformula.or φ ψ) ↔ tr e φ ∨ tr e ψ)
    (hall : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      tr e (Semiformula.all φ) ↔ ∀ d, tr (Matrix.vecCons d e) φ)
    (hexs : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      tr e (Semiformula.exs φ) ↔ ∃ d, tr (Matrix.vecCons d e) φ) :
    ∀ {m : ℕ} (φ : Semisentence ℒₛₑₜ m) (e : Fin m → ZFSet.{0}),
      tr e φ ↔ stdEv e φ := by
  intro m φ
  induction φ with
  | verum =>
    intro e
    unfold stdEv
    rw [ev_verum_c]
    exact ⟨fun _ => trivial, fun _ => hverum e⟩
  | falsum =>
    intro e
    unfold stdEv
    rw [ev_falsum_c]
    exact ⟨fun h => hfalsum e h, False.elim⟩
  | rel r v =>
    intro e
    exact tr_rel_iff_stdEv tr heq hmem e r v
  | nrel r v =>
    intro e
    unfold stdEv
    rw [hnrel e r v, ev_nrel_c]
    exact not_congr (tr_rel_iff_stdEv tr heq hmem e r v)
  | and φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hand e φ ψ, ev_and_c]
    exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hor e φ ψ, ev_or_c]
    exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    intro e
    unfold stdEv at *
    rw [hall e φ, ev_all_c]
    exact forall_congr' fun d => ih (Matrix.vecCons d e)
  | exs φ ih =>
    intro e
    unfold stdEv at *
    rw [hexs e φ, ev_exs_c]
    exact exists_congr fun d => ih (Matrix.vecCons d e)

/- ## Section 2: `EvalTermAt` Combinators for Formula-as-Function Expressions -/

private def EvalTermAt {m : ℕ} (e : Fin m → ZFSet.{0}) (Ψ : SetTheorySemisentence (m + 1))
    (val : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv (y :> e) Ψ ↔ y = val

private def DefinesConst (Ψ : SetTheorySemisentence 1) (c : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv ![y] Ψ ↔ y = c

private lemma stdEv_e0 (e1 e2 : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 0) :
    stdEv e1 φ ↔ stdEv e2 φ := by
  rw [Subsingleton.elim e1 e2]

private lemma stdEv_e1 (y : ZFSet.{0}) (e : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 1) :
    stdEv (y :> e) φ ↔ stdEv ![y] φ := by
  rw [Subsingleton.elim e ![]]

private lemma et_bvar_succ {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    EvalTermAt e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  unfold stdEv
  rw [ev_eq']
  simp [tval_bvar]

private lemma et_bvar1 {m : ℕ} (a : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ (a :> e) 0

private lemma et_bvar2 {m : ℕ} (a b : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ (a :> b :> e) 1

private lemma et_bvar3 {m : ℕ} (a b c : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ (a :> b :> c :> e) 2

private lemma et_bvar4 {m : ℕ} (a b c d : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ (a :> b :> c :> d :> e) 3

private lemma et_bvar5 {m : ℕ} (a b c d f : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ (a :> b :> c :> d :> f :> e) 4

private lemma et_bvar6 {m : ℕ} (a b c d f g : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ (a :> b :> c :> d :> f :> g :> e) 5

private lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : ZFSet.{0})
    (e : Fin m → ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ stdEv ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_imp', ev_top', ev_subst']
  simp only [true_imp_iff]
  refine ev_congr φ ?_ rfl
  funext i
  fin_cases i
  simp [Fin.addNat, tval_bvar]

private lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : ZFSet.{0}}
    (hΨ : DefinesConst Ψ c) (e : Fin m → ZFSet.{0}) :
    EvalTermAt e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

private lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ stdEv ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 2 =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k
    fin_cases k <;> simp [Fin.addNat, Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀, stdEv ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw φ h₀ y, hφ y v₀]

private lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → ZFSet.{0}}
    {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ stdEv ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he_psi0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_psi1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 3 =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addNat, tval_bvar]
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tval_bvar]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3}
    {G : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀ x₁, stdEv ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw φ h₀ h₁ y, hφ y v₀ v₁]

private lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ stdEv ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 1 =>
      exTv.choose (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k
    fin_cases k
    simp [Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ stdEv ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 2 =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tval_bvar]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma ev_faf_eq {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro heq d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_eq']
    simpa [tval_bvar] using heq

private lemma ev_faf_ne {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro hne d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_eq']
    simpa [tval_bvar] using hne

private lemma ev_faf_mem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∈ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hmem d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_mem']
    simpa [tval_bvar] using hmem

private lemma ev_faf_notMem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∉ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hnm d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_mem']
    simpa [tval_bvar] using hnm

private lemma ev_faf_ball {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h x hx
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_ballMem, tval_bvar] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_ballMem, tval_bvar]
    exact h

private lemma ev_faf_bexs {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_bexsMem, tval_bvar] at hv1
    exact hv1
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_bexsMem, tval_bvar]
    exact h

private lemma ev_existsUnique {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence (m + 1)) :
    stdEv e (∃¹! φ) ↔ ∃! y, stdEv (y :> e) φ := by
  unfold Semiformula.existsUnique stdEv ExistsUnique
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_and', ev_subst', ev_all']
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 1)) k)) = (y :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp', ev_subst', ev_eq']
  have he2 : (fun k : Fin (m + 1) =>
      exTv.choose (z :> y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 2)) k)) = (z :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he2]
  simp [tval_bvar]

/- ## Section 3: Von Neumann Ordinals, Pairs, Projections, Functions, and Encoded Integers -/

private def vnNat : ℕ → ZFSet.{0}
  | 0 => ∅
  | k + 1 => insert (vnNat k) (vnNat k)

private noncomputable def vnOmega : ZFSet.{0} := ZFSet.range vnNat

private lemma mem_vnNat_iff {x : ZFSet.{0}} {m : ℕ} :
    x ∈ vnNat m ↔ ∃ k < m, x = vnNat k := by
  induction m with
  | zero =>
    simp [vnNat]
  | succ m ih =>
    simp only [vnNat, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

private lemma vnNat_lt_mem {a b : ℕ} (h : a < b) : vnNat a ∈ vnNat b :=
  mem_vnNat_iff.mpr ⟨a, h, rfl⟩

private lemma vnNat_injective : Function.Injective vnNat := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm : vnNat a ∈ vnNat b := vnNat_lt_mem hlt
    rw [← hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)
  · rfl
  · have hm : vnNat b ∈ vnNat a := vnNat_lt_mem hgt
    rw [hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)

private lemma mem_vnOmega_iff_inductive (x : ZFSet.{0}) :
    x ∈ vnOmega ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I := by
  unfold vnOmega
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨k, rfl⟩ I ⟨h0, hsucc⟩
    induction k with
    | zero => exact h0
    | succ k ih => exact hsucc (vnNat k) ih
  · intro h
    apply ZFSet.mem_range.mp
    refine h (ZFSet.range vnNat) ⟨⟨0, rfl⟩ |> ZFSet.mem_range.mpr, ?_⟩
    intro y hy
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
    exact ZFSet.mem_range.mpr ⟨k + 1, rfl⟩

/- Basic `SetTheory` definitions -/

private lemma ev_isEmpty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isEmpty ↔ x = ∅ := by
  unfold SetTheory.isEmpty stdEv
  simp [ZFSet.eq_empty]

private lemma ev_isNonempty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isNonempty ↔ x.Nonempty := by
  unfold SetTheory.isNonempty stdEv
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_mem']
  simp

private lemma ev_isSubsetOf (x y : ZFSet.{0}) : stdEv ![x, y] SetTheory.isSubsetOf ↔ x ⊆ y := by
  unfold SetTheory.isSubsetOf stdEv
  simp [ZFSet.subset_def]

private lemma ev_doubleton (p x y : ZFSet.{0}) :
    stdEv ![p, x, y] SetTheory.doubleton.dfn ↔ p = ({x, y} : ZFSet.{0}) := by
  unfold SetTheory.doubleton.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private lemma ev_singleton (p x : ZFSet.{0}) :
    stdEv ![p, x] SetTheory.singleton.dfn ↔ p = ({x} : ZFSet.{0}) := by
  unfold SetTheory.singleton.dfn
  exact (stdEv_subst3 _ _ _ _ _).trans
    ((ev_doubleton p x x).trans (by rw [ZFSet.pair_eq_singleton]))

private lemma ev_sUnion (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sUnion.dfn ↔ u = ZFSet.sUnion x := by
  unfold SetTheory.sUnion.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ ∃ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    exact iff_congr Iff.rfl (exists_congr fun y => and_congr_right fun _ => by
      rw [stdEv_mem]; simp only [stdTv_bvar]; rfl)
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sUnion]
    · rintro rfl z
      rw [ZFSet.mem_sUnion]

private lemma ev_union (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.union.dfn ↔ u = x ∪ y := by
  unfold SetTheory.union.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ d : ZFSet.{0}, d = ({x, y} : ZFSet.{0}) → u = ZFSet.sUnion d).trans ?_
  · refine forall_congr' fun d => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton d x y))
      ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u d))
  · rw [← ZFSet.sUnion_pair]
    exact ⟨fun h => h ({x, y} : ZFSet.{0}) rfl, fun h d hd => hd ▸ h⟩

private lemma ev_insert (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.insert.dfn ↔ u = insert x y := by
  unfold SetTheory.insert.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ s : ZFSet.{0}, s = ({x} : ZFSet.{0}) → u = s ∪ y).trans ?_
  · refine forall_congr' fun s => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst2 _ _ _ _).trans (ev_singleton s x))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_union u s y))
  · rw [ZFSet.insert_eq]
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl, fun h s hs => hs ▸ h⟩

private lemma ev_sInter (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sInter.dfn ↔ u = ZFSet.sInter x := by
  unfold SetTheory.sInter.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ x.Nonempty ∧ ∀ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_ballMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (and_congr ((stdEv_subst1 _ _ _).trans (ev_isNonempty x)) ?_)
    exact forall₂_congr fun y _ => by rw [stdEv_mem]; simp only [stdTv_bvar]; rfl
  · rcases ZFSet.eq_empty_or_nonempty x with rfl | hne
    · simp only [ZFSet.not_nonempty_empty, false_and, iff_false, ZFSet.sInter_empty, ZFSet.eq_empty]
    · constructor
      · intro h
        ext z
        rw [h z, ZFSet.mem_sInter hne]
        exact ⟨And.right, fun hall => ⟨hne, hall⟩⟩
      · rintro rfl z
        rw [ZFSet.mem_sInter hne]
        exact ⟨fun hall => ⟨hne, hall⟩, And.right⟩

private lemma ev_kpair (k x y : ZFSet.{0}) :
    stdEv ![k, x, y] SetTheory.kpair.dfn ↔ k = ZFSet.pair x y := by
  unfold SetTheory.kpair.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x' : ZFSet.{0}, x' = ({x} : ZFSet.{0}) →
      ∀ z : ZFSet.{0}, z = ({x, y} : ZFSet.{0}) → k = ({x', z} : ZFSet.{0})).trans ?_
  · refine forall_congr' fun x' => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_singleton x' x)) (forall_congr' fun z => ?_)
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton z x y))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton k x' z))
  · unfold ZFSet.pair
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl ({x, y} : ZFSet.{0}) rfl,
      fun h x' hx' z hz => by subst hx' hz; exact h⟩

private def pi1Val (w : ZFSet.{0}) : ZFSet.{0} := ZFSet.sUnion (ZFSet.sInter w)

private def pi2Val (w : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sUnion ((ZFSet.sUnion w).sep (fun z => z ∈ ZFSet.sInter w → ZFSet.sUnion w = ZFSet.sInter w))

private lemma sInter_kpair (a b : ZFSet.{0}) :
    ZFSet.sInter (ZFSet.pair a b) = ({a} : ZFSet.{0}) := by
  have hne : (ZFSet.pair a b).Nonempty := ⟨({a} : ZFSet.{0}), by simp [ZFSet.pair]⟩
  ext z
  rw [ZFSet.mem_sInter hne, ZFSet.mem_singleton]
  constructor
  · intro h
    exact ZFSet.mem_singleton.mp (h ({a} : ZFSet.{0}) (by simp [ZFSet.pair]))
  · intro hza y hy
    subst hza
    have hy' : y = ({z} : ZFSet.{0}) ∨ y = ({z, b} : ZFSet.{0}) := by
      simpa [ZFSet.pair] using hy
    rcases hy' with rfl | rfl <;> simp

private lemma sUnion_kpair (a b : ZFSet.{0}) :
    ZFSet.sUnion (ZFSet.pair a b) = ({a, b} : ZFSet.{0}) := by
  ext z
  simp only [ZFSet.pair, ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨w, (rfl | rfl), hz⟩
    · exact Or.inl (ZFSet.mem_singleton.mp hz)
    · simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz
  · rintro (hza | hzb)
    · subst hza
      exact ⟨({z} : ZFSet.{0}), Or.inl rfl, ZFSet.mem_singleton.mpr rfl⟩
    · subst hzb
      exact ⟨({a, z} : ZFSet.{0}), Or.inr rfl, by simp⟩

private lemma pi1Val_pair (a b : ZFSet.{0}) : pi1Val (ZFSet.pair a b) = a := by
  unfold pi1Val
  rw [sInter_kpair, ZFSet.sUnion_singleton]

private lemma pi2Val_pair (a b : ZFSet.{0}) : pi2Val (ZFSet.pair a b) = b := by
  unfold pi2Val
  rw [sUnion_kpair, sInter_kpair]
  by_cases hab : a = b
  · subst hab
    have hsep : ({a, a} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, a} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({a} : ZFSet.{0}) := by
      ext z
      simp [ZFSet.pair_eq_singleton]
    rw [hsep, ZFSet.sUnion_singleton]
  · have hne_ui : ({a, b} : ZFSet.{0}) ≠ ({a} : ZFSet.{0}) := by
      intro heq
      have hb : b ∈ ({a} : ZFSet.{0}) := heq ▸ (by simp : b ∈ ({a, b} : ZFSet.{0}))
      exact hab (ZFSet.mem_singleton.mp hb).symm
    have hsep : ({a, b} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, b} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({b} : ZFSet.{0}) := by
      ext z
      simp only [ZFSet.mem_sep, ZFSet.mem_insert_iff, ZFSet.mem_singleton, hne_ui, imp_false]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
        fun hz => ⟨Or.inr hz, fun hza => hab (hza.symm.trans hz)⟩⟩
    rw [hsep, ZFSet.sUnion_singleton]

private lemma ev_pi1 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1Val w := by
  unfold SetTheory.kpair.π₁.dfn pi1Val
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ i : ZFSet.{0}, i = ZFSet.sInter w → p = ZFSet.sUnion i).trans
    ⟨fun h => h (ZFSet.sInter w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [stdEv_imp]
  exact imp_congr
    ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w))
    ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p i))

private lemma ev_pi2 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2Val w := by
  unfold SetTheory.kpair.π₂.dfn pi2Val
  rw [stdEv_all]
  let u0 := ZFSet.sUnion w
  let i0 := ZFSet.sInter w
  let s0 := u0.sep (fun z => z ∈ i0 → u0 = i0)
  refine (?_ : _ ↔ ∀ u : ZFSet.{0}, u = u0 → ∀ i : ZFSet.{0}, i = i0 →
      ∀ s : ZFSet.{0}, (∀ z : ZFSet.{0}, z ∈ s ↔ z ∈ u ∧ (z ∈ i → u = i)) →
        p = ZFSet.sUnion s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u w)) (forall_congr' fun i => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w)) (forall_congr' fun s => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p s))
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_mem, stdEv_imp, stdEv_mem, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      exact h u0 rfl i0 rfl s0 (fun z => ZFSet.mem_sep)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = s0 := by
        ext z
        rw [hs z, ZFSet.mem_sep]
      rw [hseq, hp]

private lemma ev_prod (p X Y : ZFSet.{0}) :
    stdEv ![p, X, Y] SetTheory.prod.dfn ↔ p = ZFSet.prod X Y := by
  unfold SetTheory.prod.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (stdEv_subst3 _ _ _ _ _).trans (ev_kpair z x y)
  · simp_rw [← ZFSet.mem_prod]
    exact ⟨fun h => ZFSet.ext h, fun h z => by rw [h]⟩

private lemma ev_succ (y x : ZFSet.{0}) :
    stdEv ![y, x] SetTheory.succ.dfn ↔ y = insert x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ y ↔ z = x ∨ z ∈ x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_mem]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff]

private lemma ev_IsInductive (I : ZFSet.{0}) :
    stdEv ![I] SetTheory.IsInductive.dfn ↔ (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) := by
  unfold SetTheory.IsInductive.dfn
  rw [stdEv_and, stdEv_all, stdEv_ballMem]
  simp only [stdTv_bvar]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e = ∅ → e ∈ I).trans
      ⟨fun h => h ∅ rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_isEmpty e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [stdEv_all]
    refine (?_ : _ ↔ ∀ y' : ZFSet.{0}, y' = insert y y → y' ∈ I).trans
      ⟨fun h => h (insert y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_succ y' y)) Iff.rfl

private lemma dc_isω : DefinesConst SetTheory.isω vnOmega := by
  intro w
  unfold SetTheory.isω
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x : ZFSet.{0},
      x ∈ w ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_all]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_IsInductive I)) Iff.rfl
  · simp_rw [← mem_vnOmega_iff_inductive]
    exact ⟨fun h => ZFSet.ext h, fun h x => by rw [h]⟩

/- `range.dfn`, `function.dfn`, `IsFunction.dfn`, `value.dfn` -/

private def relRange (R : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion R)).sep (fun y => ∃ x, ZFSet.pair x y ∈ R)

private lemma mem_relRange {R y : ZFSet.{0}} :
    y ∈ relRange R ↔ ∃ x, ZFSet.pair x y ∈ R := by
  unfold relRange
  rw [ZFSet.mem_sep]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [ZFSet.mem_sUnion]
  refine ⟨({x, y} : ZFSet.{0}), ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair x y, hx, by simp [ZFSet.pair]⟩

private lemma ev_range (r R : ZFSet.{0}) :
    stdEv ![r, R] SetTheory.range.dfn ↔ r = relRange R := by
  unfold SetTheory.range.dfn
  change stdEv ![r, R] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ y : ZFSet.{0}, y ∈ r ↔ ∃ x, ZFSet.pair x y ∈ R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [stdEv_iff]
    refine iff_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 y _) (et_bvar3 _ y r _)
    · rw [stdEv_exs]
      refine exists_congr fun x => ?_
      exact ev_faf_mem
        (et_comp2 ev_kpair (et_bvar1 x _) (et_bvar2 x y _))
        (et_bvar5 _ x y r R _)
  · simp_rw [← mem_relRange]
    exact ⟨fun h => ZFSet.ext h, fun h y => by rw [h]⟩

private lemma ev_function (F Y X : ZFSet.{0}) :
    stdEv ![F, Y, X] SetTheory.function.dfn ↔ F = ZFSet.funs X Y := by
  unfold SetTheory.function.dfn
  change stdEv ![F, Y, X] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ f : ZFSet.{0}, f ∈ F ↔ f ∈ ZFSet.funs X Y).trans
    ⟨fun h => ZFSet.ext h, fun h f => by rw [h]⟩
  refine forall_congr' fun f => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 f _) (et_bvar3 _ f F _)) ?_
  rw [stdEv_and, ZFSet.mem_funs, ZFSet.IsFunc]
  refine and_congr ?_ ?_
  · rw [ev_nest2 SetTheory.isSubsetOf (et_bvar1 f _)
      (et_comp2 ev_prod (et_bvar4 f F Y X _) (et_bvar3 f F Y _)), ev_isSubsetOf]
  · rw [ev_faf_ball (et_bvar4 f F Y X _)]
    refine forall₂_congr fun x _ => ?_
    rw [ev_existsUnique]
    refine existsUnique_congr fun y => ?_
    exact ev_faf_mem
      (et_comp2 ev_kpair (et_bvar2 y x _) (et_bvar1 y _))
      (et_bvar5 _ y x _ f _)

private lemma ev_IsFunction (f : ZFSet.{0}) :
    stdEv ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y := by
  unfold SetTheory.IsFunction.dfn
  change stdEv ![f] (∃¹ ∃¹ _) ↔ _
  rw [stdEv_exs]
  refine exists_congr fun X => ?_
  rw [stdEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem (et_bvar3 Y X f _)
    (et_comp2 ev_function (et_bvar2 _ Y _) (et_bvar3 _ Y X _))

private def zfcApp (f x : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (relRange f)).sep (fun z => ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f)

private lemma ev_value (v f x : ZFSet.{0}) :
    stdEv ![v, f, x] SetTheory.value.dfn ↔ v = zfcApp f x := by
  unfold SetTheory.value.dfn
  change stdEv ![v, f, x] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0},
      z ∈ v ↔ z ∈ ZFSet.sUnion (relRange f) ∧ ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff]
    refine iff_congr (ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z v _)) ?_
    rw [stdEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 z _)
        (et_comp1 ev_sUnion (et_comp1 ev_range (et_bvar4 _ z v f _)))
    · rw [stdEv_exs]
      refine exists_congr fun y => ?_
      rw [stdEv_and]
      refine and_congr
        (ev_faf_mem (et_bvar2 y z _) (et_bvar2 _ y _))
        (ev_faf_mem (et_comp2 ev_kpair (et_bvar5 y z v f x _) (et_bvar1 y _))
          (et_bvar5 _ y z v f _))
  · unfold zfcApp
    constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sep]
    · rintro rfl z
      rw [ZFSet.mem_sep]

private lemma zfcApp_of_mem_funs {X Y f x y : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (_hx : x ∈ X) (hpair : ZFSet.pair x y ∈ f) :
    zfcApp f x = y := by
  rw [ZFSet.mem_funs] at hf
  obtain ⟨_, huniq⟩ := hf
  obtain ⟨y0, hy0_mem, hy0_eq⟩ := huniq x _hx
  have hy_eq : y = y0 := hy0_eq y hpair
  subst hy_eq
  ext z
  unfold zfcApp
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, y', hz', hp'⟩
    have rfl' : y' = y := hy0_eq y' hp'
    rwa [← rfl']
  · intro hz
    refine ⟨?_, y, hz, hy0_mem⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨y, mem_relRange.mpr ⟨x, hy0_mem⟩, hz⟩

private lemma zfcApp_mem_codomain {X Y f x : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (hx : x ∈ X) :
    zfcApp f x ∈ Y := by
  have hf' := ZFSet.mem_funs.mp hf
  obtain ⟨y, hy, _⟩ := hf'.2 x hx
  rw [zfcApp_of_mem_funs hf hx hy]
  exact (ZFSet.pair_mem_prod.mp (hf'.1 hy)).2

private lemma funs_ext {X Y f1 f2 : ZFSet.{0}}
    (hf1 : f1 ∈ ZFSet.funs X Y) (hf2 : f2 ∈ ZFSet.funs X Y)
    (heq : ∀ x ∈ X, zfcApp f1 x = zfcApp f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := ZFSet.mem_funs.mp hf1
  obtain ⟨hsub2, huniq2⟩ := ZFSet.mem_funs.mp hf2
  ext p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub1 hp1)
    have ha1 := zfcApp_of_mem_funs hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcApp_of_mem_funs hf2 hx hy2
    have hy_eq : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy_eq]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub2 hp2)
    have ha2 := zfcApp_of_mem_funs hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcApp_of_mem_funs hf1 hx hy1
    have hy_eq : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy_eq]

/- `Constant14` numerals, finite sets, and encoded integers -/

private lemma dc_zero : DefinesConst Constant14.zero ∅ := by
  intro z
  unfold Constant14.zero
  exact (stdEv_subst1 _ _ _).trans (ev_isEmpty z)

private lemma dc_numeral (k : ℕ) : DefinesConst (Constant14.numeral k) (vnNat k) := by
  induction k with
  | zero => exact dc_zero
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNat
    exact et_comp1 ev_succ ih y

private lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) :
    DefinesConst (Constant14.setPair Ψ₁ Ψ₂) (ZFSet.pair v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 ev_kpair (h₁ ·) (h₂ ·) y
  rwa [stdEv_e1] at h

private lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) (h₃ : DefinesConst Ψ₃ v₃) :
    DefinesConst (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (ZFSet.pair v₁ (ZFSet.pair v₂ v₃)) :=
  dc_setPair h₁ (dc_setPair h₂ h₃)

private def listToZFSet : List ZFSet.{0} → ZFSet.{0}
  | [] => ∅
  | x :: xs => insert x (listToZFSet xs)

private lemma mem_listToZFSet {z : ZFSet.{0}} {xs : List ZFSet.{0}} :
    z ∈ listToZFSet xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToZFSet]
  | cons x xs ih => simp [listToZFSet, ih]

private lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → ZFSet.{0})
    (hf : ∀ a, DefinesConst (fForm a) (fVal a)) :
    DefinesConst (Constant14.finiteSet (l.map fForm)) (listToZFSet (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToZFSet]
    have h := et_comp2 ev_insert (hf a ·) (ih ·) y
    rwa [stdEv_e1] at h

private noncomputable def intSet : ZFSet.{0} := ZFSet.prod (vnNat 2) vnOmega

private lemma dc_integers : DefinesConst Constant14.integers intSet := by
  intro y
  unfold Constant14.integers intSet
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral 2) _) (et_const0 dc_isω _))

private def encodeInt : ℤ → ZFSet.{0}
  | Int.ofNat k => ZFSet.pair (vnNat 0) (vnNat k)
  | Int.negSucc k => ZFSet.pair (vnNat 1) (vnNat k)

private lemma encodeInt_mem (z : ℤ) : encodeInt z ∈ intSet := by
  unfold intSet
  cases z with
  | ofNat k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 0 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩
  | negSucc k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 1 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩

private lemma mem_intSet_iff {w : ZFSet.{0}} :
    w ∈ intSet ↔ ∃ z : ℤ, w = encodeInt z := by
  refine ⟨?_, fun ⟨z, hz⟩ => hz ▸ encodeInt_mem z⟩
  unfold intSet vnOmega
  intro hw
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
  obtain ⟨s, hs, rfl⟩ := mem_vnNat_iff.mp ha
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hb
  interval_cases s
  · exact ⟨Int.ofNat k, rfl⟩
  · exact ⟨Int.negSucc k, rfl⟩

private lemma encodeInt_injective : Function.Injective encodeInt := by
  intro z1 z2 heq
  cases z1 <;> cases z2 <;> simp only [encodeInt, ZFSet.pair_inj] at heq
  · rw [vnNat_injective heq.2]
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · rw [vnNat_injective heq.2]

private lemma dc_integerZero : DefinesConst Constant14.integerZero (encodeInt 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _) (et_const0 (dc_numeral 0) _))

private lemma ev_integerSucc_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerSucc.dfn ↔ w' = encodeInt (z + 1) := by
  unfold Constant14.integerSucc.dfn
  rw [stdEv_or, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  refine (?_ : _ ↔
      ((pi1Val (encodeInt z) = vnNat 0 ∧
          w' = ZFSet.pair (vnNat 0) (insert (pi2Val (encodeInt z)) (pi2Val (encodeInt z)))) ∨
        (pi1Val (encodeInt z) = vnNat 1 ∧
          ((pi2Val (encodeInt z) = vnNat 0 ∧ w' = encodeInt 0) ∨
            ∃ m ∈ vnOmega, pi2Val (encodeInt z) = insert m m ∧
              w' = ZFSet.pair (vnNat 1) m)))).trans ?_
  · rw [stdEv_or, stdEv_and, stdEv_and, stdEv_or, stdEv_and]
    refine or_congr
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
        (ev_faf_eq (et_bvar1 w' _)
          (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
            (et_comp1 ev_succ (et_comp1 ev_pi2 (et_bvar3 _ w' (encodeInt z) _))))))
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 1) _))
        (or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
            (ev_faf_eq (et_bvar1 w' _) (et_const0 dc_integerZero _)))
          ?_))
    rw [ev_faf_bexs (et_const0 dc_isω _)]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    rw [stdEv_and]
    exact and_congr
      (ev_faf_eq (et_comp1 ev_pi2 (et_bvar4 m vnOmega w' (encodeInt z) _))
        (et_comp1 ev_succ (et_bvar2 _ m _)))
      (ev_faf_eq (et_bvar3 m vnOmega w' _)
        (et_comp2 ev_kpair (et_const0 (dc_numeral 1) _) (et_bvar2 _ m _)))
  · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
    have h10 : vnNat 1 ≠ vnNat 0 := h01.symm
    cases z with
    | ofNat k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h01, false_and, or_false, true_and]
      rfl
    | negSucc k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h10, false_and, false_or, true_and]
      cases k with
      | zero =>
        have hno_pred : ¬ ∃ m ∈ vnOmega, vnNat 0 = insert m m ∧ w' = ZFSet.pair (vnNat 1) m := by
          rintro ⟨m, _, hm, _⟩
          have : m ∈ vnNat 0 := hm ▸ ZFSet.mem_insert m m
          exact ZFSet.notMem_empty m this
        simp only [true_and, hno_pred, or_false]
        rfl
      | succ k =>
        have hne0 : vnNat (k + 1) ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by omega)
        simp only [hne0, false_and, false_or]
        constructor
        · rintro ⟨m, hm, hsucc, rfl⟩
          obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hm
          have hr : k + 1 = r + 1 := vnNat_injective hsucc
          have hk : r = k := by omega
          subst hk
          rfl
        · rintro rfl
          exact ⟨vnNat k, ZFSet.mem_range.mpr ⟨k, rfl⟩, rfl, rfl⟩

private lemma ev_integerPred_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerPred.dfn ↔ w' = encodeInt (z - 1) := by
  unfold Constant14.integerPred.dfn
  rw [stdEv_or, stdEv_and, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_mem (et_bvar1 w' _) (et_const0 dc_integers _),
      ev_nest2 Constant14.integerSucc.dfn (et_bvar2 w' (encodeInt z) _) (et_bvar1 w' _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw', hsucc⟩
    obtain ⟨u, rfl⟩ := mem_intSet_iff.mp hw'
    rw [ev_integerSucc_encode u (encodeInt z)] at hsucc
    have hzu : z = u + 1 := encodeInt_injective hsucc
    have hu : u = z - 1 := by omega
    rw [hu]
  · rintro rfl
    refine ⟨encodeInt_mem (z - 1), ?_⟩
    rw [ev_integerSucc_encode (z - 1) (encodeInt z)]
    congr 1
    omega

/- ## Section 4: Instruction Table, Configurations, `nextStep`, `orbit`, and `halts` -/

private noncomputable def cfgSetVal (N : ℕ) : ZFSet.{0} :=
  ZFSet.prod (vnNat N) (ZFSet.prod intSet (ZFSet.funs intSet (vnNat 2)))

private lemma dc_configSet (N : ℕ) : DefinesConst (Constant14.configSet N) (cfgSetVal N) := by
  intro y
  unfold Constant14.configSet cfgSetVal
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral N) _)
      (et_comp2 ev_prod (et_const0 dc_integers _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))))

private lemma mem_cfgSetVal_iff {N : ℕ} {z : ZFSet.{0}} :
    z ∈ cfgSetVal N ↔
      ∃ (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0}),
        qCode < N ∧ g ∈ ZFSet.funs intSet (vnNat 2) ∧
          z = ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g) := by
  unfold cfgSetVal
  constructor
  · intro hz
    obtain ⟨s, hs, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp hs
    obtain ⟨w, hw, g, hg, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨pos, rfl⟩ := mem_intSet_iff.mp hw
    exact ⟨qCode, pos, g, hq, hg, rfl⟩
  · rintro ⟨qCode, pos, g, hq, hg, rfl⟩
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem hq, ZFSet.pair_mem_prod.mpr ⟨encodeInt_mem pos, hg⟩⟩

private def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.pair (vnNat t.1) (vnNat t.2.1))
    (ZFSet.pair (vnNat t.2.2.1) (ZFSet.pair (vnNat t.2.2.2.1) (vnNat t.2.2.2.2)))

private lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst (entryForm t) (entryVal t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair (dc_setPair (dc_numeral _) (dc_numeral _))
    (dc_setTriple (dc_numeral _) (dc_numeral _) (dc_numeral _))

private def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

private def instrTableVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ZFSet.{0} :=
  listToZFSet ((transTuples M).map entryVal)

private lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.instructionTable M) (instrTableVal M) := by
  unfold Constant14.instructionTable instrTableVal
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map (transTuples M) entryForm entryVal dc_entryForm

private def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) : ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

private lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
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

private lemma instrTableVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    instrTableVal M ∈ ZFSet.funs
        (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
        (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) ∧
      ∀ (qCode symCode : ℕ), qCode < n + 1 → symCode < 2 →
        zfcApp (instrTableVal M) (ZFSet.pair (vnNat qCode) (vnNat symCode)) =
          let o := transLookup M qCode symCode
          ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
  have hmem_iff : ∀ p : ZFSet.{0}, p ∈ instrTableVal M ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableVal
    rw [mem_listToZFSet, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn,
      Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · refine ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  have hfuns : instrTableVal M ∈ ZFSet.funs
      (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
      (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) := by
    rw [ZFSet.mem_funs, ZFSet.IsFunc]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases (hmem_iff p).mp hp with ⟨q, sym, rfl⟩ | ⟨sym, rfl⟩
      · obtain ⟨hb1, hb2, hb3⟩ := transitionCode_bounds M q sym
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_of_lt q.isLt), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb1,
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb2, vnNat_lt_mem hb3⟩⟩⟩
      · exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n),
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem sym.isLt, vnNat_lt_mem (by decide : 1 < 3)⟩⟩⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hx
      obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp ha
      obtain ⟨symCode, hs, rfl⟩ := mem_vnNat_iff.mp hb
      let o := transLookup M qCode symCode
      refine ⟨ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)), ?_, ?_⟩
      · dsimp only
        rw [hmem_iff]
        by_cases hqn : qCode < n
        · left
          refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
        · have hqe : qCode = n := by omega
          subst qCode
          right
          refine ⟨⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
      · intro y hy
        rcases (hmem_iff _).mp hy with ⟨q, sym, heq⟩ | ⟨sym, heq⟩
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = q.val := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_pos q.isLt, dif_pos sym.isLt]
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = n := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_neg (Nat.lt_irrefl n)]
  refine ⟨hfuns, fun qCode symCode hq hs => ?_⟩
  have hx : ZFSet.pair (vnNat qCode) (vnNat symCode) ∈ ZFSet.prod (vnNat (n + 1)) (vnNat 2) :=
    ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hq, vnNat_lt_mem hs⟩
  let o := transLookup M qCode symCode
  have hmem_pair : ZFSet.pair (ZFSet.pair (vnNat qCode) (vnNat symCode))
      (ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))) ∈ instrTableVal M := by
    rw [hmem_iff]
    by_cases hqn : qCode < n
    · left; refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right; refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
  exact zfcApp_of_mem_funs hfuns hx hmem_pair

/- ZFC-level one-step configuration function `zfcStepFn` -/

private noncomputable def zfcUpdateTape (g posSet valSet : ZFSet.{0}) : ZFSet.{0} :=
  letI : ZFSet.Definable₁ (fun w => if w = posSet then valSet else zfcApp g w) :=
    Classical.allZFSetDefinable _
  ZFSet.map (fun w => if w = posSet then valSet else zfcApp g w) intSet

private lemma zfcUpdateTape_mem_funs {g posSet valSet : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) :
    zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => if w = posSet then valSet else zfcApp g w
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
  rw [ZFSet.mem_funs, ZFSet.map_isFunc]
  intro w hw
  dsimp [fn]
  split_ifs
  · exact hval
  · exact zfcApp_mem_codomain hg hw

private lemma zfcUpdateTape_app {g posSet valSet w : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) (hw : w ∈ intSet) :
    zfcApp (zfcUpdateTape g posSet valSet) w =
      if w = posSet then valSet else zfcApp g w := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun u => if u = posSet then valSet else zfcApp g u
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfuns : zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) :=
    zfcUpdateTape_mem_funs hg hval
  have hmem : ZFSet.pair w (fn w) ∈ zfcUpdateTape g posSet valSet := by
    change ZFSet.pair w (fn w) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨w, hw, rfl⟩
  exact zfcApp_of_mem_funs hfuns hw hmem

private noncomputable def decodePos (w : ZFSet.{0}) : ℤ :=
  if hw : w ∈ intSet then Classical.choose (mem_intSet_iff.mp hw) else 0

private lemma decodePos_encodeInt (p : ℤ) : decodePos (encodeInt p) = p := by
  unfold decodePos
  rw [dif_pos (encodeInt_mem p)]
  exact encodeInt_injective (Classical.choose_spec (mem_intSet_iff.mp (encodeInt_mem p))).symm

private noncomputable def zfcStepFn {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z : ZFSet.{0}) : ZFSet.{0} :=
  if z ∈ cfgSetVal (n + 1) then
    let qSet := pi1Val z
    let posSet := pi1Val (pi2Val z)
    let g := pi2Val (pi2Val z)
    let symSet := zfcApp g posSet
    let t := zfcApp (instrTableVal M) (ZFSet.pair qSet symSet)
    let qNext := pi1Val t
    let wrSet := pi1Val (pi2Val t)
    let dirSet := pi2Val (pi2Val t)
    let posVal := decodePos posSet
    let posNext : ZFSet.{0} :=
      if dirSet = vnNat 0 then encodeInt (posVal - 1)
      else if dirSet = vnNat 1 then encodeInt posVal
      else encodeInt (posVal + 1)
    let gNext := zfcUpdateTape g posSet wrSet
    ZFSet.pair qNext (ZFSet.pair posNext gNext)
  else ∅

private lemma zfcStepFn_of_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0})
    (hq : qCode < n + 1) (hg : g ∈ ZFSet.funs intSet (vnNat 2))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcApp g (encodeInt pos) = vnNat symCode) :
    let o := transLookup M qCode symCode
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    zfcStepFn M (ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)) =
      ZFSet.pair (vnNat o.1)
        (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) := by
  let z := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
  have hz : z ∈ cfgSetVal (n + 1) := mem_cfgSetVal_iff.mpr ⟨qCode, pos, g, hq, hg, rfl⟩
  unfold zfcStepFn
  rw [if_pos hz]
  dsimp only
  have hp1 : pi1Val z = vnNat qCode := pi1Val_pair _ _
  have hp2 : pi2Val z = ZFSet.pair (encodeInt pos) g := pi2Val_pair _ _
  have hpos : pi1Val (pi2Val z) = encodeInt pos := by rw [hp2, pi1Val_pair]
  have hgv : pi2Val (pi2Val z) = g := by rw [hp2, pi2Val_pair]
  obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
  let o := transLookup M qCode symCode
  have ht : zfcApp (instrTableVal M)
      (ZFSet.pair (pi1Val z) (zfcApp (pi2Val (pi2Val z)) (pi1Val (pi2Val z)))) =
      ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
    rw [hp1, hgv, hpos, hsym]
    exact happ qCode symCode hq hs
  rw [ht, pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hpos, hgv, decodePos_encodeInt]
  congr 1; congr 1
  have hd0 : (vnNat o.2.2 = vnNat 0) ↔ (o.2.2 = 0) := vnNat_injective.eq_iff
  have hd1 : (vnNat o.2.2 = vnNat 1) ↔ (o.2.2 = 1) := vnNat_injective.eq_iff
  simp only [hd0, hd1]
  dsimp only [o]
  split_ifs <;> rfl

private lemma zfcStepFn_mem_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    {z : ZFSet.{0}} (hz : z ∈ cfgSetVal (n + 1)) :
    zfcStepFn M z ∈ cfgSetVal (n + 1) := by
  obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
  have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
    zfcApp_mem_codomain hg (encodeInt_mem pos)
  obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
  rw [zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym]
  let o := transLookup M qCode symCode
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]
      dsimp only
      exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  exact mem_cfgSetVal_iff.mpr
    ⟨o.1, if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1,
     zfcUpdateTape g (encodeInt pos) (vnNat o.2.1),
     hob.1, zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1), rfl⟩

private lemma ev_nextConfig_iff {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z' z : ZFSet.{0}) :
    stdEv ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z ∈ cfgSetVal (n + 1) ∧ z' = zfcStepFn M z := by
  unfold Constant14.nextConfig
  rw [stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 z' z _) (et_const0 (dc_configSet (n + 1)) _),
      ev_faf_mem (et_bvar1 z' _) (et_const0 (dc_configSet (n + 1)) _)]
  by_cases hz : z ∈ cfgSetVal (n + 1)
  · simp only [hz, true_and]
    obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
    let z0 := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
    have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
      zfcApp_mem_codomain hg (encodeInt_mem pos)
    obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]
        dsimp only
        exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    let tVal := ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    have hstep_val := zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym
    change zfcStepFn M z0 = ZFSet.pair (vnNat o.1)
      (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) at hstep_val
    obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
    have htVal_eq : zfcApp (instrTableVal M)
        (ZFSet.pair (pi1Val z0) (zfcApp (pi2Val (pi2Val z0)) (pi1Val (pi2Val z0)))) = tVal := by
      dsimp [z0, tVal]
      rw [pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hsym]
      exact happ qCode symCode hq hs
    rw [stdEv_exs]
    refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
        (t = tVal ∧
         pi1Val z' = pi1Val t ∧
         ((pi2Val (pi2Val t) = vnNat 0 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerPred.dfn) ∨
           (pi2Val (pi2Val t) = vnNat 1 ∧ pi1Val (pi2Val z') = pi1Val (pi2Val z0)) ∨
           (pi2Val (pi2Val t) = vnNat 2 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerSucc.dfn)) ∧
         zfcApp (pi2Val (pi2Val z')) (pi1Val (pi2Val z0)) = pi1Val (pi2Val t) ∧
         ∀ k ∈ intSet, k ≠ pi1Val (pi2Val z0) →
           zfcApp (pi2Val (pi2Val z')) k = zfcApp (pi2Val (pi2Val z0)) k)))).trans ?_
    · rw [stdEv_and, stdEv_and, stdEv_and, stdEv_and]
      refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
      · rw [ev_faf_eq (et_bvar1 t _)
          (et_comp2 ev_value (et_const0 (dc_instructionTable M) _)
            (et_comp2 ev_kpair
              (et_comp1 ev_pi1 (et_bvar4 _ t z' z0 _))
              (et_comp2 ev_value
                (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))),
          htVal_eq]
      · exact ev_faf_eq
          (et_comp1 ev_pi1 (et_bvar2 t z' _))
          (et_comp1 ev_pi1 (et_bvar2 _ t _))
      · rw [stdEv_or, stdEv_or, stdEv_and, stdEv_and, stdEv_and]
        refine or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
              (et_const0 (dc_numeral 0) _))
            (ev_nest2 Constant14.integerPred.dfn
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _)))))
          (or_congr
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 1) _))
              (ev_faf_eq
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 2) _))
              (ev_nest2 Constant14.integerSucc.dfn
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))))
      · exact ev_faf_eq
          (et_comp2 ev_value
            (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))
          (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 _ t _)))
      · rw [ev_faf_ball (et_const0 dc_integers _)]
        refine forall₂_congr fun k _ => ?_
        rw [stdEv_imp]
        exact imp_congr
          (ev_faf_ne (et_bvar1 k _)
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _))))
          (ev_faf_eq
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 k intSet t z' _)))
              (et_bvar1 k _))
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _)))
              (et_bvar2 _ k _)))
    · constructor
      · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
        obtain ⟨q2, pos2, g2, _, hg2, rfl⟩ := mem_cfgSetVal_iff.mp hz'
        dsimp [z0, tVal] at hq_eq hdir hwr hrest
        rw [pi1Val_pair, pi1Val_pair] at hq_eq
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hdir
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hwr
        simp only [pi2Val_pair, pi1Val_pair] at hrest
        rw [hstep_val, hq_eq]
        congr 1; congr 1
        · have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            have h02 : vnNat 0 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h01, h02, false_and, or_false] at hdir
            rw [ev_integerPred_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h10 : vnNat 1 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h12 : vnNat 1 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h20 : vnNat 2 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h21 : vnNat 2 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h20, h21, false_and, false_or] at hdir
            rw [ev_integerSucc_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
        · refine funs_ext hg2 (zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1)) fun k hk => ?_
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk]
          by_cases hkp : k = encodeInt pos
          · rw [if_pos hkp, hkp, hwr]
          · rw [if_neg hkp, hrest k hk hkp]
      · rintro rfl
        refine ⟨zfcStepFn_mem_cfg M hz, tVal, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hstep_val]; dsimp [tVal]; rw [pi1Val_pair, pi1Val_pair]
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · left; refine ⟨rfl, ?_⟩
            rw [ev_integerPred_encode]; dsimp [pos']; rw [hdv]; rfl
          · right; left; refine ⟨rfl, ?_⟩
            dsimp [pos']; rw [hdv]; rfl
          · right; right; refine ⟨rfl, ?_⟩
            rw [ev_integerSucc_encode]; dsimp [pos']; rw [hdv]; rfl
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) (encodeInt_mem pos), if_pos rfl]
        · intro k hk hne
          dsimp [z0] at hne
          rw [pi2Val_pair, pi1Val_pair] at hne
          rw [hstep_val]; dsimp [z0]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi2Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk, if_neg hne]
  · simp [hz]

private noncomputable def nextStepVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ZFSet.{0} :=
  letI : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))

private lemma nextStepVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) ∧
      ∀ z ∈ cfgSetVal (n + 1), zfcApp (nextStepVal M) z = zfcStepFn M z := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  have hfuns : nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) := by
    change ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1)) ∈ _
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    exact fun _ hz => zfcStepFn_mem_cfg M hz
  refine ⟨hfuns, fun z hz => ?_⟩
  have hmem : ZFSet.pair z (zfcStepFn M z) ∈ nextStepVal M := by
    change ZFSet.pair z (zfcStepFn M z) ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    exact ZFSet.mem_map.mpr ⟨z, hz, rfl⟩
  exact zfcApp_of_mem_funs hfuns hz hmem

private lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepVal M) := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  intro p
  unfold Constant14.nextStep
  change stdEv ![p] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e ∈ p ↔ e ∈ nextStepVal M).trans
    ⟨fun h => ZFSet.ext h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 e _) (et_bvar3 _ e p _)) ?_
  rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
  refine (?_ : _ ↔ ∃ z ∈ cfgSetVal (n + 1),
      ∃ z' ∈ cfgSetVal (n + 1), e = ZFSet.pair z z' ∧ z' = zfcStepFn M z).trans ?_
  · refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
    refine exists_congr fun z' => and_congr_right fun _ => ?_
    rw [stdEv_and]
    rw [ev_faf_eq (et_bvar5 z' _ z _ e _)
          (et_comp2 ev_kpair (et_bvar4 _ z' _ z _) (et_bvar2 _ z' _)),
        ev_nest2 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
          (et_bvar1 z' _) (et_bvar3 z' _ z _),
        ev_nextConfig_iff M z' z]
    exact and_congr Iff.rfl ⟨And.right, fun h => ⟨hz, h⟩⟩
  · change _ ↔ e ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    rw [ZFSet.mem_map]
    constructor
    · rintro ⟨z, hz, z', _, rfl, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, zfcStepFn M z, zfcStepFn_mem_cfg M hz, rfl, rfl⟩

/- ## Section 5: Encoded Lean Configurations, `orbit`, and Final Contradiction -/

private noncomputable def encodeTape (T : Tape (Fin 2)) (pos : ℤ) : ZFSet.{0} :=
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  letI : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  ZFSet.map fn intSet

private lemma encodeTape_funs_and_app (T : Tape (Fin 2)) (pos : ℤ) :
    encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) ∧
      ∀ m : ℤ, zfcApp (encodeTape T pos) (encodeInt m) = vnNat (T.nth (m - pos)).val := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfn_eq (m : ℤ) : fn (encodeInt m) = vnNat (T.nth (m - pos)).val := by
    dsimp [fn]
    rw [decodePos_encodeInt]
  have hfuns : encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) := by
    change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    intro w hw
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [hfn_eq m]
    exact vnNat_lt_mem (T.nth (m - pos)).isLt
  refine ⟨hfuns, fun m => ?_⟩
  have hmem : ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ encodeTape T pos := by
    change ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨encodeInt m, encodeInt_mem m, rfl⟩
  rw [zfcApp_of_mem_funs hfuns (encodeInt_mem m) hmem, hfn_eq m]

private lemma blank_tape_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i = 0 := by
  cases i with
  | ofNat k =>
    cases k <;> simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]
  | negSucc k =>
    simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]

private lemma dc_emptyTape :
    DefinesConst Constant14.emptyTape (encodeTape (Tape.mk₁ []) 0) := by
  intro f
  unfold Constant14.emptyTape
  rw [stdEv_and]
  rw [ev_faf_mem (et_bvar1 f _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _)),
      ev_faf_ball (et_const0 dc_integers _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcApp f i = vnNat 0))).trans ?_
  · exact ev_faf_eq
      (et_comp2 ev_value (et_bvar3 i intSet f _) (et_bvar1 i _))
      (et_const0 (dc_numeral 0) _)
  · obtain ⟨he_funs, he_app⟩ := encodeTape_funs_and_app (Tape.mk₁ []) 0
    constructor
    · rintro ⟨hf, hall⟩
      refine funs_ext hf he_funs fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [hall (encodeInt m) hw, he_app m, blank_tape_nth]
      rfl
    · rintro rfl
      refine ⟨he_funs, fun w hw => ?_⟩
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [he_app m, blank_tape_nth]
      rfl

private abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

private def extInit (n : ℕ) [NeZero n] : ExtCfg n :=
  (some 0, 0, Tape.mk₁ [])

private def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

private noncomputable def encodeExtCfg {n : ℕ} (c : ExtCfg n) : ZFSet.{0} :=
  ZFSet.pair (vnNat (Constant14.stateCode c.1))
    (ZFSet.pair (encodeInt c.2.1) (encodeTape c.2.2 c.2.1))

private lemma encodeExtCfg_mem {n : ℕ} (c : ExtCfg n) :
    encodeExtCfg c ∈ cfgSetVal (n + 1) := by
  refine mem_cfgSetVal_iff.mpr ⟨Constant14.stateCode c.1, c.2.1, encodeTape c.2.2 c.2.1, ?_,
    (encodeTape_funs_and_app c.2.2 c.2.1).1, rfl⟩
  cases c.1 with
  | none => exact Nat.lt_succ_self n
  | some q => exact Nat.lt_succ_of_lt q.isLt

private lemma dc_initialConfig (n : ℕ) [NeZero n] :
    DefinesConst Constant14.initialConfig (encodeExtCfg (extInit n)) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq (et_bvar1 z _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
      (et_comp2 ev_kpair (et_const0 dc_integerZero _) (et_const0 dc_emptyTape _)))]
  rfl

private lemma zfcStepFn_encodeExtCfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) :
    zfcStepFn M (encodeExtCfg c) = encodeExtCfg (extStep M c) := by
  rcases c with ⟨qOpt, pos, T⟩
  obtain ⟨hg, happ⟩ := encodeTape_funs_and_app T pos
  have hsym : zfcApp (encodeTape T pos) (encodeInt pos) = vnNat T.head.val := by
    have h := happ pos
    rw [sub_self] at h
    exact h
  cases qOpt with
  | none =>
    have hstep := zfcStepFn_of_cfg M n pos (encodeTape T pos) (Nat.lt_succ_self n) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    dsimp only [encodeExtCfg, extStep, Constant14.stateCode]
    rw [hstep]
    have hlu : transLookup M n T.head.val = (n, T.head.val, 1) := by
      unfold transLookup; rw [dif_neg (Nat.lt_irrefl n)]
    rw [hlu]
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    congr 1; congr 1
    refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
    by_cases hmp : m = pos
    · subst hmp
      rw [if_pos rfl, happ m, sub_self]; rfl
    · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
      rw [if_neg hne]
  | some q =>
    have hstep := zfcStepFn_of_cfg M q.val pos (encodeTape T pos) (Nat.lt_succ_of_lt q.isLt) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    change zfcStepFn M (ZFSet.pair (vnNat q.val) (ZFSet.pair (encodeInt pos) (encodeTape T pos))) =
      encodeExtCfg (extStep M (some q, pos, T))
    rw [hstep]
    have hlu : transLookup M q.val T.head.val = Constant14.transitionCode M q T.head := by
      unfold transLookup
      rw [dif_pos q.isLt, dif_pos T.head.isLt]
    rw [hlu]
    cases hM : M q T.head with
    | none =>
      rw [Constant14.transitionCode, extStep, hM]
      dsimp only [encodeExtCfg, Constant14.directionCode, Constant14.stateCode]
      refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
      refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
      by_cases hmp : m = pos
      · subst hmp; rw [if_pos rfl, happ m, sub_self]; rfl
      · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
        rw [if_neg hne]
    | some pairOut =>
      rcases pairOut with ⟨q', ⟨sym, d⟩⟩
      cases d with
      | left =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.left) (pos - 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_left_nth]
        have hidx : m - (pos - 1) - 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]
      | right =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.right) (pos + 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_right_nth]
        have hidx : m - (pos + 1) + 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]

private lemma iterate_nextStepVal_eq {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    (zfcApp (nextStepVal M))^[k] (encodeExtCfg (extInit n)) =
      encodeExtCfg ((extStep M)^[k] (extInit n)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    obtain ⟨_, happ⟩ := nextStepVal_funs_and_app M
    rw [happ _ (encodeExtCfg_mem _), zfcStepFn_encodeExtCfg]

private lemma ev_orbit_range {f x0 : ZFSet.{0}}
    (hfunc : ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y) :
    stdEv ![ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0), f, x0] Constant14.orbit := by
  let O := ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0)
  unfold Constant14.orbit
  rw [stdEv_and]
  refine ⟨?_, ?_⟩
  · rw [ev_nest1 SetTheory.IsFunction.dfn (et_bvar2 O f _), ev_IsFunction]
    exact hfunc
  · rw [stdEv_all]
    intro z
    rw [stdEv_iff]
    rw [ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z O _)]
    rw [stdEv_all]
    have hO_iff : z ∈ O ↔ ∀ A : ZFSet.{0}, (x0 ∈ A ∧ ∀ y ∈ A, zfcApp f y ∈ A) → z ∈ A := by
      constructor
      · intro hzO A ⟨hx0, hclosed⟩
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hzO
        clear hzO
        induction k with
        | zero => exact hx0
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed _ ih
      · intro hall
        refine hall O ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
        intro y hy
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
        exact ZFSet.mem_range.mpr ⟨k + 1, Function.iterate_succ_apply' _ k x0⟩
    rw [hO_iff]
    symm
    refine forall_congr' fun A => ?_
    rw [stdEv_imp, stdEv_and]
    refine imp_congr (and_congr ?_ ?_)
      (ev_faf_mem (et_bvar2 A z _) (et_bvar2 _ A _))
    · exact ev_faf_mem (et_bvar5 A z O f x0 _) (et_bvar2 _ A _)
    · rw [ev_faf_ball (et_bvar1 A _)]
      refine forall₂_congr fun y _ => ?_
      exact ev_faf_mem
        (et_comp2 ev_value (et_bvar6 y A A z O f _) (et_bvar1 y _))
        (et_bvar4 _ y A A _)

private lemma multiStep_agrees_with_extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∀ (k : ℕ) (qk : Fin n) (Tk : Tape (Fin 2)),
      M.multiStep (Machine.init []) k = some ⟨some qk, Tk⟩ →
        ((extStep M)^[k] (extInit n)).1 = some qk ∧
          ((extStep M)^[k] (extInit n)).2.2 = Tk := by
  intro k
  induction k with
  | zero =>
    intro qk Tk h0
    simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero, Option.some.injEq,
      Cfg.mk.injEq] at h0
    rcases h0 with ⟨hq, hT⟩
    subst hq hT
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro qk1 Tk1 hsucc
    rw [Machine.multiStep_succ] at hsucc
    cases hmk : M.multiStep (Machine.init []) k with
    | none =>
      rw [hmk] at hsucc; simp at hsucc
    | some cfg =>
      rw [hmk, Option.bind_some] at hsucc
      rcases cfg with ⟨qOpt, Tk⟩
      cases qOpt with
      | none =>
        simp [Machine.step] at hsucc
      | some qk =>
        obtain ⟨hq_ih, hT_ih⟩ := ih qk Tk hmk
        simp only [Machine.step] at hsucc
        cases hMq : M qk Tk.head with
        | none =>
          rw [hMq] at hsucc; simp at hsucc
        | some out =>
          rw [hMq, Option.map_some, Option.some.injEq] at hsucc
          rcases out with ⟨qNext, ⟨sym, d⟩⟩
          injection hsucc with hqN hTN
          subst hqN hTN
          rw [Function.iterate_succ_apply']
          rcases hext : (extStep M)^[k] (extInit n) with ⟨c1, posk, cT⟩
          rw [hext] at hq_ih hT_ih
          dsimp only at hq_ih hT_ih
          subst hq_ih hT_ih
          simp [extStep, hMq]

private lemma not_stdEv_halts {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hM : ¬ M.IsHalting) :
    ¬ stdEv (Fin.elim0 : Fin 0 → ZFSet.{0}) (Constant14.halts M) := by
  intro hhalts
  rw [stdEv_e0 (Fin.elim0 : Fin 0 → ZFSet.{0}) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs (et_const0 dc_integers ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs
    (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := ZFSet.pair (vnNat n) (ZFSet.pair m g)
  let Fstep := nextStepVal M
  let x0 := encodeExtCfg (extInit n)
  let O := ZFSet.range (fun k : ℕ => (zfcApp Fstep)^[k] x0)
  have htarget : EvalTermAt (g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 ev_kpair (et_const0 (dc_numeral n) _)
      (et_comp2 ev_kpair (et_bvar3 g _ m _) (et_bvar1 g _))
  unfold stdEv at hg_body
  rw [ev_all'] at hg_body
  have hv1 := (ev_imp' _ _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [ev_all'] at hv1
  have horbit_nest : stdEv (O :> target :> g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw Constant14.orbit
      (et_const0 (dc_nextStep M) _) (et_const0 (dc_initialConfig n) _) O]
    exact ev_orbit_range ⟨cfgSetVal (n + 1), cfgSetVal (n + 1), (nextStepVal_funs_and_app M).1⟩
  have hmem_O := (ev_imp' _ _ _ _).mp (hv1 O) horbit_nest
  rw [ev_mem'] at hmem_O
  have htarget_in_O : target ∈ O := by simpa [tval_bvar] using hmem_O
  obtain ⟨k, hk⟩ := ZFSet.mem_range.mp htarget_in_O
  rw [iterate_nextStepVal_eq M k] at hk
  dsimp [encodeExtCfg, target] at hk
  obtain ⟨hq_eq, _⟩ := ZFSet.pair_injective hk
  have hcode_eq : Constant14.stateCode ((extStep M)^[k] (extInit n)).1 = n :=
    vnNat_injective hq_eq
  have hnot_after : ¬ M.HaltsAfter (Machine.init []) k :=
    fun ha => hM ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨k, ha⟩)
  obtain ⟨qk, Tk, hms⟩ := Machine.exists_of_not_haltsAfter M (Machine.init []) k hnot_after
  obtain ⟨hstate, _⟩ := multiStep_agrees_with_extStep M k qk Tk hms
  rw [hstate] at hcode_eq
  dsimp [Constant14.stateCode] at hcode_eq
  exact absurd hcode_eq (Nat.ne_of_lt qk.isLt)



private lemma multiStep_agrees_extStep_all {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    match M.multiStep (Machine.init []) k with
    | none => ((extStep M)^[k] (extInit n)).1 = none
    | some cfg => ((extStep M)^[k] (extInit n)).1 = cfg.q ∧
                  ((extStep M)^[k] (extInit n)).2.2 = cfg.tape := by
  induction k with
  | zero =>
    simp [Machine.multiStep_zero, Machine.init, extInit, Fin.default_eq_zero]
  | succ k ih =>
    rw [Machine.multiStep_succ, Function.iterate_succ_apply']
    cases hmk : M.multiStep (Machine.init []) k with
    | none =>
      rw [hmk] at ih
      dsimp only at ih ⊢
      rcases hext : (extStep M)^[k] (extInit n) with ⟨qOpt, pos, T⟩
      rw [hext] at ih; dsimp only at ih; subst ih
      rfl
    | some cfg =>
      rw [hmk] at ih
      dsimp only [Option.bind_some] at ih ⊢
      rcases cfg with ⟨qOpt, Tk⟩
      rcases hext : (extStep M)^[k] (extInit n) with ⟨c1, pos, cT⟩
      rw [hext] at ih; dsimp only at ih
      rcases ih with ⟨rfl, rfl⟩
      cases c1 with
      | none =>
        simp [Machine.step, extStep]
      | some qk =>
        dsimp only [Machine.step, extStep]
        cases hMq : M qk cT.head with
        | none => simp
        | some out =>
          rcases out with ⟨qNext, ⟨sym, d⟩⟩
          simp

private lemma stdEv_halts_of_isHalting {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hM : M.IsHalting) :
    stdEv (Fin.elim0 : Fin 0 → ZFSet.{0}) (Constant14.halts M) := by
  obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  have hN : M.multiStep (Machine.init []) (k + 1) = none := hk
  have hnone : ((extStep M)^[k + 1] (extInit n)).1 = none := by
    have h1 := multiStep_agrees_extStep_all M (k + 1)
    rw [hN] at h1
    exact h1
  let cN := (extStep M)^[k + 1] (extInit n)
  let mVal := encodeInt cN.2.1
  let gVal := encodeTape cN.2.2 cN.2.1
  let x0 := encodeExtCfg (extInit n)
  let xN := encodeExtCfg cN
  have htarget_eq : ZFSet.pair (vnNat n) (ZFSet.pair mVal gVal) = xN := by
    dsimp only [xN, encodeExtCfg, mVal, gVal]
    rw [hnone]
    rfl
  rw [stdEv_e0 (Fin.elim0 : Fin 0 → ZFSet.{0}) ![]]
  unfold Constant14.halts
  rw [ev_faf_bexs (et_const0 dc_integers ![])]
  refine ⟨mVal, mem_intSet_iff.mpr ⟨cN.2.1, rfl⟩, ?_⟩
  rw [ev_faf_bexs
    (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))]
  refine ⟨gVal, (encodeTape_funs_and_app cN.2.2 cN.2.1).1, ?_⟩
  have htarget : EvalTermAt (gVal :> ZFSet.funs intSet (vnNat 2) :> mVal :> intSet :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      xN := by
    rw [← htarget_eq]
    exact et_comp2 ev_kpair (et_const0 (dc_numeral n) _)
      (et_comp2 ev_kpair (et_bvar3 gVal _ mVal _) (et_bvar1 gVal _))
  rw [stdEv_all]
  intro t
  rw [stdEv_imp]
  intro ht
  have ht_eq : t = xN := (htarget t).mp ht
  subst ht_eq
  rw [stdEv_all]
  intro O
  rw [stdEv_imp]
  intro hO_nest
  rw [ev_nestFunc2_raw Constant14.orbit
    (et_const0 (dc_nextStep M) _) (et_const0 (dc_initialConfig n) _) O] at hO_nest
  unfold Constant14.orbit at hO_nest
  rw [stdEv_and] at hO_nest
  have hO_mem := hO_nest.2
  rw [stdEv_all] at hO_mem
  have hO_t := hO_mem xN
  rw [stdEv_iff, ev_faf_mem (et_bvar1 xN _) (et_bvar3 _ xN O _)] at hO_t
  rw [stdEv_mem]
  simp only [stdTv_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine hO_t.mpr ?_
  rw [stdEv_all]
  intro A
  rw [stdEv_imp, stdEv_and]
  rintro ⟨hA0_raw, hAstep_raw⟩
  have hA0 : x0 ∈ A :=
    (ev_faf_mem (et_bvar5 A xN O (nextStepVal M) x0 _) (et_bvar2 _ A _)).mp hA0_raw
  rw [ev_faf_ball (et_bvar1 A _)] at hAstep_raw
  have hAstep : ∀ y : ZFSet.{0}, y ∈ A → zfcApp (nextStepVal M) y ∈ A := by
    intro y hy
    exact (ev_faf_mem
      (et_comp2 ev_value (et_bvar6 y A A xN O (nextStepVal M) _) (et_bvar1 y _))
      (et_bvar4 _ y A A _)).mp (hAstep_raw y hy)
  have hAk : ∀ j : ℕ, (zfcApp (nextStepVal M))^[j] x0 ∈ A := by
    intro j
    induction j with
    | zero => exact hA0
    | succ j ih => rw [Function.iterate_succ_apply']; exact hAstep _ ih
  have hN_in : xN ∈ A := by
    have := hAk (k + 1)
    rwa [iterate_nextStepVal_eq M (k + 1)] at this
  exact (ev_faf_mem (et_bvar2 A xN _) (et_bvar2 _ A _)).mpr hN_in

theorem sound_halt {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (hnh : ¬ M.IsHalting) :
    𝗭𝗙𝗖 ⊬ Constant14.halts M := by
  intro hprov
  exact not_stdEv_halts M hnh (sound_theory zfsetModel hprov)

theorem sound_nonhalt {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (hh : M.IsHalting) :
    𝗭𝗙𝗖 ⊬ ∼Constant14.halts M := by
  intro hprov
  have hsat := sound_theory zfsetModel hprov
  exact (ev_not' (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Constant14.halts M)).mp hsat (stdEv_halts_of_isHalting M hh)


end C14ZFSetFaithful

namespace C14H4R1H1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/- ## Section 1: Basic Primitive-Recursive Combinators -/

def natPair (a b : ℕ) : ℕ := Nat.pair a b

lemma primrec₂_natPair : Primrec₂ natPair := by
  show Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
  have h1 : Primrec (fun n : ℕ => Nat.pair (Nat.unpair n).1 (Nat.unpair n).2) := by
    rw [Primrec.nat_iff]
    exact Nat.Primrec.pair (Primrec.nat_iff.mp (Primrec.fst.comp Primrec.unpair))
      (Primrec.nat_iff.mp (Primrec.snd.comp Primrec.unpair))
  have h2 : Primrec (fun p : ℕ × ℕ => Nat.pair (Nat.unpair (Encodable.encode p)).1
      (Nat.unpair (Encodable.encode p)).2) := h1.comp Primrec.encode
  refine h2.of_eq fun p => ?_
  change Nat.pair (Nat.unpair (Nat.pair p.1 p.2)).1 (Nat.unpair (Nat.pair p.1 p.2)).2 = Nat.pair p.1 p.2
  rw [Nat.unpair_pair]

def natPow (b e : ℕ) : ℕ :=
  Nat.rec 1 (fun _ acc => acc * b) e

lemma natPow_eq (b e : ℕ) : natPow b e = b ^ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change natPow b e * b = b ^ (e + 1)
    rw [ih, pow_succ]

lemma primrec₂_natPow : Primrec₂ natPow := by
  have hstep : Primrec₂ (fun (b : ℕ) (p : ℕ × ℕ) => p.2 * b) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  exact Primrec.nat_rec (Primrec.const 1) hstep

def natMax (a b : ℕ) : ℕ := if a ≤ b then b else a

lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [if_pos h, max_eq_right h]
  · rw [if_neg h, max_eq_left (Nat.le_of_not_ge h)]

lemma primrec₂_natMax : Primrec₂ natMax :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst

def natEqB (a b : ℕ) : Bool := decide (a = b)

lemma primrec₂_natEqB : Primrec₂ natEqB :=
  Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)
    |>.of_eq fun p => by
      by_cases h : p.1 = p.2 <;> simp [natEqB, h]

def natLtB (a b : ℕ) : Bool := decide (a < b)

lemma primrec₂_natLtB : Primrec₂ natLtB :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)
    |>.of_eq fun p => by
      by_cases h : p.1 < p.2 <;> simp [natLtB, h]

def natLeB (a b : ℕ) : Bool := decide (a ≤ b)

lemma primrec₂_natLeB : Primrec₂ natLeB :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)
    |>.of_eq fun p => by
      by_cases h : p.1 ≤ p.2 <;> simp [natLeB, h]

def listCount (l : List ℕ) (a : ℕ) : ℕ :=
  l.foldl (fun acc x => if x = a then acc + 1 else acc) 0

lemma listCount_eq (l : List ℕ) (a : ℕ) : listCount l a = l.count a := by
  unfold listCount
  suffices ∀ (init : ℕ), l.foldl (fun acc x => if x = a then acc + 1 else acc) init = init + l.count a by
    simpa using this 0
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, ih, List.count_cons, beq_iff_eq]
    by_cases h : x = a
    · simp [h]; omega
    · simp [h]

lemma primrec₂_listCount : Primrec₂ listCount := by
  have hstep : Primrec₂ (fun (p : List ℕ × ℕ) (sb : ℕ × ℕ) => if sb.2 = p.2 then sb.1 + 1 else sb.1) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst (Primrec.const 0) hstep

def listAll {α : Type} (p : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc x => acc && p x) true

lemma listAll_iff {α : Type} (p : α → Bool) (l : List α) :
    listAll p l = true ↔ ∀ x ∈ l, p x = true := by
  unfold listAll
  suffices ∀ (init : Bool),
      l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true by
    simpa using this true
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

lemma primrec_listAll {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => listAll (p a) (f a)) := by
  have hstep : Primrec₂ (fun (a : α) (sb : Bool × β) => sb.1 && p a sb.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl hf (Primrec.const true) hstep

def listPerm (l₁ l₂ : List ℕ) : Bool :=
  listAll (fun a => natEqB (listCount l₁ a) (listCount l₂ a)) (l₁ ++ l₂)

lemma listPerm_iff (l₁ l₂ : List ℕ) : listPerm l₁ l₂ = true ↔ l₁.Perm l₂ := by
  rw [listPerm, listAll_iff, List.perm_iff_count]
  constructor
  · intro h a
    by_cases ha : a ∈ l₁ ∨ a ∈ l₂
    · have hmem : a ∈ l₁ ++ l₂ := List.mem_append.mpr ha
      have h1 := h a hmem
      simp only [natEqB, decide_eq_true_eq, listCount_eq] at h1
      exact h1
    · push Not at ha
      rw [List.count_eq_zero.mpr ha.1, List.count_eq_zero.mpr ha.2]
  · intro h a _
    simp only [natEqB, decide_eq_true_eq, listCount_eq]
    exact h a

lemma primrec₂_listPerm : Primrec₂ listPerm := by
  refine primrec_listAll (Primrec.list_append.comp Primrec.fst Primrec.snd) ?_
  exact primrec₂_natEqB.comp
    (primrec₂_listCount.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec₂_listCount.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

def listSub (l₁ l₂ : List ℕ) : Bool :=
  listAll (fun a => natLtB 0 (listCount l₂ a)) l₁

lemma listSub_iff (l₁ l₂ : List ℕ) : listSub l₁ l₂ = true ↔ ∀ a ∈ l₁, a ∈ l₂ := by
  rw [listSub, listAll_iff]
  refine forall₂_congr fun a _ => ?_
  simp only [natLtB, decide_eq_true_eq, listCount_eq, List.count_pos_iff]

lemma primrec₂_listSub : Primrec₂ listSub := by
  refine primrec_listAll Primrec.fst ?_
  exact primrec₂_natLtB.comp (Primrec.const 0)
    (primrec₂_listCount.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

def mkNode (tag payload : ℕ) : ℕ := natPair tag payload + 2

lemma primrec₂_mkNode : Primrec₂ mkNode :=
  Primrec.nat_add.comp primrec₂_natPair (Primrec.const 2)

lemma payload_lt_mkNode (tag payload : ℕ) : payload < mkNode tag payload := by
  have h : payload ≤ Nat.pair tag payload := Nat.right_le_pair tag payload
  unfold mkNode natPair
  omega

lemma left_lt_mkNode (tag a b : ℕ) : a < mkNode tag (natPair a b) := by
  have h1 : a ≤ Nat.pair a b := Nat.left_le_pair a b
  have h2 : Nat.pair a b < mkNode tag (natPair a b) := payload_lt_mkNode tag (natPair a b)
  unfold natPair at h2 ⊢
  omega

lemma right_lt_mkNode (tag a b : ℕ) : b < mkNode tag (natPair a b) := by
  have h1 : b ≤ Nat.pair a b := Nat.right_le_pair a b
  have h2 : Nat.pair a b < mkNode tag (natPair a b) := payload_lt_mkNode tag (natPair a b)
  unfold natPair at h2 ⊢
  omega

lemma unpair_left_lt_of_ge2 {c : ℕ} (hc : 2 ≤ c) : (Nat.unpair (Nat.unpair (c - 2)).2).1 < c := by
  have h1 : (Nat.unpair (Nat.unpair (c - 2)).2).1 ≤ (Nat.unpair (c - 2)).2 := Nat.unpair_left_le _
  have h2 : (Nat.unpair (c - 2)).2 ≤ c - 2 := Nat.unpair_right_le _
  omega

lemma unpair_right_lt_of_ge2 {c : ℕ} (hc : 2 ≤ c) : (Nat.unpair (Nat.unpair (c - 2)).2).2 < c := by
  have h1 : (Nat.unpair (Nat.unpair (c - 2)).2).2 ≤ (Nat.unpair (c - 2)).2 := Nat.unpair_right_le _
  have h2 : (Nat.unpair (c - 2)).2 ≤ c - 2 := Nat.unpair_right_le _
  omega

lemma payload_lt_of_ge2 {c : ℕ} (hc : 2 ≤ c) : (Nat.unpair (c - 2)).2 < c := by
  have h : (Nat.unpair (c - 2)).2 ≤ c - 2 := Nat.unpair_right_le _
  omega

/- ## Section 2: Gödel Encoding and Decoding of `ℒₛₑₜ` Terms and Formulas -/

def encTerm {k : ℕ} : Semiterm ℒₛₑₜ ℕ k → ℕ
  | .bvar i => 2 * i.val
  | .fvar x => 2 * x + 1
  | .func f _ => f.elim

def wfTerm (k t : ℕ) : Bool :=
  natEqB (t % 2) 1 || natLtB (t / 2) k

lemma primrec₂_wfTerm : Primrec₂ wfTerm :=
  Primrec.or.comp
    (primrec₂_natEqB.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1))
    (primrec₂_natLtB.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) Primrec.fst)

def decTerm (k t : ℕ) : Option (Semiterm ℒₛₑₜ ℕ k) :=
  if t % 2 = 0 then
    if h : t / 2 < k then some (.bvar ⟨t / 2, h⟩) else none
  else
    some (.fvar (t / 2))

lemma decTerm_encTerm {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) : decTerm k (encTerm t) = some t := by
  cases t with
  | bvar i =>
    have hmod : (2 * i.val) % 2 = 0 := by omega
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    simp [encTerm, decTerm, hmod, hdiv, i.isLt]
  | fvar x =>
    have hmod : (2 * x + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * x + 1) / 2 = x := by omega
    simp [encTerm, decTerm, hdiv]
  | func f _ => exact f.elim

lemma encTerm_of_decTerm {k t : ℕ} {tm : Semiterm ℒₛₑₜ ℕ k} (h : decTerm k t = some tm) :
    encTerm tm = t := by
  unfold decTerm at h
  split_ifs at h with h1 h2
  · injection h with h; subst h; simp only [encTerm]; omega
  · injection h with h; subst h; simp only [encTerm]; omega

lemma wfTerm_iff_isSome (k t : ℕ) : wfTerm k t = true ↔ (decTerm k t).isSome = true := by
  unfold wfTerm decTerm natEqB natLtB
  by_cases h0 : t % 2 = 0
  · by_cases hlt : t / 2 < k <;> simp [h0, hlt]
  · have h1 : t % 2 = 1 := by omega
    simp [h1]

def encForm {k : ℕ} : Semiformula ℒₛₑₜ ℕ k → ℕ
  | .verum => 0
  | .falsum => 1
  | .rel .eq v => mkNode 0 (natPair (encTerm (v 0)) (encTerm (v 1)))
  | .rel .mem v => mkNode 1 (natPair (encTerm (v 0)) (encTerm (v 1)))
  | .nrel .eq v => mkNode 2 (natPair (encTerm (v 0)) (encTerm (v 1)))
  | .nrel .mem v => mkNode 3 (natPair (encTerm (v 0)) (encTerm (v 1)))
  | .and φ ψ => mkNode 4 (natPair (encForm φ) (encForm ψ))
  | .or φ ψ => mkNode 5 (natPair (encForm φ) (encForm ψ))
  | .all φ => mkNode 6 (encForm φ)
  | .exs φ => mkNode 7 (encForm φ)

def encSent {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : ℕ :=
  encForm (Rewriting.emb (ξ := ℕ) φ)

def decForm : (k : ℕ) → (c : ℕ) → Option (Semiformula ℒₛₑₜ ℕ k)
  | _, 0 => some .verum
  | _, 1 => some .falsum
  | k, c + 2 =>
    match (Nat.unpair c).1 with
    | 0 =>
      match decTerm k (Nat.unpair (Nat.unpair c).2).1, decTerm k (Nat.unpair (Nat.unpair c).2).2 with
      | some t, some u => some (.rel .eq ![t, u])
      | _, _ => none
    | 1 =>
      match decTerm k (Nat.unpair (Nat.unpair c).2).1, decTerm k (Nat.unpair (Nat.unpair c).2).2 with
      | some t, some u => some (.rel .mem ![t, u])
      | _, _ => none
    | 2 =>
      match decTerm k (Nat.unpair (Nat.unpair c).2).1, decTerm k (Nat.unpair (Nat.unpair c).2).2 with
      | some t, some u => some (.nrel .eq ![t, u])
      | _, _ => none
    | 3 =>
      match decTerm k (Nat.unpair (Nat.unpair c).2).1, decTerm k (Nat.unpair (Nat.unpair c).2).2 with
      | some t, some u => some (.nrel .mem ![t, u])
      | _, _ => none
    | 4 =>
      have _ : (Nat.unpair (Nat.unpair c).2).1 < c + 2 := by
        have h1 := Nat.unpair_left_le (Nat.unpair c).2
        have h2 := Nat.unpair_right_le c
        omega
      have _ : (Nat.unpair (Nat.unpair c).2).2 < c + 2 := by
        have h1 := Nat.unpair_right_le (Nat.unpair c).2
        have h2 := Nat.unpair_right_le c
        omega
      match decForm k (Nat.unpair (Nat.unpair c).2).1, decForm k (Nat.unpair (Nat.unpair c).2).2 with
      | some φ, some ψ => some (.and φ ψ)
      | _, _ => none
    | 5 =>
      have _ : (Nat.unpair (Nat.unpair c).2).1 < c + 2 := by
        have h1 := Nat.unpair_left_le (Nat.unpair c).2
        have h2 := Nat.unpair_right_le c
        omega
      have _ : (Nat.unpair (Nat.unpair c).2).2 < c + 2 := by
        have h1 := Nat.unpair_right_le (Nat.unpair c).2
        have h2 := Nat.unpair_right_le c
        omega
      match decForm k (Nat.unpair (Nat.unpair c).2).1, decForm k (Nat.unpair (Nat.unpair c).2).2 with
      | some φ, some ψ => some (.or φ ψ)
      | _, _ => none
    | 6 =>
      have _ : (Nat.unpair c).2 < c + 2 := by
        have h2 := Nat.unpair_right_le c
        omega
      match decForm (k + 1) (Nat.unpair c).2 with
      | some φ => some (.all φ)
      | none => none
    | 7 =>
      have _ : (Nat.unpair c).2 < c + 2 := by
        have h2 := Nat.unpair_right_le c
        omega
      match decForm (k + 1) (Nat.unpair c).2 with
      | some φ => some (.exs φ)
      | none => none
    | _ => none
termination_by _ c => c

lemma vec2_eq {α : Type*} (v : Fin 2 → α) : ![v 0, v 1] = v := by
  funext i; fin_cases i <;> rfl

lemma decForm_encForm {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) : decForm k (encForm φ) = some φ := by
  induction φ with
  | verum => simp [encForm, decForm]
  | falsum => simp [encForm, decForm]
  | rel r v =>
    cases r with
    | eq =>
      simp only [encForm, mkNode, natPair]
      rw [decForm]
      simp only [Nat.unpair_pair, decTerm_encTerm, vec2_eq]
    | mem =>
      simp only [encForm, mkNode, natPair]
      rw [decForm]
      simp only [Nat.unpair_pair, decTerm_encTerm, vec2_eq]
  | nrel r v =>
    cases r with
    | eq =>
      simp only [encForm, mkNode, natPair]
      rw [decForm]
      simp only [Nat.unpair_pair, decTerm_encTerm, vec2_eq]
    | mem =>
      simp only [encForm, mkNode, natPair]
      rw [decForm]
      simp only [Nat.unpair_pair, decTerm_encTerm, vec2_eq]
  | and φ ψ ih1 ih2 =>
    simp only [encForm, mkNode, natPair]
    rw [decForm]
    simp only [Nat.unpair_pair, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    simp only [encForm, mkNode, natPair]
    rw [decForm]
    simp only [Nat.unpair_pair, ih1, ih2]
  | all φ ih =>
    simp only [encForm, mkNode, natPair]
    rw [decForm]
    simp only [Nat.unpair_pair, ih]
  | exs φ ih =>
    simp only [encForm, mkNode, natPair]
    rw [decForm]
    simp only [Nat.unpair_pair, ih]

lemma encForm_inj {k : ℕ} {φ ψ : Semiformula ℒₛₑₜ ℕ k} (h : encForm φ = encForm ψ) : φ = ψ := by
  have h1 : some φ = some ψ := by rw [← decForm_encForm φ, ← decForm_encForm ψ, h]
  exact Option.some.inj h1

lemma encForm_of_decForm : ∀ (c k : ℕ) (φ : Semiformula ℒₛₑₜ ℕ k),
    decForm k c = some φ → encForm φ = c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro k φ hdec
    match c with
    | 0 =>
      rw [decForm] at hdec; injection hdec with h; subst h; rfl
    | 1 =>
      rw [decForm] at hdec; injection hdec with h; subst h; rfl
    | c + 2 =>
      rw [decForm] at hdec
      dsimp only at hdec
      have hpair : Nat.pair (Nat.unpair c).1 (Nat.unpair c).2 = c := Nat.pair_unpair c
      have hsub_l : (Nat.unpair (Nat.unpair c).2).1 < c + 2 := by
        have := Nat.unpair_left_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      have hsub_r : (Nat.unpair (Nat.unpair c).2).2 < c + 2 := by
        have := Nat.unpair_right_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      have hsub_p : (Nat.unpair c).2 < c + 2 := by
        have := Nat.unpair_right_le c; omega
      rcases htag : (Nat.unpair c).1 with _ | _ | _ | _ | _ | _ | _ | _ | n
      · rw [htag] at hdec
        cases ht : decTerm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ht] at hdec; simp at hdec
        | some t =>
          cases hu : decTerm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ht, hu] at hdec; simp at hdec
          | some u =>
            rw [ht, hu] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [encTerm_of_decTerm ht, encTerm_of_decTerm hu, Nat.pair_unpair]
            conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ht : decTerm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ht] at hdec; simp at hdec
        | some t =>
          cases hu : decTerm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ht, hu] at hdec; simp at hdec
          | some u =>
            rw [ht, hu] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [encTerm_of_decTerm ht, encTerm_of_decTerm hu, Nat.pair_unpair]
            conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ht : decTerm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ht] at hdec; simp at hdec
        | some t =>
          cases hu : decTerm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ht, hu] at hdec; simp at hdec
          | some u =>
            rw [ht, hu] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [encTerm_of_decTerm ht, encTerm_of_decTerm hu, Nat.pair_unpair]
            conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ht : decTerm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ht] at hdec; simp at hdec
        | some t =>
          cases hu : decTerm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ht, hu] at hdec; simp at hdec
          | some u =>
            rw [ht, hu] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [encTerm_of_decTerm ht, encTerm_of_decTerm hu, Nat.pair_unpair]
            conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ha : decForm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ha] at hdec; simp at hdec
        | some a =>
          cases hb : decForm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ha, hb] at hdec; simp at hdec
          | some b =>
            rw [ha, hb] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair]
            rw [ih _ hsub_l k a ha, ih _ hsub_r k b hb, Nat.pair_unpair]; conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ha : decForm k (Nat.unpair (Nat.unpair c).2).1 with
        | none => rw [ha] at hdec; simp at hdec
        | some a =>
          cases hb : decForm k (Nat.unpair (Nat.unpair c).2).2 with
          | none => rw [ha, hb] at hdec; simp at hdec
          | some b =>
            rw [ha, hb] at hdec; injection hdec with h; subst h
            simp only [encForm, mkNode, natPair]
            rw [ih _ hsub_l k a ha, ih _ hsub_r k b hb, Nat.pair_unpair]; conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ha : decForm (k + 1) (Nat.unpair c).2 with
        | none => rw [ha] at hdec; simp at hdec
        | some a =>
          rw [ha] at hdec; injection hdec with h; subst h
          simp only [encForm, mkNode, natPair]
          rw [ih _ hsub_p (k + 1) a ha]; conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec
        cases ha : decForm (k + 1) (Nat.unpair c).2 with
        | none => rw [ha] at hdec; simp at hdec
        | some a =>
          rw [ha] at hdec; injection hdec with h; subst h
          simp only [encForm, mkNode, natPair]
          rw [ih _ hsub_p (k + 1) a ha]; conv_rhs => rw [← hpair, htag]
      · rw [htag] at hdec; simp at hdec

@[simp] lemma rew_bind_bvar {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (b : Fin n₁ → Semiterm ℒₛₑₜ ξ₂ n₂) (e : ξ₁ → Semiterm ℒₛₑₜ ξ₂ n₂) (i : Fin n₁) :
    (Rew.bind b e) #i = b i := rfl

@[simp] lemma rew_bind_fvar {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (b : Fin n₁ → Semiterm ℒₛₑₜ ξ₂ n₂) (e : ξ₁ → Semiterm ℒₛₑₜ ξ₂ n₂) (x : ξ₁) :
    (Rew.bind b e) &x = e x := rfl

@[simp] lemma rew_emb_bvar {n : ℕ} (i : Fin n) :
    (Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ)) #i = #i := rfl

lemma rew_ext {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂}
    (h : ∀ t, ω₁ t = ω₂ t) : ω₁ = ω₂ := by
  cases ω₁
  cases ω₂
  congr
  funext t
  exact h t

lemma rew_emb_q {k : ℕ} :
    (Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := k)).q = Rew.emb := by
  apply rew_ext
  intro t
  cases t with
  | bvar i => exact Fin.cases rfl (fun _ => rfl) i
  | fvar x => exact x.elim
  | func f _ => exact f.elim

lemma emb_all {k : ℕ} (φ : Semisentence ℒₛₑₜ (k + 1)) :
    Rewriting.emb (ξ := ℕ) (∀¹ φ) = ∀¹ Rewriting.emb (ξ := ℕ) φ := by
  change ∀¹ Semiformula.rewAux Rew.emb.q φ = ∀¹ Semiformula.rewAux Rew.emb φ
  rw [rew_emb_q]

lemma emb_exs {k : ℕ} (φ : Semisentence ℒₛₑₜ (k + 1)) :
    Rewriting.emb (ξ := ℕ) (∃¹ φ) = ∃¹ Rewriting.emb (ξ := ℕ) φ := by
  change ∃¹ Semiformula.rewAux Rew.emb.q φ = ∃¹ Semiformula.rewAux Rew.emb φ
  rw [rew_emb_q]

lemma emb_imp {k : ℕ} (a b : Semisentence ℒₛₑₜ k) :
    Rewriting.emb (ξ := ℕ) (a 🡒 b) = Rewriting.emb (ξ := ℕ) a 🡒 Rewriting.emb (ξ := ℕ) b :=
  (Rewriting.emb (ξ := ℕ)).map_imply' a b

lemma emb_neg {k : ℕ} (a : Semisentence ℒₛₑₜ k) :
    Rewriting.emb (ξ := ℕ) (∼a) = ∼Rewriting.emb (ξ := ℕ) a :=
  (Rewriting.emb (ξ := ℕ)).map_neg' a

lemma emb_term_toEmpty {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) (h : t.freeVariables = ∅) :
    Rew.emb (t.toEmpty h) = t := by
  cases t with
  | bvar i => rfl
  | fvar x => simp [Semiterm.freeVariables] at h
  | func f _ => exact f.elim

lemma emb_toEmpty {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) (h : φ.freeVariables = ∅) :
    Rewriting.emb (ξ := ℕ) (φ.toEmpty h) = φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    change Semiformula.rel r _ = Semiformula.rel r v
    congr 1; funext i; exact emb_term_toEmpty (v i) _
  | nrel r v =>
    change Semiformula.nrel r _ = Semiformula.nrel r v
    congr 1; funext i; exact emb_term_toEmpty (v i) _
  | and φ ψ ih1 ih2 =>
    change Rewriting.emb (φ.toEmpty _) ⋏ Rewriting.emb (ψ.toEmpty _) = φ ⋏ ψ
    rw [ih1, ih2]
  | or φ ψ ih1 ih2 =>
    change Rewriting.emb (φ.toEmpty _) ⋎ Rewriting.emb (ψ.toEmpty _) = φ ⋎ ψ
    rw [ih1, ih2]
  | all φ ih =>
    have h' : φ.freeVariables = ∅ := h
    change Rewriting.emb (∀¹ φ.toEmpty h') = ∀¹ φ
    rw [emb_all, ih h']
  | exs φ ih =>
    have h' : φ.freeVariables = ∅ := h
    change Rewriting.emb (∃¹ φ.toEmpty h') = ∃¹ φ
    rw [emb_exs, ih h']

/- ## Section 3: Universal `Primrec` Formula-Recursion Combinator `formRec` -/

/-- Depth-indexed structural recursion on encoded formulas `c : ℕ`.
At `all`/`exs` nodes, `d` increments to `d + 1`. -/
def formRec {α : Type}
    (f0 f1 : α → ℕ → ℕ)
    (fRel : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ)
    (fBad : α → ℕ → ℕ)
    (p : α) : ℕ → ℕ → ℕ
  | d, 0 => f0 p d
  | d, 1 => f1 p d
  | d, c + 2 =>
    if (Nat.unpair c).1 < 4 then
      fRel p (Nat.unpair c).1 d (Nat.unpair (Nat.unpair c).2).1 (Nat.unpair (Nat.unpair c).2).2
    else if (Nat.unpair c).1 < 6 then
      have _ : (Nat.unpair (Nat.unpair c).2).1 < c + 2 := by
        have := Nat.unpair_left_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      have _ : (Nat.unpair (Nat.unpair c).2).2 < c + 2 := by
        have := Nat.unpair_right_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      fBin p (Nat.unpair c).1 d (formRec f0 f1 fRel fBin fQuant fBad p d (Nat.unpair (Nat.unpair c).2).1)
        (formRec f0 f1 fRel fBin fQuant fBad p d (Nat.unpair (Nat.unpair c).2).2)
    else if (Nat.unpair c).1 < 8 then
      have _ : (Nat.unpair c).2 < c + 2 := by have := Nat.unpair_right_le c; omega
      fQuant p (Nat.unpair c).1 d (formRec f0 f1 fRel fBin fQuant fBad p (d + 1) (Nat.unpair c).2)
    else
      fBad p d
termination_by _ c => c

lemma formRec_zero {α : Type}
    (f0 f1 : α → ℕ → ℕ) (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ) (fBad : α → ℕ → ℕ) (p : α) (d : ℕ) :
    formRec f0 f1 fRel fBin fQuant fBad p d 0 = f0 p d := by
  rw [formRec]

lemma formRec_one {α : Type}
    (f0 f1 : α → ℕ → ℕ) (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ) (fBad : α → ℕ → ℕ) (p : α) (d : ℕ) :
    formRec f0 f1 fRel fBin fQuant fBad p d 1 = f1 p d := by
  rw [formRec]

lemma formRec_mkNode_rel {α : Type}
    (f0 f1 : α → ℕ → ℕ) (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ) (fBad : α → ℕ → ℕ)
    (p : α) (d tag t u : ℕ) (htag : tag < 4) :
    formRec f0 f1 fRel fBin fQuant fBad p d (mkNode tag (natPair t u)) = fRel p tag d t u := by
  simp only [mkNode, natPair]
  rw [formRec]
  simp only [Nat.unpair_pair, htag, ↓reduceIte]

lemma formRec_mkNode_bin {α : Type}
    (f0 f1 : α → ℕ → ℕ) (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ) (fBad : α → ℕ → ℕ)
    (p : α) (d tag a b : ℕ) (h4 : ¬(tag < 4)) (h6 : tag < 6) :
    formRec f0 f1 fRel fBin fQuant fBad p d (mkNode tag (natPair a b)) =
      fBin p tag d (formRec f0 f1 fRel fBin fQuant fBad p d a)
        (formRec f0 f1 fRel fBin fQuant fBad p d b) := by
  simp only [mkNode, natPair]
  rw [formRec]
  simp only [Nat.unpair_pair, h4, h6, ↓reduceIte]

lemma formRec_mkNode_quant {α : Type}
    (f0 f1 : α → ℕ → ℕ) (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ) (fBad : α → ℕ → ℕ)
    (p : α) (d tag a : ℕ) (h4 : ¬(tag < 4)) (h6 : ¬(tag < 6)) (h8 : tag < 8) :
    formRec f0 f1 fRel fBin fQuant fBad p d (mkNode tag a) =
      fQuant p tag d (formRec f0 f1 fRel fBin fQuant fBad p (d + 1) a) := by
  simp only [mkNode, natPair]
  rw [formRec]
  simp only [Nat.unpair_pair, h4, h6, h8, ↓reduceIte]

/-- Truncated table whose entries at `d` with `d + c ≤ B` agree with `formRec`. -/
def formRecTrunc {α : Type}
    (f0 f1 : α → ℕ → ℕ)
    (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ)
    (fBad : α → ℕ → ℕ)
    (pB : α × ℕ) (c : ℕ) : List ℕ :=
  (List.range (pB.2 + 1)).map (fun d =>
    if d + c ≤ pB.2 then formRec f0 f1 fRel fBin fQuant fBad pB.1 d c else 0)

def formRecTruncStep {α : Type}
    (f0 f1 : α → ℕ → ℕ)
    (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ)
    (fBad : α → ℕ → ℕ)
    (pB : α × ℕ) (prev : List (List ℕ)) : Option (List ℕ) :=
  let c := prev.length
  let ds := List.range (pB.2 + 1)
  some (ds.map fun d =>
    if d + c ≤ pB.2 then
      if c = 0 then f0 pB.1 d
      else if c = 1 then f1 pB.1 d
      else
        let u := Nat.unpair (c - 2)
        let tag := u.1
        let pay := u.2
        if tag < 4 then
          let q := Nat.unpair pay
          fRel pB.1 tag d q.1 q.2
        else if tag < 6 then
          let q := Nat.unpair pay
          let ta := (prev[q.1]?).getD []
          let tb := (prev[q.2]?).getD []
          fBin pB.1 tag d ((ta[d]?).getD 0) ((tb[d]?).getD 0)
        else if tag < 8 then
          let ta := (prev[pay]?).getD []
          fQuant pB.1 tag d ((ta[d + 1]?).getD 0)
        else
          fBad pB.1 d
    else 0)

lemma formRecTruncStep_eq {α : Type}
    (f0 f1 : α → ℕ → ℕ)
    (fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fQuant : α → ℕ → ℕ → ℕ → ℕ)
    (fBad : α → ℕ → ℕ)
    (pB : α × ℕ) (c : ℕ) :
    formRecTruncStep f0 f1 fRel fBin fQuant fBad pB
      ((List.range c).map (formRecTrunc f0 f1 fRel fBin fQuant fBad pB))
      = some (formRecTrunc f0 f1 fRel fBin fQuant fBad pB c) := by
  unfold formRecTruncStep formRecTrunc
  apply congrArg some
  simp only [List.length_map, List.length_range]
  refine List.map_congr_left fun d hd => ?_
  have hd_le : d < pB.2 + 1 := List.mem_range.mp hd
  by_cases hbound : d + c ≤ pB.2
  · rw [if_pos hbound, if_pos hbound]
    match c with
    | 0 => simp [formRec]
    | 1 => simp [formRec]
    | c' + 2 =>
      have hne0 : c' + 2 ≠ 0 := by omega
      have hne1 : c' + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, Nat.add_sub_cancel]
      rw [formRec]
      dsimp only
      by_cases h4 : (Nat.unpair c').1 < 4
      · simp [h4]
      · by_cases h6 : (Nat.unpair c').1 < 6
        · simp only [h4, h6, ↓reduceIte]
          have hq1 : (Nat.unpair (Nat.unpair c').2).1 < c' + 2 := by
            have := Nat.unpair_left_le (Nat.unpair c').2; have := Nat.unpair_right_le c'; omega
          have hq2 : (Nat.unpair (Nat.unpair c').2).2 < c' + 2 := by
            have := Nat.unpair_right_le (Nat.unpair c').2; have := Nat.unpair_right_le c'; omega
          have hb1 : d + (Nat.unpair (Nat.unpair c').2).1 ≤ pB.2 := by omega
          have hb2 : d + (Nat.unpair (Nat.unpair c').2).2 ≤ pB.2 := by omega
          simp [hq1, hq2, hd_le, hb1, hb2]
        · by_cases h8 : (Nat.unpair c').1 < 8
          · simp only [h4, h6, h8, ↓reduceIte]
            have hp : (Nat.unpair c').2 < c' + 2 := by
              have := Nat.unpair_right_le c'; omega
            have hp1 : (Nat.unpair c').2 + 1 < c' + 2 := by
              have := Nat.unpair_right_le c'; omega
            have hd1 : d + 1 < pB.2 + 1 := by omega
            have hb : (d + 1) + (Nat.unpair c').2 ≤ pB.2 := by omega
            simp [hp, hd1, hb]
          · simp [h4, h6, h8]
  · rw [if_neg hbound, if_neg hbound]

lemma primrec_formRec {α : Type} [Primcodable α]
    {f0 f1 : α → ℕ → ℕ}
    {fRel fBin : α → ℕ → ℕ → ℕ → ℕ → ℕ}
    {fQuant : α → ℕ → ℕ → ℕ → ℕ}
    {fBad : α → ℕ → ℕ}
    (hf0 : Primrec₂ f0) (hf1 : Primrec₂ f1)
    (hfRel : Primrec fun x : α × ℕ × ℕ × ℕ × ℕ => fRel x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (hfBin : Primrec fun x : α × ℕ × ℕ × ℕ × ℕ => fBin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (hfQuant : Primrec fun x : α × ℕ × ℕ × ℕ => fQuant x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hfBad : Primrec₂ fBad) :
    Primrec (fun x : α × ℕ × ℕ => formRec f0 f1 fRel fBin fQuant fBad x.1 x.2.1 x.2.2) := by
  have hstep : Primrec₂ (formRecTruncStep f0 f1 fRel fBin fQuant fBad) := by
    show Primrec (fun inp : (α × ℕ) × List (List ℕ) =>
      formRecTruncStep f0 f1 fRel fBin fQuant fBad inp.1 inp.2)
    unfold formRecTruncStep
    have hA : Primrec (fun inp : (α × ℕ) × List (List ℕ) => inp.1.1) := Primrec.fst.comp Primrec.fst
    have hB : Primrec (fun inp : (α × ℕ) × List (List ℕ) => inp.1.2) := Primrec.snd.comp Primrec.fst
    have hprev : Primrec (fun inp : (α × ℕ) × List (List ℕ) => inp.2) := Primrec.snd
    have hc : Primrec (fun inp : (α × ℕ) × List (List ℕ) => inp.2.length) := Primrec.list_length.comp hprev
    have hds : Primrec (fun inp : (α × ℕ) × List (List ℕ) => List.range (inp.1.2 + 1)) :=
      Primrec.list_range.comp (Primrec.succ.comp hB)
    refine Primrec.option_some.comp (Primrec.list_map hds ?_)
    -- Inner function takes `z : ((α × ℕ) × List (List ℕ)) × ℕ` where `z.2 = d`
    have zA : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => z.1.1.1) := hA.comp Primrec.fst
    have zB : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => z.1.1.2) := hB.comp Primrec.fst
    have zprev : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => z.1.2) := hprev.comp Primrec.fst
    have zc : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => z.1.2.length) := hc.comp Primrec.fst
    have zd : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => z.2) := Primrec.snd
    have zu : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => Nat.unpair (z.1.2.length - 2)) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp zc (Primrec.const 2))
    have ztag : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => (Nat.unpair (z.1.2.length - 2)).1) :=
      Primrec.fst.comp zu
    have zpay : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => (Nat.unpair (z.1.2.length - 2)).2) :=
      Primrec.snd.comp zu
    have zq : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => Nat.unpair (Nat.unpair (z.1.2.length - 2)).2) :=
      Primrec.unpair.comp zpay
    have zq1 : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => (Nat.unpair (Nat.unpair (z.1.2.length - 2)).2).1) :=
      Primrec.fst.comp zq
    have zq2 : Primrec (fun z : ((α × ℕ) × List (List ℕ)) × ℕ => (Nat.unpair (Nat.unpair (z.1.2.length - 2)).2).2) :=
      Primrec.snd.comp zq
    have getAt (idx : (((α × ℕ) × List (List ℕ)) × ℕ) → ℕ)
        (didx : (((α × ℕ) × List (List ℕ)) × ℕ) → ℕ)
        (hidx : Primrec idx) (hdidx : Primrec didx) :
        Primrec (fun z => let ta := (z.1.2[idx z]?).getD []; (ta[didx z]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp zprev hidx) (Primrec.const []))
          hdidx)
        (Primrec.const 0)
    refine Primrec.ite (Primrec.nat_le.comp (Primrec.nat_add.comp zd zc) zB) ?_ (Primrec.const 0)
    refine Primrec.ite (Primrec.eq.comp zc (Primrec.const 0)) (hf0.comp zA zd) ?_
    refine Primrec.ite (Primrec.eq.comp zc (Primrec.const 1)) (hf1.comp zA zd) ?_
    refine Primrec.ite (Primrec.nat_lt.comp ztag (Primrec.const 4))
      (hfRel.comp (zA.pair (ztag.pair (zd.pair (zq1.pair zq2))))) ?_
    refine Primrec.ite (Primrec.nat_lt.comp ztag (Primrec.const 6))
      (hfBin.comp (zA.pair (ztag.pair (zd.pair
        ((getAt _ _ zq1 zd).pair (getAt _ _ zq2 zd)))))) ?_
    refine Primrec.ite (Primrec.nat_lt.comp ztag (Primrec.const 8))
      (hfQuant.comp (zA.pair (ztag.pair (zd.pair (getAt _ _ zpay (Primrec.succ.comp zd))))))
      (hfBad.comp zA zd)
  have htrunc : Primrec₂ (formRecTrunc f0 f1 fRel fBin fQuant fBad) :=
    Primrec.nat_strong_rec _ hstep (formRecTruncStep_eq f0 f1 fRel fBin fQuant fBad)
  have hmain : Primrec (fun x : α × ℕ × ℕ =>
      let row := formRecTrunc f0 f1 fRel fBin fQuant fBad (x.1, x.2.1 + x.2.2) x.2.2
      (row[x.2.1]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (htrunc.comp
          (Primrec.pair Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.const 0)
  refine hmain.of_eq fun x => ?_
  have hlt : x.2.1 < (x.2.1 + x.2.2) + 1 := by omega
  simp [formRecTrunc, hlt]

/- ### Instantiations of `formRec` -/

/-- Well-formedness check for formula codes with `k` bound variables (`1` = true, `0` = false). -/
def wfFormN (k c : ℕ) : ℕ :=
  formRec
    (fun _ _ => 1)
    (fun _ _ => 1)
    (fun k _ d t u => if wfTerm (k + d) t && wfTerm (k + d) u then 1 else 0)
    (fun _ _ _ a b => if a = 1 ∧ b = 1 then 1 else 0)
    (fun _ _ _ a => a)
    (fun _ _ => 0)
    k 0 c

def wfForm (k c : ℕ) : Bool := natEqB (wfFormN k c) 1

lemma primrec₂_wfForm : Primrec₂ wfForm := by
  have hN : Primrec₂ wfFormN := by
    have h := primrec_formRec
      (f0 := fun (_ : ℕ) _ => 1) (f1 := fun (_ : ℕ) _ => 1)
      (fRel := fun k _ d t u => if wfTerm (k + d) t && wfTerm (k + d) u then 1 else 0)
      (fBin := fun _ _ _ a b => if a = 1 ∧ b = 1 then 1 else 0)
      (fQuant := fun _ _ _ a => a) (fBad := fun _ _ => 0)
      (Primrec.const 1) (Primrec.const 1)
      (Primrec.cond
        (Primrec.and.comp
          (primrec₂_wfTerm.comp (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
          (primrec₂_wfTerm.comp (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const 1) (Primrec.const 0)
        |>.of_eq fun x => by cases wfTerm (x.1 + x.2.2.1) x.2.2.2.1 <;> cases wfTerm (x.1 + x.2.2.1) x.2.2.2.2 <;> rfl)
      (Primrec.ite
        (PrimrecPred.and
          (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1))
          (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1)))
        (Primrec.const 1) (Primrec.const 0))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 0)
    exact h.comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))
  exact primrec₂_natEqB.comp hN (Primrec.const 1)

lemma wfForm_aux : ∀ (c k d : ℕ),
    formRec (fun _ _ => 1) (fun _ _ => 1)
      (fun k _ d t u => if wfTerm (k + d) t && wfTerm (k + d) u then 1 else 0)
      (fun _ _ _ a b => if a = 1 ∧ b = 1 then 1 else 0)
      (fun _ _ _ a => a) (fun _ _ => 0) k d c = 1 ↔ (decForm (k + d) c).isSome = true := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro k d
    match c with
    | 0 => simp [formRec, decForm]
    | 1 => simp [formRec, decForm]
    | c + 2 =>
      rw [formRec, decForm]
      dsimp only
      have hsub_l : (Nat.unpair (Nat.unpair c).2).1 < c + 2 := by
        have := Nat.unpair_left_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      have hsub_r : (Nat.unpair (Nat.unpair c).2).2 < c + 2 := by
        have := Nat.unpair_right_le (Nat.unpair c).2; have := Nat.unpair_right_le c; omega
      have hsub_p : (Nat.unpair c).2 < c + 2 := by
        have := Nat.unpair_right_le c; omega
      rcases htag : (Nat.unpair c).1 with _ | _ | _ | _ | _ | _ | _ | _ | n
      · simp only [Nat.zero_lt_succ, ↓reduceIte, Bool.and_eq_true, wfTerm_iff_isSome]
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;> simp
      · simp only [show 1 < 4 by decide, ↓reduceIte, Bool.and_eq_true, wfTerm_iff_isSome]
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;> simp
      · simp only [show 2 < 4 by decide, ↓reduceIte, Bool.and_eq_true, wfTerm_iff_isSome]
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;> simp
      · simp only [show 3 < 4 by decide, ↓reduceIte, Bool.and_eq_true, wfTerm_iff_isSome]
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases decTerm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;> simp
      · simp only [show ¬(4 < 4) by decide, show 4 < 6 by decide, ↓reduceIte]
        have i1 := ih _ hsub_l k d
        have i2 := ih _ hsub_r k d
        cases h1 : decForm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases h2 : decForm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;>
        simp [h1, h2] at i1 i2 ⊢ <;> simp [i1, i2]
      · simp only [show ¬(5 < 4) by decide, show 5 < 6 by decide, ↓reduceIte]
        have i1 := ih _ hsub_l k d
        have i2 := ih _ hsub_r k d
        cases h1 : decForm (k + d) (Nat.unpair (Nat.unpair c).2).1 <;>
        cases h2 : decForm (k + d) (Nat.unpair (Nat.unpair c).2).2 <;>
        simp [h1, h2] at i1 i2 ⊢ <;> simp [i1, i2]
      · simp only [show ¬(6 < 4) by decide, show ¬(6 < 6) by decide, show 6 < 8 by decide, ↓reduceIte]
        have i1 := ih _ hsub_p k (d + 1)
        rw [show k + (d + 1) = k + d + 1 by omega] at i1
        cases h1 : decForm (k + d + 1) (Nat.unpair c).2 <;> simp [h1] at i1 ⊢ <;> exact i1
      · simp only [show ¬(7 < 4) by decide, show ¬(7 < 6) by decide, show 7 < 8 by decide, ↓reduceIte]
        have i1 := ih _ hsub_p k (d + 1)
        rw [show k + (d + 1) = k + d + 1 by omega] at i1
        cases h1 : decForm (k + d + 1) (Nat.unpair c).2 <;> simp [h1] at i1 ⊢ <;> exact i1
      · simp [show ¬(n + 8 < 4) by omega, show ¬(n + 8 < 6) by omega, show ¬(n + 8 < 8) by omega]

lemma wfForm_iff_isSome (k c : ℕ) : wfForm k c = true ↔ (decForm k c).isSome = true := by
  simpa [wfForm, wfFormN, natEqB] using wfForm_aux c k 0

lemma wfForm_encForm {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) : wfForm k (encForm φ) = true := by
  rw [wfForm_iff_isSome, decForm_encForm]; rfl

/-- Negation on formula codes. -/
def negCode (c : ℕ) : ℕ :=
  formRec
    (fun _ _ => 1)
    (fun _ _ => 0)
    (fun _ tag _ t u =>
      let tag' := if tag < 2 then tag + 2 else tag - 2
      mkNode tag' (natPair t u))
    (fun _ tag _ a b =>
      let tag' := if tag = 4 then 5 else 4
      mkNode tag' (natPair a b))
    (fun _ tag _ a =>
      let tag' := if tag = 6 then 7 else 6
      mkNode tag' a)
    (fun _ _ => 0)
    () 0 c

lemma primrec_negCode : Primrec negCode := by
  have h := primrec_formRec
    (f0 := fun (_ : Unit) _ => 1) (f1 := fun (_ : Unit) _ => 0)
    (fRel := fun _ tag _ t u => mkNode (if tag < 2 then tag + 2 else tag - 2) (natPair t u))
    (fBin := fun _ tag _ a b => mkNode (if tag = 4 then 5 else 4) (natPair a b))
    (fQuant := fun _ tag _ a => mkNode (if tag = 6 then 7 else 6) a)
    (fBad := fun _ _ => 0)
    (Primrec.const 1) (Primrec.const 0)
    (primrec₂_mkNode.comp
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)))
      (primrec₂_natPair.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (primrec₂_mkNode.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4))
        (Primrec.const 5) (Primrec.const 4))
      (primrec₂_natPair.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (primrec₂_mkNode.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 6))
        (Primrec.const 7) (Primrec.const 6))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const 0)
  exact h.comp ((Primrec.const ()).pair ((Primrec.const 0).pair Primrec.id))

lemma negCode_aux {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) :
    ∀ d, formRec (fun (_ : Unit) _ => 1) (fun _ _ => 0)
      (fun _ tag _ t u => mkNode (if tag < 2 then tag + 2 else tag - 2) (natPair t u))
      (fun _ tag _ a b => mkNode (if tag = 4 then 5 else 4) (natPair a b))
      (fun _ tag _ a => mkNode (if tag = 6 then 7 else 6) a)
      (fun _ _ => 0) () d (encForm φ) = encForm (∼φ) := by
  induction φ with
  | verum => intro d; simp only [encForm]; rw [formRec_zero]; rfl
  | falsum => intro d; simp only [encForm]; rw [formRec_one]; rfl
  | rel r v =>
    intro d; cases r <;> (simp only [encForm]; rw [formRec_mkNode_rel (htag := by decide)]; rfl)
  | nrel r v =>
    intro d; cases r <;> (simp only [encForm]; rw [formRec_mkNode_rel (htag := by decide)]; rfl)
  | and φ ψ ih1 ih2 =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1, ih2]; rfl
  | or φ ψ ih1 ih2 =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1, ih2]; rfl
  | all φ ih =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide), ih]; rfl
  | exs φ ih =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide), ih]; rfl

lemma negCode_encForm {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) : negCode (encForm φ) = encForm (∼φ) :=
  negCode_aux φ 0

/-- Upper bound on free variables `φ.fvSup` on formula codes. -/
def fvSupTerm (t : ℕ) : ℕ := if t % 2 = 1 then t / 2 + 1 else 0

lemma primrec_fvSupTerm : Primrec fvSupTerm :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) (Primrec.const 0)

def fvSupCode (c : ℕ) : ℕ :=
  formRec
    (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ t u => natMax (fvSupTerm t) (fvSupTerm u))
    (fun _ _ _ a b => natMax a b)
    (fun _ _ _ a => a)
    (fun _ _ => 0)
    () 0 c

lemma primrec_fvSupCode : Primrec fvSupCode := by
  have h := primrec_formRec
    (f0 := fun (_ : Unit) _ => 0) (f1 := fun (_ : Unit) _ => 0)
    (fRel := fun _ _ _ t u => natMax (fvSupTerm t) (fvSupTerm u))
    (fBin := fun _ _ _ a b => natMax a b)
    (fQuant := fun _ _ _ a => a) (fBad := fun _ _ => 0)
    (Primrec.const 0) (Primrec.const 0)
    (primrec₂_natMax.comp
      (primrec_fvSupTerm.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_fvSupTerm.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (primrec₂_natMax.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const 0)
  exact h.comp ((Primrec.const ()).pair ((Primrec.const 0).pair Primrec.id))

lemma fvSup_union (s t : Finset ℕ) :
    (WithBot.recBotCoe 0 Nat.succ (s ∪ t).max : ℕ) =
      max (WithBot.recBotCoe 0 Nat.succ s.max : ℕ) (WithBot.recBotCoe 0 Nat.succ t.max : ℕ) := by
  rw [Finset.max_union]
  cases s.max with
  | bot => simp
  | coe a =>
    cases t.max with
    | bot => simp
    | coe b =>
      rcases le_total a b with h | h <;> simp [h]

lemma fvSupTerm_encTerm {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) :
    fvSupTerm (encTerm t) = (t.freeVariables.max).recBotCoe 0 Nat.succ := by
  cases t with
  | bvar i =>
    simp [encTerm, fvSupTerm, Semiterm.freeVariables]
  | fvar x =>
    have h1 : (2 * x + 1) % 2 = 1 := by omega
    have h2 : (2 * x + 1) / 2 = x := by omega
    simp [encTerm, fvSupTerm, h1, h2, Semiterm.freeVariables]
  | func f _ => exact f.elim

lemma fvSupCode_aux {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) :
    ∀ d, formRec (fun (_ : Unit) _ => 0) (fun _ _ => 0)
      (fun _ _ _ t u => natMax (fvSupTerm t) (fvSupTerm u))
      (fun _ _ _ a b => natMax a b)
      (fun _ _ _ a => a) (fun _ _ => 0) () d (encForm φ) = φ.fvSup := by
  induction φ with
  | verum => intro d; simp only [encForm]; rw [formRec_zero]; rfl
  | falsum => intro d; simp only [encForm]; rw [formRec_one]; rfl
  | rel r v =>
    intro d
    cases r with
    | eq =>
      have hfv : (Semiformula.rel Language.Set.Rel.eq v).freeVariables = (v 0).freeVariables ∪ (v 1).freeVariables := by
        ext x; simp [Semiformula.freeVariables, Fin.exists_fin_two]
      simp only [encForm]
      rw [formRec_mkNode_rel (htag := by decide), natMax_eq, fvSupTerm_encTerm, fvSupTerm_encTerm]
      unfold Semiformula.fvSup; rw [hfv, fvSup_union]
    | mem =>
      have hfv : (Semiformula.rel Language.Set.Rel.mem v).freeVariables = (v 0).freeVariables ∪ (v 1).freeVariables := by
        ext x; simp [Semiformula.freeVariables, Fin.exists_fin_two]
      simp only [encForm]
      rw [formRec_mkNode_rel (htag := by decide), natMax_eq, fvSupTerm_encTerm, fvSupTerm_encTerm]
      unfold Semiformula.fvSup; rw [hfv, fvSup_union]
  | nrel r v =>
    intro d
    cases r with
    | eq =>
      have hfv : (Semiformula.nrel Language.Set.Rel.eq v).freeVariables = (v 0).freeVariables ∪ (v 1).freeVariables := by
        ext x; simp [Semiformula.freeVariables, Fin.exists_fin_two]
      simp only [encForm]
      rw [formRec_mkNode_rel (htag := by decide), natMax_eq, fvSupTerm_encTerm, fvSupTerm_encTerm]
      unfold Semiformula.fvSup; rw [hfv, fvSup_union]
    | mem =>
      have hfv : (Semiformula.nrel Language.Set.Rel.mem v).freeVariables = (v 0).freeVariables ∪ (v 1).freeVariables := by
        ext x; simp [Semiformula.freeVariables, Fin.exists_fin_two]
      simp only [encForm]
      rw [formRec_mkNode_rel (htag := by decide), natMax_eq, fvSupTerm_encTerm, fvSupTerm_encTerm]
      unfold Semiformula.fvSup; rw [hfv, fvSup_union]
  | and φ ψ ih1 ih2 =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1, ih2, natMax_eq]
    unfold Semiformula.fvSup
    simp only [Semiformula.freeVariables, fvSup_union]
  | or φ ψ ih1 ih2 =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1, ih2, natMax_eq]
    unfold Semiformula.fvSup
    simp only [Semiformula.freeVariables, fvSup_union]
  | all φ ih =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide), ih]
    rfl
  | exs φ ih =>
    intro d; simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide), ih]
    rfl

lemma fvSupCode_encForm {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) : fvSupCode (encForm φ) = φ.fvSup :=
  fvSupCode_aux φ 0

/-- Bound-variable shift by `d` on term codes (`#j ↦ #(j + d)`, `&x ↦ &x`). -/
def bShiftCode (d t : ℕ) : ℕ := if t % 2 = 0 then t + 2 * d else t

lemma primrec₂_bShiftCode : Primrec₂ bShiftCode :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_add.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    Primrec.snd

lemma bShiftCode_encTerm {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) :
    bShiftCode 1 (encTerm t) = encTerm (Rew.bShift t) := by
  cases t with
  | bvar i =>
    have h : (2 * i.val) % 2 = 0 := by omega
    simp only [encTerm, bShiftCode, h, ↓reduceIte, Rew.bShift, Rew.map, rew_bind_bvar, Fin.val_succ]
    omega
  | fvar x =>
    simp [encTerm, bShiftCode, Rew.bShift, Rew.map]
  | func f _ => exact f.elim

lemma bShiftCode_add (d₁ d₂ t : ℕ) : bShiftCode d₁ (bShiftCode d₂ t) = bShiftCode (d₁ + d₂) t := by
  unfold bShiftCode
  by_cases h : t % 2 = 0
  · have h' : (t + 2 * d₂) % 2 = 0 := by omega
    simp only [h, h', ↓reduceIte]; omega
  · simp [h]

/-- Lifting a base term-rewriting function `f0 : α → ℕ → ℕ` under `d` quantifiers (`ω.q^[d]`). -/
def liftTerm {α : Type} (f0 : α → ℕ → ℕ) (p : α) (d t : ℕ) : ℕ :=
  if t % 2 = 0 then
    if t / 2 < d then t
    else bShiftCode d (f0 p (2 * (t / 2 - d)))
  else bShiftCode d (f0 p t)

lemma primrec_liftTerm {α : Type} [Primcodable α] {f0 : α → ℕ → ℕ} (hf0 : Primrec₂ f0) :
    Primrec (fun x : α × ℕ × ℕ => liftTerm f0 x.1 x.2.1 x.2.2) := by
  unfold liftTerm
  have hp : Primrec (fun x : α × ℕ × ℕ => x.1) := Primrec.fst
  have hd : Primrec (fun x : α × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : α × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp ht (Primrec.const 2)) (Primrec.const 0)) ?_ ?_
  · refine Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_div.comp ht (Primrec.const 2)) hd) ht ?_
    exact primrec₂_bShiftCode.comp hd
      (hf0.comp hp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_div.comp ht (Primrec.const 2)) hd)))
  · exact primrec₂_bShiftCode.comp hd (hf0.comp hp ht)

/-- General formula rewriting on codes via `formRec` + `liftTerm`. -/
def rewMapCode {α : Type} (f0 : α → ℕ → ℕ) (p : α) (c : ℕ) : ℕ :=
  formRec
    (fun _ _ => 0)
    (fun _ _ => 1)
    (fun p tag d t u => mkNode tag (natPair (liftTerm f0 p d t) (liftTerm f0 p d u)))
    (fun _ tag _ a b => mkNode tag (natPair a b))
    (fun _ tag _ a => mkNode tag a)
    (fun _ _ => 0)
    p 0 c

lemma primrec₂_rewMapCode {α : Type} [Primcodable α] {f0 : α → ℕ → ℕ} (hf0 : Primrec₂ f0) :
    Primrec₂ (rewMapCode f0) := by
  have hlt := primrec_liftTerm hf0
  have h := primrec_formRec
    (f0 := fun (_ : α) _ => 0) (f1 := fun (_ : α) _ => 1)
    (fRel := fun p tag d t u => mkNode tag (natPair (liftTerm f0 p d t) (liftTerm f0 p d u)))
    (fBin := fun _ tag _ a b => mkNode tag (natPair a b))
    (fQuant := fun _ tag _ a => mkNode tag a)
    (fBad := fun _ _ => 0)
    (Primrec.const 0) (Primrec.const 1)
    (primrec₂_mkNode.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_natPair.comp
        (hlt.comp (Primrec.fst.pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
        (hlt.comp (Primrec.fst.pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))
    (primrec₂_mkNode.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_natPair.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (primrec₂_mkNode.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const 0)
  exact h.comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))

lemma liftTerm_zero {α : Type} (f0 : α → ℕ → ℕ) (p : α) {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) :
    liftTerm f0 p 0 (encTerm t) = f0 p (encTerm t) := by
  cases t with
  | bvar i =>
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : ¬ ((2 * i.val) / 2 < 0) := by omega
    have h2 : 2 * ((2 * i.val) / 2 - 0) = 2 * i.val := by omega
    simp only [encTerm, liftTerm, h0, h1, ↓reduceIte, h2, bShiftCode]
    by_cases he : f0 p (2 * i.val) % 2 = 0 <;> simp [he]
  | fvar x =>
    have h0 : (2 * x + 1) % 2 ≠ 0 := by omega
    simp only [encTerm, liftTerm, h0, ↓reduceIte, bShiftCode]
    by_cases he : f0 p (2 * x + 1) % 2 = 0 <;> simp [he]
  | func f _ => exact f.elim

lemma liftTerm_succ {α : Type} (f0 : α → ℕ → ℕ) (p : α) (d : ℕ) {n₁ n₂ : ℕ}
    (ω : SyntacticRew ℒₛₑₜ n₁ n₂)
    (hω : ∀ t : Semiterm ℒₛₑₜ ℕ n₁, liftTerm f0 p d (encTerm t) = encTerm (ω t)) :
    ∀ t : Semiterm ℒₛₑₜ ℕ (n₁ + 1), liftTerm f0 p (d + 1) (encTerm t) = encTerm (ω.q t) := by
  intro t
  cases t with
  | bvar i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [encTerm, liftTerm, Rew.q]
    · have h0 : (2 * j.succ.val) % 2 = 0 := by omega
      have hdiv : (2 * j.succ.val) / 2 = j.val + 1 := by simp [Fin.val_succ]
      change liftTerm f0 p (d + 1) (2 * j.succ.val) = encTerm (Rew.bShift (ω #j))
      rw [← bShiftCode_encTerm, ← hω #j]
      simp only [liftTerm, encTerm, h0, hdiv, ↓reduceIte]
      have hj0 : (2 * j.val) % 2 = 0 := by omega
      have hjdiv : (2 * j.val) / 2 = j.val := by omega
      simp only [hj0, hjdiv, ↓reduceIte]
      by_cases hjd : j.val < d
      · have h1 : j.val + 1 < d + 1 := by omega
        simp only [hjd, h1, ↓reduceIte, bShiftCode, hj0, Fin.val_succ]
        omega
      · have h1 : ¬ (j.val + 1 < d + 1) := by omega
        have hsub : j.val + 1 - (d + 1) = j.val - d := by omega
        simp only [hjd, h1, ↓reduceIte, hsub]
        rw [bShiftCode_add, Nat.add_comm 1 d]
  | fvar x =>
    have h0 : (2 * x + 1) % 2 ≠ 0 := by omega
    change liftTerm f0 p (d + 1) (2 * x + 1) = encTerm (Rew.bShift (ω &x))
    rw [← bShiftCode_encTerm, ← hω &x]
    simp only [liftTerm, encTerm, h0, ↓reduceIte]
    rw [bShiftCode_add, Nat.add_comm 1 d]
  | func f _ => exact f.elim

lemma rewMapCode_aux {α : Type} (f0 : α → ℕ → ℕ) (p : α) :
    ∀ {n₁ n₂ : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n₁) (d : ℕ) (ω : SyntacticRew ℒₛₑₜ n₁ n₂),
      (∀ t : Semiterm ℒₛₑₜ ℕ n₁, liftTerm f0 p d (encTerm t) = encTerm (ω t)) →
      formRec (fun _ _ => 0) (fun _ _ => 1)
        (fun p tag d t u => mkNode tag (natPair (liftTerm f0 p d t) (liftTerm f0 p d u)))
        (fun _ tag _ a b => mkNode tag (natPair a b))
        (fun _ tag _ a => mkNode tag a) (fun _ _ => 0) p d (encForm φ)
        = encForm (Semiformula.rewAux ω φ) := by
  intro n₁ n₂ φ
  induction φ generalizing n₂ with
  | verum => intro _ _ _; simp only [encForm]; rw [formRec_zero]; rfl
  | falsum => intro _ _ _; simp only [encForm]; rw [formRec_one]; rfl
  | rel r v =>
    intro d ω hω
    cases r <;> (simp only [encForm]; rw [formRec_mkNode_rel (htag := by decide), hω, hω]; rfl)
  | nrel r v =>
    intro d ω hω
    cases r <;> (simp only [encForm]; rw [formRec_mkNode_rel (htag := by decide), hω, hω]; rfl)
  | and φ ψ ih1 ih2 =>
    intro d ω hω
    simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1 d ω hω, ih2 d ω hω]; rfl
  | or φ ψ ih1 ih2 =>
    intro d ω hω
    simp only [encForm]
    rw [formRec_mkNode_bin (h4 := by decide) (h6 := by decide), ih1 d ω hω, ih2 d ω hω]; rfl
  | all φ ih =>
    intro d ω hω
    simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide),
      ih (d + 1) ω.q (liftTerm_succ f0 p d ω hω)]; rfl
  | exs φ ih =>
    intro d ω hω
    simp only [encForm]
    rw [formRec_mkNode_quant (h4 := by decide) (h6 := by decide) (h8 := by decide),
      ih (d + 1) ω.q (liftTerm_succ f0 p d ω hω)]; rfl

lemma rewMapCode_encForm {α : Type} (f0 : α → ℕ → ℕ) (p : α) {n₁ n₂ : ℕ}
    (ω : SyntacticRew ℒₛₑₜ n₁ n₂) (φ : Semiformula ℒₛₑₜ ℕ n₁)
    (hω : ∀ t : Semiterm ℒₛₑₜ ℕ n₁, f0 p (encTerm t) = encTerm (ω t)) :
    rewMapCode f0 p (encForm φ) = encForm (Semiformula.rewAux ω φ) :=
  rewMapCode_aux f0 p φ 0 ω (fun t => (liftTerm_zero f0 p t).trans (hω t))

/- ### Concrete Rewriting Codes: `shiftCode`, `freeCode`, `subst1Code`, `substListCode`, `fixitrCode`, `univClCode` -/

def shiftTerm (_ : Unit) (t : ℕ) : ℕ := if t % 2 = 1 then t + 2 else t

def shiftCode (c : ℕ) : ℕ := rewMapCode shiftTerm () c

lemma primrec_shiftCode : Primrec shiftCode :=
  (primrec₂_rewMapCode (f0 := shiftTerm) (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1))
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) Primrec.snd)).comp
    (Primrec.const ()) Primrec.id

lemma shiftCode_encForm {k : ℕ} (φ : Semiformula ℒₛₑₜ ℕ k) :
    shiftCode (encForm φ) = encForm (Rewriting.shift φ) := by
  refine rewMapCode_encForm shiftTerm () Rew.shift φ fun t => ?_
  cases t with
  | bvar i =>
    simp [encTerm, shiftTerm, Rew.shift, Rew.map]
  | fvar x =>
    have h : (2 * x + 1) % 2 = 1 := by omega
    simp only [encTerm, shiftTerm, h, ↓reduceIte, Rew.shift, Rew.map, rew_bind_fvar]
    omega
  | func f _ => exact f.elim

def freeTerm (_ : Unit) (t : ℕ) : ℕ := if t % 2 = 0 then 1 else t + 2

def freeCode (c : ℕ) : ℕ := rewMapCode freeTerm () c

lemma primrec_freeCode : Primrec freeCode :=
  (primrec₂_rewMapCode (f0 := freeTerm) (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 1) (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))).comp
    (Primrec.const ()) Primrec.id

lemma freeCode_encForm (φ : Semiproposition ℒₛₑₜ 1) :
    freeCode (encForm φ) = encForm φ.free := by
  refine rewMapCode_encForm freeTerm () Rew.free φ fun t => ?_
  cases t with
  | bvar i =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h : (2 * (0 : Fin 1).val) % 2 = 0 := by simp
    change (if (2 * (0 : Fin 1).val) % 2 = 0 then 1 else _) = encTerm ((Rew.free : SyntacticRew ℒₛₑₜ 1 0) #0)
    rw [if_pos h]
    rfl
  | fvar x =>
    have h : (2 * x + 1) % 2 ≠ 0 := by omega
    simp only [encTerm, freeTerm, h, ↓reduceIte, Rew.free, rew_bind_fvar]
    change 2 * x + 1 + 2 = 2 * (x + 1) + 1; omega
  | func f _ => exact f.elim

def subst1Term (u t : ℕ) : ℕ := if t % 2 = 0 then u else t

def subst1Code (u c : ℕ) : ℕ := rewMapCode subst1Term u c

lemma primrec₂_subst1Code : Primrec₂ subst1Code :=
  primrec₂_rewMapCode (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    Primrec.fst Primrec.snd)

lemma subst1Code_encForm (u : Semiterm ℒₛₑₜ ℕ 0) (φ : Semiproposition ℒₛₑₜ 1) :
    subst1Code (encTerm u) (encForm φ) = encForm (φ/[u]) := by
  refine rewMapCode_encForm subst1Term (encTerm u) (Rew.subst ![u]) φ fun t => ?_
  cases t with
  | bvar i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [encTerm, subst1Term, Rew.subst]
  | fvar x =>
    simp [encTerm, subst1Term, Rew.subst]
  | func f _ => exact f.elim

def substListTerm (ws : List ℕ) (t : ℕ) : ℕ :=
  if t % 2 = 0 then (ws[t / 2]?).getD 0 else t

def substListCode (ws : List ℕ) (c : ℕ) : ℕ := rewMapCode substListTerm ws c

lemma primrec₂_substListCode : Primrec₂ substListCode :=
  primrec₂_rewMapCode (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.const 0))
    Primrec.snd)

lemma substListCode_encForm {n₁ n₂ : ℕ} (w : Fin n₁ → Semiterm ℒₛₑₜ ℕ n₂)
    (φ : Semiformula ℒₛₑₜ ℕ n₁) :
    substListCode (List.ofFn fun i => encTerm (w i)) (encForm φ) = encForm (φ ⇜ w) := by
  refine rewMapCode_encForm substListTerm _ (Rew.subst w) φ fun t => ?_
  cases t with
  | bvar i =>
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have h1 : (2 * i.val) / 2 = i.val := by omega
    simp [encTerm, substListTerm, h0, h1, Rew.subst, i.isLt]
  | fvar x =>
    simp [encTerm, substListTerm, Rew.subst]
  | func f _ => exact f.elim

def fixitrTerm (m t : ℕ) : ℕ :=
  if t % 2 = 0 then t
  else if t / 2 < m then 2 * (t / 2)
  else 2 * (t / 2 - m) + 1

def fixitrCode (m c : ℕ) : ℕ := rewMapCode fixitrTerm m c

lemma primrec₂_fixitrCode : Primrec₂ fixitrCode :=
  primrec₂_rewMapCode (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
    Primrec.snd
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) Primrec.fst)))))

lemma fixitr_fvar_zero (m x : ℕ) :
    Rew.fixitr 0 m (&x : Semiterm ℒₛₑₜ ℕ 0) =
      if h : x < m then #(Fin.natAdd 0 ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr 0 m &x) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

lemma fixitrCode_encForm (m : ℕ) (φ : Proposition ℒₛₑₜ) :
    fixitrCode m (encForm φ) = encForm (@Rew.fixitr ℒₛₑₜ 0 m ▹ φ) := by
  refine rewMapCode_encForm fixitrTerm m (Rew.fixitr 0 m) φ fun t => ?_
  cases t with
  | bvar i => exact Fin.elim0 i
  | fvar x =>
    have h0 : (2 * x + 1) % 2 ≠ 0 := by omega
    have h1 : (2 * x + 1) / 2 = x := by omega
    rw [fixitr_fvar_zero]
    simp only [encTerm, fixitrTerm, h0, h1, ↓reduceIte]
    by_cases hxm : x < m
    · simp [hxm]
    · simp [hxm]
  | func f _ => exact f.elim

def allItrCode (k c : ℕ) : ℕ := Nat.rec c (fun _ acc => mkNode 6 acc) k

lemma primrec₂_allItrCode : Primrec₂ allItrCode := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => mkNode 6 p.2) :=
    primrec₂_mkNode.comp (Primrec.const 6) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec Primrec.id hstep
  exact (h.comp Primrec.snd Primrec.fst).of_eq fun _ => rfl

lemma allItrCode_encForm {n : ℕ} : ∀ (k : ℕ) (φ : Semiformula ℒₛₑₜ ℕ (n + k)),
    allItrCode k (encForm φ) = encForm (∀¹^[k] φ) := by
  intro k
  induction k with
  | zero => intro φ; rfl
  | succ k ih =>
    intro φ
    change mkNode 6 (allItrCode k (encForm φ)) = encForm (∀¹^[k] (∀¹ φ))
    -- Wait: check induction order: `allItr (k + 1) φ = allItr k (∀¹ φ)`, so `mkNode 6` is INSIDE!
    have hcomm : ∀ (m c : ℕ), allItrCode m (mkNode 6 c) = mkNode 6 (allItrCode m c) := by
      intro m c
      induction m with
      | zero => rfl
      | succ m ihm => change mkNode 6 (allItrCode m (mkNode 6 c)) = _; rw [ihm]; rfl
    rw [← hcomm]
    exact ih (∀¹ φ)

lemma allClosure_eq_allItr : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n),
    allItrCode n (encForm φ) = encForm (∀¹* φ) := by
  intro n
  induction n with
  | zero => intro φ; rfl
  | succ n ih =>
    intro φ
    have hcomm : ∀ (m c : ℕ), allItrCode m (mkNode 6 c) = mkNode 6 (allItrCode m c) := by
      intro m c
      induction m with
      | zero => rfl
      | succ m ihm => change mkNode 6 (allItrCode m (mkNode 6 c)) = _; rw [ihm]; rfl
    change mkNode 6 (allItrCode n (encForm φ)) = encForm (∀¹* (∀¹ φ))
    rw [← hcomm]
    exact ih (∀¹ φ)

def univClCode (c : ℕ) : ℕ :=
  let m := fvSupCode c
  allItrCode m (fixitrCode m c)

lemma primrec_univClCode : Primrec univClCode :=
  primrec₂_allItrCode.comp primrec_fvSupCode (primrec₂_fixitrCode.comp primrec_fvSupCode Primrec.id)

lemma univClCode_encForm (φ : Proposition ℒₛₑₜ) :
    univClCode (encForm φ) = encSent (Semiformula.univCl φ) := by
  unfold encSent Semiformula.univCl
  rw [emb_toEmpty]
  unfold Semiformula.univCl' univClCode
  dsimp only
  rw [fvSupCode_encForm, fixitrCode_encForm]
  simpa only [Nat.zero_add] using allClosure_eq_allItr ((@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ▹ φ)

/- ## Section 4: `Primrec` Builders for `Constant14.halts (dec c).2` and ZFC Axioms -/

def mkAnd (a b : ℕ) : ℕ := mkNode 4 (natPair a b)
def mkOr (a b : ℕ) : ℕ := mkNode 5 (natPair a b)
def mkAll (a : ℕ) : ℕ := mkNode 6 a
def mkExs (a : ℕ) : ℕ := mkNode 7 a
def mkImp (a b : ℕ) : ℕ := mkOr (negCode a) b
def mkIff (a b : ℕ) : ℕ := mkAnd (mkImp a b) (mkImp b a)
def mkEq (t u : ℕ) : ℕ := mkNode 0 (natPair t u)
def mkMem (t u : ℕ) : ℕ := mkNode 1 (natPair t u)
def mkBexsMem (t a : ℕ) : ℕ := mkExs (mkAnd (mkMem 0 (bShiftCode 1 t)) a)

lemma primrec₂_mkAnd : Primrec₂ mkAnd := primrec₂_mkNode.comp (Primrec.const 4) primrec₂_natPair
lemma primrec₂_mkOr : Primrec₂ mkOr := primrec₂_mkNode.comp (Primrec.const 5) primrec₂_natPair
lemma primrec_mkAll : Primrec mkAll := primrec₂_mkNode.comp (Primrec.const 6) Primrec.id
lemma primrec_mkExs : Primrec mkExs := primrec₂_mkNode.comp (Primrec.const 7) Primrec.id
lemma primrec₂_mkImp : Primrec₂ mkImp := primrec₂_mkOr.comp (primrec_negCode.comp Primrec.fst) Primrec.snd
lemma primrec₂_mkIff : Primrec₂ mkIff :=
  primrec₂_mkAnd.comp (primrec₂_mkImp.comp Primrec.fst Primrec.snd) (primrec₂_mkImp.comp Primrec.snd Primrec.fst)
lemma primrec₂_mkEq : Primrec₂ mkEq := primrec₂_mkNode.comp (Primrec.const 0) primrec₂_natPair
lemma primrec₂_mkMem : Primrec₂ mkMem := primrec₂_mkNode.comp (Primrec.const 1) primrec₂_natPair
lemma primrec₂_mkBexsMem : Primrec₂ mkBexsMem :=
  primrec_mkExs.comp (primrec₂_mkAnd.comp
    (primrec₂_mkMem.comp (Primrec.const 0) (primrec₂_bShiftCode.comp (Primrec.const 1) Primrec.fst))
    Primrec.snd)

lemma encForm_all {k : ℕ} (a : Semiformula ℒₛₑₜ ℕ (k + 1)) : encForm (∀¹ a) = mkAll (encForm a) := rfl
lemma encForm_exs {k : ℕ} (a : Semiformula ℒₛₑₜ ℕ (k + 1)) : encForm (∃¹ a) = mkExs (encForm a) := rfl
lemma encForm_and {k : ℕ} (a b : Semiformula ℒₛₑₜ ℕ k) : encForm (a ⋏ b) = mkAnd (encForm a) (encForm b) := rfl
lemma encForm_or {k : ℕ} (a b : Semiformula ℒₛₑₜ ℕ k) : encForm (a ⋎ b) = mkOr (encForm a) (encForm b) := rfl

lemma encForm_imp {k : ℕ} (a b : Semiformula ℒₛₑₜ ℕ k) :
    encForm (a 🡒 b) = mkImp (encForm a) (encForm b) := by
  change encForm ((∼a) ⋎ b) = mkOr (negCode (encForm a)) (encForm b)
  rw [negCode_encForm]; rfl

lemma encForm_iff {k : ℕ} (a b : Semiformula ℒₛₑₜ ℕ k) :
    encForm (a 🡘 b) = mkIff (encForm a) (encForm b) := by
  change encForm ((a 🡒 b) ⋏ (b 🡒 a)) = mkAnd (mkImp (encForm a) (encForm b)) (mkImp (encForm b) (encForm a))
  rw [encForm_and, encForm_imp, encForm_imp]

lemma encForm_bexsMem {k : ℕ} (t : Semiterm ℒₛₑₜ ℕ k) (a : Semiformula ℒₛₑₜ ℕ (k + 1)) :
    encForm (Semiformula.bexsMem t a) = mkBexsMem (encTerm t) (encForm a) := by
  change encForm (∃¹ (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋏ a)) =
    mkExs (mkAnd (mkMem 0 (bShiftCode 1 (encTerm t))) (encForm a))
  rw [bShiftCode_encTerm]; rfl

lemma emb_rewAux {n₁ n₂ : ℕ} (w : Fin n₁ → Semiterm ℒₛₑₜ Empty n₂) (φ : Semisentence ℒₛₑₜ n₁) :
    Rewriting.emb (ξ := ℕ) (φ ⇜ w) =
      (Rewriting.emb (ξ := ℕ) φ) ⇜ (fun i => Rew.emb (w i)) := by
  have hcomp : ∀ {k₁ k₂ : ℕ} (ω₁ : Rew ℒₛₑₜ Empty k₁ Empty k₂) (ω₂ : Rew ℒₛₑₜ ℕ k₁ ℕ k₂),
      (∀ t : Semiterm ℒₛₑₜ Empty k₁, Rew.emb (ω₁ t) = ω₂ (Rew.emb t)) →
      ∀ (ψ : Semisentence ℒₛₑₜ k₁),
        Semiformula.rewAux Rew.emb (Semiformula.rewAux ω₁ ψ) =
          Semiformula.rewAux ω₂ (Semiformula.rewAux Rew.emb ψ) := by
    intro k₁ k₂ ω₁ ω₂ hterm ψ
    induction ψ generalizing k₂ with
    | verum => rfl
    | falsum => rfl
    | rel r v =>
      change Semiformula.rel r _ = Semiformula.rel r _
      congr 1; funext i; exact hterm (v i)
    | nrel r v =>
      change Semiformula.nrel r _ = Semiformula.nrel r _
      congr 1; funext i; exact hterm (v i)
    | and a b ih1 ih2 =>
      change _ ⋏ _ = _ ⋏ _; rw [ih1 ω₁ ω₂ hterm, ih2 ω₁ ω₂ hterm]
    | or a b ih1 ih2 =>
      change _ ⋎ _ = _ ⋎ _; rw [ih1 ω₁ ω₂ hterm, ih2 ω₁ ω₂ hterm]
    | all a ih =>
      change ∀¹ _ = ∀¹ _
      rw [rew_emb_q, rew_emb_q]
      refine congrArg Semiformula.all (ih ω₁.q ω₂.q fun t => ?_)
      cases t with
      | bvar i =>
        refine Fin.cases rfl (fun j => ?_) i
        change Rew.emb (Rew.bShift (ω₁ #j)) = Rew.bShift (ω₂ (Rew.emb (o := Empty) #j))
        rw [← hterm #j]
        cases ω₁ #j with
        | bvar m => rfl
        | fvar x => exact x.elim
        | func f _ => exact f.elim
      | fvar x => exact x.elim
      | func f _ => exact f.elim
    | exs a ih =>
      change ∃¹ _ = ∃¹ _
      rw [rew_emb_q, rew_emb_q]
      refine congrArg Semiformula.exs (ih ω₁.q ω₂.q fun t => ?_)
      cases t with
      | bvar i =>
        refine Fin.cases rfl (fun j => ?_) i
        change Rew.emb (Rew.bShift (ω₁ #j)) = Rew.bShift (ω₂ (Rew.emb (o := Empty) #j))
        rw [← hterm #j]
        cases ω₁ #j with
        | bvar m => rfl
        | fvar x => exact x.elim
        | func f _ => exact f.elim
      | fvar x => exact x.elim
      | func f _ => exact f.elim
  refine hcomp (Rew.subst w) (Rew.subst (fun i => Rew.emb (w i))) (fun t => ?_) φ
  cases t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f _ => exact f.elim

def conjListCode (xs : List ℕ) : ℕ :=
  xs.reverse.foldl (fun acc x => mkAnd x acc) 0

lemma primrec_conjListCode : Primrec conjListCode := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => mkAnd p.2 p.1) :=
    primrec₂_mkAnd.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hstep

lemma conjListCode_ofFn {n k : ℕ} (v : Fin n → Semiformula ℒₛₑₜ ℕ k) :
    conjListCode (List.ofFn fun i => encForm (v i)) = encForm (Matrix.conj v) := by
  have hfold : ∀ (l : List ℕ), l.reverse.foldl (fun acc x => mkAnd x acc) 0 =
      l.foldr mkAnd 0 := by
    intro l; rw [List.foldl_reverse]
  unfold conjListCode
  rw [hfold]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => v i.succ)]
    rfl

/-- Code builder for `Semiformula.nestFormulaeFunc φ Ψ` (`m` remaining bound vars, `n = Ψ.length`). -/
def nestFormulaeFuncCode (m : ℕ) (φ : ℕ) (Ψ : List ℕ) : ℕ :=
  let n := Ψ.length
  let tailVars := (List.range m).map (fun j => 2 * ((j + 1) + n))
  let hypCodes := (List.range n).map fun i =>
    substListCode ((2 * i) :: tailVars) ((Ψ[i]?).getD 0)
  let phiVars := (2 * n) :: ((List.range n).map (fun i => 2 * i))
  allItrCode n (mkImp (conjListCode hypCodes) (substListCode phiVars φ))

lemma primrec_nestFormulaeFuncCode :
    Primrec (fun x : ℕ × ℕ × List ℕ => nestFormulaeFuncCode x.1 x.2.1 x.2.2) := by
  unfold nestFormulaeFuncCode
  have hm : Primrec (fun x : ℕ × ℕ × List ℕ => x.1) := Primrec.fst
  have hφ : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hΨ : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.2.length) := Primrec.list_length.comp hΨ
  have htail : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (List.range x.1).map (fun j => 2 * ((j + 1) + x.2.2.length))) :=
    Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.succ.comp Primrec.snd) (hn.comp Primrec.fst)))
  have hhyps : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (List.range x.2.2.length).map fun i =>
        substListCode ((2 * i) :: (List.range x.1).map (fun j => 2 * ((j + 1) + x.2.2.length)))
          ((x.2.2[i]?).getD 0)) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (primrec₂_substListCode.comp
        (Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (htail.comp Primrec.fst))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hΨ.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))
  have hphiVars : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (2 * x.2.2.length) :: (List.range x.2.2.length).map (fun i => 2 * i)) :=
    Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
      (Primrec.list_map (Primrec.list_range.comp hn) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  exact primrec₂_allItrCode.comp hn
    (primrec₂_mkImp.comp
      (primrec_conjListCode.comp hhyps)
      (primrec₂_substListCode.comp hphiVars hφ))

lemma nestFormulaeFuncCode_eq {n m : ℕ} (φ : SetTheorySemisentence (n + 1))
    (Ψ : Fin n → SetTheorySemisentence (m + 1)) :
    nestFormulaeFuncCode m (encSent φ) (List.ofFn fun i => encSent (Ψ i)) =
      encSent (Semiformula.nestFormulaeFunc φ Ψ) := by
  unfold encSent Semiformula.nestFormulaeFunc nestFormulaeFuncCode
  simp only [List.length_ofFn]
  have hemb_allItr : ∀ (k : ℕ) {r : ℕ} (χ : Semisentence ℒₛₑₜ (r + k)),
      Rewriting.emb (ξ := ℕ) (∀¹^[k] χ) = ∀¹^[k] (Rewriting.emb (ξ := ℕ) χ) := by
    intro k
    induction k with
    | zero => intro r χ; rfl
    | succ k ih =>
      intro r χ
      change Rewriting.emb (∀¹^[k] (∀¹ χ)) = ∀¹^[k] (∀¹ Rewriting.emb χ)
      rw [ih (∀¹ χ), emb_all]
  rw [hemb_allItr, ← allItrCode_encForm]
  congr 1
  have hemb_imp : ∀ {r : ℕ} (a b : Semisentence ℒₛₑₜ r),
      encForm (Rewriting.emb (ξ := ℕ) (a 🡒 b)) =
        mkImp (encForm (Rewriting.emb (ξ := ℕ) a)) (encForm (Rewriting.emb (ξ := ℕ) b)) := by
    intro r a b
    rw [emb_imp, encForm_imp]
  rw [hemb_imp]
  congr 1
  · have hemb_conj : ∀ {k r : ℕ} (v : Fin k → Semisentence ℒₛₑₜ r),
        Rewriting.emb (ξ := ℕ) (Matrix.conj v) = Matrix.conj (fun i => Rewriting.emb (ξ := ℕ) (v i)) := by
      intro k
      induction k with
      | zero => intro r v; rfl
      | succ k ih =>
        intro r v
        change Rewriting.emb (v 0) ⋏ Rewriting.emb (Matrix.conj (Matrix.vecTail v)) = _
        rw [ih]; rfl
    rw [hemb_conj, ← conjListCode_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getElem?_ofFn]
      have hin : i < n := by simpa using hi1
      simp only [hin, ↓reduceDIte, Option.getD_some]
      rw [emb_rewAux, ← substListCode_encForm]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        cases j with
        | zero => simp [encTerm, Fin.addCast]
        | succ j =>
          simp [encTerm, Fin.addNat]
  · rw [emb_rewAux, ← substListCode_encForm]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      cases j with
      | zero => simp [encTerm, Fin.addNat]
      | succ j =>
        simp [encTerm, Fin.addCast]

/-- Code builder for `Semiformula.nestFormulae φ Ψ` (`m` remaining bound vars, `n = Ψ.length`). -/
def nestFormulaeCode (m : ℕ) (φ : ℕ) (Ψ : List ℕ) : ℕ :=
  let n := Ψ.length
  let tailVars := (List.range m).map (fun j => 2 * (j + n))
  let hypCodes := (List.range n).map fun i =>
    substListCode ((2 * i) :: tailVars) ((Ψ[i]?).getD 0)
  let phiVars := (List.range n).map (fun i => 2 * i)
  allItrCode n (mkImp (conjListCode hypCodes) (substListCode phiVars φ))

lemma primrec_nestFormulaeCode :
    Primrec (fun x : ℕ × ℕ × List ℕ => nestFormulaeCode x.1 x.2.1 x.2.2) := by
  unfold nestFormulaeCode
  have hm : Primrec (fun x : ℕ × ℕ × List ℕ => x.1) := Primrec.fst
  have hφ : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hΨ : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun x : ℕ × ℕ × List ℕ => x.2.2.length) := Primrec.list_length.comp hΨ
  have htail : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (List.range x.1).map (fun j => 2 * (j + x.2.2.length))) :=
    Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.snd (hn.comp Primrec.fst)))
  have hhyps : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (List.range x.2.2.length).map fun i =>
        substListCode ((2 * i) :: (List.range x.1).map (fun j => 2 * (j + x.2.2.length)))
          ((x.2.2[i]?).getD 0)) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (primrec₂_substListCode.comp
        (Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (htail.comp Primrec.fst))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hΨ.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))
  have hphiVars : Primrec (fun x : ℕ × ℕ × List ℕ =>
      (List.range x.2.2.length).map (fun i => 2 * i)) :=
    Primrec.list_map (Primrec.list_range.comp hn) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  exact primrec₂_allItrCode.comp hn
    (primrec₂_mkImp.comp
      (primrec_conjListCode.comp hhyps)
      (primrec₂_substListCode.comp hphiVars hφ))

lemma nestFormulaeCode_eq {n m : ℕ} (φ : SetTheorySemisentence n)
    (Ψ : Fin n → SetTheorySemisentence (m + 1)) :
    nestFormulaeCode m (encSent φ) (List.ofFn fun i => encSent (Ψ i)) =
      encSent (Semiformula.nestFormulae φ Ψ) := by
  unfold encSent Semiformula.nestFormulae nestFormulaeCode
  simp only [List.length_ofFn]
  have hemb_allItr : ∀ (k : ℕ) {r : ℕ} (χ : Semisentence ℒₛₑₜ (r + k)),
      Rewriting.emb (ξ := ℕ) (∀¹^[k] χ) = ∀¹^[k] (Rewriting.emb (ξ := ℕ) χ) := by
    intro k
    induction k with
    | zero => intro r χ; rfl
    | succ k ih =>
      intro r χ
      change Rewriting.emb (∀¹^[k] (∀¹ χ)) = ∀¹^[k] (∀¹ Rewriting.emb χ)
      rw [ih (∀¹ χ), emb_all]
  rw [hemb_allItr, ← allItrCode_encForm]
  congr 1
  have hemb_imp : ∀ {r : ℕ} (a b : Semisentence ℒₛₑₜ r),
      encForm (Rewriting.emb (ξ := ℕ) (a 🡒 b)) =
        mkImp (encForm (Rewriting.emb (ξ := ℕ) a)) (encForm (Rewriting.emb (ξ := ℕ) b)) := by
    intro r a b
    rw [emb_imp, encForm_imp]
  rw [hemb_imp]
  congr 1
  · have hemb_conj : ∀ {k r : ℕ} (v : Fin k → Semisentence ℒₛₑₜ r),
        Rewriting.emb (ξ := ℕ) (Matrix.conj v) = Matrix.conj (fun i => Rewriting.emb (ξ := ℕ) (v i)) := by
      intro k
      induction k with
      | zero => intro r v; rfl
      | succ k ih =>
        intro r v
        change Rewriting.emb (v 0) ⋏ Rewriting.emb (Matrix.conj (Matrix.vecTail v)) = _
        rw [ih]; rfl
    rw [hemb_conj, ← conjListCode_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getElem?_ofFn]
      have hin : i < n := by simpa using hi1
      simp only [hin, ↓reduceDIte, Option.getD_some]
      rw [emb_rewAux, ← substListCode_encForm]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        cases j with
        | zero => simp [encTerm, Fin.addCast]
        | succ j =>
          simp [encTerm, Fin.addNat]
  · rw [emb_rewAux, ← substListCode_encForm]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp [encTerm, Fin.addCast]

/- ### `haltsCode` matching `Constant14.halts (dec c).2` -/

def decMachine (c : ℕ) : (n : ℕ) × Machine (Fin 2) (Fin (n + 1)) :=
  let n := (Nat.unpair c).1
  let t := (Nat.unpair c).2
  let B := 4 * (n + 2) + 1
  ⟨n, fun q a =>
    let v := (t / B ^ (2 * q.val + a.val)) % B
    if v = 0 then none
    else
      let w := v - 1
      let s := w / 4
      let b : Fin 2 := ⟨(w / 2) % 2, Nat.mod_lt _ (by decide)⟩
      let d : Dir := if w % 2 = 0 then .left else .right
      some (if h : s < n + 1 then some ⟨s, h⟩ else none, Stmt.write b d)⟩

def numeralCode (k : ℕ) : ℕ :=
  Nat.rec (encSent Constant14.zero)
    (fun _ acc => nestFormulaeFuncCode 0 (encSent SetTheory.succ.dfn) [acc]) k

lemma primrec_numeralCode : Primrec numeralCode := by
  have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × ℕ) =>
      nestFormulaeFuncCode 0 (encSent SetTheory.succ.dfn) [p.2]) :=
    primrec_nestFormulaeFuncCode.comp
      ((Primrec.const 0).pair ((Primrec.const (encSent SetTheory.succ.dfn)).pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))
  have h : Primrec₂ (fun (_ : Unit) (k : ℕ) => numeralCode k) :=
    Primrec.nat_rec (Primrec.const (encSent Constant14.zero)) hstep
  exact h.comp (Primrec.const ()) Primrec.id

lemma numeralCode_eq (k : ℕ) : numeralCode k = encSent (Constant14.numeral k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nestFormulaeFuncCode 0 (encSent SetTheory.succ.dfn) [numeralCode k] = _
    rw [ih]
    have hlist : [encSent (Constant14.numeral k)] =
        List.ofFn (fun i : Fin 1 => encSent (![Constant14.numeral k] i)) := by simp
    rw [hlist, nestFormulaeFuncCode_eq]
    rfl

def setPairCode (x y : ℕ) : ℕ :=
  nestFormulaeFuncCode 0 (encSent SetTheory.kpair.dfn) [x, y]

lemma primrec₂_setPairCode : Primrec₂ setPairCode :=
  primrec_nestFormulaeFuncCode.comp
    ((Primrec.const 0).pair ((Primrec.const (encSent SetTheory.kpair.dfn)).pair
      (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))

lemma setPairCode_eq (x y : SetTheorySemisentence 1) :
    setPairCode (encSent x) (encSent y) = encSent (Constant14.setPair x y) := by
  unfold setPairCode Constant14.setPair
  have h : [encSent x, encSent y] = List.ofFn (fun i : Fin 2 => encSent (![x, y] i)) := by
    simp [List.ofFn_succ]
  rw [h, nestFormulaeFuncCode_eq]

def setTripleCode (x y z : ℕ) : ℕ := setPairCode x (setPairCode y z)

lemma setTripleCode_eq (x y z : SetTheorySemisentence 1) :
    setTripleCode (encSent x) (encSent y) (encSent z) = encSent (Constant14.setTriple x y z) := by
  simp [setTripleCode, Constant14.setTriple, setPairCode_eq]

def transitionEntryCode (q a q' w d : ℕ) : ℕ :=
  setPairCode (setPairCode (numeralCode q) (numeralCode a))
    (setTripleCode (numeralCode q') (numeralCode w) (numeralCode d))

lemma transitionEntryCode_eq (q a q' w d : ℕ) :
    transitionEntryCode q a q' w d = encSent (Constant14.transitionEntry q a q' w d) := by
  simp [transitionEntryCode, Constant14.transitionEntry, numeralCode_eq, setPairCode_eq, setTripleCode_eq]

def finiteSetCode (xs : List ℕ) : ℕ :=
  xs.reverse.foldl (fun acc x => nestFormulaeFuncCode 0 (encSent SetTheory.insert.dfn) [x, acc])
    (encSent Constant14.zero)

lemma primrec_finiteSetCode : Primrec finiteSetCode := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) =>
      nestFormulaeFuncCode 0 (encSent SetTheory.insert.dfn) [p.2, p.1]) :=
    primrec_nestFormulaeFuncCode.comp
      ((Primrec.const 0).pair ((Primrec.const (encSent SetTheory.insert.dfn)).pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])))))
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const (encSent Constant14.zero)) hstep

lemma finiteSetCode_eq (xs : List (SetTheorySemisentence 1)) :
    finiteSetCode (xs.map encSent) = encSent (Constant14.finiteSet xs) := by
  have hfold : ∀ (l : List ℕ),
      l.reverse.foldl (fun acc x => nestFormulaeFuncCode 0 (encSent SetTheory.insert.dfn) [x, acc])
        (encSent Constant14.zero) =
      l.foldr (fun x acc => nestFormulaeFuncCode 0 (encSent SetTheory.insert.dfn) [x, acc])
        (encSent Constant14.zero) := by
    intro l; rw [List.foldl_reverse]
  unfold finiteSetCode; rw [hfold]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, Constant14.finiteSet]
    have h : [encSent x, encSent (Constant14.finiteSet xs)] =
        List.ofFn (fun i : Fin 2 => encSent (![x, Constant14.finiteSet xs] i)) := by
      simp [List.ofFn_succ]
    rw [h, nestFormulaeFuncCode_eq]

def decEntry (c idx : ℕ) : ℕ :=
  let n := (Nat.unpair c).1
  let t := (Nat.unpair c).2
  let B := 4 * (n + 2) + 1
  let q := idx / 2
  let a := idx % 2
  let v := (t / natPow B idx) % B
  if v = 0 then
    transitionEntryCode q a (n + 1) a 1
  else
    let w := v - 1
    let s := w / 4
    let b := (w / 2) % 2
    let d := if w % 2 = 0 then 0 else 2
    let q' := if s < n + 1 then s else n + 1
    transitionEntryCode q a q' b d

lemma primrec_transitionEntryCode :
    Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      transitionEntryCode x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold transitionEntryCode setTripleCode
  have x1 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1) := Primrec.fst
  have x2 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have x3 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have x4 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have x5 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact primrec₂_setPairCode.comp
    (primrec₂_setPairCode.comp (primrec_numeralCode.comp x1) (primrec_numeralCode.comp x2))
    (primrec₂_setPairCode.comp (primrec_numeralCode.comp x3)
      (primrec₂_setPairCode.comp (primrec_numeralCode.comp x4) (primrec_numeralCode.comp x5)))

lemma primrec₂_decEntry : Primrec₂ decEntry := by
  have hc : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hidx : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hn : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).1) := Primrec.fst.comp (Primrec.unpair.comp hc)
  have ht : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).2) := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hB : Primrec (fun p : ℕ × ℕ => 4 * ((Nat.unpair p.1).1 + 2) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp hn (Primrec.const 2)))
      (Primrec.const 1)
  have hq : Primrec (fun p : ℕ × ℕ => p.2 / 2) := Primrec.nat_div.comp hidx (Primrec.const 2)
  have ha : Primrec (fun p : ℕ × ℕ => p.2 % 2) := Primrec.nat_mod.comp hidx (Primrec.const 2)
  have hv := Primrec.nat_mod.comp (Primrec.nat_div.comp ht (primrec₂_natPow.comp hB hidx)) hB
  have hw := Primrec.nat_sub.comp hv (Primrec.const 1)
  have hs := Primrec.nat_div.comp hw (Primrec.const 4)
  have hb := Primrec.nat_mod.comp (Primrec.nat_div.comp hw (Primrec.const 2)) (Primrec.const 2)
  have hd := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hw (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0) (Primrec.const 2)
  have hn1 := Primrec.nat_add.comp hn (Primrec.const 1)
  have hq' := Primrec.ite (Primrec.nat_lt.comp hs hn1) hs hn1
  have hres := Primrec.ite (Primrec.eq.comp hv (Primrec.const 0))
    (primrec_transitionEntryCode.comp (hq.pair (ha.pair (hn1.pair (ha.pair (Primrec.const 1))))))
    (primrec_transitionEntryCode.comp (hq.pair (ha.pair (hq'.pair (hb.pair hd)))))
  exact hres.of_eq fun p => rfl

def instructionTableCode (c : ℕ) : ℕ :=
  let n := (Nat.unpair c).1
  let mainEntries := (List.range (2 * (n + 1))).map (decEntry c)
  let haltEntries := [transitionEntryCode (n + 1) 0 (n + 1) 0 1,
                      transitionEntryCode (n + 1) 1 (n + 1) 1 1]
  finiteSetCode (mainEntries ++ haltEntries)

lemma primrec_instructionTableCode : Primrec instructionTableCode := by
  have hn : Primrec (fun c : ℕ => (Nat.unpair c).1) := Primrec.fst.comp Primrec.unpair
  have hn1 : Primrec (fun c : ℕ => (Nat.unpair c).1 + 1) := Primrec.nat_add.comp hn (Primrec.const 1)
  have hmain : Primrec (fun c : ℕ => (List.range (2 * ((Nat.unpair c).1 + 1))).map (decEntry c)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) hn1))
      primrec₂_decEntry
  have hhalt0 := primrec_transitionEntryCode.comp
    (hn1.pair ((Primrec.const 0).pair (hn1.pair ((Primrec.const 0).pair (Primrec.const 1)))))
  have hhalt1 := primrec_transitionEntryCode.comp
    (hn1.pair ((Primrec.const 1).pair (hn1.pair ((Primrec.const 1).pair (Primrec.const 1)))))
  have hhalt := Primrec.list_cons.comp hhalt0 (Primrec.list_cons.comp hhalt1 (Primrec.const []))
  exact (primrec_finiteSetCode.comp (Primrec.list_append.comp hmain hhalt)).of_eq fun c => rfl

lemma instructionTableCode_eq (c : ℕ) :
    instructionTableCode c = encSent (Constant14.instructionTable (decMachine c).2) := by
  unfold instructionTableCode Constant14.instructionTable
  dsimp only
  rw [← finiteSetCode_eq]
  refine congrArg finiteSetCode ?_
  unfold Constant14.transitionEntries
  rw [List.map_append]
  refine congrArg₂ List.append ?_ ?_
  · set n := (Nat.unpair c).1
    have hflat_get : ∀ (k : ℕ) (f : Fin k → Fin 2 → ℕ) (idx : ℕ) (hq : idx / 2 < k),
        (List.ofFn fun q : Fin k => List.ofFn fun a : Fin 2 => f q a).flatten[idx]? =
          some (f ⟨idx / 2, hq⟩ ⟨idx % 2, Nat.mod_lt _ (by decide)⟩) := by
      intro k
      induction k with
      | zero => intro f idx hq; omega
      | succ k ihk =>
        intro f idx hq
        rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
        rcases idx with _ | _ | idx'
        · rfl
        · rfl
        · have hq' : idx' / 2 < k := by omega
          have heq := ihk (fun q a => f q.succ a) idx' hq'
          have hdiv : (idx' + 2) / 2 = idx' / 2 + 1 := by omega
          have hmod : (idx' + 2) % 2 = idx' % 2 := by omega
          simpa [hdiv, hmod] using heq
    have hflat : ∀ (k : ℕ) (f : Fin k → Fin 2 → ℕ),
        ((List.ofFn fun q : Fin k => List.ofFn fun a : Fin 2 => f q a).flatten) =
        (List.range (2 * k)).map (fun idx =>
          if h : idx / 2 < k then f ⟨idx / 2, h⟩ ⟨idx % 2, Nat.mod_lt _ (by decide)⟩ else 0) := by
      intro k f
      apply List.ext_getElem
      · have hlen : ∀ (m : ℕ) (g : Fin m → List ℕ), (∀ i, (g i).length = 2) →
            (List.ofFn g).flatten.length = 2 * m := by
          intro m
          induction m with
          | zero => intro g _; simp
          | succ m ihm =>
            intro g hg
            rw [List.ofFn_succ, List.flatten_cons, List.length_append, hg 0, ihm _ (fun i => hg i.succ)]
            omega
        rw [hlen k _ (fun _ => by simp), List.length_map, List.length_range]
      · intro idx h1 h2
        have hidx : idx < 2 * k := by simpa using h2
        have hq : idx / 2 < k := by omega
        simp only [List.getElem_map, List.getElem_range, dif_pos hq]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem h1]
        exact hflat_get k f idx hq
    rw [List.map_flatten, List.map_ofFn]
    have hmap2 : (List.ofFn
        (List.map encSent ∘ fun q : Fin ((decMachine c).1 + 1) =>
          List.ofFn fun symbol : Fin 2 =>
            Constant14.transitionEntry q.val symbol.val
              (Constant14.transitionCode (decMachine c).2 q symbol).1
              (Constant14.transitionCode (decMachine c).2 q symbol).2.1
              (Constant14.transitionCode (decMachine c).2 q symbol).2.2)) =
        (List.ofFn fun q : Fin ((decMachine c).1 + 1) =>
          List.ofFn fun symbol : Fin 2 =>
            encSent (Constant14.transitionEntry q.val symbol.val
              (Constant14.transitionCode (decMachine c).2 q symbol).1
              (Constant14.transitionCode (decMachine c).2 q symbol).2.1
              (Constant14.transitionCode (decMachine c).2 q symbol).2.2)) := by
      refine congrArg List.ofFn (funext fun q => by simp only [Function.comp_def, List.map_ofFn])
    rw [hmap2, hflat]
    refine List.map_congr_left fun idx hidx => ?_
    have hlt : idx < 2 * (n + 1) := List.mem_range.mp hidx
    have hq : idx / 2 < (decMachine c).1 + 1 := by
      change idx / 2 < n + 1; omega
    rw [dif_pos hq, ← transitionEntryCode_eq]
    let p : ℕ × ℕ × ℕ :=
      let v := (Nat.unpair c).2 / (4 * ((Nat.unpair c).1 + 2) + 1) ^ idx % (4 * ((Nat.unpair c).1 + 2) + 1)
      if v = 0 then ((Nat.unpair c).1 + 1, idx % 2, 1)
      else (if (v - 1) / 4 < (Nat.unpair c).1 + 1 then (v - 1) / 4 else (Nat.unpair c).1 + 1,
            ((v - 1) / 2) % 2, if (v - 1) % 2 = 0 then 0 else 2)
    have hdec : decEntry c idx = transitionEntryCode (idx / 2) (idx % 2) p.1 p.2.1 p.2.2 := by
      unfold decEntry
      dsimp only [p]
      rw [natPow_eq]
      split_ifs <;> rfl
    have hcode : p = Constant14.transitionCode (decMachine c).2 ⟨idx / 2, hq⟩ ⟨idx % 2, Nat.mod_lt _ (by decide)⟩ := by
      dsimp only [p]
      unfold Constant14.transitionCode decMachine
      have hidx_eq : 2 * (idx / 2) + idx % 2 = idx := by omega
      dsimp only
      simp only [hidx_eq]
      by_cases hv : (Nat.unpair c).2 / (4 * ((Nat.unpair c).1 + 2) + 1) ^ idx % (4 * ((Nat.unpair c).1 + 2) + 1) = 0
      · simp [hv, Constant14.directionCode]
      · by_cases hs : ((Nat.unpair c).2 / (4 * ((Nat.unpair c).1 + 2) + 1) ^ idx % (4 * ((Nat.unpair c).1 + 2) + 1) - 1) / 4 < (Nat.unpair c).1 + 1 <;>
        by_cases hmod : ((Nat.unpair c).2 / (4 * ((Nat.unpair c).1 + 2) + 1) ^ idx % (4 * ((Nat.unpair c).1 + 2) + 1) - 1) % 2 = 0 <;>
        simp [hv, hs, hmod, Constant14.stateCode, Constant14.directionCode]
    rw [hdec, hcode]
  · simp [List.ofFn_succ, transitionEntryCode_eq, Constant14.directionCode, decMachine]

def configSetCode (n : ℕ) : ℕ :=
  mkAll (mkImp (mkEq 0 2)
    (mkAll (mkImp
      (nestFormulaeFuncCode 2 (encSent SetTheory.prod.dfn)
        [nestFormulaeFuncCode 2 (numeralCode n) [],
         nestFormulaeFuncCode 2 (encSent SetTheory.prod.dfn)
          [nestFormulaeFuncCode 2 (encSent Constant14.integers) [],
           nestFormulaeFuncCode 2 (encSent SetTheory.function.dfn)
            [nestFormulaeFuncCode 2 (numeralCode 2) [],
             nestFormulaeFuncCode 2 (encSent Constant14.integers) []]]])
      (mkEq 2 0))))

lemma primrec_configSetCode : Primrec configSetCode := by
  unfold configSetCode
  have h0 : Primrec (fun n : ℕ => nestFormulaeFuncCode 2 (numeralCode n) []) :=
    primrec_nestFormulaeFuncCode.comp
      ((Primrec.const 2).pair (primrec_numeralCode.pair (Primrec.const [])))
  have hinner := primrec_nestFormulaeFuncCode.comp
    ((Primrec.const 2).pair ((Primrec.const (encSent SetTheory.prod.dfn)).pair
      (Primrec.list_cons.comp h0 (Primrec.const
        [nestFormulaeFuncCode 2 (encSent SetTheory.prod.dfn)
          [nestFormulaeFuncCode 2 (encSent Constant14.integers) [],
           nestFormulaeFuncCode 2 (encSent SetTheory.function.dfn)
            [nestFormulaeFuncCode 2 (numeralCode 2) [],
             nestFormulaeFuncCode 2 (encSent Constant14.integers) []]]]))))
  exact primrec_mkAll.comp (primrec₂_mkImp.comp (Primrec.const (mkEq 0 2))
    (primrec_mkAll.comp (primrec₂_mkImp.comp hinner (Primrec.const (mkEq 2 0)))))

lemma encSent_imp {k : ℕ} (a b : Semisentence ℒₛₑₜ k) :
    encSent (a 🡒 b) = mkImp (encSent a) (encSent b) := by
  unfold encSent
  rw [emb_imp, encForm_imp]

lemma encSent_iff {k : ℕ} (a b : Semisentence ℒₛₑₜ k) :
    encSent (a 🡘 b) = mkIff (encSent a) (encSent b) := by
  change encForm (Rewriting.emb (a 🡒 b) ⋏ Rewriting.emb (b 🡒 a)) = _
  unfold mkIff mkAnd
  rw [← encSent_imp, ← encSent_imp]; rfl

lemma encSent_and {k : ℕ} (a b : Semisentence ℒₛₑₜ k) :
    encSent (a ⋏ b) = mkAnd (encSent a) (encSent b) := rfl

lemma encSent_all {k : ℕ} (a : Semisentence ℒₛₑₜ (k + 1)) :
    encSent (∀¹ a) = mkAll (encSent a) := by
  unfold encSent; rw [emb_all]; rfl

lemma encSent_exs {k : ℕ} (a : Semisentence ℒₛₑₜ (k + 1)) :
    encSent (∃¹ a) = mkExs (encSent a) := by
  unfold encSent; rw [emb_exs]; rfl

lemma encSent_bexsMem {k : ℕ} (t : Semiterm ℒₛₑₜ Empty k) (a : Semisentence ℒₛₑₜ (k + 1)) :
    encSent (Semiformula.bexsMem t a) = mkBexsMem (encTerm (Rew.emb t)) (encSent a) := by
  unfold Semiformula.bexsMem mkBexsMem encSent
  change encForm (Rewriting.emb (∃¹ (Semiformula.Operator.Mem.mem.operator (#0 :> Rew.bShift t :> ![]) ⋏ a))) = _
  rw [emb_exs]
  change encForm (∃¹ (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.emb (Rew.bShift t)] ⋏ Rewriting.emb a)) = _
  have hsh : encTerm (Rew.emb (Rew.bShift t)) = bShiftCode 1 (encTerm (Rew.emb t)) := by
    rw [bShiftCode_encTerm]
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  rw [encForm_exs, encForm_and]
  refine congrArg mkExs (congrArg (fun x => mkAnd x _) ?_)
  change mkMem 0 (encTerm (Rew.emb (Rew.bShift t))) = mkMem 0 (bShiftCode 1 (encTerm (Rew.emb t)))
  rw [hsh]

lemma nest0_eq {m : ℕ} (φ : SetTheorySemisentence 1) :
    nestFormulaeFuncCode m (encSent φ) [] = encSent (Semiformula.nestFormulaeFunc (m := m) φ ![]) := by
  have h : ([] : List ℕ) =
      List.ofFn (fun i : Fin 0 => encSent ((![] : Fin 0 → SetTheorySemisentence (m + 1)) i)) := rfl
  rw [h, nestFormulaeFuncCode_eq]

lemma nest2_eq {m : ℕ} (φ : SetTheorySemisentence 3) (a b : SetTheorySemisentence (m + 1)) :
    nestFormulaeFuncCode m (encSent φ) [encSent a, encSent b] =
      encSent (Semiformula.nestFormulaeFunc (m := m) φ ![a, b]) := by
  have h : [encSent a, encSent b] = List.ofFn (fun i : Fin 2 => encSent (![a, b] i)) := by
    simp [List.ofFn_succ]
  rw [h, nestFormulaeFuncCode_eq]

lemma nestRel2_eq {m : ℕ} (φ : SetTheorySemisentence 2) (a b : SetTheorySemisentence (m + 1)) :
    nestFormulaeCode m (encSent φ) [encSent a, encSent b] =
      encSent (Semiformula.nestFormulae (m := m) φ ![a, b]) := by
  have h : [encSent a, encSent b] = List.ofFn (fun i : Fin 2 => encSent (![a, b] i)) := by
    simp [List.ofFn_succ]
  rw [h, nestFormulaeCode_eq]

lemma configSetCode_eq (n : ℕ) : configSetCode n = encSent (Constant14.configSet n) := by
  unfold configSetCode Constant14.configSet
  rw [numeralCode_eq n, numeralCode_eq 2, nest0_eq, nest0_eq, nest0_eq,
      nest2_eq, nest2_eq, nest2_eq]
  rw [encSent_all, encSent_imp, encSent_all, encSent_imp]
  rfl

/-- Constant right-hand subformula inside `Constant14.nextConfig` (independent of `n` and `instructions`). -/
def nextConfigConstPart : SetTheorySemisentence 3 :=
  match Constant14.nextConfig 0 Constant14.zero with
  | .and _ (.and _ (.exs (.and _ rest))) => rest
  | _ => ⊤

/-- Constant second argument inside `value.dfn` in `Constant14.nextConfig`. -/
def nextConfigLookupArg : SetTheorySemisentence 5 :=
  Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
    (Semiformula.nestFormulaeFunc SetTheory.kpair.π₁.dfn (op(=).operator (#0 :> #4 :> ![]) :> ![]) :>
      Semiformula.nestFormulaeFunc SetTheory.value.dfn
        (Semiformula.nestFormulaeFunc SetTheory.kpair.π₂.dfn
          (Semiformula.nestFormulaeFunc SetTheory.kpair.π₂.dfn
            (op(=).operator (#0 :> #4 :> ![]) :> ![]) :> ![]) :>
        Semiformula.nestFormulaeFunc SetTheory.kpair.π₁.dfn
          (Semiformula.nestFormulaeFunc SetTheory.kpair.π₂.dfn
            (op(=).operator (#0 :> #4 :> ![]) :> ![]) :> ![]) :> ![]) :> ![])

def nextConfigCode (n instr : ℕ) : ℕ :=
  let cs := configSetCode n
  let p1 := mkAll (mkImp (mkEq 0 4) (mkAll (mkImp (nestFormulaeFuncCode 3 cs []) (mkMem 2 0))))
  let p2 := mkAll (mkImp (mkEq 0 2) (mkAll (mkImp (nestFormulaeFuncCode 3 cs []) (mkMem 2 0))))
  let p3a := mkAll (mkImp (mkEq 0 2)
    (mkAll (mkImp
      (nestFormulaeFuncCode 4 (encSent SetTheory.value.dfn)
        [nestFormulaeFuncCode 4 instr [], encSent nextConfigLookupArg])
      (mkEq 2 0))))
  mkAnd p1 (mkAnd p2 (mkExs (mkAnd p3a (encSent nextConfigConstPart))))

lemma primrec₂_nextConfigCode : Primrec₂ nextConfigCode := by
  unfold nextConfigCode
  have hcs : Primrec (fun p : ℕ × ℕ => configSetCode p.1) := primrec_configSetCode.comp Primrec.fst
  have hcsN : Primrec (fun p : ℕ × ℕ => nestFormulaeFuncCode 3 (configSetCode p.1) []) :=
    primrec_nestFormulaeFuncCode.comp ((Primrec.const 3).pair (hcs.pair (Primrec.const [])))
  have hp1 : Primrec (fun p : ℕ × ℕ =>
      mkAll (mkImp (mkEq 0 4) (mkAll (mkImp (nestFormulaeFuncCode 3 (configSetCode p.1) []) (mkMem 2 0))))) :=
    primrec_mkAll.comp (primrec₂_mkImp.comp (Primrec.const (mkEq 0 4))
      (primrec_mkAll.comp (primrec₂_mkImp.comp hcsN (Primrec.const (mkMem 2 0)))))
  have hp2 : Primrec (fun p : ℕ × ℕ =>
      mkAll (mkImp (mkEq 0 2) (mkAll (mkImp (nestFormulaeFuncCode 3 (configSetCode p.1) []) (mkMem 2 0))))) :=
    primrec_mkAll.comp (primrec₂_mkImp.comp (Primrec.const (mkEq 0 2))
      (primrec_mkAll.comp (primrec₂_mkImp.comp hcsN (Primrec.const (mkMem 2 0)))))
  have hinstrN : Primrec (fun p : ℕ × ℕ => nestFormulaeFuncCode 4 p.2 []) :=
    primrec_nestFormulaeFuncCode.comp ((Primrec.const 4).pair (Primrec.snd.pair (Primrec.const [])))
  have hp3a : Primrec (fun p : ℕ × ℕ =>
      mkAll (mkImp (mkEq 0 2)
        (mkAll (mkImp
          (nestFormulaeFuncCode 4 (encSent SetTheory.value.dfn)
            [nestFormulaeFuncCode 4 p.2 [], encSent nextConfigLookupArg])
          (mkEq 2 0))))) :=
    primrec_mkAll.comp (primrec₂_mkImp.comp (Primrec.const (mkEq 0 2))
      (primrec_mkAll.comp (primrec₂_mkImp.comp
        (primrec_nestFormulaeFuncCode.comp
          ((Primrec.const 4).pair ((Primrec.const (encSent SetTheory.value.dfn)).pair
            (Primrec.list_cons.comp hinstrN (Primrec.const [encSent nextConfigLookupArg])))))
        (Primrec.const (mkEq 2 0)))))
  exact primrec₂_mkAnd.comp hp1 (primrec₂_mkAnd.comp hp2
    (primrec_mkExs.comp (primrec₂_mkAnd.comp hp3a (Primrec.const (encSent nextConfigConstPart)))))

lemma nextConfigCode_eq (n : ℕ) (instr : SetTheorySemisentence 1) :
    nextConfigCode n (encSent instr) = encSent (Constant14.nextConfig n instr) := by
  unfold nextConfigCode
  dsimp only
  rw [configSetCode_eq, nest0_eq, nest0_eq]
  rw [nest2_eq (φ := SetTheory.value.dfn)]
  unfold Constant14.nextConfig nextConfigConstPart nextConfigLookupArg
  rw [encSent_and, encSent_and, encSent_exs, encSent_and]
  rw [encSent_all, encSent_imp, encSent_all, encSent_imp]
  rw [encSent_all, encSent_imp, encSent_all, encSent_imp]
  rw [encSent_all, encSent_imp, encSent_all, encSent_imp]
  rfl

def nextStepConstLeft : SetTheorySemisentence 2 :=
  ∀¹ (op(=).operator (#0 :> #1 :> ![]) 🡒
    ∀¹ (op(=).operator (#0 :> #3 :> ![]) 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))

def nextStepConstPair : SetTheorySemisentence 6 :=
  ∀¹ (op(=).operator (#0 :> #5 :> ![]) 🡒
    ∀¹ (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
      (op(=).operator (#0 :> #4 :> ![]) :> op(=).operator (#0 :> #2 :> ![]) :> ![]) 🡒
      op(=).operator (#1 :> #0 :> ![])))

def nextStepCode (n instr : ℕ) : ℕ :=
  let cs := configSetCode n
  let nc := nextConfigCode n instr
  mkAll (mkIff (encSent nextStepConstLeft)
    (mkAll (mkImp (nestFormulaeFuncCode 2 cs [])
      (mkBexsMem 0
        (mkAll (mkImp (nestFormulaeFuncCode 4 cs [])
          (mkBexsMem 0
            (mkAnd (encSent nextStepConstPair)
              (nestFormulaeCode 6 nc [mkEq 0 2, mkEq 0 6])))))))))

lemma primrec₂_nextStepCode : Primrec₂ nextStepCode := by
  unfold nextStepCode
  have hcs : Primrec (fun p : ℕ × ℕ => configSetCode p.1) := primrec_configSetCode.comp Primrec.fst
  have hcs2 := primrec_nestFormulaeFuncCode.comp ((Primrec.const 2).pair (hcs.pair (Primrec.const [])))
  have hcs4 := primrec_nestFormulaeFuncCode.comp ((Primrec.const 4).pair (hcs.pair (Primrec.const [])))
  have hnc := primrec_nestFormulaeCode.comp
    ((Primrec.const 6).pair (Primrec.pair primrec₂_nextConfigCode (Primrec.const [mkEq 0 2, mkEq 0 6])))
  exact primrec_mkAll.comp (primrec₂_mkIff.comp (Primrec.const (encSent nextStepConstLeft))
    (primrec_mkAll.comp (primrec₂_mkImp.comp hcs2
      (primrec₂_mkBexsMem.comp (Primrec.const 0)
        (primrec_mkAll.comp (primrec₂_mkImp.comp hcs4
          (primrec₂_mkBexsMem.comp (Primrec.const 0)
            (primrec₂_mkAnd.comp (Primrec.const (encSent nextStepConstPair)) hnc))))))))

lemma nextStepCode_eq (n : ℕ) (instr : SetTheorySemisentence 1) :
    nextStepCode n (encSent instr) = encSent (Constant14.nextStep n instr) := by
  unfold nextStepCode Constant14.nextStep
  dsimp only
  rw [configSetCode_eq, nextConfigCode_eq, nest0_eq, nest0_eq]
  have heq1 : mkEq 0 2 = encSent (op(=).operator (#0 :> #1 :> ![]) : SetTheorySemisentence 7) := rfl
  have heq2 : mkEq 0 6 = encSent (op(=).operator (#0 :> #3 :> ![]) : SetTheorySemisentence 7) := rfl
  rw [heq1, heq2, nestRel2_eq]
  rw [encSent_all, encSent_iff]
  refine congrArg mkAll (congrArg₂ mkIff rfl ?_)
  rw [encSent_all, encSent_imp, encSent_bexsMem, encSent_all, encSent_imp, encSent_bexsMem, encSent_and]
  rfl

def haltsConstFunc : SetTheorySemisentence 3 :=
  Semiformula.nestFormulaeFunc SetTheory.function.dfn
    (Semiformula.nestFormulaeFunc (Constant14.numeral 2) ![] :>
      Semiformula.nestFormulaeFunc Constant14.integers ![] :> ![])

def haltsConstPairMG : SetTheorySemisentence 5 :=
  Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
    (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![])

def haltsCode (c : ℕ) : ℕ :=
  let n := (Nat.unpair c).1 + 1
  let ns := nextStepCode (n + 1) (instructionTableCode c)
  mkAll (mkImp (nestFormulaeFuncCode 0 (encSent Constant14.integers) [])
    (mkBexsMem 0
      (mkAll (mkImp (encSent haltsConstFunc)
        (mkBexsMem 0
          (mkAll (mkImp
            (nestFormulaeFuncCode 4 (encSent SetTheory.kpair.dfn)
              [nestFormulaeFuncCode 4 (numeralCode n) [], encSent haltsConstPairMG])
            (mkAll (mkImp
              (nestFormulaeFuncCode 5 (encSent Constant14.orbit)
                [nestFormulaeFuncCode 5 ns [],
                 nestFormulaeFuncCode 5 (encSent Constant14.initialConfig) []])
              (mkMem 2 0))))))))))

lemma primrec_haltsCode : Primrec haltsCode := by
  unfold haltsCode
  have hn : Primrec (fun c : ℕ => (Nat.unpair c).1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)
  have hns : Primrec (fun c : ℕ => nextStepCode ((Nat.unpair c).1 + 1 + 1) (instructionTableCode c)) :=
    primrec₂_nextStepCode.comp (Primrec.succ.comp hn) primrec_instructionTableCode
  have htarget := primrec_nestFormulaeFuncCode.comp
    ((Primrec.const 4).pair ((Primrec.const (encSent SetTheory.kpair.dfn)).pair
      (Primrec.list_cons.comp
        (primrec_nestFormulaeFuncCode.comp ((Primrec.const 4).pair ((primrec_numeralCode.comp hn).pair (Primrec.const []))))
        (Primrec.const [encSent haltsConstPairMG]))))
  have horb := primrec_nestFormulaeFuncCode.comp
    ((Primrec.const 5).pair ((Primrec.const (encSent Constant14.orbit)).pair
      (Primrec.list_cons.comp
        (primrec_nestFormulaeFuncCode.comp ((Primrec.const 5).pair (hns.pair (Primrec.const []))))
        (Primrec.const [nestFormulaeFuncCode 5 (encSent Constant14.initialConfig) []]))))
  exact primrec_mkAll.comp (primrec₂_mkImp.comp
    (Primrec.const (nestFormulaeFuncCode 0 (encSent Constant14.integers) []))
    (primrec₂_mkBexsMem.comp (Primrec.const 0)
      (primrec_mkAll.comp (primrec₂_mkImp.comp (Primrec.const (encSent haltsConstFunc))
        (primrec₂_mkBexsMem.comp (Primrec.const 0)
          (primrec_mkAll.comp (primrec₂_mkImp.comp htarget
            (primrec_mkAll.comp (primrec₂_mkImp.comp horb (Primrec.const (mkMem 2 0)))))))))))

lemma haltsCode_eq (c : ℕ) : haltsCode c = encSent (Constant14.halts (decMachine c).2) := by
  unfold haltsCode Constant14.halts
  dsimp only
  rw [instructionTableCode_eq, nextStepCode_eq, numeralCode_eq]
  rw [nest0_eq, nest0_eq, nest0_eq, nest0_eq]
  rw [nest2_eq (φ := SetTheory.kpair.dfn), nest2_eq (φ := Constant14.orbit)]
  rw [encSent_all, encSent_imp, encSent_bexsMem, encSent_all, encSent_imp, encSent_bexsMem,
      encSent_all, encSent_imp, encSent_all, encSent_imp]
  rfl

/- ### Forward Witness Checker for `𝗭𝗙𝗖` Axioms -/

def sepBodyCode (φ : ℕ) : ℕ :=
  mkAll (mkExs (mkAll (mkIff (mkMem 0 2) (mkAnd (mkMem 0 4) (substListCode [0] φ)))))

def repBodyCode (φ : ℕ) : ℕ :=
  let φ1 := substListCode [2, 0] φ
  let exUniq := mkExs (mkAnd (substListCode [0, 2] φ1)
    (mkAll (mkImp (substListCode [0, 4] φ1) (mkEq 0 2))))
  mkImp (mkAll exUniq)
    (mkAll (mkExs (mkAll (mkIff (mkMem 0 2) (mkBexsMem 4 (substListCode [0, 2] φ))))))

lemma sepBodyCode_eq (φ : SetTheorySemiproposition 1) :
    univClCode (sepBodyCode (encForm φ)) = encSent (Axiom.separationSchema φ) := by
  unfold Axiom.separationSchema
  rw [← univClCode_encForm]
  refine congrArg univClCode ?_
  unfold sepBodyCode
  have h1 : [0] = List.ofFn (fun i : Fin 1 => encTerm ((#0 :> ![] : Fin 1 → Semiterm ℒₛₑₜ ℕ 3) i)) := by
    simp [encTerm]
  rw [h1, substListCode_encForm, encForm_all, encForm_exs, encForm_all, encForm_iff, encForm_and]
  rfl

lemma repBodyCode_eq (φ : SetTheorySemiproposition 2) :
    univClCode (repBodyCode (encForm φ)) = encSent (Axiom.replacementSchema φ) := by
  unfold Axiom.replacementSchema
  rw [← univClCode_encForm]
  refine congrArg univClCode ?_
  unfold repBodyCode
  dsimp only
  have h1 : [2, 0] = List.ofFn (fun i : Fin 2 => encTerm ((#1 :> #0 :> ![] : Fin 2 → Semiterm ℒₛₑₜ ℕ 2) i)) := by
    simp [List.ofFn_succ, encTerm]
  have h2 : [0, 2] = List.ofFn (fun i : Fin 2 => encTerm ((#0 :> fun x : Fin 1 => #(BinderNotation.finSuccItr x 1) : Fin 2 → Semiterm ℒₛₑₜ ℕ 2) i)) := by
    simp [List.ofFn_succ, encTerm]
  have h3 : [0, 4] = List.ofFn (fun i : Fin 2 => encTerm ((#0 :> fun x : Fin 1 => #(BinderNotation.finSuccItr x 2) : Fin 2 → Semiterm ℒₛₑₜ ℕ 3) i)) := by
    simp [List.ofFn_succ, encTerm]
  have h4 : [0, 2] = List.ofFn (fun i : Fin 2 => encTerm ((#0 :> #1 :> ![] : Fin 2 → Semiterm ℒₛₑₜ ℕ 4) i)) := by
    simp [List.ofFn_succ, encTerm]
  rw [encForm_imp]
  refine congrArg₂ mkImp ?_ ?_
  · rw [h1, substListCode_encForm, h2, substListCode_encForm, h3, substListCode_encForm]
    unfold Semiformula.existsUnique
    rw [encForm_all, encForm_exs, encForm_and, encForm_all, encForm_imp]
    rfl
  · rw [h4, substListCode_encForm, encForm_all, encForm_exs, encForm_all, encForm_iff, encForm_bexsMem]
    rfl

def fixedZFC : List SetTheorySentence :=
  [ Theory.Eq.refl ℒₛₑₜ,
    Theory.Eq.symm ℒₛₑₜ,
    Theory.Eq.trans ℒₛₑₜ,
    Theory.Eq.relExt Language.Set.Rel.eq,
    Theory.Eq.relExt Language.Set.Rel.mem,
    Axiom.empty,
    Axiom.extentionality,
    Axiom.pairing,
    Axiom.union,
    Axiom.power,
    Axiom.infinity,
    Axiom.foundation,
    Axiom.choice ]

def fixedZFCCodes : List ℕ := fixedZFC.map encSent

def validAxWit (w : ℕ) : Bool :=
  let tag := (Nat.unpair w).1
  let param := (Nat.unpair w).2
  if tag < 13 then true
  else if tag = 13 then wfForm 1 param
  else if tag = 14 then wfForm 2 param
  else false

def axCode (w : ℕ) : ℕ :=
  let tag := (Nat.unpair w).1
  let param := (Nat.unpair w).2
  if tag < 13 then (fixedZFCCodes[tag]?).getD 0
  else if tag = 13 then univClCode (sepBodyCode param)
  else univClCode (repBodyCode param)

lemma primrec_validAxWit : Primrec validAxWit := by
  unfold validAxWit
  have htag := Primrec.fst.comp Primrec.unpair
  have hpar := Primrec.snd.comp Primrec.unpair
  refine Primrec.ite (Primrec.nat_lt.comp htag (Primrec.const 13)) (Primrec.const true) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 13)) (primrec₂_wfForm.comp (Primrec.const 1) hpar) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 14)) (primrec₂_wfForm.comp (Primrec.const 2) hpar)
    (Primrec.const false)

lemma primrec_sepBodyCode : Primrec sepBodyCode :=
  primrec_mkAll.comp (primrec_mkExs.comp (primrec_mkAll.comp
    (primrec₂_mkIff.comp (Primrec.const (mkMem 0 2))
      (primrec₂_mkAnd.comp (Primrec.const (mkMem 0 4))
        (primrec₂_substListCode.comp (Primrec.const [0]) Primrec.id)))))

lemma primrec_repBodyCode : Primrec repBodyCode := by
  unfold repBodyCode
  have hφ1 := primrec₂_substListCode.comp (Primrec.const [2, 0]) Primrec.id
  have hex := primrec_mkExs.comp (primrec₂_mkAnd.comp
    (primrec₂_substListCode.comp (Primrec.const [0, 2]) hφ1)
    (primrec_mkAll.comp (primrec₂_mkImp.comp
      (primrec₂_substListCode.comp (Primrec.const [0, 4]) hφ1) (Primrec.const (mkEq 0 2)))))
  exact primrec₂_mkImp.comp (primrec_mkAll.comp hex)
    (primrec_mkAll.comp (primrec_mkExs.comp (primrec_mkAll.comp
      (primrec₂_mkIff.comp (Primrec.const (mkMem 0 2))
        (primrec₂_mkBexsMem.comp (Primrec.const 4)
          (primrec₂_substListCode.comp (Primrec.const [0, 2]) Primrec.id))))))

lemma primrec_axCode : Primrec axCode := by
  unfold axCode
  have htag := Primrec.fst.comp Primrec.unpair
  have hpar := Primrec.snd.comp Primrec.unpair
  refine Primrec.ite (Primrec.nat_lt.comp htag (Primrec.const 13))
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const fixedZFCCodes) htag) (Primrec.const 0)) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 13))
    (primrec_univClCode.comp (primrec_sepBodyCode.comp hpar))
    (primrec_univClCode.comp (primrec_repBodyCode.comp hpar))

lemma fixedZFC_mem (i : ℕ) (hi : i < 13) :
    ∃ ψ ∈ 𝗭𝗙𝗖, (fixedZFCCodes[i]?).getD 0 = encSent ψ := by
  interval_cases i
  · exact ⟨_, Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl), rfl⟩
  · exact ⟨_, Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm), rfl⟩
  · exact ⟨_, Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans), rfl⟩
  · exact ⟨_, Or.inl (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt Language.Set.Rel.eq)), rfl⟩
  · exact ⟨_, Or.inl (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt Language.Set.Rel.mem)), rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_empty_set, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_extentionality, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_pairing, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_union, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_power_set, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_infinity, rfl⟩
  · exact ⟨_, Or.inl ZermeloFraenkel.axiom_of_foundation, rfl⟩
  · exact ⟨_, Or.inr rfl, rfl⟩

lemma axWit_sound {w : ℕ} (h : validAxWit w = true) : ∃ ψ ∈ 𝗭𝗙𝗖, axCode w = encSent ψ := by
  unfold validAxWit at h
  unfold axCode
  dsimp only at h ⊢
  split_ifs at h with h13 heq13 heq14
  · rw [if_pos h13]; exact fixedZFC_mem _ h13
  · rw [if_neg h13, if_pos heq13]
    rw [wfForm_iff_isSome] at h
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp h
    refine ⟨Axiom.separationSchema φ, Or.inl (ZermeloFraenkel.axiom_of_separation φ), ?_⟩
    rw [← encForm_of_decForm _ 1 φ hφ, sepBodyCode_eq]
  · rw [if_neg h13, if_neg heq13]
    rw [wfForm_iff_isSome] at h
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp h
    refine ⟨Axiom.replacementSchema φ, Or.inl (ZermeloFraenkel.axiom_of_replacement φ), ?_⟩
    rw [← encForm_of_decForm _ 2 φ hφ, repBodyCode_eq]

lemma axWit_complete {ψ : SetTheorySentence} (h : ψ ∈ 𝗭𝗙𝗖) :
    ∃ w : ℕ, validAxWit w = true ∧ axCode w = encSent ψ := by
  rcases h with h | h
  · cases h with
    | axiom_of_equality _ heq =>
      cases heq with
      | refl => exact ⟨Nat.pair 0 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
      | symm => exact ⟨Nat.pair 1 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
      | trans => exact ⟨Nat.pair 2 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
      | funcExt f => exact f.elim
      | relExt r =>
        cases r with
        | eq => exact ⟨Nat.pair 3 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
        | mem => exact ⟨Nat.pair 4 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_empty_set => exact ⟨Nat.pair 5 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_extentionality => exact ⟨Nat.pair 6 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_pairing => exact ⟨Nat.pair 7 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_union => exact ⟨Nat.pair 8 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_power_set => exact ⟨Nat.pair 9 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_infinity => exact ⟨Nat.pair 10 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_foundation => exact ⟨Nat.pair 11 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩
    | axiom_of_separation φ =>
      refine ⟨Nat.pair 13 (encForm φ), ?_, ?_⟩
      · simp [validAxWit, wfForm_encForm]
      · simp [axCode, sepBodyCode_eq]
    | axiom_of_replacement φ =>
      refine ⟨Nat.pair 14 (encForm φ), ?_, ?_⟩
      · simp [validAxWit, wfForm_encForm]
      · simp [axCode, repBodyCode_eq]
  · have h' : ψ = Axiom.choice := h
    subst h'
    exact ⟨Nat.pair 12 0, by simp [validAxWit], by simp [axCode, fixedZFCCodes, fixedZFC]⟩

/- ## Section 5: Flat LK Derivation Trace Checker & `Nat.Partrec.rfind` -/

abbrev Step := List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ
abbrev Cert := List ℕ × List Step

def wfSeq (l : List ℕ) : Bool := listAll (wfForm 0) l

lemma primrec_wfSeq : Primrec wfSeq :=
  primrec_listAll Primrec.id (primrec₂_wfForm.comp (Primrec.const 0) Primrec.snd)

def stepSeqAt (steps : List Step) (i : ℕ) : List ℕ :=
  Option.casesOn (steps[i]?) [] (fun st => st.1)

lemma primrec₂_stepSeqAt : Primrec₂ stepSeqAt :=
  Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const []) (Primrec.fst.comp Primrec.snd)

lemma stepSeqAt_of_lt {steps : List Step} {i : ℕ} (hi : i < steps.length) :
    stepSeqAt steps i = steps[i].1 := by
  unfold stepSeqAt
  rw [List.getElem?_eq_getElem hi]

lemma stepSeqAt_append_left {s₁ s₂ : List Step} {i : ℕ} (hi : i < s₁.length) :
    stepSeqAt (s₁ ++ s₂) i = stepSeqAt s₁ i := by
  unfold stepSeqAt
  rw [List.getElem?_append_left hi]

lemma stepSeqAt_append_right {s₁ s₂ : List Step} {i : ℕ} (hge : s₁.length ≤ i) :
    stepSeqAt (s₁ ++ s₂) i = stepSeqAt s₂ (i - s₁.length) := by
  unfold stepSeqAt
  rw [List.getElem?_append_right hge]

lemma stepSeqAt_snoc_last (steps : List Step) (st : Step) :
    stepSeqAt (steps ++ [st]) ((steps ++ [st]).length - 1) = st.1 := by
  rw [stepSeqAt_of_lt (by simp)]
  simp

def checkStep (steps : List Step) (idx : ℕ) (st : Step) : Bool :=
  let seq := st.1
  let tag := st.2.1
  let a1 := st.2.2.1
  let a2 := st.2.2.2.1
  let a3 := st.2.2.2.2.1
  let g1 := st.2.2.2.2.2.1
  let g2 := st.2.2.2.2.2.2
  if tag = 0 then
    -- identity: a1 = rel (0 eq, 1 mem), a2 = t, a3 = u
    natLtB a1 2 && wfTerm 0 a2 && wfTerm 0 a3 &&
      listPerm seq [mkNode a1 (natPair a2 a3), mkNode (a1 + 2) (natPair a2 a3)]
  else if tag = 1 then
    -- cut: a1 = i, a2 = j, a3 = φ, g1 = Γ, g2 = Δ
    natLtB a1 idx && natLtB a2 idx && wfForm 0 a3 && wfSeq g1 && wfSeq g2 &&
      listPerm (stepSeqAt steps a1) (g1 ++ [a3]) &&
      listPerm (stepSeqAt steps a2) (g2 ++ [negCode a3]) &&
      listPerm seq (g1 ++ g2)
  else if tag = 2 then
    -- contraction: a1 = i
    natLtB a1 idx && wfSeq seq && listSub (stepSeqAt steps a1) seq
  else if tag = 3 then
    -- verum
    listPerm seq [0]
  else if tag = 4 then
    -- or: a1 = i, a2 = φ, a3 = ψ, g1 = Γ
    natLtB a1 idx && wfForm 0 a2 && wfForm 0 a3 && wfSeq g1 &&
      listPerm (stepSeqAt steps a1) (g1 ++ [a2, a3]) &&
      listPerm seq (g1 ++ [mkOr a2 a3])
  else if tag = 5 then
    -- and: a1 = i, a2 = j, a3 = Nat.pair φ ψ, g1 = Γ
    let φ := (Nat.unpair a3).1
    let ψ := (Nat.unpair a3).2
    natLtB a1 idx && natLtB a2 idx && wfForm 0 φ && wfForm 0 ψ && wfSeq g1 &&
      listPerm (stepSeqAt steps a1) (g1 ++ [φ]) &&
      listPerm (stepSeqAt steps a2) (g1 ++ [ψ]) &&
      listPerm seq (g1 ++ [mkAnd φ ψ])
  else if tag = 6 then
    -- all: a1 = i, a2 = φ, g1 = Γ
    natLtB a1 idx && wfForm 1 a2 && wfSeq g1 &&
      listPerm (stepSeqAt steps a1) (g1.map shiftCode ++ [freeCode a2]) &&
      listPerm seq (g1 ++ [mkAll a2])
  else if tag = 7 then
    -- exs: a1 = i, a2 = φ, a3 = t, g1 = Γ
    natLtB a1 idx && wfForm 1 a2 && wfTerm 0 a3 && wfSeq g1 &&
      listPerm (stepSeqAt steps a1) (g1 ++ [subst1Code a3 a2]) &&
      listPerm seq (g1 ++ [mkExs a2])
  else false

lemma primrec_checkStep : Primrec (fun x : List Step × ℕ × Step => checkStep x.1 x.2.1 x.2.2) := by
  unfold checkStep
  have hsteps : Primrec (fun x : List Step × ℕ × Step => x.1) := Primrec.fst
  have hidx : Primrec (fun x : List Step × ℕ × Step => x.2.1) := Primrec.fst.comp Primrec.snd
  have hst : Primrec (fun x : List Step × ℕ × Step => x.2.2) := Primrec.snd.comp Primrec.snd
  have hseq := Primrec.fst.comp hst
  have htag := Primrec.fst.comp (Primrec.snd.comp hst)
  have ha1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have ha2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))
  have ha3 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst))))
  have hg1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))))
  have hg2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))))
  have pAnd {f g : (List Step × ℕ × Step) → Bool} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun x => f x && g x) := Primrec.and.comp hf hg
  have hs1 := primrec₂_stepSeqAt.comp hsteps ha1
  have hs2 := primrec₂_stepSeqAt.comp hsteps ha2
  have snoc {l : (List Step × ℕ × Step) → List ℕ} {a : (List Step × ℕ × Step) → ℕ}
      (hl : Primrec l) (ha : Primrec a) : Primrec (fun x => l x ++ [a x]) :=
    Primrec.list_append.comp hl (Primrec.list_cons.comp ha (Primrec.const []))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ?_ ?_
  · exact pAnd (pAnd (pAnd (primrec₂_natLtB.comp ha1 (Primrec.const 2))
        (primrec₂_wfTerm.comp (Primrec.const 0) ha2))
        (primrec₂_wfTerm.comp (Primrec.const 0) ha3))
      (primrec₂_listPerm.comp hseq
        (Primrec.list_cons.comp (primrec₂_mkNode.comp ha1 (primrec₂_natPair.comp ha2 ha3))
          (Primrec.list_cons.comp (primrec₂_mkNode.comp (Primrec.nat_add.comp ha1 (Primrec.const 2))
            (primrec₂_natPair.comp ha2 ha3)) (Primrec.const []))))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ?_ ?_
  · exact pAnd (pAnd (pAnd (pAnd (pAnd (pAnd (pAnd
        (primrec₂_natLtB.comp ha1 hidx)
        (primrec₂_natLtB.comp ha2 hidx))
        (primrec₂_wfForm.comp (Primrec.const 0) ha3))
        (primrec_wfSeq.comp hg1))
        (primrec_wfSeq.comp hg2))
        (primrec₂_listPerm.comp hs1 (snoc hg1 ha3)))
        (primrec₂_listPerm.comp hs2 (snoc hg2 (primrec_negCode.comp ha3))))
      (primrec₂_listPerm.comp hseq (Primrec.list_append.comp hg1 hg2))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) ?_ ?_
  · exact pAnd (pAnd (primrec₂_natLtB.comp ha1 hidx) (primrec_wfSeq.comp hseq))
      (primrec₂_listSub.comp hs1 hseq)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) ?_ ?_
  · exact primrec₂_listPerm.comp hseq (Primrec.const [0])
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) ?_ ?_
  · exact pAnd (pAnd (pAnd (pAnd (pAnd
        (primrec₂_natLtB.comp ha1 hidx)
        (primrec₂_wfForm.comp (Primrec.const 0) ha2))
        (primrec₂_wfForm.comp (Primrec.const 0) ha3))
        (primrec_wfSeq.comp hg1))
        (primrec₂_listPerm.comp hs1 (Primrec.list_append.comp hg1
          (Primrec.list_cons.comp ha2 (Primrec.list_cons.comp ha3 (Primrec.const []))))))
      (primrec₂_listPerm.comp hseq (snoc hg1 (primrec₂_mkOr.comp ha2 ha3)))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) ?_ ?_
  · have hφ := Primrec.fst.comp (Primrec.unpair.comp ha3)
    have hψ := Primrec.snd.comp (Primrec.unpair.comp ha3)
    exact pAnd (pAnd (pAnd (pAnd (pAnd (pAnd (pAnd
        (primrec₂_natLtB.comp ha1 hidx)
        (primrec₂_natLtB.comp ha2 hidx))
        (primrec₂_wfForm.comp (Primrec.const 0) hφ))
        (primrec₂_wfForm.comp (Primrec.const 0) hψ))
        (primrec_wfSeq.comp hg1))
        (primrec₂_listPerm.comp hs1 (snoc hg1 hφ)))
        (primrec₂_listPerm.comp hs2 (snoc hg1 hψ)))
      (primrec₂_listPerm.comp hseq (snoc hg1 (primrec₂_mkAnd.comp hφ hψ)))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) ?_ ?_
  · exact pAnd (pAnd (pAnd (pAnd
        (primrec₂_natLtB.comp ha1 hidx)
        (primrec₂_wfForm.comp (Primrec.const 1) ha2))
        (primrec_wfSeq.comp hg1))
        (primrec₂_listPerm.comp hs1 (snoc (Primrec.list_map hg1 (primrec_shiftCode.comp Primrec.snd))
          (primrec_freeCode.comp ha2))))
      (primrec₂_listPerm.comp hseq (snoc hg1 (primrec_mkAll.comp ha2)))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 7)) ?_ (Primrec.const false)
  · exact pAnd (pAnd (pAnd (pAnd (pAnd
        (primrec₂_natLtB.comp ha1 hidx)
        (primrec₂_wfForm.comp (Primrec.const 1) ha2))
        (primrec₂_wfTerm.comp (Primrec.const 0) ha3))
        (primrec_wfSeq.comp hg1))
        (primrec₂_listPerm.comp hs1 (snoc hg1 (primrec₂_subst1Code.comp ha3 ha2))))
      (primrec₂_listPerm.comp hseq (snoc hg1 (primrec_mkExs.comp ha2)))

def checkSteps (steps : List Step) : Bool :=
  listAll (fun idx => Option.casesOn (steps[idx]?) false (fun st => checkStep steps idx st))
    (List.range steps.length)

lemma primrec_checkSteps : Primrec checkSteps :=
  primrec_listAll (Primrec.list_range.comp Primrec.list_length)
    (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const false)
      (primrec_checkStep.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))

lemma checkSteps_iff {steps : List Step} :
    checkSteps steps = true ↔ ∀ idx (hlt : idx < steps.length), checkStep steps idx steps[idx] = true := by
  rw [checkSteps, listAll_iff]
  constructor
  · intro h idx hlt
    have h1 := h idx (List.mem_range.mpr hlt)
    rw [List.getElem?_eq_getElem hlt] at h1
    exact h1
  · intro h idx hidx
    have hlt : idx < steps.length := List.mem_range.mp hidx
    rw [List.getElem?_eq_getElem hlt]
    exact h idx hlt

def checkCert (c : ℕ) (cert : Cert) : Bool :=
  let axWits := cert.1
  let steps := cert.2
  natLtB 0 steps.length &&
    listAll validAxWit axWits &&
    checkSteps steps &&
    listPerm (stepSeqAt steps (steps.length - 1))
      (negCode (haltsCode c) :: axWits.map (fun w => negCode (axCode w)))

lemma primrec₂_checkCert : Primrec₂ checkCert := by
  unfold checkCert
  have hc : Primrec (fun p : ℕ × Cert => p.1) := Primrec.fst
  have hax : Primrec (fun p : ℕ × Cert => p.2.1) := Primrec.fst.comp Primrec.snd
  have hst : Primrec (fun p : ℕ × Cert => p.2.2) := Primrec.snd.comp Primrec.snd
  have hlen := Primrec.list_length.comp hst
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (primrec₂_natLtB.comp (Primrec.const 0) hlen)
        (primrec_listAll hax (primrec_validAxWit.comp Primrec.snd)))
      (primrec_checkSteps.comp hst))
    (primrec₂_listPerm.comp
      (primrec₂_stepSeqAt.comp hst (Primrec.pred.comp hlen))
      (Primrec.list_cons.comp (primrec_negCode.comp (primrec_haltsCode.comp hc))
        (Primrec.list_map hax (primrec_negCode.comp (primrec_axCode.comp Primrec.snd)))))

def checkNat (c p : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := Cert) p) false (fun cert => checkCert c cert)

lemma primrec₂_checkNat : Primrec₂ checkNat :=
  Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
    (primrec₂_checkCert.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

/- ### Soundness of `checkCert` -/

lemma decode_wfSeq {l : List ℕ} (h : wfSeq l = true) :
    ∃ L : List (Proposition ℒₛₑₜ), L.map encForm = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    rw [wfSeq, listAll_iff] at h
    have ha : wfForm 0 a = true := h a (List.mem_cons_self ..)
    have hl : wfSeq l = true := (listAll_iff _ _).mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [wfForm_iff_isSome] at ha
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨L, hL⟩ := ih hl
    exact ⟨φ :: L, by simp [encForm_of_decForm _ 0 φ hφ, hL]⟩

lemma perm_of_map_encForm {L₁ L₂ : List (Proposition ℒₛₑₜ)}
    (h : (L₁.map encForm).Perm (L₂.map encForm)) : L₁.Perm L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    have hnil : L₂.map encForm = [] := (List.Perm.nil_eq h).symm
    cases L₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hnil
  | cons x xs ih =>
    have hx : encForm x ∈ L₂.map encForm := h.subset (List.mem_cons_self ..)
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
    have hxy : y = x := encForm_inj heq
    subst hxy
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
    have hperm' : (xs.map encForm).Perm ((l1 ++ l2).map encForm) := by
      have h1 : (encForm y :: xs.map encForm).Perm (encForm y :: (l1 ++ l2).map encForm) := by
        refine h.trans ?_
        simp only [List.map_append, List.map_cons]
        exact List.perm_middle
      exact List.Perm.cons_inv h1
    have htail : xs.Perm (l1 ++ l2) := ih hperm'
    exact (List.Perm.cons y htail).trans List.perm_middle.symm

lemma multiset_eq_of_perm_map {L₁ L₂ : List (Proposition ℒₛₑₜ)}
    (h : (L₁.map encForm).Perm (L₂.map encForm)) :
    (L₁ : Sequent ℒₛₑₜ) = (L₂ : Sequent ℒₛₑₜ) :=
  Multiset.coe_eq_coe.mpr (perm_of_map_encForm h)

lemma coe_append_singleton {α : Type*} (L : List α) (a : α) :
    ((L ++ [a] : List α) : Multiset α) = (L : Multiset α) + ⦃a⦄ := by
  rw [← Multiset.coe_add]; rfl

lemma coe_append_pair {α : Type*} (L : List α) (a b : α) :
    ((L ++ [a, b] : List α) : Multiset α) = (L : Multiset α) + ⦃a, b⦄ := by
  rw [← Multiset.coe_add]
  change (L : Multiset α) + (a ::ₘ b ::ₘ 0) = (L : Multiset α) + ({a} + {b})
  simp [Multiset.singleton_add]

lemma coe_pair {α : Type*} (a b : α) :
    (([a, b] : List α) : Multiset α) = ⦃a, b⦄ := by
  simpa using coe_append_pair ([] : List α) a b

lemma decode_of_perm_map {l : List ℕ} {L : List (Proposition ℒₛₑₜ)}
    (h : l.Perm (L.map encForm)) :
    ∃ L' : List (Proposition ℒₛₑₜ), L'.map encForm = l ∧ (L' : Sequent ℒₛₑₜ) = (L : Sequent ℒₛₑₜ) := by
  have hwf : wfSeq l = true := by
    rw [wfSeq, listAll_iff]
    intro x hx
    have hx' : x ∈ L.map encForm := h.subset hx
    obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hx'
    exact wfForm_encForm φ
  obtain ⟨L', hL'⟩ := decode_wfSeq hwf
  refine ⟨L', hL', multiset_eq_of_perm_map (hL'.symm ▸ h)⟩

lemma checkSteps_sound {steps : List Step} (hsteps : checkSteps steps = true) :
    ∀ idx (hlt : idx < steps.length),
      ∃ L : List (Proposition ℒₛₑₜ), L.map encForm = steps[idx].1 ∧ Nonempty (Derivation (L : Sequent ℒₛₑₜ)) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hlt
    have hst := (checkSteps_iff.mp hsteps) idx hlt
    set st := steps[idx]
    set seq := st.1
    set tag := st.2.1
    set a1 := st.2.2.1
    set a2 := st.2.2.2.1
    set a3 := st.2.2.2.2.1
    set g1 := st.2.2.2.2.2.1
    set g2 := st.2.2.2.2.2.2
    unfold checkStep at hst
    dsimp only at hst
    split_ifs at hst with h0 h1 h2 h3 h4 h5 h6 h7
    · -- identity
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfTerm_iff_isSome, listPerm_iff] at hst
      rcases hst with ⟨⟨⟨hr, ht⟩, hu⟩, hperm⟩
      obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.mp ht
      obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.mp hu
      have ht_eq := encTerm_of_decTerm ht'
      have hu_eq := encTerm_of_decTerm hu'
      have ha1 : st.2.2.1 = 0 ∨ st.2.2.1 = 1 := by omega
      rcases ha1 with ha1 | ha1
      · rw [ha1] at hperm
        have hL : [Semiformula.rel Language.Set.Rel.eq ![t, u],
            Semiformula.nrel Language.Set.Rel.eq ![t, u]].map encForm =
            [mkNode 0 (natPair st.2.2.2.1 st.2.2.2.2.1), mkNode 2 (natPair st.2.2.2.1 st.2.2.2.2.1)] := by
          simp [encForm, ht_eq, hu_eq]
        obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (hL ▸ hperm)
        exact ⟨L', hL'1, (hL'2.trans (coe_pair _ _)) ▸ ⟨Derivation.identity Language.Set.Rel.eq ![t, u]⟩⟩
      · rw [ha1] at hperm
        have hL : [Semiformula.rel Language.Set.Rel.mem ![t, u],
            Semiformula.nrel Language.Set.Rel.mem ![t, u]].map encForm =
            [mkNode 1 (natPair st.2.2.2.1 st.2.2.2.2.1), mkNode 3 (natPair st.2.2.2.1 st.2.2.2.2.1)] := by
          simp [encForm, ht_eq, hu_eq]
        obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (hL ▸ hperm)
        exact ⟨L', hL'1, (hL'2.trans (coe_pair _ _)) ▸ ⟨Derivation.identity Language.Set.Rel.mem ![t, u]⟩⟩
    · -- cut
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_iff_isSome, listPerm_iff] at hst
      rcases hst with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hφ⟩, hg1⟩, hg2⟩, hp1⟩, hp2⟩, hpseq⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨L2, hL2, ⟨d2⟩⟩ := ih a2 hj (lt_trans hj hlt)
      obtain ⟨φ, hφ'⟩ := Option.isSome_iff_exists.mp hφ
      have hφ_eq := encForm_of_decForm _ 0 φ hφ'
      obtain ⟨G1, hG1⟩ := decode_wfSeq hg1
      obtain ⟨G2, hG2⟩ := decode_wfSeq hg2
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      have hs2 : stepSeqAt steps a2 = L2.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hj hlt), hL2]
      rw [hs1, ← hG1, ← hφ_eq] at hp1
      rw [hs2, ← hG2, ← hφ_eq, negCode_encForm] at hp2
      have hM1 : (L1 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ) + ⦃φ⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1 ++ [φ]) (by simpa using hp1)).trans (coe_append_singleton G1 φ)
      have hM2 : (L2 : Sequent ℒₛₑₜ) = (G2 : Sequent ℒₛₑₜ) + ⦃∼φ⦄ :=
        (multiset_eq_of_perm_map (L₂ := G2 ++ [∼φ]) (by simpa using hp2)).trans (coe_append_singleton G2 (∼φ))
      rw [hM1] at d1; rw [hM2] at d2
      rw [← hG1, ← hG2] at hpseq
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := G1 ++ G2) (by simpa using hpseq)
      exact ⟨L', hL'1, hL'2 ▸ ⟨Derivation.cut d1 d2⟩⟩
    · -- contraction
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, listSub_iff] at hst
      rcases hst with ⟨⟨hi, hwfseq⟩, hsub⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨L', hL'⟩ := decode_wfSeq hwfseq
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      rw [hs1, ← hL'] at hsub
      have hsubM : (L1 : Sequent ℒₛₑₜ) ⊆ (L' : Sequent ℒₛₑₜ) := by
        rw [Multiset.subset_iff]
        intro φ hφ
        have hmem : encForm φ ∈ L'.map encForm := hsub (encForm φ) (List.mem_map_of_mem hφ)
        obtain ⟨ψ, hψ, heq⟩ := List.mem_map.mp hmem
        exact encForm_inj heq ▸ hψ
      exact ⟨L', hL', ⟨Derivation.contraction d1 hsubM⟩⟩
    · -- verum
      rw [listPerm_iff] at hst
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := [⊤]) (by simpa [encForm] using hst)
      exact ⟨L', hL'1, hL'2 ▸ ⟨Derivation.verum⟩⟩
    · -- or
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_iff_isSome, listPerm_iff] at hst
      rcases hst with ⟨⟨⟨⟨⟨hi, hφ⟩, hψ⟩, hg1⟩, hp1⟩, hpseq⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨φ, hφ'⟩ := Option.isSome_iff_exists.mp hφ
      obtain ⟨ψ, hψ'⟩ := Option.isSome_iff_exists.mp hψ
      have hφ_eq := encForm_of_decForm _ 0 φ hφ'
      have hψ_eq := encForm_of_decForm _ 0 ψ hψ'
      obtain ⟨G1, hG1⟩ := decode_wfSeq hg1
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      rw [hs1, ← hG1, ← hφ_eq, ← hψ_eq] at hp1
      have hM1 : (L1 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ) + ⦃φ, ψ⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1 ++ [φ, ψ]) (by simpa using hp1)).trans (coe_append_pair G1 φ ψ)
      rw [hM1] at d1
      rw [← hG1, ← hφ_eq, ← hψ_eq] at hpseq
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := G1 ++ [φ ⋎ ψ])
        (by simpa [encForm_or] using hpseq)
      exact ⟨L', hL'1, hL'2 ▸ (coe_append_singleton G1 (φ ⋎ ψ)).symm ▸ ⟨Derivation.or d1⟩⟩
    · -- and
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_iff_isSome, listPerm_iff] at hst
      rcases hst with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hφ⟩, hψ⟩, hg1⟩, hp1⟩, hp2⟩, hpseq⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨L2, hL2, ⟨d2⟩⟩ := ih a2 hj (lt_trans hj hlt)
      obtain ⟨φ, hφ'⟩ := Option.isSome_iff_exists.mp hφ
      obtain ⟨ψ, hψ'⟩ := Option.isSome_iff_exists.mp hψ
      have hφ_eq := encForm_of_decForm _ 0 φ hφ'
      have hψ_eq := encForm_of_decForm _ 0 ψ hψ'
      obtain ⟨G1, hG1⟩ := decode_wfSeq hg1
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      have hs2 : stepSeqAt steps a2 = L2.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hj hlt), hL2]
      rw [hs1, ← hG1, ← hφ_eq] at hp1
      rw [hs2, ← hG1, ← hψ_eq] at hp2
      have hM1 : (L1 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ) + ⦃φ⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1 ++ [φ]) (by simpa using hp1)).trans (coe_append_singleton G1 φ)
      have hM2 : (L2 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ) + ⦃ψ⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1 ++ [ψ]) (by simpa using hp2)).trans (coe_append_singleton G1 ψ)
      rw [hM1] at d1; rw [hM2] at d2
      rw [← hG1, ← hφ_eq, ← hψ_eq] at hpseq
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := G1 ++ [φ ⋏ ψ])
        (by simpa [encForm_and] using hpseq)
      exact ⟨L', hL'1, hL'2 ▸ (coe_append_singleton G1 (φ ⋏ ψ)).symm ▸ ⟨Derivation.and d1 d2⟩⟩
    · -- all
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_iff_isSome, listPerm_iff] at hst
      rcases hst with ⟨⟨⟨⟨hi, hφ⟩, hg1⟩, hp1⟩, hpseq⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨φ, hφ'⟩ := Option.isSome_iff_exists.mp hφ
      have hφ_eq := encForm_of_decForm _ 1 φ hφ'
      obtain ⟨G1, hG1⟩ := decode_wfSeq hg1
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      have hmap_shift : st.2.2.2.2.2.1.map shiftCode = (G1.map Rewriting.shift).map encForm := by
        rw [← hG1, List.map_map, List.map_map]
        refine List.map_congr_left fun x _ => shiftCode_encForm x
      rw [hs1, hmap_shift, ← hφ_eq, freeCode_encForm] at hp1
      have hM1 : (L1 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ)⁺ + ⦃φ.free⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1.map Rewriting.shift ++ [φ.free]) (by simpa using hp1)).trans
          (coe_append_singleton (G1.map Rewriting.shift) φ.free)
      rw [hM1] at d1
      rw [← hG1, ← hφ_eq] at hpseq
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := G1 ++ [∀¹ φ])
        (by simpa [encForm_all] using hpseq)
      exact ⟨L', hL'1, hL'2 ▸ (coe_append_singleton G1 (∀¹ φ)).symm ▸ ⟨Derivation.all d1⟩⟩
    · -- exs
      simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_iff_isSome, wfTerm_iff_isSome,
        listPerm_iff] at hst
      rcases hst with ⟨⟨⟨⟨⟨hi, hφ⟩, ht⟩, hg1⟩, hp1⟩, hpseq⟩
      obtain ⟨L1, hL1, ⟨d1⟩⟩ := ih a1 hi (lt_trans hi hlt)
      obtain ⟨φ, hφ'⟩ := Option.isSome_iff_exists.mp hφ
      obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.mp ht
      have hφ_eq := encForm_of_decForm _ 1 φ hφ'
      have ht_eq := encTerm_of_decTerm ht'
      obtain ⟨G1, hG1⟩ := decode_wfSeq hg1
      have hs1 : stepSeqAt steps a1 = L1.map encForm := by
        rw [stepSeqAt_of_lt (lt_trans hi hlt), hL1]
      rw [hs1, ← hG1, ← hφ_eq, ← ht_eq, subst1Code_encForm] at hp1
      have hM1 : (L1 : Sequent ℒₛₑₜ) = (G1 : Sequent ℒₛₑₜ) + ⦃φ/[t]⦄ :=
        (multiset_eq_of_perm_map (L₂ := G1 ++ [φ/[t]]) (by simpa using hp1)).trans
          (coe_append_singleton G1 (φ/[t]))
      rw [hM1] at d1
      rw [← hG1, ← hφ_eq] at hpseq
      obtain ⟨L', hL'1, hL'2⟩ := decode_of_perm_map (L := G1 ++ [∃¹ φ])
        (by simpa [encForm_exs] using hpseq)
      exact ⟨L', hL'1, hL'2 ▸ (coe_append_singleton G1 (∃¹ φ)).symm ▸ ⟨Derivation.exs d1⟩⟩

lemma checkCert_sound {c : ℕ} {cert : Cert} (h : checkCert c cert = true) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts (decMachine c).2) := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, listAll_iff, listPerm_iff] at h
  rcases h with ⟨⟨⟨hlen, hax⟩, hsteps⟩, hlast⟩
  have hlast_idx : cert.2.length - 1 < cert.2.length := by omega
  obtain ⟨L, hL, ⟨d⟩⟩ := checkSteps_sound hsteps (cert.2.length - 1) hlast_idx
  have hax_list : ∀ (ws : List ℕ), (∀ w ∈ ws, validAxWit w = true) →
      ∃ Ψ : List SetTheorySentence, (∀ ψ ∈ Ψ, ψ ∈ 𝗭𝗙𝗖) ∧
        Ψ.map (fun ψ => encForm (Rewriting.emb (ξ := ℕ) (∼ψ))) = ws.map (fun w => negCode (axCode w)) := by
    intro ws
    induction ws with
    | nil => intro _; exact ⟨[], ⟨fun _ h => by simp at h, rfl⟩⟩
    | cons w ws ih =>
      intro hw
      obtain ⟨ψ, hψmem, hψeq⟩ := axWit_sound (hw w (List.mem_cons_self ..))
      obtain ⟨Ψ, hΨmem, hΨeq⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      refine ⟨ψ :: Ψ, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hψmem
        · exact hΨmem x hx
      · simp only [List.map_cons, hΨeq, hψeq]
        refine congrArg (fun x => x :: _) ?_
        unfold encSent
        rw [negCode_encForm, emb_neg]
  obtain ⟨Ψ, hΨmem, hΨeq⟩ := hax_list cert.1 hax
  have hs_last : stepSeqAt cert.2 (cert.2.length - 1) = L.map encForm := by
    rw [stepSeqAt_of_lt hlast_idx, hL]
  rw [hs_last, haltsCode_eq, ← hΨeq] at hlast
  have hneg_halts : negCode (encSent (Constant14.halts (decMachine c).2)) =
      encForm (Rewriting.emb (ξ := ℕ) (∼Constant14.halts (decMachine c).2)) := by
    unfold encSent; rw [negCode_encForm, emb_neg]
  rw [hneg_halts] at hlast
  let goalList : List (Proposition ℒₛₑₜ) :=
    Rewriting.emb (ξ := ℕ) (∼Constant14.halts (decMachine c).2) ::
      Ψ.map (fun ψ => Rewriting.emb (ξ := ℕ) (∼ψ))
  have hgoal_map : goalList.map encForm =
      encForm (Rewriting.emb (ξ := ℕ) (∼Constant14.halts (decMachine c).2)) ::
        Ψ.map (fun ψ => encForm (Rewriting.emb (ξ := ℕ) (∼ψ))) := by
    simp [goalList, List.map_map]
  have hM : (L : Sequent ℒₛₑₜ) = (goalList : Sequent ℒₛₑₜ) :=
    multiset_eq_of_perm_map (hgoal_map ▸ hlast)
  have hM2 : (goalList : Sequent ℒₛₑₜ) =
      (⦃∼Constant14.halts (decMachine c).2⦄ + ∼(Ψ : Multiset SetTheorySentence)).map (Rewriting.emb (ξ := ℕ)) := by
    have hatom : ⦃∼Constant14.halts (decMachine c).2⦄ = ({∼Constant14.halts (decMachine c).2} : Multiset SetTheorySentence) := rfl
    have hnegM : ∼(Ψ : Multiset SetTheorySentence) = ((Ψ.map (fun ψ => ∼ψ)) : Multiset SetTheorySentence) := rfl
    rw [hatom, hnegM, Multiset.map_add, Multiset.map_singleton, Multiset.map_coe, Multiset.singleton_add]
    simp only [goalList, List.map_map]
    rfl
  rw [hM, hM2] at d
  exact ⟨⟨(Ψ : Multiset SetTheorySentence), fun ψ hψ => hΨmem ψ hψ, d⟩⟩

/- ### Completeness of `checkCert` -/

def shiftStep (off : ℕ) (st : Step) : Step :=
  let tag := st.2.1
  let a1 := st.2.2.1
  let a2 := st.2.2.2.1
  let a1' := if tag = 0 ∨ tag = 3 then a1 else a1 + off
  let a2' := if tag = 1 ∨ tag = 5 then a2 + off else a2
  (st.1, tag, a1', a2', st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2)

lemma checkStep_mono_append {s₁ s₂ : List Step} {idx : ℕ} {st : Step}
    (hidx : idx ≤ s₁.length) (h : checkStep s₁ idx st = true) :
    checkStep (s₁ ++ s₂) idx st = true := by
  have hget : ∀ i, i < idx → stepSeqAt (s₁ ++ s₂) i = stepSeqAt s₁ i := by
    intro i hi
    have hi1 : i < s₁.length := lt_of_lt_of_le hi hidx
    exact stepSeqAt_append_left hi1
  unfold checkStep at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exact h
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    rw [hget _ hi, hget _ hj]
    exact ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨hi, h2⟩, h3⟩
    rw [hget _ hi]; exact ⟨⟨hi, h2⟩, h3⟩
  · exact h
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    rw [hget _ hi, hget _ hj]
    exact ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩
  · simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨⟨hi, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

lemma checkStep_shift_prepend {s₁ s₂ : List Step} {idx : ℕ} {st : Step}
    (hidx : idx < s₂.length) (h : checkStep s₂ idx st = true) :
    checkStep (s₁ ++ s₂.map (shiftStep s₁.length)) (s₁.length + idx) (shiftStep s₁.length st) = true := by
  set s12 := s₁ ++ s₂.map (shiftStep s₁.length)
  have hget : ∀ i, i < idx → stepSeqAt s12 (i + s₁.length) = stepSeqAt s₂ i := by
    intro i hi
    have hi2 : i < s₂.length := lt_trans hi hidx
    rw [stepSeqAt_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
        stepSeqAt_of_lt (by simpa using hi2), stepSeqAt_of_lt hi2, List.getElem_map]
    rfl
  unfold checkStep at h ⊢
  unfold shiftStep
  dsimp only at h ⊢
  by_cases h0 : st.2.1 = 0
  · simp only [h0, ↓reduceIte, true_or, show (0 : ℕ) ≠ 1 by decide,
      show (0 : ℕ) ≠ 5 by decide, or_self] at h ⊢
    exact h
  by_cases h1 : st.2.1 = 1
  · simp only [h1, ↓reduceIte, true_or, or_self, show (1 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 3 by decide, Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    rw [hget _ hi, hget _ hj]
    exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  by_cases h2 : st.2.1 = 2
  · simp only [h2, ↓reduceIte, or_self, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 3 by decide, Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨hi, h2'⟩, h3⟩
    rw [hget _ hi]; exact ⟨⟨by omega, h2'⟩, h3⟩
  by_cases h3 : st.2.1 = 3
  · simp only [h3, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide] at h ⊢
    exact h
  by_cases h4 : st.2.1 = 4
  · simp only [h4, ↓reduceIte, or_self, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 5 by decide,
      Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hi, h2'⟩, h3'⟩, h4'⟩, h5⟩, h6⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨⟨by omega, h2'⟩, h3'⟩, h4'⟩, h5⟩, h6⟩
  by_cases h5 : st.2.1 = 5
  · simp only [h5, ↓reduceIte, or_true, or_self, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
      Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, h3'⟩, h4'⟩, h5'⟩, h6⟩, h7⟩, h8⟩
    rw [hget _ hi, hget _ hj]
    exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, h3'⟩, h4'⟩, h5'⟩, h6⟩, h7⟩, h8⟩
  by_cases h6 : st.2.1 = 6
  · simp only [h6, ↓reduceIte, or_self, show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
      show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide,
      show (6 : ℕ) ≠ 5 by decide, Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨hi, h2'⟩, h3'⟩, h4'⟩, h5'⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨by omega, h2'⟩, h3'⟩, h4'⟩, h5'⟩
  by_cases h7 : st.2.1 = 7
  · simp only [h7, ↓reduceIte, or_self, show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
      show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide,
      show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide,
      Bool.and_eq_true, natLtB, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨hi, h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩
    rw [hget _ hi]; exact ⟨⟨⟨⟨⟨by omega, h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩
  · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at h
    exact (Bool.false_ne_true h).elim

lemma checkSteps_snoc {steps : List Step} {st : Step}
    (hsteps : checkSteps steps = true) (hst : checkStep steps steps.length st = true) :
    checkSteps (steps ++ [st]) = true := by
  rw [checkSteps_iff] at hsteps ⊢
  intro idx hlt
  have hlt' : idx < steps.length + 1 := by simpa using hlt
  by_cases hi : idx < steps.length
  · rw [List.getElem_append_left hi]
    exact checkStep_mono_append (Nat.le_of_lt hi) (hsteps idx hi)
  · have heq : idx = steps.length := by omega
    subst heq
    let xs := steps ++ [st]
    have hlast : xs[steps.length]'(by simp [xs]) = st := by simp [xs]
    change checkStep xs steps.length (xs[steps.length]'(by simp [xs])) = true
    rw [hlast]
    exact checkStep_mono_append (le_refl _) hst

lemma checkSteps_append_shift {s₁ s₂ : List Step}
    (h1 : checkSteps s₁ = true) (h2 : checkSteps s₂ = true) :
    checkSteps (s₁ ++ s₂.map (shiftStep s₁.length)) = true := by
  rw [checkSteps_iff] at h1 h2 ⊢
  intro idx hlt
  have hlt' : idx < s₁.length + s₂.length := by simpa using hlt
  by_cases hi : idx < s₁.length
  · rw [List.getElem_append_left hi]
    exact checkStep_mono_append (Nat.le_of_lt hi) (h1 idx hi)
  · have hge : s₁.length ≤ idx := Nat.le_of_not_lt hi
    have h2lt : idx - s₁.length < s₂.length := by omega
    rw [List.getElem_append_right hge, List.getElem_map]
    have hres := checkStep_shift_prepend (s₁ := s₁) h2lt (h2 (idx - s₁.length) h2lt)
    rwa [Nat.add_sub_of_le hge] at hres

lemma wfSeq_map_encForm (L : List (Proposition ℒₛₑₜ)) : wfSeq (L.map encForm) = true := by
  rw [wfSeq, listAll_iff]
  intro x hx
  obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hx
  exact wfForm_encForm φ

lemma perm_encForm_of_multiset_eq {L₁ L₂ : List (Proposition ℒₛₑₜ)}
    (h : (L₁ : Sequent ℒₛₑₜ) = (L₂ : Sequent ℒₛₑₜ)) :
    (L₁.map encForm).Perm (L₂.map encForm) :=
  (Multiset.coe_eq_coe.mp h).map encForm

lemma derivation_complete {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    ∃ (steps : List Step) (L : List (Proposition ℒₛₑₜ)),
      0 < steps.length ∧ checkSteps steps = true ∧
      (L : Sequent ℒₛₑₜ) = Γ ∧
      stepSeqAt steps (steps.length - 1) = L.map encForm := by
  induction d with
  | identity r v =>
    cases r with
    | eq =>
      let L : List (Proposition ℒₛₑₜ) := [Semiformula.rel .eq v, Semiformula.nrel .eq v]
      let st : Step := (L.map encForm, 0, 0, encTerm (v 0), encTerm (v 1), [], [])
      refine ⟨[st], L, by simp, ?_, rfl, rfl⟩
      rw [checkSteps_iff]
      intro idx hlt
      have hi : idx = 0 := by simpa using hlt
      subst hi
      simp [st, L, checkStep, natLtB, wfTerm_iff_isSome, decTerm_encTerm, listPerm_iff, encForm]
    | mem =>
      let L : List (Proposition ℒₛₑₜ) := [Semiformula.rel .mem v, Semiformula.nrel .mem v]
      let st : Step := (L.map encForm, 0, 1, encTerm (v 0), encTerm (v 1), [], [])
      refine ⟨[st], L, by simp, ?_, rfl, rfl⟩
      rw [checkSteps_iff]
      intro idx hlt
      have hi : idx = 0 := by simpa using hlt
      subst hi
      simp [st, L, checkStep, natLtB, wfTerm_iff_isSome, decTerm_encTerm, listPerm_iff, encForm]
  | @cut Γ φ Δ _ _ ih1 ih2 =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih1
    obtain ⟨s2, L2, hlen2, hcs2, hM2, hlast2⟩ := ih2
    obtain ⟨G1, rfl⟩ := Quotient.exists_rep Γ
    obtain ⟨G2, rfl⟩ := Quotient.exists_rep Δ
    let s12 := s1 ++ s2.map (shiftStep s1.length)
    let i1 := s1.length - 1
    let i2 := (s2.length - 1) + s1.length
    let seq := (G1 ++ G2).map encForm
    let st : Step := (seq, 1, i1, i2, encForm φ, G1.map encForm, G2.map encForm)
    have hcs12 : checkSteps s12 = true := checkSteps_append_shift hcs1 hcs2
    have hlen12 : s12.length = s1.length + s2.length := by simp [s12]
    have hstep1 : stepSeqAt s12 i1 = L1.map encForm := by
      have hi1 : i1 < s1.length := by omega
      rw [stepSeqAt_append_left hi1]; exact hlast1
    have hstep2 : stepSeqAt s12 i2 = L2.map encForm := by
      have hi2 : s2.length - 1 < s2.length := by omega
      rw [stepSeqAt_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
          stepSeqAt_of_lt (by simpa using hi2), List.getElem_map]
      simpa [shiftStep, stepSeqAt_of_lt hi2] using hlast2
    have hp1 : (L1.map encForm).Perm (G1.map encForm ++ [encForm φ]) := by
      have := perm_encForm_of_multiset_eq (hM1.trans (coe_append_singleton G1 φ).symm)
      simpa using this
    have hp2 : (L2.map encForm).Perm (G2.map encForm ++ [negCode (encForm φ)]) := by
      rw [negCode_encForm]
      have := perm_encForm_of_multiset_eq (hM2.trans (coe_append_singleton G2 (∼φ)).symm)
      simpa using this
    have hst : checkStep s12 s12.length st = true := by
      unfold checkStep
      simp only [st, seq, i1, i2, hlen12, Bool.and_eq_true, natLtB, decide_eq_true_eq,
        wfForm_encForm, wfSeq_map_encForm, listPerm_iff, hstep1, hstep2,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, trivial⟩, trivial⟩, hp1⟩, hp2⟩, by simp [List.map_append]⟩
    refine ⟨s12 ++ [st], G1 ++ G2, by simp, checkSteps_snoc hcs12 hst, Multiset.coe_add G1 G2, ?_⟩
    rw [stepSeqAt_snoc_last]
  | @contraction Δ Γ _ hsub ih =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih
    obtain ⟨G, rfl⟩ := Quotient.exists_rep Γ
    let i1 := s1.length - 1
    let st : Step := (G.map encForm, 2, i1, 0, 0, [], [])
    have hsubL : ∀ a ∈ L1.map encForm, a ∈ G.map encForm := by
      intro a ha
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp ha
      have hφΔ : φ ∈ Δ := hM1 ▸ hφ
      have hφG : φ ∈ (G : Sequent ℒₛₑₜ) := Multiset.subset_iff.mp hsub hφΔ
      exact List.mem_map_of_mem hφG
    have hst : checkStep s1 s1.length st = true := by
      unfold checkStep
      simp only [st, i1, Bool.and_eq_true, natLtB, decide_eq_true_eq, wfSeq_map_encForm,
        listSub_iff, hlast1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact ⟨⟨by omega, trivial⟩, hsubL⟩
    refine ⟨s1 ++ [st], G, by simp, checkSteps_snoc hcs1 hst, rfl, ?_⟩
    rw [stepSeqAt_snoc_last]
  | verum =>
    let st : Step := ([0], 3, 0, 0, 0, [], [])
    refine ⟨[st], [⊤], by simp, ?_, rfl, rfl⟩
    rw [checkSteps_iff]
    intro idx hlt
    have hi : idx = 0 := by simpa using hlt
    subst hi
    simp [st, checkStep, listPerm_iff]
  | @or Γ φ ψ _ ih =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih
    obtain ⟨G1, rfl⟩ := Quotient.exists_rep Γ
    let i1 := s1.length - 1
    let st : Step := ((G1 ++ [φ ⋎ ψ]).map encForm, 4, i1, encForm φ, encForm ψ, G1.map encForm, [])
    have hp1 : (L1.map encForm).Perm (G1.map encForm ++ [encForm φ, encForm ψ]) := by
      have := perm_encForm_of_multiset_eq (hM1.trans (coe_append_pair G1 φ ψ).symm)
      simpa using this
    have hst : checkStep s1 s1.length st = true := by
      unfold checkStep
      simp only [st, i1, Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_encForm,
        wfSeq_map_encForm, listPerm_iff, hlast1,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      exact ⟨⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, trivial⟩, hp1⟩, by simp [List.map_append, encForm_or]⟩
    refine ⟨s1 ++ [st], G1 ++ [φ ⋎ ψ], by simp, checkSteps_snoc hcs1 hst, coe_append_singleton G1 (φ ⋎ ψ), ?_⟩
    rw [stepSeqAt_snoc_last]
  | @and Γ φ ψ _ _ ih1 ih2 =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih1
    obtain ⟨s2, L2, hlen2, hcs2, hM2, hlast2⟩ := ih2
    obtain ⟨G1, rfl⟩ := Quotient.exists_rep Γ
    let s12 := s1 ++ s2.map (shiftStep s1.length)
    let i1 := s1.length - 1
    let i2 := (s2.length - 1) + s1.length
    let seq := (G1 ++ [φ ⋏ ψ]).map encForm
    let st : Step := (seq, 5, i1, i2, Nat.pair (encForm φ) (encForm ψ), G1.map encForm, [])
    have hcs12 : checkSteps s12 = true := checkSteps_append_shift hcs1 hcs2
    have hlen12 : s12.length = s1.length + s2.length := by simp [s12]
    have hstep1 : stepSeqAt s12 i1 = L1.map encForm := by
      have hi1 : i1 < s1.length := by omega
      rw [stepSeqAt_append_left hi1]; exact hlast1
    have hstep2 : stepSeqAt s12 i2 = L2.map encForm := by
      have hi2 : s2.length - 1 < s2.length := by omega
      rw [stepSeqAt_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
          stepSeqAt_of_lt (by simpa using hi2), List.getElem_map]
      simpa [shiftStep, stepSeqAt_of_lt hi2] using hlast2
    have hp1 : (L1.map encForm).Perm (G1.map encForm ++ [encForm φ]) := by
      have := perm_encForm_of_multiset_eq (hM1.trans (coe_append_singleton G1 φ).symm)
      simpa using this
    have hp2 : (L2.map encForm).Perm (G1.map encForm ++ [encForm ψ]) := by
      have := perm_encForm_of_multiset_eq (hM2.trans (coe_append_singleton G1 ψ).symm)
      simpa using this
    have hst : checkStep s12 s12.length st = true := by
      unfold checkStep
      simp only [st, seq, i1, i2, hlen12, Nat.unpair_pair, Bool.and_eq_true, natLtB,
        decide_eq_true_eq, wfForm_encForm, wfSeq_map_encForm, listPerm_iff, hstep1, hstep2,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
      exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, trivial⟩, trivial⟩, hp1⟩, hp2⟩, by simp [List.map_append, encForm_and]⟩
    refine ⟨s12 ++ [st], G1 ++ [φ ⋏ ψ], by simp, checkSteps_snoc hcs12 hst, coe_append_singleton G1 (φ ⋏ ψ), ?_⟩
    rw [stepSeqAt_snoc_last]
  | @all Γ φ _ ih =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih
    obtain ⟨G1, rfl⟩ := Quotient.exists_rep Γ
    let i1 := s1.length - 1
    let st : Step := ((G1 ++ [∀¹ φ]).map encForm, 6, i1, encForm φ, 0, G1.map encForm, [])
    have hmap_shift : (G1.map encForm).map shiftCode = (G1.map Rewriting.shift).map encForm := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => shiftCode_encForm x
    have hp1 : (L1.map encForm).Perm ((G1.map encForm).map shiftCode ++ [freeCode (encForm φ)]) := by
      rw [hmap_shift, freeCode_encForm]
      have hM1' : (L1 : Sequent ℒₛₑₜ) = ((G1.map Rewriting.shift ++ [φ.free]) : Sequent ℒₛₑₜ) :=
        hM1.trans (coe_append_singleton (G1.map Rewriting.shift) φ.free).symm
      simpa using perm_encForm_of_multiset_eq hM1'
    have hst : checkStep s1 s1.length st = true := by
      unfold checkStep
      simp only [st, i1, Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_encForm,
        wfSeq_map_encForm, listPerm_iff, hlast1,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
        show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide,
        show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte]
      exact ⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, hp1⟩, by simp [List.map_append, encForm_all]⟩
    refine ⟨s1 ++ [st], G1 ++ [∀¹ φ], by simp, checkSteps_snoc hcs1 hst, coe_append_singleton G1 (∀¹ φ), ?_⟩
    rw [stepSeqAt_snoc_last]
  | @exs Γ φ t _ ih =>
    obtain ⟨s1, L1, hlen1, hcs1, hM1, hlast1⟩ := ih
    obtain ⟨G1, rfl⟩ := Quotient.exists_rep Γ
    let i1 := s1.length - 1
    let st : Step := ((G1 ++ [∃¹ φ]).map encForm, 7, i1, encForm φ, encTerm t, G1.map encForm, [])
    have hp1 : (L1.map encForm).Perm (G1.map encForm ++ [subst1Code (encTerm t) (encForm φ)]) := by
      rw [subst1Code_encForm]
      have := perm_encForm_of_multiset_eq (hM1.trans (coe_append_singleton G1 (φ/[t])).symm)
      simpa using this
    have hst : checkStep s1 s1.length st = true := by
      unfold checkStep
      simp only [st, i1, Bool.and_eq_true, natLtB, decide_eq_true_eq, wfForm_encForm,
        wfTerm_iff_isSome, decTerm_encTerm, wfSeq_map_encForm, listPerm_iff, hlast1,
        show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide,
        show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 3 by decide,
        show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 6 by decide, ↓reduceIte]
      exact ⟨⟨⟨⟨⟨by omega, trivial⟩, rfl⟩, trivial⟩, hp1⟩, by simp [List.map_append, encForm_exs]⟩
    refine ⟨s1 ++ [st], G1 ++ [∃¹ φ], by simp, checkSteps_snoc hcs1 hst, coe_append_singleton G1 (∃¹ φ), ?_⟩
    rw [stepSeqAt_snoc_last]

lemma checkCert_complete {c : ℕ}
    (h : FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts (decMachine c).2)) :
    ∃ p : ℕ, checkNat c p = true := by
  obtain ⟨⟨axM, haxM, hderiv⟩⟩ := h
  obtain ⟨axL, haxL_raw⟩ := Quotient.exists_rep axM
  have haxL : (axL : Multiset SetTheorySentence) = axM := haxL_raw
  have hax_wits : ∀ (Ψ : List SetTheorySentence), (∀ ψ ∈ Ψ, ψ ∈ 𝗭𝗙𝗖) →
      ∃ ws : List ℕ, (∀ w ∈ ws, validAxWit w = true) ∧
        ws.map (fun w => negCode (axCode w)) =
          Ψ.map (fun ψ => encForm (Rewriting.emb (ξ := ℕ) (∼ψ))) := by
    intro Ψ
    induction Ψ with
    | nil => intro _; exact ⟨[], ⟨fun _ h => by simp at h, rfl⟩⟩
    | cons ψ Ψ ih =>
      intro hmem
      obtain ⟨w, hw1, hw2⟩ := axWit_complete (hmem ψ (List.mem_cons_self ..))
      obtain ⟨ws, hws1, hws2⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      refine ⟨w :: ws, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hw1
        · exact hws1 x hx
      · simp only [List.map_cons, hws2, hw2]
        refine congrArg (fun x => x :: _) ?_
        unfold encSent; rw [negCode_encForm, emb_neg]
  obtain ⟨ws, hws_val, hws_eq⟩ := hax_wits axL (fun ψ hψ => haxM ψ (haxL ▸ hψ))
  obtain ⟨steps, L, hlen, hcs, hM, hlast⟩ := derivation_complete hderiv
  let cert : Cert := (ws, steps)
  refine ⟨Encodable.encode cert, ?_⟩
  unfold checkNat
  rw [Encodable.encodek]
  dsimp only
  unfold checkCert
  simp only [Bool.and_eq_true, natLtB, decide_eq_true_eq, listAll_iff, listPerm_iff]
  refine ⟨⟨⟨hlen, hws_val⟩, hcs⟩, ?_⟩
  rw [hlast, haltsCode_eq, hws_eq]
  have hneg_halts : negCode (encSent (Constant14.halts (decMachine c).2)) =
      encForm (Rewriting.emb (ξ := ℕ) (∼Constant14.halts (decMachine c).2)) := by
    unfold encSent; rw [negCode_encForm, emb_neg]
  rw [hneg_halts]
  let goalList : List (Proposition ℒₛₑₜ) :=
    Rewriting.emb (ξ := ℕ) (∼Constant14.halts (decMachine c).2) ::
      axL.map (fun ψ => Rewriting.emb (ξ := ℕ) (∼ψ))
  have hM_eq : (L : Sequent ℒₛₑₜ) = (goalList : Sequent ℒₛₑₜ) := by
    rw [hM, ← haxL]
    have hatom : ⦃∼Constant14.halts (decMachine c).2⦄ = ({∼Constant14.halts (decMachine c).2} : Multiset SetTheorySentence) := rfl
    have hnegM : ∼(axL : Multiset SetTheorySentence) = ((axL.map (fun ψ => ∼ψ)) : Multiset SetTheorySentence) := rfl
    rw [hatom, hnegM, Multiset.map_add, Multiset.map_singleton, Multiset.map_coe, Multiset.singleton_add]
    simp only [goalList, List.map_map]
    rfl
  have hperm := perm_encForm_of_multiset_eq hM_eq
  simpa [goalList, List.map_map, Function.comp_def] using hperm

/- ### Closing via `Partrec.rfind` -/

lemma partrec_enum :
    ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
      ∀ c : ℕ, (f c).Dom ↔ FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts (decMachine c).2) := by
  let p : ℕ → ℕ →. Bool := fun c n => Part.some (checkNat c n)
  have hp : Partrec₂ p := primrec₂_checkNat.to_comp.partrec.to₂
  have hf : Nat.Partrec (fun c => Nat.rfind (p c)) := Partrec.nat_iff.mp (Partrec.rfind hp)
  refine ⟨fun c => Nat.rfind (p c), hf, fun c => ?_⟩
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    have hchk : checkNat c n = true := by simpa [p] using hn
    unfold checkNat at hchk
    cases hd : Encodable.decode (α := Cert) n with
    | none => rw [hd] at hchk; simp at hchk
    | some cert => rw [hd] at hchk; exact checkCert_sound hchk
  · intro hprov
    obtain ⟨n, hn⟩ := checkCert_complete hprov
    exact ⟨n, by simpa [p] using hn, fun {m} _ => trivial⟩

end C14H4R1H1

namespace C14Ge4H4R1H2

open Turing Turing.BusyBeaver

/- ## Section 1: Fixed Universal Diagonal Program in `ToPartrec.Code` -/

private def diag (n : ℕ) : Part ℕ :=
  (Nat.Partrec.Code.ofNatCode n).eval n

private lemma partrec_diag : Partrec diag :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) Computable.id

private lemma exists_univCode :
    ∃ c : Turing.ToPartrec.Code, ∀ n : ℕ, (c.eval [n]).Dom ↔ (diag n).Dom := by
  have h1 : Nat.Partrec' (fun v : List.Vector ℕ 1 => diag v.head) :=
    Nat.Partrec'.part_iff₁.mpr partrec_diag
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code h1
  refine ⟨c, fun n => ?_⟩
  have hn := hc ⟨[n], rfl⟩
  change c.eval [n] = pure <$> diag n at hn
  rw [hn]
  rfl

private noncomputable def univCode : Turing.ToPartrec.Code :=
  exists_univCode.choose

private lemma univCode_dom (n : ℕ) :
    (univCode.eval [n]).Dom ↔ (diag n).Dom :=
  exists_univCode.choose_spec n

/- ## Section 2: Compile Fixed `univCode` to a Finite `TM0` Machine over `Bool` -/

private instance instFintypeK' : Fintype Turing.PartrecToTM2.K' :=
  ⟨{.main, .rev, .aux, .stack}, fun x => by cases x <;> simp⟩

/-- Wrapper around `PartrecToTM2.Λ'` whose `Inhabited` instance points to the initial state of
`univCode`, avoiding typeclass diamonds with `PartrecToTM2.Λ'.instInhabited`. -/
private def Λ2 : Type := Turing.PartrecToTM2.Λ'

private noncomputable instance instInhabitedΛ2 : Inhabited Λ2 :=
  ⟨Turing.PartrecToTM2.trNormal univCode .halt⟩

private abbrev Γ2 (_ : Turing.PartrecToTM2.K') : Type := Turing.PartrecToTM2.Γ'

private def M2 : Λ2 → Turing.TM2.Stmt Γ2 Λ2 (Option Turing.PartrecToTM2.Γ') :=
  Turing.PartrecToTM2.tr

private noncomputable def S2 : Finset Λ2 :=
  Turing.PartrecToTM2.codeSupp univCode .halt

private lemma hS2 : Turing.TM2.Supports M2 S2 :=
  Turing.PartrecToTM2.tr_supports univCode .halt

private lemma M2_init_eq (n : ℕ) :
    (Turing.TM2.init (Γ := Γ2) (Λ := Λ2) (σ := Option Turing.PartrecToTM2.Γ')
      .main (Turing.PartrecToTM2.trList [n])) =
    Turing.PartrecToTM2.init univCode [n] := by
  simp only [Turing.TM2.init, Turing.PartrecToTM2.init]
  congr 1
  funext k
  cases k <;> rfl

private lemma M2_eval_dom (n : ℕ) :
    (Turing.TM2.eval M2 .main (Turing.PartrecToTM2.trList [n])).Dom ↔ (diag n).Dom := by
  have h1 : (Turing.TM2.eval M2 .main (Turing.PartrecToTM2.trList [n])).Dom ↔
      (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init univCode [n])).Dom := by
    unfold Turing.TM2.eval
    rw [M2_init_eq n]
    rfl
  rw [h1, Turing.PartrecToTM2.tr_eval univCode [n]]
  exact univCode_dom n

private abbrev Γ1 : Type := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' Γ2
private abbrev Λ1 : Type :=
  Turing.TM2to1.Λ' Turing.PartrecToTM2.K' Γ2 Λ2 (Option Turing.PartrecToTM2.Γ')

private def M1 : Λ1 → Turing.TM1.Stmt Γ1 Λ1 (Option Turing.PartrecToTM2.Γ') :=
  Turing.TM2to1.tr M2

private noncomputable def S1 : Finset Λ1 :=
  Turing.TM2to1.trSupp M2 S2

private lemma hS1 : Turing.TM1.Supports M1 S1 :=
  Turing.TM2to1.tr_supports M2 hS2

private lemma M1_eval_dom (n : ℕ) :
    (Turing.TM1.eval M1
      (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList [n]))).Dom ↔ (diag n).Dom :=
  (Turing.TM2to1.tr_eval_dom M2 .main (Turing.PartrecToTM2.trList [n])).trans (M2_eval_dom n)

private lemma exists_enc1 :
    ∃ (d : ℕ) (enc : Γ1 → List.Vector Bool d) (dec₁ : List.Vector Bool d → Γ1),
      enc default = List.Vector.replicate d false ∧ ∀ a, dec₁ (enc a) = a :=
  Turing.TM1to1.exists_enc_dec

private noncomputable def d1 : ℕ := exists_enc1.choose
private noncomputable def enc1 : Γ1 → List.Vector Bool d1 := exists_enc1.choose_spec.choose
private noncomputable def dec1 : List.Vector Bool d1 → Γ1 :=
  exists_enc1.choose_spec.choose_spec.choose
private lemma enc1_zero : enc1 default = List.Vector.replicate d1 false :=
  exists_enc1.choose_spec.choose_spec.choose_spec.1
private lemma enc1_dec1 : ∀ a : Γ1, dec1 (enc1 a) = a :=
  exists_enc1.choose_spec.choose_spec.choose_spec.2

private abbrev Λ1b : Type := Turing.TM1to1.Λ' Γ1 Λ1 (Option Turing.PartrecToTM2.Γ')

private noncomputable def M1b : Λ1b → Turing.TM1.Stmt Bool Λ1b (Option Turing.PartrecToTM2.Γ') :=
  Turing.TM1to1.tr enc1 dec1 M1

private noncomputable def S1b : Finset Λ1b :=
  Turing.TM1to1.trSupp M1 S1

private lemma hS1b : Turing.TM1.Supports M1b S1b :=
  Turing.TM1to1.tr_supports enc1 dec1 M1 hS1

private lemma M1b_eval_dom (L : List Γ1) :
    (Turing.TM1.eval M1b (L.flatMap fun x => (enc1 x).toList)).Dom ↔
    (Turing.TM1.eval M1 L).Dom := by
  have hinit : Turing.TM1to1.trCfg enc1 enc1_zero
      (Turing.TM1.init (Γ := Γ1) (Λ := Λ1) (σ := Option Turing.PartrecToTM2.Γ') L) =
      Turing.TM1.init (Γ := Bool) (Λ := Λ1b) (σ := Option Turing.PartrecToTM2.Γ')
        (L.flatMap fun x => (enc1 x).toList) := by
    simp only [Turing.TM1to1.trCfg, Turing.TM1.init, Option.map_some]
    congr 1
    simp only [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.TM1to1.trTape_mk', Turing.TM1to1.trTape',
      Turing.ListBlank.flatMap_mk, List.flatMap_nil]
  have hresp := Turing.TM1to1.tr_respects dec1 M1 (enc0 := enc1_zero) enc1_dec1
  exact StateTransition.tr_eval_dom hresp hinit

private abbrev Λ0 : Type := Turing.TM1to0.Λ' M1b

private noncomputable def M0 : Turing.TM0.Machine Bool Λ0 :=
  Turing.TM1to0.tr M1b

private noncomputable def S0 : Finset Λ0 :=
  Turing.TM1to0.trStmts M1b S1b

private lemma hS0 : Turing.TM0.Supports M0 (S0 : Set Λ0) :=
  Turing.TM1to0.tr_supports M1b hS1b

private lemma M0_eval_dom (L : List Bool) :
    (Turing.TM0.eval M0 L).Dom ↔ (Turing.TM1.eval M1b L).Dom := by
  unfold M0
  rw [Turing.TM1to0.tr_eval M1b L]

private noncomputable def K_st : ℕ := S0.card - 1

private lemma S0_card_eq : S0.card = K_st + 1 := by
  have hpos : 0 < S0.card := Finset.card_pos.mpr ⟨default, hS0.1⟩
  dsimp only [K_st]
  omega

private noncomputable def eS0 : {x : Λ0 // x ∈ S0} ≃ Fin (K_st + 1) :=
  let e1 : {x : Λ0 // x ∈ S0} ≃ Fin (K_st + 1) := S0.equivFin.trans (finCongr S0_card_eq)
  e1.trans (Equiv.swap (e1 ⟨default, hS0.1⟩) 0)

private lemma eS0_default : eS0 ⟨default, hS0.1⟩ = 0 := by
  dsimp only [eS0, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

open scoped Classical in
private noncomputable def g1S0 : Turing.PointedMap Λ0 (Fin (K_st + 1)) :=
  ⟨fun q => if h : q ∈ S0 then eS0 ⟨q, h⟩ else 0, by
    change (if h : default ∈ S0 then eS0 ⟨default, h⟩ else 0) = 0
    rw [dif_pos (Finset.mem_coe.mp hS0.1), eS0_default]⟩

private noncomputable def g2S0 : Fin (K_st + 1) → Λ0 :=
  fun i => (eS0.symm i).val

private def idPM : Turing.PointedMap Bool Bool := ⟨id, rfl⟩

private noncomputable def M_fin : Turing.TM0.Machine Bool (Fin (K_st + 1)) :=
  M0.map idPM idPM g1S0 g2S0

open scoped Classical in
private lemma M_fin_eval_dom (L : List Bool) :
    (Turing.TM0.eval M_fin L).Dom ↔ (Turing.TM0.eval M0 L).Dom := by
  have hg21 : ∀ q ∈ (S0 : Set Λ0), g2S0 (g1S0 q) = q := by
    intro q hq
    change (eS0.symm (if h : q ∈ S0 then eS0 ⟨q, h⟩ else 0)).val = q
    rw [dif_pos (Finset.mem_coe.mp hq), Equiv.symm_apply_apply]
  have hresp := M0.map_respects idPM idPM g1S0 g2S0 hS0 (fun _ => rfl) hg21
  have hinit : (Turing.TM0.init (Γ := Bool) (Λ := Λ0) L).q ∈ (S0 : Set Λ0) ∧
      Turing.TM0.Cfg.map idPM g1S0 (Turing.TM0.init L) = Turing.TM0.init L := by
    refine ⟨hS0.1, ?_⟩
    rw [Turing.TM0.map_init idPM g1S0 L]
    simp [idPM]
  exact StateTransition.tr_eval_dom hresp hinit

/- ## Section 3: Primitive Recursive Encoded Input Tape `inputBits` -/

private def natBits (n : ℕ) : List Bool :=
  if h : n = 0 then [] else (n % 2 == 1) :: natBits (n / 2)

private lemma natBits_zero : natBits 0 = [] := by
  rw [natBits]; simp

private lemma natBits_pos {n : ℕ} (hn : n ≠ 0) :
    natBits n = (n % 2 == 1) :: natBits (n / 2) := by
  rw [natBits, dif_neg hn]

private lemma primrec_natBits : Primrec natBits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ L =>
    let n := L.length
    if n = 0 then some []
    else (L[n / 2]?).map fun tl => (n % 2 == 1) :: tl
  have hg : Primrec₂ g := by
    dsimp only [g]
    have hlen : Primrec (fun p : Unit × List (List Bool) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const (some [])) ?_
    have hget : Primrec (fun p : Unit × List (List Bool) => p.2[p.2.length / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp hlen (Primrec.const 2))
    have hbit : Primrec (fun p : Unit × List (List Bool) => p.2.length % 2 == 1) :=
      Primrec.beq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1)
    exact Primrec.option_map hget (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd).to₂
  have hrec : Primrec₂ (fun (_ : Unit) (n : ℕ) => natBits n) :=
    Primrec.nat_strong_rec (fun _ n => natBits n) hg fun _ n => by
      dsimp only [g]
      rw [List.length_map, List.length_range]
      by_cases hn : n = 0
      · subst hn; simp [natBits_zero]
      · rw [if_neg hn, natBits_pos hn]
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        simp [hlt]
  exact hrec.comp (Primrec.const ()) Primrec.id

private lemma trPosNum_eq (p : PosNum) :
    Turing.PartrecToTM2.trPosNum p =
      (natBits (p : ℕ)).map (fun b => bif b then .bit1 else .bit0) := by
  induction p with
  | one =>
    have h1 : (PosNum.one : ℕ) = 1 := rfl
    rw [h1, natBits_pos (by decide), natBits_zero]
    rfl
  | bit0 p ih =>
    have hp : 0 < (p : ℕ) := PosNum.cast_pos p
    have hval : (p.bit0 : ℕ) = 2 * (p : ℕ) := by simp [two_mul]
    rw [hval, natBits_pos (by omega)]
    have hmod : (2 * (p : ℕ)) % 2 = 0 := by omega
    have hdiv : (2 * (p : ℕ)) / 2 = (p : ℕ) := by omega
    rw [hmod, hdiv]
    simp [Turing.PartrecToTM2.trPosNum, ih]
  | bit1 p ih =>
    have hval : (p.bit1 : ℕ) = 2 * (p : ℕ) + 1 := by simp [two_mul]
    rw [hval, natBits_pos (by omega)]
    have hmod : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
    rw [hmod, hdiv]
    simp [Turing.PartrecToTM2.trPosNum, ih]

private lemma trNat_eq (n : ℕ) :
    Turing.PartrecToTM2.trNat n =
      (natBits n).map (fun b => bif b then .bit1 else .bit0) := by
  unfold Turing.PartrecToTM2.trNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  conv_rhs => rw [← hcast]
  cases m : (n : Num) with
  | zero =>
    change Turing.PartrecToTM2.trNum .zero =
      (natBits 0).map (fun b => bif b then .bit1 else .bit0)
    rw [natBits_zero]
    rfl
  | pos p =>
    exact trPosNum_eq p

private def cHead : Γ1 := (true, Function.update (fun _ => none) .main (some .cons))
private def cBit0 : Γ1 := (false, Function.update (fun _ => none) .main (some .bit0))
private def cBit1 : Γ1 := (false, Function.update (fun _ => none) .main (some .bit1))

private noncomputable def headBits : List Bool := (enc1 cHead).toList
private noncomputable def bit0Bits : List Bool := (enc1 cBit0).toList
private noncomputable def bit1Bits : List Bool := (enc1 cBit1).toList

private noncomputable def inputBits (n : ℕ) : List Bool :=
  headBits ++ (natBits n).reverse.flatMap (fun b => bif b then bit1Bits else bit0Bits)

private def mkCell (a : Turing.PartrecToTM2.Γ') : Γ1 :=
  (false, Function.update (fun _ => none) .main (some a))

private lemma trInit_append_cons (L : List Turing.PartrecToTM2.Γ') :
    Turing.TM2to1.trInit (Γ := Γ2) .main (L ++ [.cons]) =
      cHead :: L.reverse.map mkCell := by
  unfold Turing.TM2to1.trInit cHead mkCell
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  rfl

private lemma inputBits_eq (n : ℕ) :
    inputBits n =
      (Turing.TM2to1.trInit .main (Turing.PartrecToTM2.trList [n])).flatMap
        (fun x => (enc1 x).toList) := by
  have hlist : Turing.PartrecToTM2.trList [n] =
      Turing.PartrecToTM2.trNat n ++ [.cons] := by
    simp [Turing.PartrecToTM2.trList]
  rw [hlist, trInit_append_cons, List.flatMap_cons, trNat_eq n, List.map_reverse,
    List.map_map, ← List.map_reverse, List.flatMap_map]
  simp only [inputBits, headBits, bit0Bits, bit1Bits, cBit0, cBit1]
  congr 1
  refine List.flatMap_congr fun b _ => ?_
  cases b <;> rfl

private lemma primrec_inputBits : Primrec inputBits :=
  Primrec.list_append.comp (Primrec.const headBits)
    (Primrec.list_flatMap (Primrec.list_reverse.comp primrec_natBits)
      ((Primrec.cond Primrec.id (Primrec.const bit1Bits) (Primrec.const bit0Bits)).comp
        Primrec.snd).to₂)

private lemma M_fin_inputBits_dom (n : ℕ) :
    (Turing.TM0.eval M_fin (inputBits n)).Dom ↔ (diag n).Dom := by
  rw [M_fin_eval_dom, M0_eval_dom, inputBits_eq, M1b_eval_dom, M1_eval_dom]

/- ## Section 4: Convert `TM0` over `Bool` to Busy Beaver Machine over `Fin 2` -/

private def b2f : Turing.PointedMap Bool (Fin 2) :=
  ⟨fun b => if b then 1 else 0, rfl⟩

private def f2b : Turing.PointedMap (Fin 2) Bool :=
  ⟨fun a => a.val == 1, rfl⟩

private lemma f2b_b2f (b : Bool) : f2b (b2f b) = b := by
  cases b <;> rfl

private noncomputable def M_st : ℕ := 2 * K_st + 1

private def tm0ToBB {K : ℕ} (M : Turing.TM0.Machine Bool (Fin (K + 1))) :
    BusyBeaver.Machine (Fin 2) (Fin (2 * K + 1 + 1)) :=
  fun q a =>
    if hq : q.val < K + 1 then
      match M ⟨q.val, hq⟩ (f2b a) with
      | none => none
      | some (q', .move d) =>
        some (some ⟨q'.val, by omega⟩, Stmt.write a d)
      | some (q', .write c) =>
        some (some ⟨(K + 1) + q'.val, by omega⟩, Stmt.write (b2f c) .right)
    else
      some (some ⟨q.val - (K + 1), by omega⟩, Stmt.write a .left)

private def trCfgBB {K : ℕ} :
    Turing.TM0.Cfg Bool (Fin (K + 1)) → BusyBeaver.Cfg (Fin 2) (Fin (2 * K + 1 + 1))
  | ⟨q, T⟩ => ⟨some ⟨q.val, by omega⟩, T.map b2f⟩

private lemma tm0ToBB_respects {K : ℕ} (M : Turing.TM0.Machine Bool (Fin (K + 1))) :
    StateTransition.Respects (Turing.TM0.step M) (BusyBeaver.Machine.step (tm0ToBB M))
      (fun c₁ c₂ => trCfgBB c₁ = c₂) := by
  rw [StateTransition.fun_respects]
  rintro ⟨q, T⟩
  simp only [Turing.TM0.step, trCfgBB]
  have hhead : f2b (T.map b2f).head = T.head := by
    rw [Turing.Tape.map_fst, f2b_b2f]
  cases hM : M q T.head with
  | none =>
    simp only [StateTransition.FRespects, Option.map_none, BusyBeaver.Machine.step, tm0ToBB,
      dif_pos q.isLt, hhead, hM]
  | some out =>
    rcases out with ⟨q', st⟩
    cases st with
    | move d =>
      simp only [StateTransition.FRespects, Option.map_some]
      refine Relation.TransGen.single ?_
      change BusyBeaver.Machine.step (tm0ToBB M) ⟨some ⟨q.val, _⟩, T.map b2f⟩ =
        some ⟨some ⟨q'.val, _⟩, (T.move d).map b2f⟩
      simp only [BusyBeaver.Machine.step, tm0ToBB, dif_pos q.isLt, hhead, hM, Option.map_some]
      rw [Turing.Tape.write_self, Turing.Tape.map_move]
    | write c =>
      simp only [StateTransition.FRespects, Option.map_some]
      let mid : BusyBeaver.Cfg (Fin 2) (Fin (2 * K + 1 + 1)) :=
        ⟨some ⟨(K + 1) + q'.val, by omega⟩, ((T.map b2f).write (b2f c)).move .right⟩
      have h1 : mid ∈ BusyBeaver.Machine.step (tm0ToBB M) ⟨some ⟨q.val, by omega⟩, T.map b2f⟩ := by
        change BusyBeaver.Machine.step (tm0ToBB M) ⟨some ⟨q.val, _⟩, T.map b2f⟩ = some mid
        simp only [BusyBeaver.Machine.step, tm0ToBB, dif_pos q.isLt, hhead, hM, Option.map_some, mid]
      have hnotlt : ¬ ((K + 1) + q'.val < K + 1) := by omega
      have hsub : (K + 1) + q'.val - (K + 1) = q'.val := by omega
      have h2 : trCfgBB ⟨q', T.write c⟩ ∈ BusyBeaver.Machine.step (tm0ToBB M) mid := by
        change BusyBeaver.Machine.step (tm0ToBB M) mid = some ⟨some ⟨q'.val, _⟩, (T.write c).map b2f⟩
        simp only [BusyBeaver.Machine.step, tm0ToBB, mid, dif_neg hnotlt, Option.map_some]
        congr 1
        refine BusyBeaver.Cfg.ext ?_ ?_
        · simp [hsub]
        · rw [Turing.Tape.write_self, Turing.Tape.move_right_left, Turing.Tape.map_write]
      exact Relation.TransGen.head h1 (Relation.TransGen.single h2)

private lemma tm0ToBB_eval_dom {K : ℕ} (M : Turing.TM0.Machine Bool (Fin (K + 1)))
    (L : List Bool) :
    ((tm0ToBB M).eval (L.map b2f)).Dom ↔ (Turing.TM0.eval M L).Dom := by
  have hinit : trCfgBB (Turing.TM0.init (Γ := Bool) (Λ := Fin (K + 1)) L) =
      BusyBeaver.Machine.init (L.map b2f) := by
    simp only [trCfgBB, Turing.TM0.init, BusyBeaver.Machine.init, Turing.Tape.map_mk₁]
    rfl
  exact StateTransition.tr_eval_dom (tm0ToBB_respects M) hinit

private noncomputable def BB_univ : BusyBeaver.Machine (Fin 2) (Fin (M_st + 1)) :=
  tm0ToBB M_fin

private lemma BB_univ_inputBits_dom (n : ℕ) :
    (BB_univ.eval ((inputBits n).map b2f)).Dom ↔ (diag n).Dom :=
  (tm0ToBB_eval_dom M_fin (inputBits n)).trans (M_fin_inputBits_dom n)

/- ## Section 5: Prepend Input Bitstring `lbs` to a Busy Beaver Machine -/

private def prependBB {m : ℕ} (lbs : List Bool) (B : BusyBeaver.Machine (Fin 2) (Fin (m + 1))) :
    BusyBeaver.Machine (Fin 2) (Fin (lbs.length + m + 1 + 1)) :=
  fun q a =>
    if h1 : q.val < lbs.length then
      some (some ⟨q.val + 1, by omega⟩, Stmt.write (b2f (lbs.getD (lbs.length - 1 - q.val) false)) .left)
    else if h2 : q.val = lbs.length then
      some (some ⟨lbs.length + 1, by omega⟩, Stmt.write 0 .right)
    else
      match B ⟨q.val - (lbs.length + 1), by omega⟩ a with
      | none => none
      | some (qOpt, st) =>
        some (qOpt.map (fun q' => ⟨lbs.length + 1 + q'.val, by omega⟩), st)

private lemma listBlank_cons_zero_default :
    (Turing.ListBlank.cons (0 : Fin 2) default) = default := by
  refine Turing.ListBlank.ext fun i => ?_
  cases i <;> rfl

private lemma listBlank_mk_zero :
    Turing.ListBlank.mk [(0 : Fin 2)] = default := by
  change Turing.ListBlank.cons (0 : Fin 2) (Turing.ListBlank.mk []) = default
  exact listBlank_cons_zero_default

private lemma prependBB_reaches_stage {m : ℕ} (lbs : List Bool)
    (B : BusyBeaver.Machine (Fin 2) (Fin (m + 1))) :
    ∀ i (hi : i ≤ lbs.length),
      StateTransition.Reaches (prependBB lbs B).step (BusyBeaver.Machine.init [])
        ⟨some ⟨i, by omega⟩,
          Turing.Tape.mk' default
            (Turing.ListBlank.mk (0 :: (lbs.drop (lbs.length - i)).map b2f))⟩ := by
  intro i hi
  induction i with
  | zero =>
    have hdrop : lbs.drop (lbs.length - 0) = [] := by simp
    have hcfg : (⟨some ⟨0, by omega⟩,
        Turing.Tape.mk' default
          (Turing.ListBlank.mk (0 :: (lbs.drop (lbs.length - 0)).map b2f))⟩ :
        BusyBeaver.Cfg (Fin 2) (Fin (lbs.length + m + 1 + 1))) =
        BusyBeaver.Machine.init [] := by
      refine BusyBeaver.Cfg.ext rfl ?_
      rw [hdrop, List.map_nil, listBlank_mk_zero]
      rfl
    rw [hcfg]
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    have hi_lt : i < lbs.length := by omega
    have hprev := ih (by omega)
    refine hprev.tail ?_
    change (prependBB lbs B).step
        ⟨some ⟨i, by omega⟩,
          Turing.Tape.mk' default
            (Turing.ListBlank.mk (0 :: (lbs.drop (lbs.length - i)).map b2f))⟩ =
      some ⟨some ⟨i + 1, by omega⟩,
        Turing.Tape.mk' default
          (Turing.ListBlank.mk (0 :: (lbs.drop (lbs.length - (i + 1))).map b2f))⟩
    simp only [BusyBeaver.Machine.step, prependBB, dif_pos hi_lt, Option.map_some]
    congr 1
    refine BusyBeaver.Cfg.ext rfl ?_
    have hidx : lbs.length - 1 - i < lbs.length := by omega
    have hget : lbs.getD (lbs.length - 1 - i) false = lbs[lbs.length - 1 - i] := by
      simp [List.getD_eq_getElem?_getD, hidx]
    have hdrop_eq : lbs[lbs.length - 1 - i] :: lbs.drop (lbs.length - i) =
        lbs.drop (lbs.length - (i + 1)) := by
      have hsucc : lbs.length - 1 - i + 1 = lbs.length - i := by omega
      have hsub : lbs.length - (i + 1) = lbs.length - 1 - i := by omega
      rw [hsub, ← hsucc, List.cons_getElem_drop_succ]
    have htail_def : (default : Turing.ListBlank (Fin 2)).tail = default := rfl
    have hhead_def : (default : Turing.ListBlank (Fin 2)).head = 0 := rfl
    rw [hget, Turing.Tape.write_mk', Turing.Tape.move_left_mk', htail_def, hhead_def,
      ← Turing.ListBlank.cons_mk, Turing.ListBlank.tail_cons,
      Turing.ListBlank.cons_mk, Turing.ListBlank.cons_mk, ← List.map_cons, hdrop_eq]

private def shiftCfg {m : ℕ} (lbs : List Bool) :
    BusyBeaver.Cfg (Fin 2) (Fin (m + 1)) →
      BusyBeaver.Cfg (Fin 2) (Fin (lbs.length + m + 1 + 1))
  | ⟨qOpt, T⟩ => ⟨qOpt.map (fun q => ⟨lbs.length + 1 + q.val, by omega⟩), T⟩

private lemma prependBB_reaches_start {m : ℕ} (lbs : List Bool)
    (B : BusyBeaver.Machine (Fin 2) (Fin (m + 1))) :
    StateTransition.Reaches (prependBB lbs B).step (BusyBeaver.Machine.init [])
      (shiftCfg lbs (BusyBeaver.Machine.init (lbs.map b2f))) := by
  have hstage := prependBB_reaches_stage lbs B lbs.length (le_refl _)
  refine hstage.tail ?_
  change (prependBB lbs B).step
      ⟨some ⟨lbs.length, by omega⟩,
        Turing.Tape.mk' default
          (Turing.ListBlank.mk (0 :: (lbs.drop (lbs.length - lbs.length)).map b2f))⟩ =
    some (shiftCfg lbs (BusyBeaver.Machine.init (lbs.map b2f)))
  have hnotlt : ¬ (lbs.length < lbs.length) := by omega
  simp only [BusyBeaver.Machine.step, prependBB, dif_neg hnotlt, dite_true, Option.map_some,
    shiftCfg, BusyBeaver.Machine.init]
  congr 1
  refine BusyBeaver.Cfg.ext ?_ ?_
  · simp
  · rw [Nat.sub_self, List.drop_zero, Turing.Tape.write_mk', Turing.Tape.move_right_mk',
      ← Turing.ListBlank.cons_mk, Turing.ListBlank.tail_cons, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons, listBlank_cons_zero_default]
    rfl

private lemma prependBB_respects_shift {m : ℕ} (lbs : List Bool)
    (B : BusyBeaver.Machine (Fin 2) (Fin (m + 1))) :
    StateTransition.Respects B.step (prependBB lbs B).step
      (fun c₁ c₂ => shiftCfg lbs c₁ = c₂) := by
  rw [StateTransition.fun_respects]
  rintro ⟨qOpt, T⟩
  cases qOpt with
  | none => rfl
  | some q =>
    simp only [BusyBeaver.Machine.step, shiftCfg, Option.map_some]
    have hnot1 : ¬ (lbs.length + 1 + q.val < lbs.length) := by omega
    have hnot2 : ¬ (lbs.length + 1 + q.val = lbs.length) := by omega
    have hsub : (⟨lbs.length + 1 + q.val - (lbs.length + 1), by omega⟩ : Fin (m + 1)) = q := by
      ext; dsimp only; omega
    cases hB : B q T.head with
    | none =>
      simp only [StateTransition.FRespects, Option.map_none, BusyBeaver.Machine.step, prependBB,
        dif_neg hnot1, dif_neg hnot2, hsub, hB]
    | some out =>
      rcases out with ⟨qNext, ⟨sym, d⟩⟩
      simp only [StateTransition.FRespects, Option.map_some]
      refine Relation.TransGen.single ?_
      change (prependBB lbs B).step ⟨some ⟨lbs.length + 1 + q.val, _⟩, T⟩ =
        some ⟨qNext.map (fun q' => ⟨lbs.length + 1 + q'.val, _⟩), (T.write sym).move d⟩
      simp only [BusyBeaver.Machine.step, prependBB, dif_neg hnot1, dif_neg hnot2, hsub, hB,
        Option.map_some]

private lemma prependBB_isHalting_iff {m : ℕ} (lbs : List Bool)
    (B : BusyBeaver.Machine (Fin 2) (Fin (m + 1))) :
    (prependBB lbs B).IsHalting ↔ (B.eval (lbs.map b2f)).Dom := by
  constructor
  · rintro ⟨h⟩
    have h1 : (StateTransition.eval (prependBB lbs B).step (BusyBeaver.Machine.init [])).Dom := h
    rw [StateTransition.reaches_eval (prependBB_reaches_start lbs B)] at h1
    exact (StateTransition.tr_eval_dom (prependBB_respects_shift lbs B) rfl).mp h1
  · intro h
    refine ⟨?_⟩
    change (StateTransition.eval (prependBB lbs B).step (BusyBeaver.Machine.init [])).Dom
    rw [StateTransition.reaches_eval (prependBB_reaches_start lbs B)]
    exact (StateTransition.tr_eval_dom (prependBB_respects_shift lbs B) rfl).mpr h

/- ## Section 6: Base-`B` Table Encoder `compile` and `Primrec compile` -/

private def decAux (m t : ℕ) : BusyBeaver.Machine (Fin 2) (Fin (m + 1)) :=
  let B := 4 * (m + 2) + 1
  fun q a =>
    let v := (t / B ^ (2 * q.val + a.val)) % B
    if v = 0 then none
    else
      let w := v - 1
      let s := w / 4
      let b : Fin 2 := ⟨(w / 2) % 2, Nat.mod_lt _ (by decide)⟩
      let d : Dir := if w % 2 = 0 then .left else .right
      some (if h : s < m + 1 then some ⟨s, h⟩ else none, Stmt.write b d)

private def dec (c : ℕ) : (m : ℕ) × BusyBeaver.Machine (Fin 2) (Fin (m + 1)) :=
  ⟨(Nat.unpair c).1, decAux (Nat.unpair c).1 (Nat.unpair c).2⟩

private lemma isHalting_of_sigma_eq
    {p q : (m : ℕ) × BusyBeaver.Machine (Fin 2) (Fin (m + 1))} (h : p = q) :
    p.2.IsHalting ↔ q.2.IsHalting := by
  subst h; rfl

private def polySum (B : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => polySum B d k + d k * B ^ k

private lemma polySum_lt {B : ℕ} (d : ℕ → ℕ) :
    ∀ k, (∀ j < k, d j < B) → polySum B d k < B ^ k := by
  intro k
  induction k with
  | zero =>
    intro _; simp [polySum]
  | succ k ih =>
    intro hd
    have h1 : polySum B d k < B ^ k := ih (fun j hj => hd j (by omega))
    have h2 : d k < B := hd k (Nat.lt_succ_self k)
    have h3 : (d k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) h2
    calc
      polySum B d (k + 1) = polySum B d k + d k * B ^ k := rfl
      _ < B ^ k + d k * B ^ k := Nat.add_lt_add_right h1 _
      _ = (d k + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := h3
      _ = B ^ (k + 1) := by rw [Nat.pow_succ, mul_comm]

private lemma polySum_div_mod {B : ℕ} (hB : 0 < B) (d : ℕ → ℕ) :
    ∀ k, (∀ j < k, d j < B) → ∀ i < k, (polySum B d k / B ^ i) % B = d i := by
  intro k
  induction k with
  | zero =>
    intro _ i hi; omega
  | succ k ih =>
    intro hd i hi
    have hlt_k : ∀ j < k, d j < B := fun j hj => hd j (by omega)
    have hdk : d k < B := hd k (Nat.lt_succ_self k)
    by_cases hik : i = k
    · subst hik
      have hpos : 0 < B ^ i := Nat.pow_pos hB
      have hsum_lt : polySum B d i < B ^ i := polySum_lt d i hlt_k
      change ((polySum B d i + d i * B ^ i) / B ^ i) % B = d i
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hsum_lt, zero_add, Nat.mod_eq_of_lt hdk]
    · have hi_lt : i < k := by omega
      have hpos : 0 < B ^ i := Nat.pow_pos hB
      have hpow : B ^ k = (B * B ^ (k - i - 1)) * B ^ i := by
        have hexp : 1 + (k - i - 1) + i = k := by omega
        calc
          B ^ k = B ^ (1 + (k - i - 1) + i) := by rw [hexp]
          _ = B ^ (1 + (k - i - 1)) * B ^ i := by rw [Nat.pow_add]
          _ = (B * B ^ (k - i - 1)) * B ^ i := by rw [Nat.pow_add, Nat.pow_one]
      change ((polySum B d k + d k * B ^ k) / B ^ i) % B = d i
      rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ hpos]
      have hmulB : d k * (B * B ^ (k - i - 1)) = (d k * B ^ (k - i - 1)) * B := by ring
      rw [hmulB, Nat.add_mul_mod_self_right]
      exact ih hlt_k i hi_lt

private noncomputable def univBaseDigit (j : ℕ) : ℕ :=
  if hq : j / 2 < M_st + 1 then
    match BB_univ ⟨j / 2, hq⟩ ⟨j % 2, Nat.mod_lt _ (by decide)⟩ with
    | none => 0
    | some (qOpt, ⟨b, d⟩) =>
      let s0 := match qOpt with
        | some q' => 1 + q'.val
        | none => M_st + 2
      let dBit := match d with
        | .left => 0
        | .right => 1
      1 + 4 * s0 + 2 * b.val + dBit
  else 0

private noncomputable def univTable : List ℕ :=
  (List.range (2 * (M_st + 1))).map univBaseDigit

private noncomputable def digitOf (lbs : List Bool) (idx : ℕ) : ℕ :=
  let r := lbs.length
  let q := idx / 2
  if q < r then
    let b := if lbs.getD (r - 1 - q) false then 1 else 0
    1 + 4 * (q + 1) + 2 * b
  else if q = r then
    4 * (r + 1) + 2
  else
    let base := univTable.getD (idx - 2 * (r + 1)) 0
    if base = 0 then 0 else base + 4 * r

private noncomputable def compileList (lbs : List Bool) : ℕ :=
  let r := lbs.length
  let m := r + M_st + 1
  let B := 4 * (m + 2) + 1
  Nat.pair m (polySum B (digitOf lbs) (2 * (m + 1)))

private noncomputable def compile (n : ℕ) : ℕ :=
  compileList (inputBits n)

private lemma digitOf_lt (lbs : List Bool) {idx : ℕ}
    (hidx : idx < 2 * (lbs.length + M_st + 1 + 1)) :
    digitOf lbs idx < 4 * (lbs.length + M_st + 1 + 2) + 1 := by
  dsimp only [digitOf]
  by_cases h1 : idx / 2 < lbs.length
  · rw [if_pos h1]
    cases lbs.getD (lbs.length - 1 - idx / 2) false <;> simp <;> omega
  · rw [if_neg h1]
    by_cases h2 : idx / 2 = lbs.length
    · rw [if_pos h2]; omega
    · rw [if_neg h2]
      by_cases h3 : univTable.getD (idx - 2 * (lbs.length + 1)) 0 = 0
      · rw [if_pos h3]; omega
      · rw [if_neg h3]
        have hj : idx - 2 * (lbs.length + 1) < 2 * (M_st + 1) := by omega
        have hget : univTable.getD (idx - 2 * (lbs.length + 1)) 0 =
            univBaseDigit (idx - 2 * (lbs.length + 1)) := by
          simp [univTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
        rw [hget]
        unfold univBaseDigit
        have hq : (idx - 2 * (lbs.length + 1)) / 2 < M_st + 1 := by omega
        rw [dif_pos hq]
        cases htr : BB_univ ⟨(idx - 2 * (lbs.length + 1)) / 2, hq⟩
            ⟨(idx - 2 * (lbs.length + 1)) % 2, Nat.mod_lt _ (by decide)⟩ with
        | none => dsimp only; omega
        | some out =>
          rcases out with ⟨qOpt, ⟨b, d⟩⟩
          have hb : b.val < 2 := b.isLt
          cases qOpt with
          | none => cases d <;> dsimp only <;> omega
          | some q' =>
            have hq' : q'.val < M_st + 1 := q'.isLt
            cases d <;> dsimp only <;> omega

private def decodeDigit (m v : ℕ) : Option (Option (Fin (m + 1)) × BusyBeaver.Stmt (Fin 2)) :=
  if v = 0 then none
  else
    let w := v - 1
    let s := w / 4
    let b : Fin 2 := ⟨(w / 2) % 2, Nat.mod_lt _ (by decide)⟩
    let d : Dir := if w % 2 = 0 then .left else .right
    some (if h : s < m + 1 then some ⟨s, h⟩ else none, Stmt.write b d)

private lemma decodeDigit_eq {m : ℕ} {qOpt : Option (Fin (m + 1))} {b : Fin 2} {d : Dir} :
    let s := match qOpt with | some q' => q'.val | none => m + 1
    let dBit := match d with | .left => 0 | .right => 1
    decodeDigit m (1 + 4 * s + 2 * b.val + dBit) = some (qOpt, Stmt.write b d) := by
  intro s dBit
  let v := 1 + 4 * s + 2 * b.val + dBit
  have hb : b.val < 2 := b.isLt
  have hdBit : dBit < 2 := by dsimp only [dBit]; cases d <;> decide
  have hv_ne : v ≠ 0 := by dsimp only [v]; omega
  have hs_div : (v - 1) / 4 = s := by dsimp only [v]; omega
  have hb_eq : (⟨((v - 1) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b := by
    ext; dsimp only [v]; omega
  have hd_eq : (if (v - 1) % 2 = 0 then Dir.left else Dir.right) = d := by
    cases d
    · have h0 : (v - 1) % 2 = 0 := by dsimp only [v, dBit]; omega
      rw [if_pos h0]
    · have h1 : (v - 1) % 2 ≠ 0 := by dsimp only [v, dBit]; omega
      rw [if_neg h1]
  have hq_eq : (if h : (v - 1) / 4 < m + 1 then some ⟨(v - 1) / 4, h⟩ else none) = qOpt := by
    cases qOpt with
    | none =>
      have hnot : ¬ ((v - 1) / 4 < m + 1) := by rw [hs_div]; dsimp only [s]; omega
      rw [dif_neg hnot]
    | some q' =>
      have hlt : (v - 1) / 4 < m + 1 := by rw [hs_div]; exact q'.isLt
      rw [dif_pos hlt]
      congr 1
      ext
      exact hs_div
  change decodeDigit m v = some (qOpt, Stmt.write b d)
  unfold decodeDigit
  rw [if_neg hv_ne]
  dsimp only
  rw [hq_eq, hb_eq, hd_eq]

private lemma decAux_compileList (lbs : List Bool) :
    decAux (lbs.length + M_st + 1)
      (polySum (4 * (lbs.length + M_st + 1 + 2) + 1) (digitOf lbs)
        (2 * (lbs.length + M_st + 1 + 1))) =
    prependBB lbs BB_univ := by
  funext q a
  let r := lbs.length
  let m := r + M_st + 1
  let B := 4 * (m + 2) + 1
  have hB : 0 < B := by dsimp only [B]; omega
  have hidx : 2 * q.val + a.val < 2 * (m + 1) := by
    have hq := q.isLt; have ha := a.isLt; dsimp only [m, r]; omega
  have hv :
      (polySum B (digitOf lbs) (2 * (m + 1)) / B ^ (2 * q.val + a.val)) % B =
      digitOf lbs (2 * q.val + a.val) :=
    polySum_div_mod hB (digitOf lbs) (2 * (m + 1)) (fun j hj => digitOf_lt lbs hj) _ hidx
  have hqdiv : (2 * q.val + a.val) / 2 = q.val := by have ha := a.isLt; omega
  change decodeDigit m
      ((polySum B (digitOf lbs) (2 * (m + 1)) / B ^ (2 * q.val + a.val)) % B) =
    prependBB lbs BB_univ q a
  rw [hv]
  dsimp only [digitOf, prependBB]
  rw [hqdiv]
  by_cases h1 : q.val < r
  · rw [if_pos h1, dif_pos h1]
    have hb : (if lbs.getD (r - 1 - q.val) false then 1 else 0) =
        (b2f (lbs.getD (r - 1 - q.val) false)).val := by
      cases lbs.getD (r - 1 - q.val) false <;> rfl
    rw [hb]
    simpa only [add_zero] using
      (@decodeDigit_eq m (some ⟨q.val + 1, by omega⟩)
        (b2f (lbs.getD (r - 1 - q.val) false)) .left)
  · rw [if_neg h1, dif_neg h1]
    by_cases h2 : q.val = r
    · rw [if_pos h2, dif_pos h2]
      have h42 : 4 * (r + 1) + 2 = 1 + 4 * (r + 1) + 2 * (0 : Fin 2).val + 1 := by
        simp only [Fin.val_zero]; omega
      rw [h42]
      exact @decodeDigit_eq m (some ⟨r + 1, by omega⟩) 0 .right
    · rw [if_neg h2, dif_neg h2]
      have hj_lt : 2 * q.val + a.val - 2 * (r + 1) < 2 * (M_st + 1) := by
        have hq := q.isLt; have ha := a.isLt; dsimp only [r] at *; omega
      have hget : univTable.getD (2 * q.val + a.val - 2 * (r + 1)) 0 =
          univBaseDigit (2 * q.val + a.val - 2 * (r + 1)) := by
        simp [univTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_lt]
      have hq_sub : (2 * q.val + a.val - 2 * (r + 1)) / 2 = q.val - (r + 1) := by
        have ha := a.isLt; omega
      have ha_sub : (2 * q.val + a.val - 2 * (r + 1)) % 2 = a.val := by
        have ha := a.isLt; omega
      have hq_lt : (2 * q.val + a.val - 2 * (r + 1)) / 2 < M_st + 1 := by omega
      have hfin_q : (⟨(2 * q.val + a.val - 2 * (r + 1)) / 2, hq_lt⟩ : Fin (M_st + 1)) =
          ⟨q.val - (r + 1), by omega⟩ := by ext; exact hq_sub
      have hfin_a : (⟨(2 * q.val + a.val - 2 * (r + 1)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
          a := by ext; exact ha_sub
      rw [hget]
      unfold univBaseDigit
      rw [dif_pos hq_lt, hfin_q, hfin_a]
      cases htr : BB_univ ⟨q.val - (r + 1), by omega⟩ a with
      | none => simp [decodeDigit]
      | some out =>
        rcases out with ⟨qOpt, ⟨b, d⟩⟩
        cases qOpt with
        | none =>
          cases d <;> dsimp only
          · rw [if_neg (by omega)]
            have heq : 1 + 4 * (M_st + 2) + 2 * b.val + 0 + 4 * r =
                1 + 4 * (m + 1) + 2 * b.val + 0 := by dsimp only [m, r]; omega
            rw [heq]
            exact @decodeDigit_eq m none b .left
          · rw [if_neg (by omega)]
            have heq : 1 + 4 * (M_st + 2) + 2 * b.val + 1 + 4 * r =
                1 + 4 * (m + 1) + 2 * b.val + 1 := by dsimp only [m, r]; omega
            rw [heq]
            exact @decodeDigit_eq m none b .right
        | some q' =>
          cases d <;> dsimp only
          · rw [if_neg (by omega)]
            have heq : 1 + 4 * (1 + q'.val) + 2 * b.val + 0 + 4 * r =
                1 + 4 * (r + 1 + q'.val) + 2 * b.val + 0 := by omega
            rw [heq]
            exact @decodeDigit_eq m (some ⟨r + 1 + q'.val, by omega⟩) b .left
          · rw [if_neg (by omega)]
            have heq : 1 + 4 * (1 + q'.val) + 2 * b.val + 1 + 4 * r =
                1 + 4 * (r + 1 + q'.val) + 2 * b.val + 1 := by omega
            rw [heq]
            exact @decodeDigit_eq m (some ⟨r + 1 + q'.val, by omega⟩) b .right

private lemma dec_compileList_eq (lbs : List Bool) :
    dec (compileList lbs) = ⟨lbs.length + M_st + 1, prependBB lbs BB_univ⟩ := by
  dsimp only [dec, compileList]
  rw [Nat.unpair_pair, decAux_compileList lbs]

private lemma dec_compile_isHalting_iff (n : ℕ) :
    (dec (compile n)).2.IsHalting ↔ (diag n).Dom := by
  rw [compile, isHalting_of_sigma_eq (dec_compileList_eq (inputBits n)),
    prependBB_isHalting_iff, BB_univ_inputBits_dom]

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun b k => by
      dsimp only
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, ← ih]

private lemma primrec_digitOf : Primrec₂ digitOf := by
  have hr : Primrec (fun p : List Bool × ℕ => p.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hq : Primrec (fun p : List Bool × ℕ => p.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hb : Primrec (fun p : List Bool × ℕ =>
      if p.1.getD (p.1.length - 1 - p.2 / 2) false then 1 else 0) :=
    Primrec.ite
      (Primrec.eq.comp
        ((Primrec.list_getD false).comp Primrec.fst
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp hr (Primrec.const 1)) hq))
        (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hbr1 : Primrec (fun p : List Bool × ℕ =>
      1 + 4 * (p.2 / 2 + 1) + 2 * (if p.1.getD (p.1.length - 1 - p.2 / 2) false then 1 else 0)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp hq (Primrec.const 1))))
      (Primrec.nat_mul.comp (Primrec.const 2) hb)
  have hbr2 : Primrec (fun p : List Bool × ℕ => 4 * (p.1.length + 1) + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp hr (Primrec.const 1)))
      (Primrec.const 2)
  have hbase : Primrec (fun p : List Bool × ℕ =>
      univTable.getD (p.2 - 2 * (p.1.length + 1)) 0) :=
    (Primrec.list_getD 0).comp (Primrec.const univTable)
      (Primrec.nat_sub.comp Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hr (Primrec.const 1))))
  have hbr3 : Primrec (fun p : List Bool × ℕ =>
      let base := univTable.getD (p.2 - 2 * (p.1.length + 1)) 0
      if base = 0 then 0 else base + 4 * p.1.length) :=
    Primrec.ite (Primrec.eq.comp hbase (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_add.comp hbase (Primrec.nat_mul.comp (Primrec.const 4) hr))
  refine (Primrec.ite (Primrec.nat_lt.comp hq hr) hbr1
    (Primrec.ite (Primrec.eq.comp hq hr) hbr2 hbr3)).of_eq ?_
  rintro ⟨lbs, idx⟩
  rfl

private lemma primrec_compileList : Primrec compileList := by
  have hr : Primrec (fun lbs : List Bool => lbs.length) := Primrec.list_length
  have hm : Primrec (fun lbs : List Bool => lbs.length + M_st + 1) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hr (Primrec.const M_st)) (Primrec.const 1)
  have hB : Primrec (fun lbs : List Bool => 4 * (lbs.length + M_st + 1 + 2) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp hm (Primrec.const 2)))
      (Primrec.const 1)
  have hK : Primrec (fun lbs : List Bool => 2 * (lbs.length + M_st + 1 + 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp hm (Primrec.const 1))
  have hstep : Primrec₂ (fun (lbs : List Bool) (p : ℕ × ℕ) =>
      p.2 + digitOf lbs p.1 * (4 * (lbs.length + M_st + 1 + 2) + 1) ^ p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_mul.comp
        (primrec_digitOf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (primrec_pow.comp (hB.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
  have hpoly : Primrec (fun lbs : List Bool =>
      polySum (4 * (lbs.length + M_st + 1 + 2) + 1) (digitOf lbs)
        (2 * (lbs.length + M_st + 1 + 1))) :=
    (Primrec.nat_rec' hK (Primrec.const 0) hstep).of_eq fun lbs => by
      dsimp only
      generalize 2 * (lbs.length + M_st + 1 + 1) = k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [polySum]
        rw [← ih]
  exact Primrec₂.natPair.comp hm hpoly

private lemma primrec_compile : Primrec compile :=
  primrec_compileList.comp primrec_inputBits

/- ## Section 7: Diagonal Contradiction -/

theorem main_proof :
    ∀ f : ℕ →. ℕ, Nat.Partrec f →
      (∀ c : ℕ, (f c).Dom → ¬ (C14H4R1H1.decMachine c).2.IsHalting) →
      ∃ c : ℕ, ¬ (C14H4R1H1.decMachine c).2.IsHalting ∧ ¬ (f c).Dom := by
  intro f hf hsound
  by_contra hnone
  push Not at hnone
  have hiff : ∀ c : ℕ, (f c).Dom ↔ ¬ (dec c).2.IsHalting :=
    fun c => ⟨hsound c, hnone c⟩
  let g : ℕ →. ℕ := fun n => f (compile n)
  have hg : Nat.Partrec g :=
    Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hf).comp primrec_compile.to_comp)
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 hg
  let n0 : ℕ := e.encodeCode
  have hdiag : diag n0 = g n0 := by
    dsimp only [diag, n0]
    have hof : Nat.Partrec.Code.ofNatCode e.encodeCode = e :=
      Denumerable.ofNat_encode e
    rw [hof, he]
  have h1 : (g n0).Dom ↔ (f (compile n0)).Dom := Iff.rfl
  have h2 : (f (compile n0)).Dom ↔ ¬ (dec (compile n0)).2.IsHalting := hiff (compile n0)
  have h3 : (dec (compile n0)).2.IsHalting ↔ (diag n0).Dom := dec_compile_isHalting_iff n0
  have h4 : (diag n0).Dom ↔ (g n0).Dom := by rw [hdiag]
  exact iff_not_self (h1.trans (h2.trans (not_congr (h3.trans h4))))

end C14Ge4H4R1H2

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_R3_H1_R1.H1 := by
  obtain ⟨f, hf, hiff⟩ := C14H4R1H1.partrec_enum
  have hsound : ∀ c : ℕ, (f c).Dom → ¬ (C14H4R1H1.decMachine c).2.IsHalting :=
    fun c hc hhalt => C14ZFSetFaithful.sound_nonhalt _ hhalt ((hiff c).mp hc)
  obtain ⟨c, hnh, hndom⟩ := C14Ge4H4R1H2.main_proof f hf hsound
  exact ⟨(Nat.unpair c).1 + 1, inferInstance, (C14H4R1H1.decMachine c).2,
    C14ZFSetFaithful.sound_halt _ hnh, fun hprov => hndom ((hiff c).mpr hprov)⟩
