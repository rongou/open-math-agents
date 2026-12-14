import OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction `Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1`

Reduces `OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1` (existence of a `𝗭𝗙`-definable cumulative,
continuous, `∈`-linear, transitive, upward-covering, `Def`-closed well-ordered hierarchy `L_α` with
stage well-orderings `R_α ∈ L` inside every normal model `(V, mem) ⊨ 𝗭𝗙`) to two completely
orthogonal pillars:

* `H1`: **Existence of an absolute one-step `Def`-closure & canonical well-ordering operator**
  `φOp : SetTheorySemisentence 4` (`(X, R) ↦ (Def(X), nextWO(X, R))`) — purely local / finite
  first-order definability and lexicographic end-extending well-ordering on a single transitive set
  `X`, absolute for transitive `𝗭𝗙` inner models (no ordinals, no transfinite recursion, no
  reflection).
* `H2`: **Inner-model `𝗭𝗙` closure** — any `𝗭𝗙`-definable cumulative, continuous, `∈`-linear,
  transitive, upward-covering, `Def`-closed hierarchy `φS` (without stage well-orderings) yields a
  transitive inner model `({x // P x}, mem|_P) ⊨ 𝗭𝗙`.

Inside `main` (with zero extra definitions), we prove full **transfinite recursion along von Neumann
ordinals `Ord`** in `(V, mem) ⊨ 𝗭𝗙`, construct `φS` (`∃ α ∈ Ord, X = L_α`), prove all five hierarchy
axioms (`Transitivity`, `∈`-Linearity, arbitrary `⋃`-Closure, Upward Covering, `Def`-Closure) and
stage well-orderedness `wo(L_α, R_α)` by transfinite induction, invoke `H2` to obtain `(P, ∈) ⊨ 𝗭𝗙`,
re-run the exact same transfinite recursion inside `(P, ∈) ⊨ 𝗭𝗙`, and prove `(L_α^P, R_α^P) = (L_α^V, R_α^V)`
via `Δ₀`-absoluteness of `Ord` and Clause-4 absoluteness of `φOp`, establishing `R_α ∈ P`.

Credits: this file is a port of `reductions/Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.lean`, built by
`@Narden91` (merged as PR 66660). The parent hypothesis here is word for word the same statement as
`Constant14.c14_le_20.R1.H1.R1.H1.R1.H1`; only the import and the namespace differ. The two
hypotheses are identical to the steps `H1`, `H2` of that file, so a proof of either ports directly.
-/

namespace OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/-- Existence of a `𝗭𝗙`-definable, transitive-`𝗭𝗙`-absolute one-step `Def`-closure and canonical
end-extending well-ordering operator `φOp : SetTheorySemisentence 4` (`(X, R) ↦ (Def(X), R⁺)`). -/
def H1 : Prop :=
  let ev (V : Type) (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  ∃ φOp : SetTheorySemisentence 4,
    ∀ (V : Type) (m : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
      let tr (X : V) := ∀ u v, m v X → m u v → m u X
      let lt (R a b : V) := ∃ q, m q R ∧ ev V m ![q, a, b] kpair.dfn
      let wo (X R : V) := (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ ev V m ![q, a, b] kpair.dfn) ∧
        (∀ a b, m a X → m b X → ¬ (lt R a b ∧ lt R b a)) ∧
        ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → lt R x y
      (∀ X R, ∃! p : V × V, ev V m ![X, R, p.1, p.2] φOp) ∧
      (∀ X R Y R', tr X → wo X R → ev V m ![X, R, Y, R'] φOp →
        (∀ u v, m u Y → m v u → m v X) ∧ wo Y R' ∧ (∀ q, m q R → m q R') ∧
        (∀ a b, m a X → m b Y → ¬ m b X → lt R' a b) ∧
        ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // m x X}),
          ∃ Z, m Z Y ∧ ∀ u, m u Z ↔ ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u, h⟩ :> p) ψ) ∧
      ∀ (P : V → Prop), (∀ x y, P y → m x y → P x) →
        let mP (a b : {x // P x}) := m a.1 b.1
        (∀ ψ ∈ 𝗭𝗙, ev {x // P x} mP Fin.elim0 ψ) →
        ∀ X R Y R' : {x // P x}, ev {x // P x} mP ![X, R, Y, R'] φOp ↔ ev V m ![X.1, R.1, Y.1, R'.1] φOp

/-- Every `𝗭𝗙`-definable cumulative, continuous, `∈`-linear, transitive, upward-covering,
`Def`-closed hierarchy `φS` in `(V, mem) ⊨ 𝗭𝗙` generates a transitive inner model `({x // P x}, ∈) ⊨ 𝗭𝗙`. -/
def H2 : Prop :=
  let ev (V : Type) (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  ∀ (V : Type) (m : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
    ∀ φS : SetTheorySemisentence 1,
      let S (X : V) := ev V m ![X] φS
      let P (x : V) := ∃ X, S X ∧ m x X
      (∀ X, S X → ∀ u v, m v X → m u v → m u X) →
      (∀ X Y, S X → S Y → X = Y ∨ m X Y ∨ m Y X) →
      (∀ C, (∀ X, m X C → S X) → ∃ U, S U ∧ ∀ z, m z U ↔ ∃ X, m X C ∧ m z X) →
      (∀ A, (∀ a, m a A → P a) → ∃ X, S X ∧ ∀ a, m a A → m a X) →
      (∀ X, S X → ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // m x X}),
        ∃ Y, S Y ∧ ∃ Z, m Z Y ∧ ∀ u, m u Z ↔
          ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u, h⟩ :> p) ψ) →
      ∀ ψ ∈ 𝗭𝗙, ev {x // P x} (fun a b => m a.1 b.1) Fin.elim0 ψ

section Helpers

/- ## Part 1: Zero-def Tarski Semantics & Structural Combinators -/

private lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

private lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

private lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True) (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

private lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

private lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

private lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 mem e ε v

private lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.1 mem e ε v

private lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.2.1 mem e ε v

private lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.2.2.1 mem e ε v

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      exEv.choose mem e Empty.elim φ ↔
        let tv {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact tv_bvar e' Empty.elim i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw mem e Empty.elim
  | falsum => intro e; exact ev_falsum_raw mem e Empty.elim
  | rel r v => intro e; cases r <;> simp only [ev_rel_eq, ev_rel_mem, htv]
  | nrel r v => intro e; cases r <;> simp only [ev_nrel_eq, ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 => intro e; exact (ev_and_raw mem e Empty.elim φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 => intro e; exact (ev_or_raw mem e Empty.elim φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih => intro e; exact (ev_all_raw mem e Empty.elim φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih => intro e; exact (ev_exs_raw mem e Empty.elim φ).trans (exists_congr fun d => ih (d :> e))

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _; rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _; rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _; rw [ev_exs_raw, ev_all_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _; rw [ev_all_raw, ev_exs_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _; rw [ev_or, ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]; exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]; exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]; exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔ exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]; refine ev_congr mem φ rfl (funext fun x => tv_fvar e ε x)

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball; rw [ev_all]
  refine forall_congr' fun d => ?_; rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]; rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs; rw [ev_exs]
  refine exists_congr fun d => ?_; rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]; rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) => exTv.choose (y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]; refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) => exTv.choose (z :> y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]; rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isEmpty; rw [ev_all]
  refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isNonempty; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]; unfold isSucc; rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]; exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro _ _ _ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε; cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => ⟨fun h b => by rw [show b = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := funext fun i => by cases i using Fin.cases <;> rfl
      rw [hb]; exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b; exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _; rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl; rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'; rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val); rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔ exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]; exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b; rw [ev_rew]; exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private lemma exRelativize (φP : SetTheorySemisentence 1) :
    ∃ rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m,
      ∀ {V : Type} (mem : V → V → Prop) (P : V → Prop),
        (∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP) →
        ∀ {ξ : Type} {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x})
          (ψ : Semiformula ℒₛₑₜ ξ m),
          exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ (m + 1) :=
    fun {ξ} {m} => Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP
  let rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => Semiformula ℒₛₑₜ ξ n)
        Semiformula.verum Semiformula.falsum
        (fun r v => Semiformula.rel r v) (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b) (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a)) (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V : Type} (P : V → Prop) {ξ : Type} {m : ℕ}
      (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel, ?_⟩
  intro V mem P hP ξ m e ε ψ
  induction ψ with
  | verum => change exEv.choose mem _ _ Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => change exEv.choose mem _ _ Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem => change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_and_raw, ev_and_raw]; exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => change exEv.choose mem _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_or_raw, ev_or_raw]; exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · intro h d
      have hd := (ev_or mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg mem _ _ _).mp hnp ((hp0_iff d.1).mpr d.2))
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel; exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, hp0_iff d]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons]; exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    have hp0_iff : ∀ (d : V), exEv.choose mem (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1, ← hP d]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ev_and mem _ _ _ _).mp hd with ⟨hp0, hrel⟩
      have hdP : P d := (hp0_iff d).mp hp0
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel; exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, (ev_and mem _ _ _ _).mpr ⟨(hp0_iff d.1).mpr d.2, ?_⟩⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons]; exact (ih (d :> e)).mpr hd

/- ## Part 2: `𝗭𝗙` Axioms, Kuratowski Pairs & Basic Set Operations -/

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h; rw [ev_exs] at h; obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩; rw [ev_all] at he; have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy; exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_exs] at hxy; obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩; rw [ev_all] at hz; have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw; exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h; rw [ev_all] at h; intro x
  have hx := h x; rw [ev_exs] at hx; obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h; rw [ev_all] at h; intro x hx
  have h1 := h x; rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩; rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin; exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_all] at h1
  have h2 := h1 x; rw [ev_exs] at h2; obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl (ev_congr mem φ ?_ rfl))
  funext i; fin_cases i; exact tv_bvar _ _ 0

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

private lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

private lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {x y : V} (hxy : mem x y) :
    ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

private lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩; rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

private lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF; have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      exEv.choose mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c; unfold SetTheory.doubleton.dfn; rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; rfl
  have hSng : ∀ a b : V,
      exEv.choose mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b; unfold SetTheory.singleton.dfn; rw [ev_subst]
    have h1 : (fun i : Fin 3 => exTv.choose ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1, hDbl]; exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn; rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x; have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s; rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => exTv.choose (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng] at h1; have h2 := h1 hs'; rw [ev_all] at h2
    have h3 := h2 d; rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d, x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl] at h3; have h4 := h3 hd; rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s, d] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl] at h4; exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => exTv.choose (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng]; intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm; subst hs_eq
    rw [ev_all]; intro d'; rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d', x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl]; intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm; subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s', d'] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl]; exact hp

private lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x; obtain ⟨d, hd⟩ := zf_pair hZF x y; obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

private lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : exEv.choose mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩; subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm; subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm); subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl <;> exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    rcases (hp₂ d₁).mp ((hp₁ d₁).mpr (Or.inr rfl)) with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

/- ## Part 3: Von Neumann Ordinals (`exIsOrd`, `exIsLimit`) & Transfinite Induction -/

private lemma exIsOrd :
    ∃ φOrd : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φOrd ↔
          (∀ a, mem a x → ∀ b, mem b a → mem b x) ∧
          (∀ a, mem a x → ∀ b, mem b a → ∀ c, mem c b → mem c a) := by
  let isTr : SetTheorySemisentence 1 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #0
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))
  let φOrd : SetTheorySemisentence 1 :=
    isTr ⋏ Semiformula.ballMem #0
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isTr)
  have hTr : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isTr ↔ ∀ a, mem a u → ∀ b, mem b a → mem b u := by
    intro V mem u; dsimp only [isTr]
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
  refine ⟨φOrd, fun V mem x => ?_⟩
  dsimp only [φOrd]; rw [ev_and]
  refine and_congr (hTr V mem x) ?_
  rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
  rw [ev_rew]
  have he1 : (fun i : Fin 1 => exTv.choose (a :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![a] := by
    funext i; fin_cases i; exact tv_bvar _ _ 0
  have hε1 : (fun z : Empty => exTv.choose (a :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
    funext z; exact z.elim
  rw [he1, hε1]; exact hTr V mem a

private lemma exIsLimit :
    ∃ φLim : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φLim ↔
          (∃ z, mem z x) ∧
          (∀ β, mem β x → ∃ γ, mem γ x ∧ ∀ z, mem z γ ↔ z = β ∨ mem z β) := by
  let φLim : SetTheorySemisentence 1 :=
    (isNonempty ⇜ ![#0]) ⋏
      Semiformula.ballMem #0 (Semiformula.bexsMem #1 (isSucc ⇜ ![#0, #1]))
  refine ⟨φLim, fun V mem x => ?_⟩
  dsimp only [φLim]; rw [ev_and, ev_isNonempty, tv_bvar]
  refine and_congr Iff.rfl ?_
  rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
  rw [ev_bexsMem, tv_bvar]; refine exists_congr fun γ => and_congr Iff.rfl ?_
  rw [ev_isSucc, tv_bvar, tv_bvar]; rfl

private lemma isOrd_abs_trans {V : Type} {mem : V → V → Prop} (T : V → Prop)
    (hT : ∀ u v, T v → mem u v → T u) (x : V) (hx : T x) :
    exEv.choose (fun a b : {v // T v} => mem a.1 b.1) ![⟨x, hx⟩] Empty.elim exIsOrd.choose ↔
    exEv.choose mem ![x] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec {v // T v} _ ⟨x, hx⟩, exIsOrd.choose_spec V mem x]
  refine and_congr ?_ ?_
  · exact ⟨fun h a ha b hb => h ⟨a, hT a x hx ha⟩ ha ⟨b, hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a, haT⟩ ha ⟨b, hbT⟩ hb ⟨c, hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩

private lemma ord_empty {V : Type} {mem : V → V → Prop} {e : V} (he : ∀ z, ¬ mem z e) :
    exEv.choose mem ![e] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  exact ⟨fun a ha => False.elim (he a ha), fun a ha => False.elim (he a ha)⟩

private lemma ord_mem {V : Type} {mem : V → V → Prop} {α β : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose) (hβα : mem β α) :
    exEv.choose mem ![β] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  exact ⟨fun a ha b hb => hα.2 β hβα a ha b hb,
    fun a ha b hb c hc => hα.2 a (hα.1 β hβα a ha) b hb c hc⟩

private lemma ord_succ {V : Type} {mem : V → V → Prop} {α α' : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose)
    (hα' : ∀ z, mem z α' ↔ z = α ∨ mem z α) :
    exEv.choose mem ![α'] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · rcases (hα' a).mp ha with rfl | haα
    · exact (hα' b).mpr (Or.inr hb)
    · exact (hα' b).mpr (Or.inr (hα.1 a haα b hb))
  · rcases (hα' a).mp ha with rfl | haα
    · exact hα.1 b hb c hc
    · exact hα.2 a haα b hb c hc

private lemma ord_union {V : Type} {mem : V → V → Prop} {A U : V}
    (hA : ∀ β, mem β A → exEv.choose mem ![β] Empty.elim exIsOrd.choose)
    (hU : ∀ z, mem z U ↔ ∃ β, mem β A ∧ mem z β) :
    exEv.choose mem ![U] Empty.elim exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  refine ⟨fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · obtain ⟨β, hβA, haβ⟩ := (hU a).mp ha
    exact (hU b).mpr ⟨β, hβA, ((exIsOrd.choose_spec V mem β).mp (hA β hβA)).1 a haβ b hb⟩
  · obtain ⟨β, hβA, haβ⟩ := (hU a).mp ha
    exact ((exIsOrd.choose_spec V mem β).mp (hA β hβA)).2 a haβ b hb c hc

private lemma ord_trans_ind {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V)
    (hstep : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      (∀ β : V, mem β α → exEv.choose mem ![β] ε φ) → exEv.choose mem ![α] ε φ) :
    ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose → exEv.choose mem ![α] ε φ := by
  intro α hα
  by_contra hnot
  obtain ⟨α', hα'⟩ := exists_succ hZF α
  obtain ⟨B, hB⟩ := zf_sep hZF (∼φ) ε α'
  have hB_iff : ∀ γ : V, mem γ B ↔ (γ = α ∨ mem γ α) ∧ ¬ exEv.choose mem ![γ] ε φ := by
    intro γ; rw [hB, hα', ev_neg]
  obtain ⟨m, hmB, hmMin⟩ := zf_found hZF B ⟨α, (hB_iff α).mpr ⟨Or.inl rfl, hnot⟩⟩
  obtain ⟨hmα, hmnφ⟩ := (hB_iff m).mp hmB
  have hmOrd : exEv.choose mem ![m] Empty.elim exIsOrd.choose := by
    rcases hmα with rfl | hmα'
    · exact hα
    · exact ord_mem hα hmα'
  apply hmnφ
  refine hstep m hmOrd fun β hβm => ?_
  by_contra hβnφ
  have hβα : mem β α := by
    rcases hmα with rfl | hmα'
    · exact hβm
    · exact ((exIsOrd.choose_spec V mem α).mp hα).1 m hmα' β hβm
  exact hmMin β ((hB_iff β).mpr ⟨Or.inr hβα, hβnφ⟩) hβm

private lemma ord_trichotomy {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ α β : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![β] Empty.elim exIsOrd.choose →
      α = β ∨ mem α β ∨ mem β α := by
  have hExt := zf_ext hZF
  obtain ⟨v0, _⟩ := zf_empty hZF
  let φIn : SetTheorySemiproposition 1 :=
    (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![(&0 : Semiterm ℒₛₑₜ ℕ 1), #0]) ⋎
    ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![(&0 : Semiterm ℒₛₑₜ ℕ 1), #0]) ⋎
     (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, (&0 : Semiterm ℒₛₑₜ ℕ 1)]))
  let φOut : SetTheorySemiproposition 1 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose) 🡒
      ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0]) ⋎
       ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0]) ⋎
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]))))
  have hOut_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => v0) φOut ↔
      ∀ β : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose → α = β ∨ mem α β ∨ mem β α := by
    intro α; dsimp only [φOut]; rw [ev_all]
    refine forall_congr' fun β => ?_
    rw [ev_imp, ev_rew, ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar]
    refine imp_congr ?_ Iff.rfl
    have he1 : (fun i : Fin 1 => exTv.choose (β :> ![α]) (fun _ : ℕ => v0)
        (Rew.bind ![#0] Empty.elim #i)) = ![β] := by funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun w : Empty => exTv.choose (β :> ![α]) (fun _ : ℕ => v0)
        (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
    rw [he1, hε1]
  have hIn_iff : ∀ α β : V, exEv.choose mem ![β] (fun _ => α) φIn ↔ α = β ∨ mem α β ∨ mem β α := by
    intro α β; dsimp only [φIn]
    rw [ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, tv_fvar, tv_bvar]; rfl
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => v0) φOut := by
    refine ord_trans_ind hZF φOut (fun _ => v0) fun α hα ihOut => (hOut_iff α).mpr ?_
    have hIn : ∀ β : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose →
        exEv.choose mem ![β] (fun _ => α) φIn := by
      refine ord_trans_ind hZF φIn (fun _ => α) fun β hβ ihIn => (hIn_iff α β).mpr ?_
      by_cases h1 : ∃ β', mem β' β ∧ (α = β' ∨ mem α β')
      · obtain ⟨β', hβ'β, hαβ'⟩ := h1
        refine Or.inr (Or.inl ?_)
        rcases hαβ' with rfl | hαβ'
        · exact hβ'β
        · exact ((exIsOrd.choose_spec V mem β).mp hβ).1 β' hβ'β α hαβ'
      · have hβα_sub : ∀ β', mem β' β → mem β' α := fun β' hβ'β => by
          rcases (hIn_iff α β').mp (ihIn β' hβ'β) with hEq | hlt | hgt
          · exact False.elim (h1 ⟨β', hβ'β, Or.inl hEq⟩)
          · exact False.elim (h1 ⟨β', hβ'β, Or.inr hlt⟩)
          · exact hgt
        by_cases h2 : ∃ α', mem α' α ∧ ¬ mem α' β
        · obtain ⟨α', hα'α, hα'nβ⟩ := h2
          rcases (hOut_iff α').mp (ihOut α' hα'α) β hβ with hEq | hlt | hgt
          · exact Or.inr (Or.inr (hEq ▸ hα'α))
          · exact False.elim (hα'nβ hlt)
          · exact Or.inr (Or.inr (((exIsOrd.choose_spec V mem α).mp hα).1 α' hα'α β hgt))
        · refine Or.inl ((hExt α β).mpr fun z => ⟨fun hzα => ?_, fun hzβ => hβα_sub z hzβ⟩)
          by_contra hznβ; exact h2 ⟨z, hzα, hznβ⟩
    exact fun β hβ => (hIn_iff α β).mp (hIn β hβ)
  exact fun α β hα hβ => (hOut_iff α).mp (hAll α hα) β hβ

private lemma ord_subset_le {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {α β : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose)
    (hβ : exEv.choose mem ![β] Empty.elim exIsOrd.choose)
    (hsub : ∀ z, mem z α → mem z β) : α = β ∨ mem α β := by
  rcases ord_trichotomy hZF α β hα hβ with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr h1
  · exact False.elim (no_self_mem hZF β (hsub β h2))

private lemma ord_cases {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {α : V}
    (hα : exEv.choose mem ![α] Empty.elim exIsOrd.choose) :
    (∀ z, ¬ mem z α) ∨
    (∃ β, mem β α ∧ ∀ z, mem z α ↔ z = β ∨ mem z β) ∨
    exEv.choose mem ![α] Empty.elim exIsLimit.choose := by
  by_cases hemp : ∀ z, ¬ mem z α
  · exact Or.inl hemp
  · push Not at hemp
    by_cases hmax : ∃ β, mem β α ∧ ∀ γ, mem γ α → γ = β ∨ mem γ β
    · obtain ⟨β, hβα, hβmax⟩ := hmax
      refine Or.inr (Or.inl ⟨β, hβα, fun z => ⟨hβmax z, fun h => ?_⟩⟩)
      rcases h with rfl | hzβ
      · exact hβα
      · exact ((exIsOrd.choose_spec V mem α).mp hα).1 β hβα z hzβ
    · refine Or.inr (Or.inr ((exIsLimit.choose_spec V mem α).mpr ⟨hemp, fun β hβα => ?_⟩))
      obtain ⟨β', hβ'⟩ := exists_succ hZF β
      have hβ'Ord : exEv.choose mem ![β'] Empty.elim exIsOrd.choose := ord_succ (ord_mem hα hβα) hβ'
      have hnotmax : ∃ γ, mem γ α ∧ ¬ (γ = β ∨ mem γ β) := by
        by_contra hall; push Not at hall; exact hmax ⟨β, hβα, hall⟩
      obtain ⟨γ, hγα, hγnot⟩ := hnotmax
      have hβγ : mem β γ := by
        rcases ord_trichotomy hZF γ β (ord_mem hα hγα) (ord_mem hα hβα) with h1 | h2 | h3
        · exact False.elim (hγnot (Or.inl h1))
        · exact False.elim (hγnot (Or.inr h2))
        · exact h3
      have hβ'sub : ∀ z, mem z β' → mem z γ := fun z hz => by
        rcases (hβ' z).mp hz with rfl | hzβ
        · exact hβγ
        · exact ((exIsOrd.choose_spec V mem γ).mp (ord_mem hα hγα)).1 β hβγ z hzβ
      rcases ord_subset_le hZF hβ'Ord (ord_mem hα hγα) hβ'sub with rfl | hβ'γ
      · exact ⟨β', hγα, hβ'⟩
      · exact ⟨β', ((exIsOrd.choose_spec V mem α).mp hα).1 γ hγα β' hβ'γ, hβ'⟩

/- ## Part 4: Generic Transfinite Recursion Along `Ord` (`exTransfiniteL`) -/

private lemma exists_insert {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (a A : V) :
    ∃ B : V, ∀ z : V, mem z B ↔ z = a ∨ mem z A := by
  obtain ⟨s, hs⟩ := zf_pair hZF a a
  obtain ⟨d, hd⟩ := zf_pair hZF s A
  obtain ⟨B, hB⟩ := zf_union hZF d
  refine ⟨B, fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩

private lemma kpair_uniq {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {a b p₁ p₂ : V}
    (h1 : exEv.choose mem ![p₁, a, b] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p₂, a, b] Empty.elim SetTheory.kpair.dfn) : p₁ = p₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p₁ a b).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p₂ a b).mp h2
  have hs : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  have hd : d₁ = d₂ := (hExt d₁ d₂).mpr fun w => (hd₁ w).trans (hd₂ w).symm
  subst hs hd; exact (hExt p₁ p₂).mpr fun w => (hp₁ w).trans (hp₂ w).symm

private lemma exIsWO :
    ∃ φWO : SetTheorySemisentence 2,
      ∀ (V : Type) (mem : V → V → Prop) (X R : V),
        exEv.choose mem ![X, R] Empty.elim φWO ↔
          (∀ q, mem q R → ∃ a b, mem a X ∧ mem b X ∧
            exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
          (∀ a b, mem a X → mem b X →
            ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
               (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) ∧
          (∀ W, (∀ w, mem w W → mem w X) → (∃ w, mem w W) →
            ∃ m, mem m W ∧ ∀ y, mem y W → y ≠ m →
              ∃ q, mem q R ∧ exEv.choose mem ![q, m, y] Empty.elim SetTheory.kpair.dfn) := by
  let cDom : SetTheorySemisentence 2 :=
    Semiformula.ballMem #1
      (Semiformula.bexsMem #1
        (Semiformula.bexsMem #2 (Rew.bind ![#2, #1, #0] Empty.elim ▹ SetTheory.kpair.dfn)))
  let cAsym : SetTheorySemisentence 2 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #1
      (∼((Semiformula.bexsMem #3 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #3 (Rew.bind ![#0, #1, #2] Empty.elim ▹ SetTheory.kpair.dfn)))))
  let cMin : SetTheorySemisentence 2 :=
    ∀¹ ((Rew.bind ![#0, #1] Empty.elim ▹ isSubsetOf) 🡒
      ((Rew.bind ![#0] Empty.elim ▹ isNonempty) 🡒
        Semiformula.bexsMem #0
          (Semiformula.ballMem #1
            ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
             (Semiformula.bexsMem #4 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn))))))
  refine ⟨cDom ⋏ (cAsym ⋏ cMin), fun V mem X R => ?_⟩
  rw [ev_and, ev_and]; refine and_congr ?_ (and_congr ?_ ?_)
  · dsimp only [cDom]; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun q => imp_congr Iff.rfl ?_
    rw [ev_bexsMem, tv_bvar]; refine exists_congr fun a => ?_
    rw [ev_bexsMem, tv_bvar]
    constructor
    · rintro ⟨ha, b, hb, hk⟩; rw [ev_rew] at hk
      exact ⟨b, ha, hb, (ev_congr mem SetTheory.kpair.dfn
        (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)).mp hk⟩
    · rintro ⟨b, ha, hb, hk⟩; refine ⟨ha, b, hb, ?_⟩; rw [ev_rew]
      exact (ev_congr mem SetTheory.kpair.dfn
        (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)).mpr hk
  · dsimp only [cAsym]; rw [ev_ballMem, tv_bvar]
    have hstep : ∀ a, mem a X → (exEv.choose mem (a :> ![X, R]) Empty.elim
        (Semiformula.ballMem #1
          (∼((Semiformula.bexsMem #3 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
             (Semiformula.bexsMem #3 (Rew.bind ![#0, #1, #2] Empty.elim ▹ SetTheory.kpair.dfn))))) ↔
        ∀ b, mem b X → ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
          (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) := by
      intro a _; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_neg, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar]
      refine not_congr (and_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (exists_congr fun q => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    exact ⟨fun h a b ha hb => (hstep a ha).mp (h a ha) b hb,
      fun h a ha => (hstep a ha).mpr fun b hb => h a b ha hb⟩
  · dsimp only [cMin]; rw [ev_all]; refine forall_congr' fun W => ?_
    rw [ev_imp, ev_imp, ev_rew, ev_rew, ev_bexsMem, tv_bvar]
    have hSub : exEv.choose mem (fun i => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSubsetOf ↔
        ∀ w, mem w W → mem w X := by
      have he1 : (fun i : Fin 2 => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![W, X] := by
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      have hε1 : (fun w : Empty => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
      refine forall_congr' fun w => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hNe : exEv.choose mem (fun i => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim #i))
        (fun w => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) isNonempty ↔
        ∃ w, mem w W := by
      have he1 : (fun i : Fin 1 => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim #i)) = ![W] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose (W :> ![X, R]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isNonempty; rw [ev_exs]; refine exists_congr fun w => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
    rw [hSub, hNe]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun m => and_congr Iff.rfl ?_))
    rw [ev_ballMem, tv_bvar]; refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [ev_or, ev_eq_op, tv_bvar, tv_bvar]
    change (y = m ∨ _) ↔ _
    have hne_or : ∀ Q : Prop, (y = m ∨ Q) ↔ (y ≠ m → Q) := fun Q => by tauto
    rw [hne_or]; refine imp_congr Iff.rfl ?_
    rw [ev_bexsMem, tv_bvar]; refine exists_congr fun q => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)

private lemma exLAttempt (φOp : SetTheorySemisentence 4) :
    ∃ φAtt : SetTheorySemisentence 3,
      ∀ (V : Type) (mem : V → V → Prop) (fL fR α : V),
        exEv.choose mem ![fL, fR, α] Empty.elim φAtt ↔
          (∀ e, (∀ y, ¬ mem y e) →
            (∃ p, mem p fL ∧ exEv.choose mem ![p, e, e] Empty.elim SetTheory.kpair.dfn) ∧
            (∃ q, mem q fR ∧ exEv.choose mem ![q, e, e] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ β, mem β α → ∀ β', (∀ z, mem z β' ↔ z = β ∨ mem z β) →
            ∀ X R,
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X] Empty.elim SetTheory.kpair.dfn) →
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R] Empty.elim SetTheory.kpair.dfn) →
              ∀ Y R', exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
                (∃ p', mem p' fL ∧ exEv.choose mem ![p', β', Y] Empty.elim SetTheory.kpair.dfn) ∧
                (∃ q', mem q' fR ∧ exEv.choose mem ![q', β', R'] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ lam, (lam = α ∨ mem lam α) →
            exEv.choose mem ![lam] Empty.elim exIsLimit.choose →
            ∀ UL UR,
              (∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ X,
                (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X] Empty.elim SetTheory.kpair.dfn) ∧ mem z X) →
              (∀ z, mem z UR ↔ ∃ β, mem β lam ∧ ∃ R,
                (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R] Empty.elim SetTheory.kpair.dfn) ∧ mem z R) →
              (∃ p, mem p fL ∧ exEv.choose mem ![p, lam, UL] Empty.elim SetTheory.kpair.dfn) ∧
              (∃ q, mem q fR ∧ exEv.choose mem ![q, lam, UR] Empty.elim SetTheory.kpair.dfn)) ∧
          (∀ β, (β = α ∨ mem β α) →
            (∀ X₁ X₂,
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X₁] Empty.elim SetTheory.kpair.dfn) →
              (∃ p, mem p fL ∧ exEv.choose mem ![p, β, X₂] Empty.elim SetTheory.kpair.dfn) → X₁ = X₂) ∧
            (∀ R₁ R₂,
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R₁] Empty.elim SetTheory.kpair.dfn) →
              (∃ q, mem q fR ∧ exEv.choose mem ![q, β, R₂] Empty.elim SetTheory.kpair.dfn) → R₁ = R₂)) := by
  let cZero : SetTheorySemisentence 3 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ isEmpty) 🡒
      ((Semiformula.bexsMem #1 (Rew.bind ![#0, #1, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (Semiformula.bexsMem #2 (Rew.bind ![#0, #1, #1] Empty.elim ▹ SetTheory.kpair.dfn))))
  let cSucc : SetTheorySemisentence 3 :=
    Semiformula.ballMem #2
      (∀¹ ((Rew.bind ![#0, #1] Empty.elim ▹ isSucc) 🡒
        ∀¹ (∀¹ ((Semiformula.bexsMem #4 (Rew.bind ![#0, #4, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
          (Semiformula.bexsMem #5 (Rew.bind ![#0, #4, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
          ∀¹ (∀¹ ((Rew.bind ![#3, #2, #1, #0] Empty.elim ▹ φOp) 🡒
            ((Semiformula.bexsMem #6 (Rew.bind ![#0, #5, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
             (Semiformula.bexsMem #7 (Rew.bind ![#0, #5, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))))
  let cLim : SetTheorySemisentence 3 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3])) 🡒
      (Rew.bind ![#0] Empty.elim ▹ exIsLimit.choose) 🡒
      ∀¹ (∀¹ (
        (∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]) 🡘
          Semiformula.bexsMem #3
            (∃¹ ((Semiformula.bexsMem #6 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
                 Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #0])))) 🡒
        (∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]) 🡘
          Semiformula.bexsMem #3
            (∃¹ ((Semiformula.bexsMem #7 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
                 Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #0])))) 🡒
        ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn))))))
  let cUniq : SetTheorySemisentence 3 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3])) 🡒
      ((∀¹ (∀¹ ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0]))) ⋏
       (∀¹ (∀¹ ((Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #4 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0])))))
  refine ⟨cZero ⋏ (cSucc ⋏ (cLim ⋏ cUniq)), fun V mem fL fR α => ?_⟩
  rw [ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · dsimp only [cZero]; rw [ev_all]; refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    have hEmp : exEv.choose mem (fun i => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim #i))
        (fun w => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) isEmpty ↔
        ∀ y, ¬ mem y e := by
      have he1 : (fun i : Fin 1 => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim #i)) = ![e] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose (e :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    rw [hEmp]
    refine imp_congr Iff.rfl (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cSucc]; rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun β' => ?_
    rw [ev_imp, ev_rew]
    have hSc : exEv.choose mem (fun i => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSucc ↔
        ∀ z, mem z β' ↔ z = β ∨ mem z β := by
      have he1 : (fun i : Fin 2 => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![β', β] := by
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      have hε1 : (fun w : Empty => exTv.choose (β' :> β :> ![fL, fR, α]) Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]; unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl
    rw [hSc]; refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) ?_)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun Y => ?_
      rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
      refine imp_congr
        (ev_congr mem φOp (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
        (and_congr (exists_congr fun p' => and_congr Iff.rfl ?_) (exists_congr fun q' => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cLim]; rw [ev_all]; refine forall_congr' fun lam => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, ev_imp, ev_rew]
    refine imp_congr Iff.rfl (imp_congr
      (ev_congr mem exIsLimit.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)) ?_)
    rw [ev_all]; refine forall_congr' fun UL => ?_
    rw [ev_all]; refine forall_congr' fun UR => ?_
    rw [ev_imp, ev_imp, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr ?_ (imp_congr ?_ (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_)))
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun X => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      refine and_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun R => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      refine and_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  · dsimp only [cUniq]; rw [ev_all]; refine forall_congr' fun β => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, ev_and]
    refine imp_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ev_all]; refine forall_congr' fun X₁ => ?_
      rw [ev_all]; refine forall_congr' fun X₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun R₁ => ?_
      rw [ev_all]; refine forall_congr' fun R₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)

private lemma exTransfiniteL (φOp : SetTheorySemisentence 4) :
    ∃ φVal : SetTheorySemisentence 3,
      ∀ (V : Type) (mem : V → V → Prop),
        (∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) →
        (∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp) →
        (∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
          ∃! p : V × V, exEv.choose mem ![α, p.1, p.2] Empty.elim φVal) ∧
        (∀ e X R : V, (∀ z, ¬ mem z e) → exEv.choose mem ![e, X, R] Empty.elim φVal →
          (∀ z, ¬ mem z X) ∧ (∀ z, ¬ mem z R)) ∧
        (∀ β β' X R Y R' : V, exEv.choose mem ![β] Empty.elim exIsOrd.choose →
          (∀ z, mem z β' ↔ z = β ∨ mem z β) →
          exEv.choose mem ![β, X, R] Empty.elim φVal →
          exEv.choose mem ![β', Y, R'] Empty.elim φVal →
          exEv.choose mem ![X, R, Y, R'] Empty.elim φOp) ∧
        (∀ lam X R : V, exEv.choose mem ![lam] Empty.elim exIsOrd.choose →
          exEv.choose mem ![lam] Empty.elim exIsLimit.choose →
          exEv.choose mem ![lam, X, R] Empty.elim φVal →
          (∀ z, mem z X ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem z A) ∧
          (∀ q, mem q R ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem q B)) := by
  let φAtt := (exLAttempt φOp).choose
  let φVal : SetTheorySemisentence 3 := -- ![α, X, R]
    ∃¹ (∃¹ ((Rew.bind ![#1, #0, #2] Empty.elim ▹ φAtt) ⋏
      ((Semiformula.bexsMem #1 (Rew.bind ![#0, #3, #4] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (Semiformula.bexsMem #0 (Rew.bind ![#0, #3, #5] Empty.elim ▹ SetTheory.kpair.dfn)))))
  have hVal_iff : ∀ (V : Type) (mem : V → V → Prop) (α X R : V),
      exEv.choose mem ![α, X, R] Empty.elim φVal ↔
        ∃ fL fR : V, exEv.choose mem ![fL, fR, α] Empty.elim φAtt ∧
          (∃ p, mem p fL ∧ exEv.choose mem ![p, α, X] Empty.elim SetTheory.kpair.dfn) ∧
          (∃ q, mem q fR ∧ exEv.choose mem ![q, α, R] Empty.elim SetTheory.kpair.dfn) := by
    intro V mem α X R; dsimp only [φVal]
    rw [ev_exs]; refine exists_congr fun fL => ?_
    rw [ev_exs]; refine exists_congr fun fR => ?_
    rw [ev_and, ev_and, ev_rew, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine and_congr
      (ev_congr mem φAtt (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_) (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  -- Formula φIndAtt(α): ∃ X R, φVal(α, X, R) ∧ ∀ fL' fR', φAtt(fL', fR', α) → ...
  let φIndAtt : SetTheorySemisentence 1 :=
    ∃¹ (∃¹ ( -- R:#0, X:#1, α:#2
      (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
      (∀¹ (∀¹ ((Rew.bind ![#1, #0, #4] Empty.elim ▹ φAtt) 🡒
        ((Semiformula.bexsMem #1 (Rew.bind ![#0, #5, #4] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (Semiformula.bexsMem #0 (Rew.bind ![#0, #5, #3] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
         (∀¹ ((Semiformula.bexsMem #2 (Rew.bind ![#0, #6, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
           Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #4])) ⋏
         (∀¹ ((Semiformula.bexsMem #1 (Rew.bind ![#0, #6, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
           Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #3]))))))))
  have hInd_iff : ∀ (V : Type) (mem : V → V → Prop) (α : V),
      exEv.choose mem ![α] Empty.elim φIndAtt ↔
        ∃ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal ∧
          ∀ fL' fR' : V, exEv.choose mem ![fL', fR', α] Empty.elim φAtt →
            (∃ p, mem p fL' ∧ exEv.choose mem ![p, α, X] Empty.elim SetTheory.kpair.dfn) ∧
            (∃ q, mem q fR' ∧ exEv.choose mem ![q, α, R] Empty.elim SetTheory.kpair.dfn) ∧
            (∀ X', (∃ p, mem p fL' ∧ exEv.choose mem ![p, α, X'] Empty.elim SetTheory.kpair.dfn) → X' = X) ∧
            (∀ R', (∃ q, mem q fR' ∧ exEv.choose mem ![q, α, R'] Empty.elim SetTheory.kpair.dfn) → R' = R) := by
    intro V mem α; dsimp only [φIndAtt]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_rew]
    refine and_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_all]; refine forall_congr' fun fL' => ?_
    rw [ev_all]; refine forall_congr' fun fR' => ?_
    rw [ev_imp, ev_rew, ev_and, ev_and, ev_and, ev_bexsMem, ev_bexsMem, tv_bvar, tv_bvar]
    refine imp_congr
      (ev_congr mem φAtt (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (and_congr (exists_congr fun q => and_congr Iff.rfl ?_) (and_congr ?_ ?_)))
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun X' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  refine ⟨φVal, fun V mem hZF hFunc => ?_⟩
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  have hRestrict : ∀ {fL fR α β : V}, exEv.choose mem ![α] Empty.elim exIsOrd.choose → mem β α →
      exEv.choose mem ![fL, fR, α] Empty.elim φAtt →
      exEv.choose mem ![fL, fR, β] Empty.elim φAtt := by
    intro fL fR α β hαOrd hβα hAtt
    have hαTr := ((exIsOrd.choose_spec V mem α).mp hαOrd).1
    obtain ⟨hZ, hS, hL, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR α).mp hAtt
    rw [(exLAttempt φOp).choose_spec]
    refine ⟨hZ, fun γ hγβ => hS γ (hαTr β hβα γ hγβ), fun lam hlam => ?_, fun γ hγ => ?_⟩
    · exact hL lam (Or.inr (by rcases hlam with rfl | h; exact hβα; exact hαTr β hβα lam h))
    · exact hU γ (Or.inr (by rcases hγ with rfl | h; exact hβα; exact hαTr β hβα γ h))
  -- Prove φIndAtt holds for all ordinals α
  have hAllInd : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] Empty.elim φIndAtt := by
    have hEmb : ∀ γ : V, exEv.choose mem ![γ] (fun _ : ℕ => eV) (Rew.emb ▹ φIndAtt) ↔
        exEv.choose mem ![γ] Empty.elim φIndAtt := fun γ => by
      rw [ev_rew]
      exact ev_congr mem φIndAtt (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)
    intro α hα
    refine (hEmb α).mp (ord_trans_ind hZF (Rew.emb ▹ φIndAtt) (fun _ => eV) ?_ α hα)
    intro β hβOrd ih_raw
    have ih : ∀ γ : V, mem γ β → exEv.choose mem ![γ] Empty.elim φIndAtt := fun γ hγ => (hEmb γ).mp (ih_raw γ hγ)
    refine (hEmb β).mpr ?_
    have hβTr := ((exIsOrd.choose_spec V mem β).mp hβOrd).1
    -- Uniqueness of φVal at any γ ∈ β
    have hValUniqLt : ∀ {γ X₁ R₁ X₂ R₂ : V}, mem γ β →
        exEv.choose mem ![γ, X₁, R₁] Empty.elim φVal →
        exEv.choose mem ![γ, X₂, R₂] Empty.elim φVal → X₁ = X₂ ∧ R₁ = R₂ := by
      intro γ X₁ R₁ X₂ R₂ hγ h1 h2
      obtain ⟨X0, R0, _, hAll⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
      obtain ⟨fL1, fR1, hA1, hp1, hq1⟩ := (hVal_iff V mem γ X₁ R₁).mp h1
      obtain ⟨fL2, fR2, hA2, hp2, hq2⟩ := (hVal_iff V mem γ X₂ R₂).mp h2
      exact ⟨(hAll fL1 fR1 hA1).2.2.1 X₁ hp1 ▸ (hAll fL2 fR2 hA2).2.2.1 X₂ hp2 ▸ rfl,
             (hAll fL1 fR1 hA1).2.2.2 R₁ hq1 ▸ (hAll fL2 fR2 hA2).2.2.2 R₂ hq2 ▸ rfl⟩
    -- Build gL = {⟨γ, X_γ⟩ | γ ∈ β} and gR = {⟨γ, R_γ⟩ | γ ∈ β} via zf_rep on β
    let φPL : SetTheorySemiproposition 2 := -- ![γ, p], &0 = β
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                (Rew.bind ![#3, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    let φPR : SetTheorySemiproposition 2 := -- ![γ, q], &0 = β
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                (Rew.bind ![#3, #2, #0] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hPL_iff : ∀ γ p : V, exEv.choose mem ![γ, p] (fun _ => β) φPL ↔
        (mem γ β ∧ ∃ X R, exEv.choose mem ![γ, X, R] Empty.elim φVal ∧
          exEv.choose mem ![p, γ, X] Empty.elim SetTheory.kpair.dfn) ∨
        (¬ mem γ β ∧ ∀ y, ¬ mem y p) := by
      intro γ p; dsimp only [φPL]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, p] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![p] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, p] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hPR_iff : ∀ γ q : V, exEv.choose mem ![γ, q] (fun _ => β) φPR ↔
        (mem γ β ∧ ∃ X R, exEv.choose mem ![γ, X, R] Empty.elim φVal ∧
          exEv.choose mem ![q, γ, R] Empty.elim SetTheory.kpair.dfn) ∨
        (¬ mem γ β ∧ ∀ y, ¬ mem y q) := by
      intro γ q; dsimp only [φPR]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, q] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![q] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, q] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncPL : ∀ γ : V, ∃! p : V, exEv.choose mem ![γ, p] (fun _ => β) φPL := by
      intro γ
      by_cases hγ : mem γ β
      · obtain ⟨X, R, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
        obtain ⟨p, hpk⟩ := kpair_exists hZF γ X
        refine ⟨p, (hPL_iff γ p).mpr (Or.inl ⟨hγ, X, R, hV, hpk⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨_, X', R', hV', hp'k⟩ | ⟨hno, _⟩
        · obtain ⟨hXeq, _⟩ := hValUniqLt hγ hV' hV; subst hXeq; exact kpair_uniq hZF hp'k hpk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨hyes, _⟩ | ⟨_, hp'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt p' eV).mpr fun w => ⟨fun h => False.elim (hp'emp w h), fun h => False.elim (heV w h)⟩
    have hFuncPR : ∀ γ : V, ∃! q : V, exEv.choose mem ![γ, q] (fun _ => β) φPR := by
      intro γ
      by_cases hγ : mem γ β
      · obtain ⟨X, R, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
        obtain ⟨q, hqk⟩ := kpair_exists hZF γ R
        refine ⟨q, (hPR_iff γ q).mpr (Or.inl ⟨hγ, X, R, hV, hqk⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨_, X', R', hV', hq'k⟩ | ⟨hno, _⟩
        · obtain ⟨_, hReq⟩ := hValUniqLt hγ hV' hV; subst hReq; exact kpair_uniq hZF hq'k hqk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨hyes, _⟩ | ⟨_, hq'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt q' eV).mpr fun w => ⟨fun h => False.elim (hq'emp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨gL, hgL_raw⟩ := zf_rep hZF φPL (fun _ => β) hFuncPL β
    obtain ⟨gR, hgR_raw⟩ := zf_rep hZF φPR (fun _ => β) hFuncPR β
    have hgL_iff : ∀ p : V, mem p gL ↔ ∃ γ, mem γ β ∧ ∃ X R,
        exEv.choose mem ![γ, X, R] Empty.elim φVal ∧ exEv.choose mem ![p, γ, X] Empty.elim SetTheory.kpair.dfn := by
      intro p; rw [hgL_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1, h2⟩ => by rcases (hPL_iff γ p).mp h2 with ⟨_, h⟩ | ⟨hno, _⟩; exact ⟨h1, h⟩; exact False.elim (hno h1),
             fun ⟨h1, h2⟩ => ⟨h1, (hPL_iff γ p).mpr (Or.inl ⟨h1, h2⟩)⟩⟩
    have hgR_iff : ∀ q : V, mem q gR ↔ ∃ γ, mem γ β ∧ ∃ X R,
        exEv.choose mem ![γ, X, R] Empty.elim φVal ∧ exEv.choose mem ![q, γ, R] Empty.elim SetTheory.kpair.dfn := by
      intro q; rw [hgR_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1, h2⟩ => by rcases (hPR_iff γ q).mp h2 with ⟨_, h⟩ | ⟨hno, _⟩; exact ⟨h1, h⟩; exact False.elim (hno h1),
             fun ⟨h1, h2⟩ => ⟨h1, (hPR_iff γ q).mpr (Or.inl ⟨h1, h2⟩)⟩⟩
    -- Determine (Xβ, Rβ) by ord_cases β, then build (fL, fR) = (gL ∪ {⟨β, Xβ⟩}, gR ∪ {⟨β, Rβ⟩})
    have hXR_ex : ∃ Xβ Rβ : V,
        ((∀ z, ¬ mem z β) → Xβ = eV ∧ Rβ = eV) ∧
        (∀ γ, mem γ β → (∀ z, mem z β ↔ z = γ ∨ mem z γ) → ∀ Xγ Rγ,
          exEv.choose mem ![γ, Xγ, Rγ] Empty.elim φVal → exEv.choose mem ![Xγ, Rγ, Xβ, Rβ] Empty.elim φOp) ∧
        (exEv.choose mem ![β] Empty.elim exIsLimit.choose →
          (∀ z, mem z Xβ ↔ ∃ γ, mem γ β ∧ ∃ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem z A) ∧
          (∀ q, mem q Rβ ↔ ∃ γ, mem γ β ∧ ∃ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem q B)) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ₀, hγ₀β, hβSucc⟩ | hLim
      · refine ⟨eV, eV, fun _ => ⟨rfl, rfl⟩, fun γ hγ => False.elim (hEmp γ hγ), fun hl => ?_⟩
        obtain ⟨⟨z, hz⟩, _⟩ := (exIsLimit.choose_spec V mem β).mp hl
        exact False.elim (hEmp z hz)
      · obtain ⟨X₀, R₀, hV₀, _⟩ := (hInd_iff V mem γ₀).mp (ih γ₀ hγ₀β)
        obtain ⟨⟨Xβ, Rβ⟩, hOp₀, _⟩ := hFunc X₀ R₀
        refine ⟨Xβ, Rβ, fun he => False.elim (he γ₀ hγ₀β), ?_, fun hl => ?_⟩
        · intro γ hγβ hSucc Xγ Rγ hVγ
          have hγeq : γ = γ₀ := by
            rcases ord_trichotomy hZF γ γ₀ (ord_mem hβOrd hγβ) (ord_mem hβOrd hγ₀β) with rfl | h1 | h2
            · rfl
            · rcases (hSucc γ₀).mp hγ₀β with rfl | h2
              · rfl
              · exact False.elim (no_two_cycle hZF h1 h2)
            · rcases (hβSucc γ).mp hγβ with rfl | h1
              · rfl
              · exact False.elim (no_two_cycle hZF h2 h1)
          subst hγeq
          obtain ⟨hXeq, hReq⟩ := hValUniqLt hγ₀β hVγ hV₀
          subst hXeq hReq; exact hOp₀
        · obtain ⟨_, hlim⟩ := (exIsLimit.choose_spec V mem β).mp hl
          obtain ⟨δ, hδβ, hδSucc⟩ := hlim γ₀ hγ₀β
          rcases (hβSucc δ).mp hδβ with rfl | hδγ₀
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ₀ ((hδSucc γ₀).mpr (Or.inl rfl)))
      · -- Limit case: build UL = ⋃ {X_γ | γ ∈ β}, UR = ⋃ {R_γ | γ ∈ β} via zf_rep + zf_union
        let φUL : SetTheorySemiproposition 2 := -- ![γ, A], &0 = β
          ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
            (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal))) ⋎
          ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
            (Rew.bind ![#1] Empty.elim ▹ isEmpty))
        let φUR : SetTheorySemiproposition 2 := -- ![γ, B], &0 = β
          ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
            (∃¹ (Rew.bind ![#1, #0, #2] Empty.elim ▹ φVal))) ⋎
          ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
            (Rew.bind ![#1] Empty.elim ▹ isEmpty))
        have hUL_iff : ∀ γ A : V, exEv.choose mem ![γ, A] (fun _ => β) φUL ↔
            (mem γ β ∧ ∃ B, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ β ∧ ∀ y, ¬ mem y A) := by
          intro γ A; dsimp only [φUL]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
            exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
          · rw [ev_rew]
            have he1 : (fun i : Fin 1 => exTv.choose ![γ, A] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![A] := by
              funext i; fin_cases i; exact tv_bvar _ _ 1
            have hε1 : (fun w : Empty => exTv.choose ![γ, A] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
              funext w; exact w.elim
            rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
        have hUR_iff : ∀ γ B : V, exEv.choose mem ![γ, B] (fun _ => β) φUR ↔
            (mem γ β ∧ ∃ A, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ β ∧ ∀ y, ¬ mem y B) := by
          intro γ B; dsimp only [φUR]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
            exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
          · rw [ev_rew]
            have he1 : (fun i : Fin 1 => exTv.choose ![γ, B] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim #i)) = ![B] := by
              funext i; fin_cases i; exact tv_bvar _ _ 1
            have hε1 : (fun w : Empty => exTv.choose ![γ, B] (fun _ : ℕ => β) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
              funext w; exact w.elim
            rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
        have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose mem ![γ, A] (fun _ => β) φUL := by
          intro γ
          by_cases hγ : mem γ β
          · obtain ⟨A, B, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
            refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ, B, hV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨_, B', hV'⟩ | ⟨hno, _⟩
            · exact (hValUniqLt hγ hV' hV).1
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
        have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose mem ![γ, B] (fun _ => β) φUR := by
          intro γ
          by_cases hγ : mem γ β
          · obtain ⟨A, B, hV, _⟩ := (hInd_iff V mem γ).mp (ih γ hγ)
            refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ, A, hV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨_, A', hV'⟩ | ⟨hno, _⟩
            · exact (hValUniqLt hγ hV' hV).2
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
        obtain ⟨CL, hCL⟩ := zf_rep hZF φUL (fun _ => β) hF_UL β
        obtain ⟨CR, hCR⟩ := zf_rep hZF φUR (fun _ => β) hF_UR β
        obtain ⟨UL, hUL⟩ := zf_union hZF CL
        obtain ⟨UR, hUR⟩ := zf_union hZF CR
        refine ⟨UL, UR, fun he => ?_, fun γ hγβ hSucc => ?_, fun _ => ⟨?_, ?_⟩⟩
        · obtain ⟨⟨z, hz⟩, _⟩ := (exIsLimit.choose_spec V mem β).mp hLim
          exact False.elim (he z hz)
        · obtain ⟨_, hlim⟩ := (exIsLimit.choose_spec V mem β).mp hLim
          obtain ⟨δ, hδβ, hδSucc⟩ := hlim γ hγβ
          rcases (hSucc δ).mp hδβ with rfl | hδγ
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ ((hδSucc γ).mpr (Or.inl rfl)))
        · intro z; rw [hUL]
          constructor
          · rintro ⟨A, hACL, hzA⟩
            obtain ⟨γ, hγβ, hU⟩ := (hCL A).mp hACL
            rcases (hUL_iff γ A).mp hU with ⟨_, B, hV⟩ | ⟨hno, _⟩
            · exact ⟨γ, hγβ, A, B, hV, hzA⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ, hγβ, A, B, hV, hzA⟩
            exact ⟨A, (hCL A).mpr ⟨γ, hγβ, (hUL_iff γ A).mpr (Or.inl ⟨hγβ, B, hV⟩)⟩, hzA⟩
        · intro q; rw [hUR]
          constructor
          · rintro ⟨B, hBCR, hqB⟩
            obtain ⟨γ, hγβ, hU⟩ := (hCR B).mp hBCR
            rcases (hUR_iff γ B).mp hU with ⟨_, A, hV⟩ | ⟨hno, _⟩
            · exact ⟨γ, hγβ, A, B, hV, hqB⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ, hγβ, A, B, hV, hqB⟩
            exact ⟨B, (hCR B).mpr ⟨γ, hγβ, (hUR_iff γ B).mpr (Or.inl ⟨hγβ, A, hV⟩)⟩, hqB⟩
    obtain ⟨Xβ, Rβ, hAtZero, hAtSucc, hAtLim⟩ := hXR_ex
    obtain ⟨pβ, hpβ⟩ := kpair_exists hZF β Xβ
    obtain ⟨qβ, hqβ⟩ := kpair_exists hZF β Rβ
    obtain ⟨fL, hfL⟩ := exists_insert hZF pβ gL
    obtain ⟨fR, hfR⟩ := exists_insert hZF qβ gR
    have hfL_lt : ∀ γ u : V, mem γ β →
        ((∃ p, mem p fL ∧ exEv.choose mem ![p, γ, u] Empty.elim SetTheory.kpair.dfn) ↔
         ∃ R, exEv.choose mem ![γ, u, R] Empty.elim φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨p, hpfL, hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpβ).1 ▸ hγβ))
        · obtain ⟨γ', _, X', R', hV', hpk'⟩ := (hgL_iff p).mp hpgL
          obtain ⟨h1, h2⟩ := kpair_inj hZF hpk hpk'; subst h1 h2; exact ⟨R', hV'⟩
      · rintro ⟨R, hV⟩
        obtain ⟨p, hpk⟩ := kpair_exists hZF γ u
        exact ⟨p, (hfL p).mpr (Or.inr ((hgL_iff p).mpr ⟨γ, hγβ, u, R, hV, hpk⟩)), hpk⟩
    have hfR_lt : ∀ γ u : V, mem γ β →
        ((∃ q, mem q fR ∧ exEv.choose mem ![q, γ, u] Empty.elim SetTheory.kpair.dfn) ↔
         ∃ X, exEv.choose mem ![γ, X, u] Empty.elim φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨q, hqfR, hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqβ).1 ▸ hγβ))
        · obtain ⟨γ', _, X', R', hV', hqk'⟩ := (hgR_iff q).mp hqgR
          obtain ⟨h1, h2⟩ := kpair_inj hZF hqk hqk'; subst h1 h2; exact ⟨X', hV'⟩
      · rintro ⟨X, hV⟩
        obtain ⟨q, hqk⟩ := kpair_exists hZF γ u
        exact ⟨q, (hfR q).mpr (Or.inr ((hgR_iff q).mpr ⟨γ, hγβ, X, u, hV, hqk⟩)), hqk⟩
    have hfL_eq : ∀ u : V, (∃ p, mem p fL ∧ exEv.choose mem ![p, β, u] Empty.elim SetTheory.kpair.dfn) ↔ u = Xβ := by
      intro u
      constructor
      · rintro ⟨p, hpfL, hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact (kpair_inj hZF hpk hpβ).2
        · obtain ⟨γ', hγ'β, _, _, _, hpk'⟩ := (hgL_iff p).mp hpgL
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨pβ, (hfL pβ).mpr (Or.inl rfl), hpβ⟩
    have hfR_eq : ∀ u : V, (∃ q, mem q fR ∧ exEv.choose mem ![q, β, u] Empty.elim SetTheory.kpair.dfn) ↔ u = Rβ := by
      intro u
      constructor
      · rintro ⟨q, hqfR, hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact (kpair_inj hZF hqk hqβ).2
        · obtain ⟨γ', hγ'β, _, _, _, hqk'⟩ := (hgR_iff q).mp hqgR
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨qβ, (hfR qβ).mpr (Or.inl rfl), hqβ⟩
    -- Verify φAtt(fL, fR, β)
    have hAtt_f : exEv.choose mem ![fL, fR, β] Empty.elim φAtt := by
      rw [(exLAttempt φOp).choose_spec]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        have heOrd : exEv.choose mem ![e] Empty.elim exIsOrd.choose := ord_empty he
        rcases ord_trichotomy hZF e β heOrd hβOrd with rfl | heβ | hβe
        · obtain ⟨hX, hR⟩ := hAtZero he
          have heEq : e = eV := (hExt e eV).mpr fun z => ⟨fun h => False.elim (he z h), fun h => False.elim (heV z h)⟩
          exact ⟨(hfL_eq e).mpr (heEq.trans hX.symm), (hfR_eq e).mpr (heEq.trans hR.symm)⟩
        · obtain ⟨X0, R0, hV0, _⟩ := (hInd_iff V mem e).mp (ih e heβ)
          obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem e X0 R0).mp hV0
          obtain ⟨hZ0, _, _, hU0⟩ := ((exLAttempt φOp).choose_spec V mem fL0 fR0 e).mp hA0
          obtain ⟨hpe, hqe⟩ := hZ0 e he
          have hXe : X0 = e := (hU0 e (Or.inl rfl)).1 X0 e hp0 hpe
          have hRe : R0 = e := (hU0 e (Or.inl rfl)).2 R0 e hq0 hqe
          rw [hXe, hRe] at hV0
          exact ⟨(hfL_lt e e heβ).mpr ⟨e, hV0⟩, (hfR_lt e e heβ).mpr ⟨e, hV0⟩⟩
        · exact False.elim (he β hβe)
      · intro γ hγβ γ' hγ' X R hpX hqR Y R' hOp
        obtain ⟨R1, hV1⟩ := (hfL_lt γ X hγβ).mp hpX
        obtain ⟨X1, hV2⟩ := (hfR_lt γ R hγβ).mp hqR
        have hR1R : R1 = R := (hValUniqLt hγβ hV1 hV2).2; subst hR1R
        have hγ'Ord : exEv.choose mem ![γ'] Empty.elim exIsOrd.choose := ord_succ (ord_mem hβOrd hγβ) hγ'
        have hγ'sub : ∀ z, mem z γ' → mem z β := fun z hz => by
          rcases (hγ' z).mp hz with rfl | hzγ; exact hγβ; exact hβTr γ hγβ z hzγ
        rcases ord_subset_le hZF hγ'Ord hβOrd hγ'sub with rfl | hγ'β
        · have hOpβ := hAtSucc γ hγβ hγ' X R1 hV1
          obtain ⟨⟨Y0, R0⟩, hOp0, hOpU⟩ := hFunc X R1
          have h1 : (Y, R') = (Y0, R0) := hOpU (Y, R') hOp
          have h2 : (Xβ, Rβ) = (Y0, R0) := hOpU (Xβ, Rβ) hOpβ
          have hYeq : Y = Xβ := congrArg Prod.fst (h1.trans h2.symm)
          have hReq : R' = Rβ := congrArg Prod.snd (h1.trans h2.symm)
          exact ⟨(hfL_eq Y).mpr hYeq, (hfR_eq R').mpr hReq⟩
        · obtain ⟨X', R'', hV', _⟩ := (hInd_iff V mem γ').mp (ih γ' hγ'β)
          obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem γ' X' R'').mp hV'
          have hA'γ : exEv.choose mem ![fL', fR', γ] Empty.elim φAtt :=
            hRestrict hγ'Ord ((hγ' γ).mpr (Or.inl rfl)) hA'
          obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
          obtain ⟨hXX0, hRR0⟩ := hValUniqLt hγβ hV1 hV0; subst hXX0 hRR0
          obtain ⟨hpγ, hqγ, _, _⟩ := hAll0 fL' fR' hA'γ
          obtain ⟨_, hS', _, hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' γ').mp hA'
          obtain ⟨hpY, hqR'⟩ := hS' γ ((hγ' γ).mpr (Or.inl rfl)) γ' hγ' X R1 hpγ hqγ Y R' hOp
          have hYeq : Y = X' := (hU' γ' (Or.inl rfl)).1 Y X' hpY hp'
          have hReq : R' = R'' := (hU' γ' (Or.inl rfl)).2 R' R'' hqR' hq'
          subst hYeq hReq
          exact ⟨(hfL_lt γ' Y hγ'β).mpr ⟨R', hV'⟩, (hfR_lt γ' R' hγ'β).mpr ⟨Y, hV'⟩⟩
      · intro lam hlam hLimL UL UR hUL hUR
        rcases hlam with rfl | hlamβ
        · obtain ⟨hXβL, hRβL⟩ := hAtLim hLimL
          have hUL_eq : UL = Xβ := (hExt UL Xβ).mpr fun z => by
            rw [hUL z, hXβL z]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ, A, hpA, hzA⟩; obtain ⟨B, hV⟩ := (hfL_lt γ A hγ).mp hpA; exact ⟨hγ, A, B, hV, hzA⟩
            · rintro ⟨hγ, A, B, hV, hzA⟩; exact ⟨hγ, A, (hfL_lt γ A hγ).mpr ⟨B, hV⟩, hzA⟩
          have hUR_eq : UR = Rβ := (hExt UR Rβ).mpr fun q => by
            rw [hUR q, hRβL q]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ, B, hqB, hq⟩; obtain ⟨A, hV⟩ := (hfR_lt γ B hγ).mp hqB; exact ⟨hγ, A, B, hV, hq⟩
            · rintro ⟨hγ, A, B, hV, hq⟩; exact ⟨hγ, B, (hfR_lt γ B hγ).mpr ⟨A, hV⟩, hq⟩
          exact ⟨(hfL_eq UL).mpr hUL_eq, (hfR_eq UR).mpr hUR_eq⟩
        · obtain ⟨X', R', hV', _⟩ := (hInd_iff V mem lam).mp (ih lam hlamβ)
          obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem lam X' R').mp hV'
          have hlamOrd := ord_mem hβOrd hlamβ
          obtain ⟨_, _, hLim', hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' lam).mp hA'
          have hUL' : ∀ z, mem z UL ↔ ∃ γ, mem γ lam ∧ ∃ A,
              (∃ p, mem p fL' ∧ exEv.choose mem ![p, γ, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
            intro z; rw [hUL z]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam, A, hpA, hzA⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨B, hVγ⟩ := (hfL_lt γ A hγβ).mp hpA
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
              exact ⟨hγlam, A, (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).1, hzA⟩
            · rintro ⟨hγlam, A, hpA', hzA⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.1 A hpA'; subst hAX0
              exact ⟨hγlam, A, (hfL_lt γ A hγβ).mpr ⟨R0, hV0⟩, hzA⟩
          have hUR' : ∀ q, mem q UR ↔ ∃ γ, mem γ lam ∧ ∃ B,
              (∃ r, mem r fR' ∧ exEv.choose mem ![r, γ, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
            intro q; rw [hUR q]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam, B, hqB, hq⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨A, hVγ⟩ := (hfR_lt γ B hγβ).mp hqB
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
              exact ⟨hγlam, B, (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.1, hq⟩
            · rintro ⟨hγlam, B, hqB', hq⟩
              have hγβ : mem γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.2 B hqB'; subst hBR0
              exact ⟨hγlam, B, (hfR_lt γ B hγβ).mpr ⟨X0, hV0⟩, hq⟩
          obtain ⟨hpUL, hqUR⟩ := hLim' lam (Or.inl rfl) hLimL UL UR hUL' hUR'
          have hUL_eq : UL = X' := (hU' lam (Or.inl rfl)).1 UL X' hpUL hp'
          have hUR_eq : UR = R' := (hU' lam (Or.inl rfl)).2 UR R' hqUR hq'
          subst hUL_eq hUR_eq
          exact ⟨(hfL_lt lam UL hlamβ).mpr ⟨UR, hV'⟩, (hfR_lt lam UR hlamβ).mpr ⟨UL, hV'⟩⟩
      · intro γ hγ
        rcases hγ with rfl | hγβ
        · exact ⟨fun X₁ X₂ h1 h2 => ((hfL_eq X₁).mp h1).trans ((hfL_eq X₂).mp h2).symm,
                 fun R₁ R₂ h1 h2 => ((hfR_eq R₁).mp h1).trans ((hfR_eq R₂).mp h2).symm⟩
        · exact ⟨fun X₁ X₂ h1 h2 =>
              let ⟨R₁, hV1⟩ := (hfL_lt γ X₁ hγβ).mp h1
              let ⟨R₂, hV2⟩ := (hfL_lt γ X₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).1,
            fun R₁ R₂ h1 h2 =>
              let ⟨X₁, hV1⟩ := (hfR_lt γ R₁ hγβ).mp h1
              let ⟨X₂, hV2⟩ := (hfR_lt γ R₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).2⟩
    -- Assemble φIndAtt(β)
    refine (hInd_iff V mem β).mpr ⟨Xβ, Rβ, (hVal_iff V mem β Xβ Rβ).mpr
      ⟨fL, fR, hAtt_f, (hfL_eq Xβ).mpr rfl, (hfR_eq Rβ).mpr rfl⟩, fun fL' fR' hAtt' => ?_⟩
    obtain ⟨hZ', hS', hL', hU'⟩ := ((exLAttempt φOp).choose_spec V mem fL' fR' β).mp hAtt'
    have hMemβ : (∃ p, mem p fL' ∧ exEv.choose mem ![p, β, Xβ] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ q, mem q fR' ∧ exEv.choose mem ![q, β, Rβ] Empty.elim SetTheory.kpair.dfn) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ, hγβ, hβSucc⟩ | hLim
      · obtain ⟨hX, hR⟩ := hAtZero hEmp
        have hβe : β = eV := (hExt β eV).mpr fun z => ⟨fun h => False.elim (hEmp z h), fun h => False.elim (heV z h)⟩
        rw [hX, hR, ← hβe]; exact hZ' β hEmp
      · obtain ⟨Xγ, Rγ, hVγ, hAllγ⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
        obtain ⟨hpγ, hqγ, _, _⟩ := hAllγ fL' fR' (hRestrict hβOrd hγβ hAtt')
        exact hS' γ hγβ β hβSucc Xγ Rγ hpγ hqγ Xβ Rβ (hAtSucc γ hγβ hβSucc Xγ Rγ hVγ)
      · obtain ⟨hXβL, hRβL⟩ := hAtLim hLim
        have hUL' : ∀ z, mem z Xβ ↔ ∃ γ, mem γ β ∧ ∃ A,
            (∃ p, mem p fL' ∧ exEv.choose mem ![p, γ, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
          intro z; rw [hXβL z]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ, A, B, hVγ, hzA⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
            exact ⟨hγβ, A, (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).1, hzA⟩
          · rintro ⟨hγβ, A, hpA', hzA⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.1 A hpA'; subst hAX0
            exact ⟨hγβ, A, R0, hV0, hzA⟩
        have hUR' : ∀ q, mem q Rβ ↔ ∃ γ, mem γ β ∧ ∃ B,
            (∃ r, mem r fR' ∧ exEv.choose mem ![r, γ, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
          intro q; rw [hRβL q]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ, A, B, hVγ, hqB⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
            exact ⟨hγβ, B, (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.1, hqB⟩
          · rintro ⟨hγβ, B, hqB', hqB⟩
            obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.2 B hqB'; subst hBR0
            exact ⟨hγβ, X0, B, hV0, hqB⟩
        exact hL' β (Or.inl rfl) hLim Xβ Rβ hUL' hUR'
    exact ⟨hMemβ.1, hMemβ.2,
      fun X' hX' => (hU' β (Or.inl rfl)).1 X' Xβ hX' hMemβ.1,
      fun R' hR' => (hU' β (Or.inl rfl)).2 R' Rβ hR' hMemβ.2⟩
  -- Derive the 4 properties from hAllInd
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Total unique value on Ord
    intro α hα
    obtain ⟨X, R, hV, hAll⟩ := (hInd_iff V mem α).mp (hAllInd α hα)
    refine ⟨(X, R), hV, fun ⟨X', R'⟩ hV' => ?_⟩
    obtain ⟨fL', fR', hA', hp', hq'⟩ := (hVal_iff V mem α X' R').mp hV'
    exact Prod.ext ((hAll fL' fR' hA').2.2.1 X' hp') ((hAll fL' fR' hA').2.2.2 R' hq')
  · -- (b) Zero equation
    intro e X R he hV
    obtain ⟨fL, fR, hA, hp, hq⟩ := (hVal_iff V mem e X R).mp hV
    obtain ⟨hZ, _, _, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR e).mp hA
    obtain ⟨hpe, hqe⟩ := hZ e he
    have hXe : X = e := (hU e (Or.inl rfl)).1 X e hp hpe
    have hRe : R = e := (hU e (Or.inl rfl)).2 R e hq hqe
    subst hXe hRe; exact ⟨he, he⟩
  · -- (c) Successor equation
    intro β β' X R Y R' hβ hβ' hVβ hVβ'
    have hβ'Ord : exEv.choose mem ![β'] Empty.elim exIsOrd.choose := ord_succ hβ hβ'
    obtain ⟨fL, fR, hA, hp', hq'⟩ := (hVal_iff V mem β' Y R').mp hVβ'
    have hAβ : exEv.choose mem ![fL, fR, β] Empty.elim φAtt := hRestrict hβ'Ord ((hβ' β).mpr (Or.inl rfl)) hA
    obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β hβ)
    obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem β X R).mp hVβ
    have hX : X = X0 := (hAll0 fL0 fR0 hA0).2.2.1 X hp0
    have hR : R = R0 := (hAll0 fL0 fR0 hA0).2.2.2 R hq0
    subst hX hR
    obtain ⟨hpβ, hqβ, _, _⟩ := hAll0 fL fR hAβ
    obtain ⟨⟨Y0, R0'⟩, hOp0, _⟩ := hFunc X R
    obtain ⟨_, hS, _, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR β').mp hA
    obtain ⟨hpY0, hqR0'⟩ := hS β ((hβ' β).mpr (Or.inl rfl)) β' hβ' X R hpβ hqβ Y0 R0' hOp0
    have hY : Y = Y0 := (hU β' (Or.inl rfl)).1 Y Y0 hp' hpY0
    have hR' : R' = R0' := (hU β' (Or.inl rfl)).2 R' R0' hq' hqR0'
    rw [hY, hR']; exact hOp0
  · -- (d) Limit equation
    intro lam X R hlam hLim hVlam
    obtain ⟨fL, fR, hA, hp, hq⟩ := (hVal_iff V mem lam X R).mp hVlam
    -- Build UL, UR via zf_rep + zf_union just to invoke hL of hA, then equate UL = X, UR = R
    obtain ⟨_, _, hL, hU⟩ := ((exLAttempt φOp).choose_spec V mem fL fR lam).mp hA
    have hAtLt : ∀ β : V, mem β lam → ∀ A B : V,
        exEv.choose mem ![β, A, B] Empty.elim φVal →
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) := by
      intro β hβlam A B hVβ
      obtain ⟨X0, R0, _, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      obtain ⟨fL0, fR0, hA0, hp0, hq0⟩ := (hVal_iff V mem β A B).mp hVβ
      have hAeq : A = X0 := (hAll0 fL0 fR0 hA0).2.2.1 A hp0
      have hBeq : B = R0 := (hAll0 fL0 fR0 hA0).2.2.2 B hq0
      subst hAeq hBeq
      have hR := hAll0 fL fR (hRestrict hlam hβlam hA)
      exact ⟨hR.1, hR.2.1⟩
    have hAtLt_revL : ∀ β : V, mem β lam → ∀ A : V,
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) →
        ∃ B, exEv.choose mem ![β, A, B] Empty.elim φVal := by
      intro β hβlam A hpA
      obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      have hAeq : A = X0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.1 A hpA
      subst hAeq; exact ⟨R0, hV0⟩
    have hAtLt_revR : ∀ β : V, mem β lam → ∀ B : V,
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) →
        ∃ A, exEv.choose mem ![β, A, B] Empty.elim φVal := by
      intro β hβlam B hqB
      obtain ⟨X0, R0, hV0, hAll0⟩ := (hInd_iff V mem β).mp (hAllInd β (ord_mem hlam hβlam))
      have hBeq : B = R0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.2 B hqB
      subst hBeq; exact ⟨X0, hV0⟩
    -- Build actual unions UL, UR over β ∈ lam via zf_rep + zf_union
    let φUL : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    let φUR : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
        (∃¹ (Rew.bind ![#1, #0, #2] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
        (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hUL_iff : ∀ γ A : V, exEv.choose mem ![γ, A] (fun _ => lam) φUL ↔
        (mem γ lam ∧ ∃ B, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ lam ∧ ∀ y, ¬ mem y A) := by
      intro γ A; dsimp only [φUL]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, A] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim #i)) = ![A] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, A] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hUR_iff : ∀ γ B : V, exEv.choose mem ![γ, B] (fun _ => lam) φUR ↔
        (mem γ lam ∧ ∃ A, exEv.choose mem ![γ, A, B] Empty.elim φVal) ∨ (¬ mem γ lam ∧ ∀ y, ¬ mem y B) := by
      intro γ B; dsimp only [φUR]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![γ, B] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim #i)) = ![B] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![γ, B] (fun _ : ℕ => lam) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose mem ![γ, A] (fun _ => lam) φUL := by
      intro γ
      by_cases hγ : mem γ lam
      · obtain ⟨A, B, hV, hAllγ⟩ := (hInd_iff V mem γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ, B, hV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨_, B', hV'⟩ | ⟨hno, _⟩
        · obtain ⟨f1, f2, hA1, hp1, _⟩ := (hVal_iff V mem γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.1 A' hp1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose mem ![γ, B] (fun _ => lam) φUR := by
      intro γ
      by_cases hγ : mem γ lam
      · obtain ⟨A, B, hV, hAllγ⟩ := (hInd_iff V mem γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ, A, hV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨_, A', hV'⟩ | ⟨hno, _⟩
        · obtain ⟨f1, f2, hA1, _, hq1⟩ := (hVal_iff V mem γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.2 B' hq1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ, heV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨CL, hCL⟩ := zf_rep hZF φUL (fun _ => lam) hF_UL lam
    obtain ⟨CR, hCR⟩ := zf_rep hZF φUR (fun _ => lam) hF_UR lam
    obtain ⟨UL, hUL⟩ := zf_union hZF CL
    obtain ⟨UR, hUR⟩ := zf_union hZF CR
    have hUL_val : ∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem z A := by
      intro z; rw [hUL]
      exact ⟨fun ⟨A, hA, hzA⟩ => let ⟨β, hβ, h⟩ := (hCL A).mp hA; by rcases (hUL_iff β A).mp h with ⟨_, B, hV⟩ | ⟨hno, _⟩; exact ⟨β, hβ, A, B, hV, hzA⟩; exact False.elim (hno hβ),
             fun ⟨β, hβ, A, B, hV, hzA⟩ => ⟨A, (hCL A).mpr ⟨β, hβ, (hUL_iff β A).mpr (Or.inl ⟨hβ, B, hV⟩)⟩, hzA⟩⟩
    have hUR_val : ∀ q, mem q UR ↔ ∃ β, mem β lam ∧ ∃ A B, exEv.choose mem ![β, A, B] Empty.elim φVal ∧ mem q B := by
      intro q; rw [hUR]
      exact ⟨fun ⟨B, hB, hqB⟩ => let ⟨β, hβ, h⟩ := (hCR B).mp hB; by rcases (hUR_iff β B).mp h with ⟨_, A, hV⟩ | ⟨hno, _⟩; exact ⟨β, hβ, A, B, hV, hqB⟩; exact False.elim (hno hβ),
             fun ⟨β, hβ, A, B, hV, hqB⟩ => ⟨B, (hCR B).mpr ⟨β, hβ, (hUR_iff β B).mpr (Or.inl ⟨hβ, A, hV⟩)⟩, hqB⟩⟩
    have hUL_f : ∀ z, mem z UL ↔ ∃ β, mem β lam ∧ ∃ A,
        (∃ p, mem p fL ∧ exEv.choose mem ![p, β, A] Empty.elim SetTheory.kpair.dfn) ∧ mem z A := by
      intro z; rw [hUL_val z]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ, A, B, hV, hzA⟩ => ⟨hβ, A, (hAtLt β hβ A B hV).1, hzA⟩,
             fun ⟨hβ, A, hpA, hzA⟩ => let ⟨B, hV⟩ := hAtLt_revL β hβ A hpA; ⟨hβ, A, B, hV, hzA⟩⟩
    have hUR_f : ∀ q, mem q UR ↔ ∃ β, mem β lam ∧ ∃ B,
        (∃ r, mem r fR ∧ exEv.choose mem ![r, β, B] Empty.elim SetTheory.kpair.dfn) ∧ mem q B := by
      intro q; rw [hUR_val q]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ, A, B, hV, hqB⟩ => ⟨hβ, B, (hAtLt β hβ A B hV).2, hqB⟩,
             fun ⟨hβ, B, hqB, hq⟩ => let ⟨A, hV⟩ := hAtLt_revR β hβ B hqB; ⟨hβ, A, B, hV, hq⟩⟩
    obtain ⟨hpUL, hqUR⟩ := hL lam (Or.inl rfl) hLim UL UR hUL_f hUR_f
    have hXeq : X = UL := (hU lam (Or.inl rfl)).1 X UL hp hpUL
    have hReq : R = UR := (hU lam (Or.inl rfl)).2 R UR hq hqUR
    rw [hXeq, hReq]; exact ⟨hUL_val, hUR_val⟩


/- ## Part 5: Stage Invariants (`stage_props`) and Ordinals in `L` (`ord_in_L_iff`) -/

private lemma stage_props {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φOp : SetTheorySemisentence 4)
    (hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp)
    (hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ) :
    ∀ α X R : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R] Empty.elim (exTransfiniteL φOp).choose →
      (∀ u v, mem v X → mem u v → mem u X) ∧
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose ∧
      (∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim (exTransfiniteL φOp).choose →
        mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
        (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
          ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) := by
  have hExt := zf_ext hZF
  obtain ⟨eV, _⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  have hStepExtra : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u, mem u X → mem u Y) ∧ mem X Y ∧ (∀ u v, mem v Y → mem u v → mem u Y) := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hSubX, _, _, _, hDef⟩ := hStep X R Y R' hTrX hWOX hOp
    have hXY : ∀ u, mem u X → mem u Y := by
      intro u huX
      let ψMem : SetTheorySemisentence 2 :=
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]
      obtain ⟨Z, hZY, hZ⟩ := hDef 1 ψMem ![⟨u, huX⟩]
      have hZu : Z = u := (hExt Z u).mpr fun v => by
        rw [hZ v]
        constructor
        · rintro ⟨hvX, hvm⟩; dsimp only [ψMem] at hvm; rw [ev_mem_op, tv_bvar, tv_bvar] at hvm; exact hvm
        · intro hvu; refine ⟨hTrX v u huX hvu, ?_⟩; dsimp only [ψMem]; rw [ev_mem_op, tv_bvar, tv_bvar]; exact hvu
      rw [hZu] at hZY; exact hZY
    have hXinY : mem X Y := by
      obtain ⟨Z, hZY, hZ⟩ := hDef 0 ⊤ Fin.elim0
      have hZX : Z = X := (hExt Z X).mpr fun v => (hZ v).trans
        ⟨fun ⟨hv, _⟩ => hv, fun hv => ⟨hv, (ev_verum _ _ _).mpr trivial⟩⟩
      rw [hZX] at hZY; exact hZY
    exact ⟨hXY, hXinY, fun u v hvY huv => hXY u (hSubX v u hvY huv)⟩
  let φProps : SetTheorySemiproposition 1 :=
    ∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
      ((Semiformula.ballMem #1 (Semiformula.ballMem #0
          (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]))) ⋏
       (Rew.bind ![#1, #0] Empty.elim ▹ exIsWO.choose) ⋏
       (Semiformula.ballMem #2
         (∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
           ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #4]) ⋏
            (Rew.bind ![#1, #4] Empty.elim ▹ isSubsetOf) ⋏
            (Rew.bind ![#0, #3] Empty.elim ▹ isSubsetOf) ⋏
            (Semiformula.ballMem #1
              (Semiformula.ballMem #5
                ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]) ⋎
                 (Semiformula.bexsMem #5 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))))))))
  have hProps_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φProps ↔
      ∀ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal →
        (∀ u v, mem v X → mem u v → mem u X) ∧
        exEv.choose mem ![X, R] Empty.elim exIsWO.choose ∧
        (∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim φVal →
          mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
          (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
            ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) := by
    intro α; dsimp only [φProps]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_and, ev_and]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [ev_ballMem, tv_bvar]
      constructor
      · intro h u v hv hu
        have h1 := h v hv; rw [ev_ballMem, tv_bvar] at h1
        have h2 := h1 u hu; rw [ev_mem_op, tv_bvar, tv_bvar] at h2; exact h2
      · intro h v hv; rw [ev_ballMem, tv_bvar]; intro u hu
        rw [ev_mem_op, tv_bvar, tv_bvar]; exact h u v hv hu
    · rw [ev_rew]
      exact ev_congr mem exIsWO.choose (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
    · rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
      rw [ev_all]; refine forall_congr' fun A => ?_
      rw [ev_all]; refine forall_congr' fun B => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr
        (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
      rw [ev_and, ev_and, ev_and, ev_mem_op, ev_rew, ev_rew, tv_bvar, tv_bvar]
      have hS1 : exEv.choose mem
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#1, #4] Empty.elim #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#1, #4] Empty.elim &w))
          isSubsetOf ↔ ∀ u, mem u A → mem u X := by
        have he1 : (fun i : Fin 2 => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#1, #4] Empty.elim #i)) = ![A, X] := by funext i; fin_cases i <;> exact tv_bvar _ _ _
        have hε1 : (fun w : Empty => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#1, #4] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
      have hS2 : exEv.choose mem
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#0, #3] Empty.elim #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV) (Rew.bind ![#0, #3] Empty.elim &w))
          isSubsetOf ↔ ∀ q, mem q B → mem q R := by
        have he1 : (fun i : Fin 2 => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#0, #3] Empty.elim #i)) = ![B, R] := by funext i; fin_cases i <;> exact tv_bvar _ _ _
        have hε1 : (fun w : Empty => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _ : ℕ => eV)
            (Rew.bind ![#0, #3] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]; unfold isSubsetOf; rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun q => imp_congr Iff.rfl ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
      rw [hS1, hS2]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      rw [ev_ballMem, tv_bvar]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
      rw [ev_ballMem, tv_bvar]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_or, ev_mem_op, tv_bvar, tv_bvar]
      change (mem b A ∨ _) ↔ _
      have hnot_or : ∀ Q : Prop, (mem b A ∨ Q) ↔ (¬ mem b A → Q) := fun Q => by tauto
      rw [hnot_or]; refine imp_congr Iff.rfl ?_
      rw [ev_bexsMem, tv_bvar]; refine exists_congr fun q => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φProps := by
    refine ord_trans_ind hZF φProps (fun _ => eV) fun α hα ih_raw => (hProps_iff α).mpr ?_
    have ih : ∀ γ, mem γ α → ∀ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal →
        (∀ u v, mem v A → mem u v → mem u A) ∧ exEv.choose mem ![A, B] Empty.elim exIsWO.choose ∧
        (∀ δ, mem δ γ → ∀ U T, exEv.choose mem ![δ, U, T] Empty.elim φVal →
          mem U A ∧ (∀ u, mem u U → mem u A) ∧ (∀ q, mem q T → mem q B) ∧
          (∀ a, mem a U → ∀ b, mem b A → ¬ mem b U →
            ∃ q, mem q B ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn)) :=
      fun γ hγα => (hProps_iff γ).mp (ih_raw γ hγα)
    intro X R hVal
    rcases ord_cases hZF hα with hEmp | ⟨γ, hγα, hαs⟩ | hLim
    · obtain ⟨hXemp, hRemp⟩ := hValZ α X R hEmp hVal
      refine ⟨fun u v hv => False.elim (hXemp v hv), ?_, fun β hβα => False.elim (hEmp β hβα)⟩
      rw [exIsWO.choose_spec]
      exact ⟨fun q hq => False.elim (hRemp q hq), fun a _ ha => False.elim (hXemp a ha), fun W hW ⟨w, hw⟩ => False.elim (hXemp w (hW w hw))⟩
    · have hγOrd := ord_mem hα hγα
      obtain ⟨⟨Xγ, Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
      obtain ⟨hTrγ, hWOγ, hMonoγ⟩ := ih γ hγα Xγ Rγ hVγ
      have hOp := hValS γ α Xγ Rγ X R hγOrd hαs hVγ hVal
      obtain ⟨_, hWOX, hRsub, hEndExt, _⟩ := hStep Xγ Rγ X R hTrγ hWOγ hOp
      obtain ⟨hXsub, hXin, hTrX⟩ := hStepExtra Xγ Rγ X R hTrγ hWOγ hOp
      refine ⟨hTrX, hWOX, fun β hβα A B hVβ => ?_⟩
      rcases (hαs β).mp hβα with rfl | hβγ
      · have heq : (A, B) = (Xγ, Rγ) := hUγ (A, B) hVβ
        have hA : A = Xγ := congrArg Prod.fst heq
        have hB : B = Rγ := congrArg Prod.snd heq
        subst hA hB; exact ⟨hXin, hXsub, hRsub, fun a ha b hb hnb => hEndExt a b ha hb hnb⟩
      · obtain ⟨hInγ, hSubγ, hRsubγ, hEndγ⟩ := hMonoγ β hβγ A B hVβ
        refine ⟨hXsub A hInγ, fun u hu => hXsub u (hSubγ u hu), fun q hq => hRsub q (hRsubγ q hq),
          fun a ha b hb hnb => ?_⟩
        by_cases hbγ : mem b Xγ
        · obtain ⟨q, hqRγ, hqk⟩ := hEndγ a ha b hbγ hnb; exact ⟨q, hRsub q hqRγ, hqk⟩
        · exact hEndExt a b (hSubγ a ha) hb hbγ
    · obtain ⟨hXlim, hRlim⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
      have hTrX : ∀ u v, mem v X → mem u v → mem u X := by
        intro u v hvX huv
        obtain ⟨β, hβα, A, B, hVβ, hvA⟩ := (hXlim v).mp hvX
        exact (hXlim u).mpr ⟨β, hβα, A, B, hVβ, (ih β hβα A B hVβ).1 u v hvA huv⟩
      have hMonoX : ∀ β, mem β α → ∀ A B, exEv.choose mem ![β, A, B] Empty.elim φVal →
          mem A X ∧ (∀ u, mem u A → mem u X) ∧ (∀ q, mem q B → mem q R) ∧
          (∀ a, mem a A → ∀ b, mem b X → ¬ mem b A →
            ∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) := by
        intro β hβα A B hVβ
        obtain ⟨β', hβ'α, hβ's⟩ := hLim'.2 β hβα
        obtain ⟨⟨A', B'⟩, hVβ', _⟩ := hValU β' (ord_mem hα hβ'α)
        have hIn' := ((ih β' hβ'α A' B' hVβ').2.2 β ((hβ's β).mpr (Or.inl rfl)) A B hVβ).1
        refine ⟨(hXlim A).mpr ⟨β', hβ'α, A', B', hVβ', hIn'⟩,
          fun u hu => (hXlim u).mpr ⟨β, hβα, A, B, hVβ, hu⟩,
          fun q hq => (hRlim q).mpr ⟨β, hβα, A, B, hVβ, hq⟩,
          fun a ha b hb hnb => ?_⟩
        obtain ⟨δ, hδα, U, T, hVδ, hbU⟩ := (hXlim b).mp hb
        have hβδ : mem β δ := by
          rcases ord_trichotomy hZF β δ (ord_mem hα hβα) (ord_mem hα hδα) with rfl | h1 | h2
          · obtain ⟨⟨_, _⟩, _, hUβ⟩ := hValU β (ord_mem hα hβα)
            have heq : (U, T) = (A, B) := (hUβ (U, T) hVδ).trans (hUβ (A, B) hVβ).symm
            have hUA : U = A := congrArg Prod.fst heq
            exact False.elim (hnb (hUA ▸ hbU))
          · exact h1
          · exact False.elim (hnb (((ih β hβα A B hVβ).2.2 δ h2 U T hVδ).2.1 b hbU))
        obtain ⟨q, hqT, hqk⟩ := ((ih δ hδα U T hVδ).2.2 β hβδ A B hVβ).2.2.2 a ha b hbU hnb
        exact ⟨q, (hRlim q).mpr ⟨δ, hδα, U, T, hVδ, hqT⟩, hqk⟩
      have hMaxOrd : ∀ δ₁ δ₂ : V, mem δ₁ α → mem δ₂ α →
          ∃ δ : V, mem δ α ∧ (δ₁ = δ ∨ mem δ₁ δ) ∧ (δ₂ = δ ∨ mem δ₂ δ) := by
        intro δ₁ δ₂ h1 h2
        rcases ord_trichotomy hZF δ₁ δ₂ (ord_mem hα h1) (ord_mem hα h2) with rfl | hlt | hgt
        · exact ⟨δ₁, h1, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨δ₂, h2, Or.inr hlt, Or.inl rfl⟩
        · exact ⟨δ₁, h1, Or.inl rfl, Or.inr hgt⟩
      have hWOX : exEv.choose mem ![X, R] Empty.elim exIsWO.choose := by
        rw [exIsWO.choose_spec]
        refine ⟨?_, ?_, ?_⟩
        · intro q hqR
          obtain ⟨γ, hγα, A, B, hVγ, hqB⟩ := (hRlim q).mp hqR
          obtain ⟨a, b, haA, hbA, hqk⟩ := ((exIsWO.choose_spec V mem A B).mp (ih γ hγα A B hVγ).2.1).1 q hqB
          have hSub := (hMonoX γ hγα A B hVγ).2.1
          exact ⟨a, b, hSub a haA, hSub b hbA, hqk⟩
        · intro a b haX hbX ⟨⟨q1, hq1R, hq1k⟩, ⟨q2, hq2R, hq2k⟩⟩
          obtain ⟨δ1, hδ1, A1, B1, hV1, ha1⟩ := (hXlim a).mp haX
          obtain ⟨δ2, hδ2, A2, B2, hV2, hb2⟩ := (hXlim b).mp hbX
          obtain ⟨δ3, hδ3, A3, B3, hV3, hq1_3⟩ := (hRlim q1).mp hq1R
          obtain ⟨δ4, hδ4, A4, B4, hV4, hq2_4⟩ := (hRlim q2).mp hq2R
          obtain ⟨δ12, hδ12, h1_12, h2_12⟩ := hMaxOrd δ1 δ2 hδ1 hδ2
          obtain ⟨δ34, hδ34, h3_34, h4_34⟩ := hMaxOrd δ3 δ4 hδ3 hδ4
          obtain ⟨δ, hδα, h12_δ, h34_δ⟩ := hMaxOrd δ12 δ34 hδ12 hδ34
          obtain ⟨⟨Xδ, Rδ⟩, hVδ, hUδ⟩ := hValU δ (ord_mem hα hδα)
          have hTransLe : ∀ x y : V, (x = y ∨ mem x y) → (y = δ ∨ mem y δ) → x = δ ∨ mem x δ := by
            intro x y hxy hyδ
            rcases hyδ with rfl | hyδ
            · exact hxy
            · rcases hxy with rfl | hxy
              · exact Or.inr hyδ
              · exact Or.inr (((exIsOrd.choose_spec V mem δ).mp (ord_mem hα hδα)).1 y hyδ x hxy)
          have hLe : ∀ γ A B, mem γ α → (γ = δ ∨ mem γ δ) → exEv.choose mem ![γ, A, B] Empty.elim φVal →
              (∀ u, mem u A → mem u Xδ) ∧ (∀ q, mem q B → mem q Rδ) := by
            intro γ A B _ hγle hVγ
            rcases hγle with rfl | hγδ
            · have heq := hUδ (A, B) hVγ
              have hA : A = Xδ := congrArg Prod.fst heq
              have hB : B = Rδ := congrArg Prod.snd heq
              exact ⟨fun _ h => hA ▸ h, fun _ h => hB ▸ h⟩
            · exact ⟨((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.1, ((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.2.1⟩
          have haδ := (hLe δ1 A1 B1 hδ1 (hTransLe δ1 δ12 h1_12 h12_δ) hV1).1 a ha1
          have hbδ := (hLe δ2 A2 B2 hδ2 (hTransLe δ2 δ12 h2_12 h12_δ) hV2).1 b hb2
          have hq1δ := (hLe δ3 A3 B3 hδ3 (hTransLe δ3 δ34 h3_34 h34_δ) hV3).2 q1 hq1_3
          have hq2δ := (hLe δ4 A4 B4 hδ4 (hTransLe δ4 δ34 h4_34 h34_δ) hV4).2 q2 hq2_4
          exact ((exIsWO.choose_spec V mem Xδ Rδ).mp (ih δ hδα Xδ Rδ hVδ).2.1).2.1 a b haδ hbδ
            ⟨⟨q1, hq1δ, hq1k⟩, ⟨q2, hq2δ, hq2k⟩⟩
        · intro W hWX ⟨w0, hw0⟩
          let φHit : SetTheorySemiproposition 1 :=
            Semiformula.bexsMem (&0 : Semiterm ℒₛₑₜ ℕ 1)
              (∃¹ (∃¹ ((Rew.bind ![#3, #1, #0] Empty.elim ▹ φVal) ⋏
                       Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #1])))
          obtain ⟨S_W, hSW⟩ := zf_sep hZF φHit (fun _ => W) α
          have hSW_iff : ∀ γ : V, mem γ S_W ↔ mem γ α ∧ ∃ w, mem w W ∧ ∃ A B,
              exEv.choose mem ![γ, A, B] Empty.elim φVal ∧ mem w A := by
            intro γ; rw [hSW]; refine and_congr Iff.rfl ?_
            dsimp only [φHit]; rw [ev_bexsMem, tv_fvar]
            refine exists_congr fun w => and_congr Iff.rfl ?_
            rw [ev_exs]; refine exists_congr fun A => ?_
            rw [ev_exs]; refine exists_congr fun B => ?_
            rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
            exact and_congr
              (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun z => z.elim)) Iff.rfl
          obtain ⟨γ0, hγ0α, A0, B0, hV0, hw0A0⟩ := (hXlim w0).mp (hWX w0 hw0)
          obtain ⟨δ, hδSW, _⟩ := zf_found hZF S_W ⟨γ0, (hSW_iff γ0).mpr ⟨hγ0α, w0, hw0, A0, B0, hV0, hw0A0⟩⟩
          obtain ⟨hδα, w1, hw1W, A1, B1, hV1, hw1A1⟩ := (hSW_iff δ).mp hδSW
          obtain ⟨W₀, hW₀⟩ := zf_sep hZF (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) (fun _ => A1) W
          have hW₀_iff : ∀ w : V, mem w W₀ ↔ mem w W ∧ mem w A1 := by
            intro w; rw [hW₀, ev_mem_op, tv_bvar, tv_fvar]; rfl
          obtain ⟨m, hmW₀, hmMin⟩ := ((exIsWO.choose_spec V mem A1 B1).mp (ih δ hδα A1 B1 hV1).2.1).2.2 W₀
            (fun w hw => ((hW₀_iff w).mp hw).2) ⟨w1, (hW₀_iff w1).mpr ⟨hw1W, hw1A1⟩⟩
          obtain ⟨hmW, hmA1⟩ := (hW₀_iff m).mp hmW₀
          obtain ⟨_, _, hB1sub, hEnd1⟩ := hMonoX δ hδα A1 B1 hV1
          refine ⟨m, hmW, fun y hyW hne => ?_⟩
          by_cases hyA1 : mem y A1
          · obtain ⟨q, hqB1, hqk⟩ := hmMin y ((hW₀_iff y).mpr ⟨hyW, hyA1⟩) hne
            exact ⟨q, hB1sub q hqB1, hqk⟩
          · exact hEnd1 m hmA1 y (hWX y hyW) hyA1
      exact ⟨hTrX, hWOX, hMonoX⟩
  exact fun α X R hα hVal => (hProps_iff α).mp (hAll α hα) X R hVal

private lemma ord_in_L_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φOp : SetTheorySemisentence 4)
    (hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp)
    (hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ) :
    ∀ α X R : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R] Empty.elim (exTransfiniteL φOp).choose →
      ∀ x : V, (mem x X ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x α := by
  have hExt := zf_ext hZF
  obtain ⟨eV, _⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  let φOrdL : SetTheorySemiproposition 1 :=
    ∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
      ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]) ⋏
           (Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose)) 🡘
          (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #3]))))
  have hOrdL_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φOrdL ↔
      ∀ X R : V, exEv.choose mem ![α, X, R] Empty.elim φVal →
        ∀ x : V, (mem x X ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x α := by
    intro α; dsimp only [φOrdL]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) ?_
    rw [ev_all]; refine forall_congr' fun x => ?_
    rw [ev_iff, ev_and, ev_mem_op, ev_mem_op, ev_rew, tv_bvar, tv_bvar, tv_bvar]
    exact iff_congr (and_congr Iff.rfl
      (ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim))) Iff.rfl
  have hAll : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φOrdL := by
    refine ord_trans_ind hZF φOrdL (fun _ => eV) fun α hα ih_raw => (hOrdL_iff α).mpr ?_
    have ih : ∀ γ, mem γ α → ∀ A B, exEv.choose mem ![γ, A, B] Empty.elim φVal →
        ∀ x, (mem x A ∧ exEv.choose mem ![x] Empty.elim exIsOrd.choose) ↔ mem x γ :=
      fun γ hγα => (hOrdL_iff γ).mp (ih_raw γ hγα)
    intro X R hVal x
    rcases ord_cases hZF hα with hEmp | ⟨β, hβα, hαs⟩ | hLim
    · obtain ⟨hXemp, _⟩ := hValZ α X R hEmp hVal
      exact ⟨fun ⟨hx, _⟩ => False.elim (hXemp x hx), fun hx => False.elim (hEmp x hx)⟩
    · have hβOrd := ord_mem hα hβα
      obtain ⟨⟨Xβ, Rβ⟩, hVβ, _⟩ := hValU β hβOrd
      obtain ⟨hTrβ, hWOβ, _⟩ := stage_props hZF φOp hFunc hStep β Xβ Rβ hβOrd hVβ
      have hSubβ := ((stage_props hZF φOp hFunc hStep α X R hα hVal).2.2 β hβα Xβ Rβ hVβ).2.1
      have hOp := hValS β α Xβ Rβ X R hβOrd hαs hVβ hVal
      obtain ⟨hSubXβ, _, _, _, hDefβ⟩ := hStep Xβ Rβ X R hTrβ hWOβ hOp
      constructor
      · rintro ⟨hxX, hxOrd⟩
        have hSub : ∀ v, mem v x → mem v β := fun v hvx =>
          (ih β hβα Xβ Rβ hVβ v).mp ⟨hSubXβ x v hxX hvx, ord_mem hxOrd hvx⟩
        exact (hαs x).mpr (ord_subset_le hZF hxOrd hβOrd hSub)
      · intro hxα
        rcases (hαs x).mp hxα with rfl | hxβ
        · obtain ⟨Z, hZX, hZ⟩ := hDefβ 0 exIsOrd.choose Fin.elim0
          have hZeq : Z = x := (hExt Z x).mpr fun u => by
            rw [hZ u]
            constructor
            · rintro ⟨huXβ, huOrd⟩
              have hev : exEv.choose (fun a b : {v // mem v Xβ} => mem a.1 b.1) ![⟨u, huXβ⟩] Empty.elim exIsOrd.choose := by
                refine (ev_congr _ exIsOrd.choose ?_ rfl).mp huOrd
                funext i; fin_cases i; rfl
              exact (ih x hβα Xβ Rβ hVβ u).mp ⟨huXβ, (isOrd_abs_trans (fun v => mem v Xβ) hTrβ u huXβ).mp hev⟩
            · intro hux
              obtain ⟨huXβ, huOrd⟩ := (ih x hβα Xβ Rβ hVβ u).mpr hux
              have hev := (isOrd_abs_trans (fun v => mem v Xβ) hTrβ u huXβ).mpr huOrd
              refine ⟨huXβ, (ev_congr _ exIsOrd.choose ?_ rfl).mp hev⟩
              funext i; fin_cases i; rfl
          rw [hZeq] at hZX; exact ⟨hZX, hβOrd⟩
        · obtain ⟨hxXβ, hxOrd⟩ := (ih β hβα Xβ Rβ hVβ x).mpr hxβ
          exact ⟨hSubβ x hxXβ, hxOrd⟩
    · obtain ⟨hXlim, _⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
      constructor
      · rintro ⟨hxX, hxOrd⟩
        obtain ⟨β, hβα, A, B, hVβ, hxA⟩ := (hXlim x).mp hxX
        exact ((exIsOrd.choose_spec V mem α).mp hα).1 β hβα x ((ih β hβα A B hVβ x).mp ⟨hxA, hxOrd⟩)
      · intro hxα
        obtain ⟨β, hβα, hβs⟩ := hLim'.2 x hxα
        obtain ⟨⟨A, B⟩, hVβ, _⟩ := hValU β (ord_mem hα hβα)
        obtain ⟨hxA, hxOrd⟩ := (ih β hβα A B hVβ x).mpr ((hβs x).mpr (Or.inl rfl))
        exact ⟨(hXlim x).mpr ⟨β, hβα, A, B, hVβ, hxA⟩, hxOrd⟩
  exact fun α X R hα hVal => (hOrdL_iff α).mp (hAll α hα) X R hVal

end Helpers

theorem main : H1 → H2 → OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1
  dsimp only at h1 h2 ⊢
  obtain ⟨φOp, hOpAll⟩ := h1
  intro V mem hZF_raw
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (ev_eq_raw mem ψ Fin.elim0).mpr (hZF_raw ψ hψ)
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  obtain ⟨hFuncRaw, hStepRaw, hAbsRaw⟩ := hOpAll V mem hZF_raw
  have hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose mem ![X, R, p.1, p.2] Empty.elim φOp := by
    intro X R; obtain ⟨p, hp, hpu⟩ := hFuncRaw X R
    exact ⟨p, (ev_eq_raw mem φOp ![X, R, p.1, p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw mem φOp ![X, R, q.1, q.2]).mp hq)⟩
  have hWO_iff_raw : ∀ X R : V, exEv.choose mem ![X, R] Empty.elim exIsWO.choose ↔
      (∀ q, mem q R → ∃ a b, mem a X ∧ mem b X ∧
        exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ a b, mem a X → mem b X →
        ¬ ((∃ q, mem q R ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
           (∃ q, mem q R ∧ exEv.choose mem ![q, b, a] Empty.elim SetTheory.kpair.dfn))) ∧
      (∀ W, (∀ w, mem w W → mem w X) → (∃ w, mem w W) →
        ∃ m, mem m W ∧ ∀ y, mem y W → y ≠ m →
          ∃ q, mem q R ∧ exEv.choose mem ![q, m, y] Empty.elim SetTheory.kpair.dfn) :=
    fun X R => exIsWO.choose_spec V mem X R
  have hStep : ∀ X R Y R' : V, (∀ u v, mem v X → mem u v → mem u X) →
      exEv.choose mem ![X, R] Empty.elim exIsWO.choose →
      exEv.choose mem ![X, R, Y, R'] Empty.elim φOp →
      (∀ u v, mem u Y → mem v u → mem v X) ∧
      exEv.choose mem ![Y, R'] Empty.elim exIsWO.choose ∧
      (∀ q, mem q R → mem q R') ∧
      (∀ a b, mem a X → mem b Y → ¬ mem b X →
        ∃ q, mem q R' ∧ exEv.choose mem ![q, a, b] Empty.elim SetTheory.kpair.dfn) ∧
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
          ∃ h : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, h⟩ :> p) Empty.elim ψ := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hDomX, hAsymX, hMinX⟩ := (hWO_iff_raw X R).mp hWOX
    have hStepOut := hStepRaw X R Y R' hTrX
      ⟨fun q hq => let ⟨a, b, ha, hb, hk⟩ := hDomX q hq
          ⟨a, b, ha, hb, (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mp hk⟩,
        fun a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩ =>
          hAsymX a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mpr h1⟩,
            ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mpr h2⟩⟩,
        fun W hW hWne =>
          let ⟨m, hmW, hmMin⟩ := hMinX W hW hWne
          ⟨m, hmW, fun y hy hne =>
            let ⟨q, hqR, hqk⟩ := hmMin y hy hne
            ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mp hqk⟩⟩⟩
      ((ev_eq_raw mem φOp ![X, R, Y, R']).mp hOp)
    obtain ⟨hSubX, ⟨hDomY, hAsymY, hMinY⟩, hRsub, hEndExt, hDefRaw⟩ := hStepOut
    refine ⟨hSubX, (hWO_iff_raw Y R').mpr ⟨?_, ?_, ?_⟩, hRsub, ?_, ?_⟩
    · intro q hq
      obtain ⟨a, b, ha, hb, hk⟩ := hDomY q hq
      exact ⟨a, b, ha, hb, (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mpr hk⟩
    · intro a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      exact hAsymY a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mp h1⟩,
        ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mp h2⟩⟩
    · intro W hW hWne
      obtain ⟨m, hmW, hmMin⟩ := hMinY W hW hWne
      exact ⟨m, hmW, fun y hy hne =>
        let ⟨q, hqR, hqk⟩ := hmMin y hy hne
        ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mpr hqk⟩⟩
    · intro a b ha hb hnb
      obtain ⟨q, hqR', hqk⟩ := hEndExt a b ha hb hnb
      exact ⟨q, hqR', (ev_eq_raw mem SetTheory.kpair.dfn ![q, a, b]).mpr hqk⟩
    · intro k ψ p
      obtain ⟨Z, hZY, hZ⟩ := hDefRaw k ψ p
      exact ⟨Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => (ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p)).symm)⟩
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU, hValZ, hValS, hValL⟩ := (exTransfiniteL φOp).choose_spec V mem hZF hFunc
  have hStage := stage_props hZF φOp hFunc hStep
  have hOrdInL := ord_in_L_iff hZF φOp hFunc hStep
  let φS : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind ![#0] Empty.elim ▹ exIsOrd.choose) ⋏
        (∃¹ (Rew.bind ![#1, #2, #0] Empty.elim ▹ φVal)))
  have hS_iff : ∀ X : V, exEv.choose mem ![X] Empty.elim φS ↔
      ∃ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        ∃ R : V, exEv.choose mem ![α, X, R] Empty.elim φVal := by
    intro X; dsimp only [φS]
    rw [ev_exs]; refine exists_congr fun α => ?_
    rw [ev_and, ev_rew]; refine and_congr
      (ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)) ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_rew]
    exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
  have hStageInj : ∀ α β X R₁ R₂ : V,
      exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![β] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α, X, R₁] Empty.elim φVal →
      exEv.choose mem ![β, X, R₂] Empty.elim φVal → α = β := by
    intro α β X R₁ R₂ hα hβ h1 h2
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · rfl
    · exact False.elim (no_self_mem hZF X (((hStage β X R₂ hβ h2).2.2 α hlt X R₁ h1).1))
    · exact False.elim (no_self_mem hZF X (((hStage α X R₁ hα h1).2.2 β hgt X R₂ h2).1))
  -- Clause 1: Transitivity
  have hTransS : ∀ X : V, exEv.choose mem ![X] Empty.elim φS →
      ∀ u v, mem v X → mem u v → mem u X := by
    intro X hSX
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp hSX
    exact (hStage α X R hα hV).1
  -- Clause 2: ∈-Linearity
  have hTrichS : ∀ X Y : V, exEv.choose mem ![X] Empty.elim φS →
      exEv.choose mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X := by
    intro X Y hSX hSY
    obtain ⟨α, hα, R₁, hV1⟩ := (hS_iff X).mp hSX
    obtain ⟨β, hβ, R₂, hV2⟩ := (hS_iff Y).mp hSY
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · obtain ⟨_, _, hU⟩ := hValU α hα
      exact Or.inl (congrArg Prod.fst ((hU (X, R₁) hV1).trans (hU (Y, R₂) hV2).symm))
    · exact Or.inr (Or.inl (((hStage β Y R₂ hβ hV2).2.2 α hlt X R₁ hV1).1))
    · exact Or.inr (Or.inr (((hStage α X R₁ hα hV1).2.2 β hgt Y R₂ hV2).1))
  -- Clause 3: Closure under arbitrary unions
  have hUnionS : ∀ C : V, (∀ X, mem X C → exEv.choose mem ![X] Empty.elim φS) →
      ∃ U : V, exEv.choose mem ![U] Empty.elim φS ∧
        ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X := by
    intro C hC
    let φIdx : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
       (Rew.bind ![#1] Empty.elim ▹ exIsOrd.choose) ⋏
       (∃¹ (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
       (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hIdx_iff : ∀ X α : V, exEv.choose mem ![X, α] (fun _ => C) φIdx ↔
        (mem X C ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
          ∃ R, exEv.choose mem ![α, X, R] Empty.elim φVal) ∨
        (¬ mem X C ∧ ∀ z, ¬ mem z α) := by
      intro X α; dsimp only [φIdx]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ ?_)) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)
      · rw [ev_exs]; refine exists_congr fun R => ?_; rw [ev_rew]
        exact ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![X, α] (fun _ : ℕ => C) (Rew.bind ![#1] Empty.elim #i)) = ![α] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![X, α] (fun _ : ℕ => C) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncIdx : ∀ X : V, ∃! α : V, exEv.choose mem ![X, α] (fun _ => C) φIdx := by
      intro X
      by_cases hXC : mem X C
      · obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
        refine ⟨α, (hIdx_iff X α).mpr (Or.inl ⟨hXC, hα, R, hV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨_, hα'Ord, R', hV'⟩ | ⟨hno, _⟩
        · exact hStageInj α' α X R' R hα'Ord hα hV' hV
        · exact False.elim (hno hXC)
      · refine ⟨eV, (hIdx_iff X eV).mpr (Or.inr ⟨hXC, heV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (hXC hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨A, hA_raw⟩ := zf_rep hZF φIdx (fun _ => C) hFuncIdx C
    have hA_iff : ∀ α : V, mem α A ↔ ∃ X, mem X C ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        ∃ R, exEv.choose mem ![α, X, R] Empty.elim φVal := by
      intro α; rw [hA_raw]; refine exists_congr fun X => ?_
      exact ⟨fun ⟨hXC, h⟩ => by rcases (hIdx_iff X α).mp h with ⟨_, hOrd, hEx⟩ | ⟨hno, _⟩; exact ⟨hXC, hOrd, hEx⟩; exact False.elim (hno hXC),
        fun ⟨hXC, hOrd, hEx⟩ => ⟨hXC, (hIdx_iff X α).mpr (Or.inl ⟨hXC, hOrd, hEx⟩)⟩⟩
    obtain ⟨γ, hγ_un⟩ := zf_union hZF A
    have hγOrd : exEv.choose mem ![γ] Empty.elim exIsOrd.choose :=
      ord_union (fun α hαA => ((hA_iff α).mp hαA).choose_spec.2.1) hγ_un
    obtain ⟨⟨U, RU⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨U, (hS_iff U).mpr ⟨γ, hγOrd, RU, hVγ⟩, fun z => ?_⟩
    have hLeγ : ∀ α : V, mem α A → α = γ ∨ mem α γ := fun α hαA =>
      ord_subset_le hZF ((hA_iff α).mp hαA).choose_spec.2.1 hγOrd fun w hw => (hγ_un w).mpr ⟨α, hαA, hw⟩
    by_cases hγA : mem γ A
    · obtain ⟨X0, hX0C, _, R0, hV0⟩ := (hA_iff γ).mp hγA
      have hX0U : X0 = U := congrArg Prod.fst (hUγ (X0, R0) hV0)
      subst hX0U
      constructor
      · intro hzU; exact ⟨X0, hX0C, hzU⟩
      · rintro ⟨X, hXC, hzX⟩
        obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
        have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
        rcases hLeγ α hαA with rfl | hαγ
        · have hXU : X = X0 := congrArg Prod.fst (hUγ (X, R) hV)
          exact hXU ▸ hzX
        · exact ((hStage γ X0 RU hγOrd hVγ).2.2 α hαγ X R hV).2.1 z hzX
    · by_cases hγEmp : ∀ w, ¬ mem w γ
      · obtain ⟨hUemp, _⟩ := hValZ γ U RU hγEmp hVγ
        constructor
        · intro hzU; exact False.elim (hUemp z hzU)
        · rintro ⟨X, hXC, hzX⟩
          obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
          have hαEmp : ∀ w, ¬ mem w α := fun w hw => hγEmp w ((hγ_un w).mpr ⟨α, hαA, hw⟩)
          exact False.elim ((hValZ α X R hαEmp hV).1 z hzX)
      · push Not at hγEmp
        have hγLim : exEv.choose mem ![γ] Empty.elim exIsLimit.choose := by
          rw [exIsLimit.choose_spec]; refine ⟨hγEmp, fun β hβγ => ?_⟩
          obtain ⟨α, hαA, hβα⟩ := (hγ_un β).mp hβγ
          have hαOrd : exEv.choose mem ![α] Empty.elim exIsOrd.choose := ((hA_iff α).mp hαA).choose_spec.2.1
          have hαγ : mem α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          obtain ⟨β', hβ'⟩ := exists_succ hZF β
          have hβ'Ord := ord_succ (ord_mem hγOrd hβγ) hβ'
          have hβ'sub : ∀ w, mem w β' → mem w α := fun w hw => by
            rcases (hβ' w).mp hw with rfl | hwβ
            · exact hβα
            · exact ((exIsOrd.choose_spec V mem α).mp hαOrd).1 β hβα w hwβ
          rcases ord_subset_le hZF hβ'Ord hαOrd hβ'sub with rfl | hβ'α
          · exact ⟨β', hαγ, hβ'⟩
          · exact ⟨β', ((exIsOrd.choose_spec V mem γ).mp hγOrd).1 α hαγ β' hβ'α, hβ'⟩
        obtain ⟨hUlim, _⟩ := hValL γ U RU hγOrd hγLim hVγ
        constructor
        · intro hzU
          obtain ⟨β, hβγ, Xβ, Rβ, hVβ, hzβ⟩ := (hUlim z).mp hzU
          obtain ⟨α, hαA, hβα⟩ := (hγ_un β).mp hβγ
          obtain ⟨X, hXC, hαOrd, R, hV⟩ := (hA_iff α).mp hαA
          exact ⟨X, hXC, ((hStage α X R hαOrd hV).2.2 β hβα Xβ Rβ hVβ).2.1 z hzβ⟩
        · rintro ⟨X, hXC, hzX⟩
          obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : mem α A := (hA_iff α).mpr ⟨X, hXC, hα, R, hV⟩
          have hαγ : mem α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          exact (hUlim z).mpr ⟨α, hαγ, X, R, hV, hzX⟩
  -- Clause 4: Upward covering
  have hCoverS : ∀ A : V, (∀ a, mem a A → ∃ X, exEv.choose mem ![X] Empty.elim φS ∧ mem a X) →
      ∃ X : V, exEv.choose mem ![X] Empty.elim φS ∧ ∀ a, mem a A → mem a X := by
    intro A hA
    let φMinOrd : SetTheorySemiproposition 2 :=
      ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0]) ⋏
       (Rew.bind ![#1] Empty.elim ▹ exIsOrd.choose) ⋏
       (∃¹ (∃¹ ((Rew.bind ![#3, #1, #0] Empty.elim ▹ φVal) ⋏
                Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#2, #1]))) ⋏
       (Semiformula.ballMem #1
         (∀¹ (∀¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) 🡒
           ∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#3, #1])))))) ⋎
      ((∼(Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, &0])) ⋏
       (Rew.bind ![#1] Empty.elim ▹ isEmpty))
    have hMin_iff : ∀ a α : V, exEv.choose mem ![a, α] (fun _ => A) φMinOrd ↔
        (mem a A ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
         (∃ X R, exEv.choose mem ![α, X, R] Empty.elim φVal ∧ mem a X) ∧
         (∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X)) ∨
        (¬ mem a A ∧ ∀ z, ¬ mem z α) := by
      intro a α; dsimp only [φMinOrd]
      rw [ev_or, ev_and, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, tv_bvar, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr mem exIsOrd.choose (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
        exact and_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
      · rw [ev_ballMem, tv_bvar]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
        rw [ev_all]; refine forall_congr' fun X => ?_
        rw [ev_all]; refine forall_congr' fun R => ?_
        rw [ev_imp, ev_rew, ev_neg, ev_mem_op, tv_bvar, tv_bvar]
        exact imp_congr
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
      · rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![a, α] (fun _ : ℕ => A) (Rew.bind ![#1] Empty.elim #i)) = ![α] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun w : Empty => exTv.choose ![a, α] (fun _ : ℕ => A) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]; unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl
    have hFuncMin : ∀ a : V, ∃! α : V, exEv.choose mem ![a, α] (fun _ => A) φMinOrd := by
      intro a
      by_cases haA : mem a A
      · obtain ⟨X0, hSX0, haX0⟩ := hA a haA
        obtain ⟨α0, hα0, R0, hV0⟩ := (hS_iff X0).mp hSX0
        obtain ⟨α0', hα0'⟩ := exists_succ hZF α0
        have hα0'Ord := ord_succ hα0 hα0'
        let φHasA : SetTheorySemiproposition 1 :=
          ∃¹ (∃¹ ((Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal) ⋏
                  Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![(&0 : Semiterm ℒₛₑₜ ℕ 3), #1]))
        obtain ⟨D, hD⟩ := zf_sep hZF φHasA (fun _ => a) α0'
        have hD_iff : ∀ β : V, mem β D ↔ mem β α0' ∧ ∃ X R, exEv.choose mem ![β, X, R] Empty.elim φVal ∧ mem a X := by
          intro β; rw [hD]; refine and_congr Iff.rfl ?_
          dsimp only [φHasA]; rw [ev_exs]; refine exists_congr fun X => ?_
          rw [ev_exs]; refine exists_congr fun R => ?_
          rw [ev_and, ev_rew, ev_mem_op, tv_fvar, tv_bvar]
          exact and_congr
            (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim)) Iff.rfl
        obtain ⟨α, hαD, hαMin⟩ := zf_found hZF D ⟨α0, (hD_iff α0).mpr ⟨(hα0' α0).mpr (Or.inl rfl), X0, R0, hV0, haX0⟩⟩
        obtain ⟨hαα0', hαHit⟩ := (hD_iff α).mp hαD
        have hαOrd := ord_mem hα0'Ord hαα0'
        have hαLeast : ∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X := by
          intro β hβα X R hVβ haX
          exact hαMin β ((hD_iff β).mpr ⟨((exIsOrd.choose_spec V mem α0').mp hα0'Ord).1 α hαα0' β hβα, X, R, hVβ, haX⟩) hβα
        refine ⟨α, (hMin_iff a α).mpr (Or.inl ⟨haA, hαOrd, hαHit, hαLeast⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨_, hα'Ord, ⟨X', R', hV', haX'⟩, hα'Least⟩ | ⟨hno, _⟩
        · rcases ord_trichotomy hZF α' α hα'Ord hαOrd with rfl | hlt | hgt
          · rfl
          · exact False.elim (hαLeast α' hlt X' R' hV' haX')
          · obtain ⟨X, R, hV, haX⟩ := hαHit
            exact False.elim (hα'Least α hgt X R hV haX)
        · exact False.elim (hno haA)
      · refine ⟨eV, (hMin_iff a eV).mpr (Or.inr ⟨haA, heV⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨hyes, _⟩ | ⟨_, hEmp⟩
        · exact False.elim (haA hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h), fun h => False.elim (heV w h)⟩
    obtain ⟨B, hB_raw⟩ := zf_rep hZF φMinOrd (fun _ => A) hFuncMin A
    have hB_iff : ∀ α : V, mem α B ↔ ∃ a, mem a A ∧ exEv.choose mem ![α] Empty.elim exIsOrd.choose ∧
        (∃ X R, exEv.choose mem ![α, X, R] Empty.elim φVal ∧ mem a X) ∧
        (∀ β, mem β α → ∀ X R, exEv.choose mem ![β, X, R] Empty.elim φVal → ¬ mem a X) := by
      intro α; rw [hB_raw]; refine exists_congr fun a => ?_
      exact ⟨fun ⟨haA, h⟩ => by rcases (hMin_iff a α).mp h with ⟨_, h1, h2, h3⟩ | ⟨hno, _⟩; exact ⟨haA, h1, h2, h3⟩; exact False.elim (hno haA),
        fun ⟨haA, h1, h2, h3⟩ => ⟨haA, (hMin_iff a α).mpr (Or.inl ⟨haA, h1, h2, h3⟩)⟩⟩
    obtain ⟨γ, hγ_un⟩ := zf_union hZF B
    have hγOrd : exEv.choose mem ![γ] Empty.elim exIsOrd.choose :=
      ord_union (fun α hαB => ((hB_iff α).mp hαB).choose_spec.2.1) hγ_un
    obtain ⟨⟨Xγ, Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨Xγ, (hS_iff Xγ).mpr ⟨γ, hγOrd, Rγ, hVγ⟩, fun a haA => ?_⟩
    obtain ⟨α, hαMin, _⟩ := hFuncMin a
    rcases (hMin_iff a α).mp hαMin with ⟨_, hαOrd, ⟨Xα, Rα, hVα, haXα⟩, hαLeast⟩ | ⟨hno, _⟩
    · have hαB : mem α B := (hB_iff α).mpr ⟨a, haA, hαOrd, ⟨Xα, Rα, hVα, haXα⟩, hαLeast⟩
      rcases ord_subset_le hZF hαOrd hγOrd (fun w hw => (hγ_un w).mpr ⟨α, hαB, hw⟩) with rfl | hαγ
      · have hXeq : Xα = Xγ := congrArg Prod.fst (hUγ (Xα, Rα) hVα)
        exact hXeq ▸ haXα
      · exact ((hStage γ Xγ Rγ hγOrd hVγ).2.2 α hαγ Xα Rα hVα).2.1 a haXα
    · exact False.elim (hno haA)
  -- Clause 5: Def-closure
  have hDefS : ∀ X : V, exEv.choose mem ![X] Empty.elim φS →
      ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
        ∃ Y : V, exEv.choose mem ![Y] Empty.elim φS ∧
          ∃ Z : V, mem Z Y ∧ ∀ u, mem u Z ↔
            ∃ hu : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, hu⟩ :> p) Empty.elim ψ := by
    intro X hSX k ψ p
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp hSX
    obtain ⟨α', hα'⟩ := exists_succ hZF α
    have hα'Ord := ord_succ hα hα'
    obtain ⟨⟨Y, R'⟩, hV', _⟩ := hValU α' hα'Ord
    obtain ⟨hTrX, hWOX, _⟩ := hStage α X R hα hV
    have hOp := hValS α α' X R Y R' hα hα' hV hV'
    obtain ⟨Z, hZY, hZ⟩ := (hStep X R Y R' hTrX hWOX hOp).2.2.2.2 k ψ p
    exact ⟨Y, (hS_iff Y).mpr ⟨α', hα'Ord, R', hV'⟩, Z, hZY, hZ⟩
  -- Step 5: Invoke H2 to obtain ({x // P x}, mem|_P) ⊨ ZF!
  let P : V → Prop := fun x => ∃ X, exEv.choose mem ![X] Empty.elim φS ∧ mem x X
  let mP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  have hTransP : ∀ x y : V, P y → mem x y → P x := by
    rintro x y ⟨X, hSX, hyX⟩ hxy
    exact ⟨X, hSX, hTransS X hSX x y hyX hxy⟩
  have hZFP_raw := h2 V mem hZF_raw φS
    (fun X hSX => hTransS X ((ev_eq_raw mem φS ![X]).mpr hSX))
    (fun X Y hSX hSY => hTrichS X Y ((ev_eq_raw mem φS ![X]).mpr hSX) ((ev_eq_raw mem φS ![Y]).mpr hSY))
    (fun C hC =>
      let ⟨U, hSU, hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw mem φS ![X]).mpr (hC X hXC))
      ⟨U, (ev_eq_raw mem φS ![U]).mp hSU, hU⟩)
    (fun A hA =>
      let ⟨X, hSX, hX⟩ := hCoverS A (fun a haA =>
        let ⟨Y, hSY, haY⟩ := hA a haA; ⟨Y, (ev_eq_raw mem φS ![Y]).mpr hSY, haY⟩)
      ⟨X, (ev_eq_raw mem φS ![X]).mp hSX, hX⟩)
    (fun X hSX k ψ p =>
      let ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X ((ev_eq_raw mem φS ![X]).mpr hSX) k ψ p
      ⟨Y, (ev_eq_raw mem φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p))⟩)
  -- Convert hZFP_raw from H2's P_raw (using raw ev) to our P (using exEv.choose)
  let evRaw (W : Type) (m : W → W → Prop) {n : ℕ} (e : Fin n → W) (φ : SetTheorySemisentence n) : Prop :=
    let tv {k} (e : Fin k → W) : Semiterm ℒₛₑₜ Empty k → W :=
      @Semiterm.rec ℒₛₑₜ Empty k (fun _ => W) e Empty.elim (fun {_} f _ _ => f.elim)
    let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → W) : Prop :=
      @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
    @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → W) → Prop)
      (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e
  have hPfun : P = (fun x => ∃ X, evRaw V mem ![X] φS ∧ mem x X) :=
    funext fun x => propext (exists_congr fun X => and_congr (ev_eq_raw mem φS ![X]) Iff.rfl)
  have hZFP_rawP : ∀ ψ ∈ 𝗭𝗙, evRaw {x // P x} mP Fin.elim0 ψ := by
    dsimp only [mP]; rw [hPfun]; exact hZFP_raw
  have hZFP : ∀ ψ ∈ 𝗭𝗙, exEv.choose mP Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (ev_eq_raw mP ψ Fin.elim0).mpr (hZFP_rawP ψ hψ)
  -- Step 6: Instantiate H1's φOp & exTransfiniteL on ({x // P x}, mP) + absoluteness of φOp!
  obtain ⟨hFuncP_raw, _, _⟩ := hOpAll {x // P x} mP hZFP_rawP
  have hFuncP : ∀ X R : {x // P x}, ∃! p : {x // P x} × {x // P x},
      exEv.choose mP ![X, R, p.1, p.2] Empty.elim φOp := by
    intro X R; obtain ⟨p, hp, hpu⟩ := hFuncP_raw X R
    exact ⟨p, (ev_eq_raw mP φOp ![X, R, p.1, p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw mP φOp ![X, R, q.1, q.2]).mp hq)⟩
  obtain ⟨hValPU, hValPZ, hValPS, hValPL⟩ := (exTransfiniteL φOp).choose_spec {x // P x} mP hZFP hFuncP
  have hOpAbs : ∀ X R Y R' : {x // P x},
      exEv.choose mP ![X, R, Y, R'] Empty.elim φOp ↔
      exEv.choose mem ![X.1, R.1, Y.1, R'.1] Empty.elim φOp := fun X R Y R' =>
    (ev_eq_raw mP φOp ![X, R, Y, R']).trans
      ((hAbsRaw P hTransP hZFP_rawP X R Y R').trans (ev_eq_raw mem φOp ![X.1, R.1, Y.1, R'.1]).symm)
  -- Step 7: Prove (L_α^P, R_α^P) = (L_α^V, R_α^V) for all α ∈ Ord^V by definable ord_trans_ind!
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind ![#0] Empty.elim ▹ φS) ⋏ Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP := by
    intro x; dsimp only [P, φP]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
    exact and_congr (ev_congr mem φS (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).symm Iff.rfl
  let relVal : SetTheorySemisentence 3 := (exRelativize φP).choose φVal
  have hRelVal_iff : ∀ a b c : {x // P x},
      exEv.choose mem ![a.1, b.1, c.1] Empty.elim relVal ↔
      exEv.choose mP ![a, b, c] Empty.elim φVal := by
    intro a b c
    have h := (exRelativize φP).choose_spec mem P hφP_iff ![a, b, c] Empty.elim φVal
    refine (ev_congr mem relVal ?_ ?_).trans h
    · funext i; fin_cases i <;> rfl
    · funext w; exact w.elim
  let φAgree : SetTheorySemiproposition 1 :=
    (Rew.bind ![#0] Empty.elim ▹ φP) ⋏
    (∃¹ (∃¹ ((Rew.bind ![#1] Empty.elim ▹ φP) ⋏
            (Rew.bind ![#0] Empty.elim ▹ φP) ⋏
            (Rew.bind ![#2, #1, #0] Empty.elim ▹ relVal) ⋏
            (Rew.bind ![#2, #1, #0] Empty.elim ▹ φVal))))
  have hAgree_iff : ∀ α : V, exEv.choose mem ![α] (fun _ => eV) φAgree ↔
      P α ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose mem ![α, X, R] Empty.elim relVal ∧
        exEv.choose mem ![α, X, R] Empty.elim φVal := by
    intro α; dsimp only [φAgree]
    rw [ev_and, ev_rew]
    refine and_congr
      ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).trans (hφP_iff α).symm) ?_
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_and, ev_and, ev_rew, ev_rew, ev_rew, ev_rew]
    refine and_congr
      ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 1) (funext fun w => w.elim)).trans (hφP_iff X).symm)
      (and_congr
        ((ev_congr mem φP (funext fun i => by fin_cases i; exact tv_bvar _ _ 0) (funext fun w => w.elim)).trans (hφP_iff R).symm)
        (and_congr
          (ev_congr mem relVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))
          (ev_congr mem φVal (funext fun i => by fin_cases i <;> exact tv_bvar _ _ _) (funext fun w => w.elim))))
  have hAllAgree : ∀ α : V, exEv.choose mem ![α] Empty.elim exIsOrd.choose →
      exEv.choose mem ![α] (fun _ => eV) φAgree := by
    refine ord_trans_ind hZF φAgree (fun _ => eV) fun α hα ih_raw => (hAgree_iff α).mpr ?_
    have ih : ∀ β, mem β α → P β ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose mem ![β, X, R] Empty.elim relVal ∧ exEv.choose mem ![β, X, R] Empty.elim φVal :=
      fun β hβα => (hAgree_iff β).mp (ih_raw β hβα)
    -- Every ordinal α ∈ Ord^V satisfies P α (via α ∈ L_{succ α}!)
    have hαP : P α := by
      obtain ⟨α', hα'⟩ := exists_succ hZF α
      have hα'Ord := ord_succ hα hα'
      obtain ⟨⟨Y, R'⟩, hV', _⟩ := hValU α' hα'Ord
      have hαY := ((hOrdInL α' Y R' hα'Ord hV' α).mpr ((hα' α).mpr (Or.inl rfl))).1
      exact ⟨Y, (hS_iff Y).mpr ⟨α', hα'Ord, R', hV'⟩, hαY⟩
    let αP : {x // P x} := ⟨α, hαP⟩
    have hαPOrd : exEv.choose mP ![αP] Empty.elim exIsOrd.choose :=
      (isOrd_abs_trans P hTransP α hαP).mpr hα
    obtain ⟨⟨XP, RP⟩, hVP, _⟩ := hValPU αP hαPOrd
    obtain ⟨⟨XV, RV⟩, hVV, _⟩ := hValU α hα
    have hEqPair : XP.1 = XV ∧ RP.1 = RV := by
      rcases ord_cases hZF hα with hEmp | ⟨β, hβα, hαs⟩ | hLim
      · obtain ⟨hXVemp, hRVemp⟩ := hValZ α XV RV hEmp hVV
        obtain ⟨hXPemp, hRPemp⟩ := hValPZ αP XP RP (fun z hz => hEmp z.1 hz) hVP
        refine ⟨(hExt XP.1 XV).mpr fun z => ⟨fun hz => False.elim (hXPemp ⟨z, hTransP z XP.1 XP.2 hz⟩ hz), fun hz => False.elim (hXVemp z hz)⟩,
                (hExt RP.1 RV).mpr fun z => ⟨fun hz => False.elim (hRPemp ⟨z, hTransP z RP.1 RP.2 hz⟩ hz), fun hz => False.elim (hRVemp z hz)⟩⟩
      · obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih β hβα
        let βP : {x // P x} := ⟨β, hβP⟩
        have hβPOrd : exEv.choose mP ![βP] Empty.elim exIsOrd.choose :=
          (isOrd_abs_trans P hTransP β hβP).mpr (ord_mem hα hβα)
        have hVβP : exEv.choose mP ![βP, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩] Empty.elim φVal :=
          (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
        have hαPs : ∀ z : {x // P x}, mP z αP ↔ z = βP ∨ mP z βP := fun z => by
          change mem z.1 α ↔ z = βP ∨ mem z.1 β; rw [hαs z.1, Subtype.ext_iff]
        have hOpP := hValPS βP αP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩ XP RP hβPOrd hαPs hVβP hVP
        have hOpV1 : exEv.choose mem ![Xβ, Rβ, XP.1, RP.1] Empty.elim φOp :=
          (hOpAbs ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩ XP RP).mp hOpP
        have hOpV2 : exEv.choose mem ![Xβ, Rβ, XV, RV] Empty.elim φOp :=
          hValS β α Xβ Rβ XV RV (ord_mem hα hβα) hαs hVβV hVV
        obtain ⟨_, _, hUop⟩ := hFunc Xβ Rβ
        have heq := (hUop (XP.1, RP.1) hOpV1).trans (hUop (XV, RV) hOpV2).symm
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · have hLim' := (exIsLimit.choose_spec V mem α).mp hLim
        have hαPLim : exEv.choose mP ![αP] Empty.elim exIsLimit.choose := by
          rw [exIsLimit.choose_spec]
          refine ⟨let ⟨z, hz⟩ := hLim'.1; ⟨⟨z, hTransP z α hαP hz⟩, hz⟩, fun βP hβP => ?_⟩
          obtain ⟨γ, hγα, hγs⟩ := hLim'.2 βP.1 hβP
          refine ⟨⟨γ, hTransP γ α hαP hγα⟩, hγα, fun z => by
            change mem z.1 γ ↔ z = βP ∨ mem z.1 βP.1; rw [hγs z.1, Subtype.ext_iff]⟩
        obtain ⟨hXPlim, hRPlim⟩ := hValPL αP XP RP hαPOrd hαPLim hVP
        obtain ⟨hXVlim, hRVlim⟩ := hValL α XV RV hα hLim hVV
        refine ⟨(hExt XP.1 XV).mpr fun z => ?_, (hExt RP.1 RV).mpr fun q => ?_⟩
        · constructor
          · intro hz
            obtain ⟨βP, hβP, AP, BP, hVβP, hzA⟩ := (hXPlim ⟨z, hTransP z XP.1 XP.2 hz⟩).mp hz
            obtain ⟨_, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            obtain ⟨_, _, hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hAeq : AP = ⟨Xβ, hXβP⟩ := congrArg Prod.fst ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩) hVβP2).symm)
            have hA1 : AP.1 = Xβ := congrArg Subtype.val hAeq
            exact (hXVlim z).mpr ⟨βP.1, hβP, Xβ, Rβ, hVβV, hA1 ▸ hzA⟩
          · intro hz
            obtain ⟨β, hβα, A, B, hVβV, hzA⟩ := (hXVlim z).mp hz
            obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV2⟩ := ih β hβα
            obtain ⟨_, _, hUβV⟩ := hValU β (ord_mem hα hβα)
            have hAeq : A = Xβ := congrArg Prod.fst ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hzXβ : mem z Xβ := hAeq ▸ hzA
            have hzP : P z := hTransP z Xβ hXβP hzXβ
            have hVβP := (hRelVal_iff ⟨β, hβP⟩ ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            exact (hXPlim ⟨z, hzP⟩).mpr ⟨⟨β, hβP⟩, hβα, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩, hVβP, hzXβ⟩
        · constructor
          · intro hq
            obtain ⟨βP, hβP, AP, BP, hVβP, hqB⟩ := (hRPlim ⟨q, hTransP q RP.1 RP.2 hq⟩).mp hq
            obtain ⟨_, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            obtain ⟨_, _, hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hBeq : BP = ⟨Rβ, hRβP⟩ := congrArg Prod.snd ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩) hVβP2).symm)
            have hB1 : BP.1 = Rβ := congrArg Subtype.val hBeq
            exact (hRVlim q).mpr ⟨βP.1, hβP, Xβ, Rβ, hVβV, hB1 ▸ hqB⟩
          · intro hq
            obtain ⟨β, hβα, A, B, hVβV, hqB⟩ := (hRVlim q).mp hq
            obtain ⟨hβP, Xβ, Rβ, hXβP, hRβP, hVβRel, hVβV2⟩ := ih β hβα
            obtain ⟨_, _, hUβV⟩ := hValU β (ord_mem hα hβα)
            have hBeq : B = Rβ := congrArg Prod.snd ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hqRβ : mem q Rβ := hBeq ▸ hqB
            have hqP : P q := hTransP q Rβ hRβP hqRβ
            have hVβP := (hRelVal_iff ⟨β, hβP⟩ ⟨Xβ, hXβP⟩ ⟨Rβ, hRβP⟩).mp hVβRel
            exact (hRPlim ⟨q, hqP⟩).mpr ⟨⟨β, hβP⟩, hβα, ⟨Xβ, hXβP⟩, ⟨Rβ, hRβP⟩, hVβP, hqRβ⟩
    refine ⟨hαP, XV, RV, hEqPair.1 ▸ XP.2, hEqPair.2 ▸ RP.2, ?_, hVV⟩
    have hRel := (hRelVal_iff αP XP RP).mpr hVP
    rw [hEqPair.1, hEqPair.2] at hRel; exact hRel
  -- Step 8: Assemble all 6 clauses of parent H1!
  refine ⟨φS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hSX; exact hTransS X ((ev_eq_raw mem φS ![X]).mpr hSX)
  · intro X Y hSX hSY; exact hTrichS X Y ((ev_eq_raw mem φS ![X]).mpr hSX) ((ev_eq_raw mem φS ![Y]).mpr hSY)
  · intro C hC
    obtain ⟨U, hSU, hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw mem φS ![X]).mpr (hC X hXC))
    exact ⟨U, (ev_eq_raw mem φS ![U]).mp hSU, hU⟩
  · intro A hA
    obtain ⟨X, hSX, hX⟩ := hCoverS A (fun a haA =>
      let ⟨Y, hSY, haY⟩ := hA a haA; ⟨Y, (ev_eq_raw mem φS ![Y]).mpr hSY, haY⟩)
    exact ⟨X, (ev_eq_raw mem φS ![X]).mp hSX, hX⟩
  · intro X hSX k ψ p
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X ((ev_eq_raw mem φS ![X]).mpr hSX) k ψ p
    exact ⟨Y, (ev_eq_raw mem φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
      (exists_congr fun hu => ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p))⟩
  · intro X hSX
    obtain ⟨α, hα, R, hV⟩ := (hS_iff X).mp ((ev_eq_raw mem φS ![X]).mpr hSX)
    obtain ⟨_, hWOX, _⟩ := hStage α X R hα hV
    obtain ⟨_, hAsym, hMin⟩ := (hWO_iff_raw X R).mp hWOX
    obtain ⟨_, X', R', _, hR'P, _, hV'⟩ := (hAgree_iff α).mp (hAllAgree α hα)
    obtain ⟨_, _, hU⟩ := hValU α hα
    have heq := (hU (X, R) hV).trans (hU (X', R') hV').symm
    have hReq : R = R' := congrArg Prod.snd heq
    have hRP : P R := hReq ▸ hR'P
    obtain ⟨W, hSW, hRW⟩ := hRP
    refine ⟨R, ⟨W, (ev_eq_raw mem φS ![W]).mp hSW, hRW⟩, ?_, ?_⟩
    · intro a b ha hb ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      exact hAsym a b ha hb ⟨⟨q1, hq1, (ev_eq_raw mem SetTheory.kpair.dfn ![q1, a, b]).mpr h1⟩,
        ⟨q2, hq2, (ev_eq_raw mem SetTheory.kpair.dfn ![q2, b, a]).mpr h2⟩⟩
    · intro W0 hW0 hW0ne
      obtain ⟨m, hmW0, hmMin⟩ := hMin W0 hW0 hW0ne
      exact ⟨m, hmW0, fun y hy hne =>
        let ⟨q, hqR, hqk⟩ := hmMin y hy hne
        ⟨q, hqR, (ev_eq_raw mem SetTheory.kpair.dfn ![q, m, y]).mp hqk⟩⟩

end OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1


namespace OMACombCase1


-- Reused by lts-wiki: OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean (LTS 11f4e73). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11f4e7370d10c88084285a0edf6fa6345e013807/proofs/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
# Closure under set operations in a model of ZF

The construction uses the Tarski evaluation and basic model lemmas of Narden91's
Constant14 reductions. Absoluteness of the minimal inductive set uses the argument
of Narden91 and KevinBigham in `Constant14.c14_le_20.R1.H1.R1.H2`.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace OMA.Constant14Step

open OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1

open private zf_power zf_inf
  from OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1

private structure Model where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ

private instance : CoeSort Model Type := ⟨Model.V⟩
private instance (M : Model) : Membership M M := ⟨fun b a => M.mem a b⟩

variable {M : Model}

private abbrev Holds (M : Model) {n : ℕ} (e : Fin n → M) (φ : SetTheorySemisentence n) : Prop :=
  exEv.choose M.mem e Empty.elim φ

private theorem extensionality {x y : M} (h : ∀ z : M, z ∈ x ↔ z ∈ y) : x = y :=
  (zf_ext M.sat x y).mpr h

private noncomputable def zero (M : Model) : M := (zf_empty M.sat).choose

@[local simp] private theorem not_mem_zero (x : M) : x ∉ zero M :=
  (zf_empty M.sat).choose_spec x

private noncomputable def pair (x y : M) : M := (zf_pair M.sat x y).choose

@[local simp] private theorem mem_pair (x y z : M) : z ∈ pair x y ↔ z = x ∨ z = y :=
  (zf_pair M.sat x y).choose_spec z

private noncomputable def join (x : M) : M := (zf_union M.sat x).choose

@[local simp] private theorem mem_join (x z : M) : z ∈ join x ↔ ∃ w : M, w ∈ x ∧ z ∈ w :=
  (zf_union M.sat x).choose_spec z

private noncomputable def upair (x y : M) : M := join (pair x y)

@[local simp] private theorem mem_upair (x y z : M) : z ∈ upair x y ↔ z ∈ x ∨ z ∈ y := by
  simp [upair]

private noncomputable def add (x s : M) : M := upair (pair x x) s

@[local simp] private theorem mem_add (x s z : M) : z ∈ add x s ↔ z = x ∨ z ∈ s := by
  simp [add]

private noncomputable def kp (x y : M) : M := pair (pair x x) (pair x y)

@[local simp] private theorem holds_kpair (q x y : M) : Holds M ![q,x,y] kpair.dfn ↔ q = kp x y := by
  have h : Holds M ![kp x y,x,y] kpair.dfn := by
    apply (kpair_eval_iff M.sat _ _ _).mpr
    exact ⟨pair x x, pair x y, fun w => (mem_pair x x w).trans or_self_iff,
      mem_pair x y, mem_pair _ _⟩
  exact ⟨fun g => kpair_uniq M.sat g h, fun e => e.symm ▸ h⟩

private theorem kp_inj {x y a b : M} (h : kp x y = kp a b) : x = a ∧ y = b := by
  exact kpair_inj M.sat ((holds_kpair (kp x y) x y).mpr rfl) ((holds_kpair (kp x y) a b).mpr h)

private def En (R a b : M) : Prop := kp a b ∈ R

private def enF : SetTheorySemisentence 3 := “R a b. ∃ q ∈ R, !kpair.dfn q a b”

private theorem sep {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (X : M) :
    ∃ Y : M, ∀ x : M, x ∈ Y ↔ x ∈ X ∧ Holds M (x :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i, h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 1) ℕ 1 :=
    Rew.bind ((#0 : Semiterm ℒₛₑₜ ℕ 1) :> fun i : Fin n => &i.val) Empty.elim
  obtain ⟨Y, hY⟩ := zf_sep M.sat (ρ ▹ φ) ε X
  refine ⟨Y, fun x => (hY x).trans (and_congr_right fun _ => ?_)⟩
  rw [ev_rew]
  apply ev_congr
  · funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar _ _ _
    | succ i =>
      change exTv.choose ![x] ε (&i.val) = e i
      rw [exTv.choose_spec.2]
      simp [ε, i.isLt]
  · exact Subsingleton.elim _ _

private theorem rep {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M)
    (h : ∀ x : M, ∃! y : M, Holds M (x :> y :> e) φ) (X : M) :
    ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ Holds M (x :> y :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i, h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 2) ℕ 2 :=
    Rew.bind ((#0 : Semiterm ℒₛₑₜ ℕ 2) :> #1 :> fun i : Fin n => &i.val) Empty.elim
  have H (x y : M) : exEv.choose M.mem ![x,y] ε (ρ ▹ φ) ↔ Holds M (x :> y :> e) φ := by
    rw [ev_rew]
    apply ev_congr
    · funext i
      cases i using Fin.cases with
      | zero => exact tv_bvar _ _ _
      | succ i =>
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ _
        | succ i =>
          change exTv.choose ![x,y] ε (&i.val) = e i
          rw [exTv.choose_spec.2]
          simp [ε, i.isLt]
    · exact Subsingleton.elim _ _
  obtain ⟨Y, hY⟩ := zf_rep M.sat (ρ ▹ φ) ε (fun x => (existsUnique_congr (H x ·)).mpr (h x)) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr_right fun _ => H x y)⟩

private theorem ev_app1 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 1)
    (i0 : Fin m) : Holds M e (φ ⇜ ![#i0]) ↔ Holds M ![e i0] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i; exact tv_bvar _ _ _
  · rfl

private theorem ev_app2 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 2)
    (i0 i1 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1]) ↔ Holds M ![e i0, e i1] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app3 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 3)
    (i0 i1 i2 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2]) ↔ Holds M ![e i0, e i1, e i2] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app4 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 4)
    (i0 i1 i2 i3 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3]) ↔ Holds M ![e i0, e i1, e i2, e i3] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app5 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 5)
    (i0 i1 i2 i3 i4 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app6 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 6)
    (i0 i1 i2 i3 i4 i5 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4, #i5]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4, e i5] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app7 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 7)
    (i0 i1 i2 i3 i4 i5 i6 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4, #i5, #i6]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4, e i5, e i6] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem holds_en (R a b : M) : Holds M ![R,a,b] enF ↔ En R a b := by
  unfold enF Holds
  rw [ev_bexsMem, tv_bvar]
  change (∃ q : M, q ∈ R ∧ Holds M (q :> ![R,a,b]) (kpair.dfn ⇜ ![#0,#2,#3])) ↔ _
  simp only [ev_app3, holds_kpair]
  change (∃ q : M, q ∈ R ∧ q = kp a b) ↔ kp a b ∈ R
  aesop

private abbrev Sub (A B : M) : Prop := ∀ z : M, z ∈ A → z ∈ B

private theorem hSub (A B : M) : Holds M ![A,B] isSubsetOf ↔ Sub A B := by
  unfold Holds isSubsetOf
  rw [ev_ballMem, tv_bvar]
  simp only [ev_mem_op, tv_bvar]
  rfl

private theorem hEmpty (x : M) : Holds M ![x] isEmpty ↔ x = zero M := by
  have h : Holds M ![x] isEmpty ↔ ∀ z : M, z ∉ x := by
    simp only [Holds, isEmpty, ev_all, ev_neg, ev_mem_op, tv_bvar]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => iff_of_false (h z) (not_mem_zero z), ?_⟩
  rintro rfl z
  exact not_mem_zero z

private noncomputable def succ (a : M) : M := add a a

private theorem hSucc (b a : M) : Holds M ![b,a] isSucc ↔ b = succ a := by
  have h : Holds M ![b,a] isSucc ↔ ∀ z : M, z ∈ b ↔ z = a ∨ z ∈ a := by
    simp only [Holds, isSucc, ev_all, ev_iff, ev_or, ev_mem_op, ev_eq_op, tv_bvar]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => (h z).trans (mem_add _ _ _).symm, ?_⟩
  rintro rfl
  exact mem_add _ _

private noncomputable def pow (A : M) : M := (zf_power M.sat A).choose

@[local simp] private theorem mem_pow (A z : M) : z ∈ pow A ↔ Sub z A :=
  (zf_power M.sat A).choose_spec z

private def prodCond : SetTheorySemisentence 3 := “q A B. ∃ a ∈ A, ∃ b ∈ B, !kpair.dfn q a b”

private theorem hProdCond (q A B : M) : Holds M ![q,A,B] prodCond ↔
    ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  simp only [prodCond, Holds, ev_bexsMem, tv_bvar, ev_app3, holds_kpair]
  rfl

private theorem prod_exists (A B : M) : ∃ T : M, ∀ q : M,
    q ∈ T ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  obtain ⟨T, hT⟩ := sep prodCond ![A,B] (pow (pow (upair A B)))
  refine ⟨T, fun q => (hT q).trans ?_⟩
  rw [hProdCond]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  simp only [kp, mem_pow, Sub, mem_pair, mem_upair]
  intro t ht u hu
  rcases ht with rfl | rfl
  · have h := (mem_pair a a u).mp hu
    rcases h with rfl | rfl <;> exact Or.inl ha
  · have h := (mem_pair a b u).mp hu
    rcases h with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb

private noncomputable def prod (A B : M) : M := (prod_exists A B).choose

private theorem mem_prod (A B q : M) : q ∈ prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b :=
  (prod_exists A B).choose_spec q

private theorem kp_mem_prod {A B a b : M} : kp a b ∈ prod A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_prod]
  refine ⟨?_, fun ⟨ha,hb⟩ => ⟨a,ha,b,hb,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

private theorem hProd (T A B : M) : Holds M ![T,A,B] prod.dfn ↔ T = prod A B := by
  have h : Holds M ![T,A,B] prod.dfn ↔ ∀ q : M, q ∈ T ↔ Holds M ![q,A,B] prodCond := by
    simp only [Holds, prod.dfn, prodCond, ev_all, ev_iff, ev_mem_op, ev_bexsMem, tv_bvar,
      ev_app3]
    rfl
  rw [h]
  simp only [hProdCond, ← mem_prod]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private theorem hPair (s a b : M) : Holds M ![s,a,b] doubleton.dfn ↔ s = pair a b := by
  have h : Holds M ![s,a,b] doubleton.dfn ↔ ∀ q : M, q ∈ s ↔ q = a ∨ q = b := by
    simp only [Holds, doubleton.dfn, ev_all, ev_iff, ev_or, ev_eq_op, ev_mem_op, tv_bvar]
    rfl
  rw [h]
  simp only [← mem_pair]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private theorem hJoin (s A : M) : Holds M ![s,A] sUnion.dfn ↔ s = join A := by
  have h : Holds M ![s,A] sUnion.dfn ↔ ∀ q : M, q ∈ s ↔ ∃ b ∈ A, q ∈ b := by
    simp only [Holds, sUnion.dfn, ev_all, ev_iff, ev_bexsMem, ev_mem_op, tv_bvar]
    rfl
  rw [h]
  simp only [← mem_join]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private noncomputable def bound (r : M) : M := join (join r)

private theorem bounds_of_en {r a b : M} (h : En r a b) : a ∈ bound r ∧ b ∈ bound r := by
  have h1 : pair a a ∈ join r := (mem_join _ _).mpr ⟨kp a b, h, (mem_pair _ _ _).mpr (Or.inl rfl)⟩
  have h2 : pair a b ∈ join r := (mem_join _ _).mpr ⟨kp a b, h, (mem_pair _ _ _).mpr (Or.inr rfl)⟩
  exact ⟨(mem_join _ _).mpr ⟨pair a a, h1, (mem_pair _ _ _).mpr (Or.inl rfl)⟩,
    (mem_join _ _).mpr ⟨pair a b, h2, (mem_pair _ _ _).mpr (Or.inr rfl)⟩⟩

private def fstCond : SetTheorySemisentence 2 := “x r. ∃ y, !enF r x y”

private def sndCond : SetTheorySemisentence 2 := “y r. ∃ x, !enF r x y”

private theorem hFstCond (x r : M) : Holds M ![x,r] fstCond ↔ ∃ y : M, En r x y := by
  simp only [fstCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

private theorem hSndCond (y r : M) : Holds M ![y,r] sndCond ↔ ∃ x : M, En r x y := by
  simp only [sndCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

private theorem fst_exists (r : M) : ∃ A : M, ∀ a : M, a ∈ A ↔ ∃ b : M, En r a b := by
  obtain ⟨A,hA⟩ := sep fstCond ![r] (bound r)
  refine ⟨A, fun a => (hA a).trans ?_⟩
  rw [hFstCond]
  exact ⟨And.right, fun ⟨b,h⟩ => ⟨(bounds_of_en h).1,b,h⟩⟩

private theorem snd_exists (r : M) : ∃ A : M, ∀ b : M, b ∈ A ↔ ∃ a : M, En r a b := by
  obtain ⟨A,hA⟩ := sep sndCond ![r] (bound r)
  refine ⟨A, fun b => (hA b).trans ?_⟩
  rw [hSndCond]
  exact ⟨And.right, fun ⟨a,h⟩ => ⟨(bounds_of_en h).2,a,h⟩⟩

private noncomputable def fst (r : M) : M := (fst_exists r).choose
private noncomputable def snd (r : M) : M := (snd_exists r).choose

private theorem mem_fst {a r : M} : a ∈ fst r ↔ ∃ b : M, En r a b := (fst_exists r).choose_spec a
private theorem mem_snd {b r : M} : b ∈ snd r ↔ ∃ a : M, En r a b := (snd_exists r).choose_spec b

private def fstF : SetTheorySemisentence 2 := “A r. ∀ x, x ∈ A ↔ !fstCond x r”
private def sndF : SetTheorySemisentence 2 := “A r. ∀ y, y ∈ A ↔ !sndCond y r”

private theorem hFst (A r : M) : Holds M ![A,r] fstF ↔ A = fst r := by
  have h : Holds M ![A,r] fstF ↔ ∀ x : M, x ∈ A ↔ x ∈ fst r := by
    simp only [fstF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, ev_app2, hFstCond, ← mem_fst]
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private theorem hSnd (A r : M) : Holds M ![A,r] sndF ↔ A = snd r := by
  have h : Holds M ![A,r] sndF ↔ ∀ x : M, x ∈ A ↔ x ∈ snd r := by
    simp only [sndF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, ev_app2, hSndCond, ← mem_snd]
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private structure TransEmb (M N : Model) where
  f : M → N
  inj : Function.Injective f
  iff_mem : ∀ {a b : M}, f a ∈ f b ↔ a ∈ b
  down : ∀ {a : M} {b : N}, b ∈ f a → ∃ x : M, f x = b

namespace TransEmb

variable {N : Model} (e : TransEmb M N)

private theorem by_mem {a : M} {b : N}
    (h : ∀ z : M, e.f z ∈ b ↔ z ∈ a)
    (hb : ∀ z : N, z ∈ b → ∃ w : M, e.f w = z) : e.f a = b := by
  apply extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := e.down hz
    exact (h w).mpr (e.iff_mem.mp hz)
  · intro hz
    obtain ⟨w, rfl⟩ := hb z hz
    exact e.iff_mem.mpr ((h w).mp hz)

private theorem zero_eq : e.f (zero M) = zero N :=
  e.by_mem (by simp) (fun z hz => (not_mem_zero z hz).elim)

private theorem pair_eq (a b : M) : e.f (pair a b) = pair (e.f a) (e.f b) := by
  apply e.by_mem
  · intro z
    simp only [mem_pair, e.inj.eq_iff]
  · intro z hz
    rcases (mem_pair _ _ _).mp hz with rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩

private theorem join_eq (a : M) : e.f (join a) = join (e.f a) := by
  apply e.by_mem
  · intro z
    simp only [mem_join]
    constructor
    · rintro ⟨w,hw,hz⟩
      obtain ⟨t,rfl⟩ := e.down hw
      exact ⟨t,e.iff_mem.mp hw,e.iff_mem.mp hz⟩
    · rintro ⟨w,hw,hz⟩
      exact ⟨e.f w,e.iff_mem.mpr hw,e.iff_mem.mpr hz⟩
  · intro z hz
    obtain ⟨w,hw,hz⟩ := (mem_join _ _).mp hz
    obtain ⟨t,rfl⟩ := e.down hw
    exact e.down (a := t) hz

private theorem add_eq (a b : M) : e.f (add a b) = add (e.f a) (e.f b) := by
  simp only [add, upair, e.join_eq, e.pair_eq]

private theorem succ_eq (a : M) : e.f (succ a) = succ (e.f a) := e.add_eq a a

private theorem kp_eq (a b : M) : e.f (kp a b) = kp (e.f a) (e.f b) := by
  simp only [kp, e.pair_eq]

private theorem en_iff {r a b : M} : En (e.f r) (e.f a) (e.f b) ↔ En r a b := by
  unfold En
  rw [← e.kp_eq, e.iff_mem]

private theorem en_down {r : M} {a b : N} (h : En (e.f r) a b) :
    (∃ x : M, e.f x = a) ∧ (∃ y : M, e.f y = b) := by
  have hB := bounds_of_en h
  have H (z : N) (hz : z ∈ bound (e.f r)) : ∃ w : M, e.f w = z := by
    apply e.down (a := bound r)
    simpa only [bound, e.join_eq] using hz
  exact ⟨H a hB.1, H b hB.2⟩

private theorem prod_eq (a b : M) : e.f (prod a b) = prod (e.f a) (e.f b) := by
  have h (z : N) (hz : z ∈ prod (e.f a) (e.f b)) :
      ∃ x y : M, x ∈ a ∧ y ∈ b ∧ z = e.f (kp x y) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
    obtain ⟨u,rfl⟩ := e.down hx
    obtain ⟨v,rfl⟩ := e.down hy
    exact ⟨u,v,e.iff_mem.mp hx,e.iff_mem.mp hy,(e.kp_eq _ _).symm⟩
  apply e.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,he⟩ := h _ hz
      exact (mem_prod _ _ _).mpr ⟨x,hx,y,hy,e.inj he⟩
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
      simpa only [e.kp_eq] using kp_mem_prod.mpr ⟨e.iff_mem.mpr hx,e.iff_mem.mpr hy⟩
  · intro z hz
    obtain ⟨x,y,_,_,he⟩ := h z hz
    exact ⟨kp x y,he.symm⟩

private theorem fst_eq (r : M) : e.f (fst r) = fst (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_fst]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨y,rfl⟩ := (e.en_down hb).2
      exact ⟨y,e.en_iff.mp hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨e.f b,e.en_iff.mpr hb⟩
  · intro z hz
    obtain ⟨b,hb⟩ := mem_fst.mp hz
    exact (e.en_down hb).1

private theorem snd_eq (r : M) : e.f (snd r) = snd (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_snd]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := (e.en_down ha).1
      exact ⟨x,e.en_iff.mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨e.f a,e.en_iff.mpr ha⟩
  · intro z hz
    obtain ⟨a,ha⟩ := mem_snd.mp hz
    exact (e.en_down ha).2

private theorem subset_iff {a b : M} : Sub (e.f a) (e.f b) ↔ Sub a b := by
  constructor
  · intro h x hx
    exact e.iff_mem.mp (h _ (e.iff_mem.mpr hx))
  · intro h x hx
    obtain ⟨z,rfl⟩ := e.down hx
    exact e.iff_mem.mpr (h z (e.iff_mem.mp hx))

end TransEmb

private def InductiveSet (W : M) : Prop := zero M ∈ W ∧ ∀ x ∈ W, succ x ∈ W

private theorem holds_inductive (W : M) : Holds M ![W] IsInductive.dfn ↔ InductiveSet W := by
  simp only [IsInductive.dfn, Holds, ev_all, ev_and, ev_imp, ev_ballMem, ev_mem_op, ev_app1,
    ev_app2, tv_bvar, hEmpty, hSucc]
  change (∀ z : M, z = zero M → z ∈ W) ∧ (∀ x ∈ W, ∀ y : M, y = succ x → y ∈ W) ↔ _
  simp [InductiveSet]

private def inOmegaF : SetTheorySemisentence 1 := “x. ∀ I, !IsInductive.dfn I → x ∈ I”

private theorem holds_inOmega (x : M) : Holds M ![x] inOmegaF ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  simp only [inOmegaF, Holds, ev_all, ev_imp, ev_app1, holds_inductive, ev_mem_op, tv_bvar]
  rfl

private theorem omega_exists (M : Model) : ∃ W : M, ∀ x : M, x ∈ W ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  obtain ⟨I,h0,hs⟩ := zf_inf M.sat
  have hI : InductiveSet I := ⟨h0 _ not_mem_zero, fun x hx => hs x hx _ (mem_add _ _)⟩
  obtain ⟨W,hW⟩ := sep inOmegaF Fin.elim0 I
  refine ⟨W, fun x => (hW x).trans ?_⟩
  rw [show (x :> (Fin.elim0 : Fin 0 → M)) = ![x] from funext fun i => by fin_cases i; rfl, holds_inOmega]
  exact ⟨And.right, fun h => ⟨h I hI,h⟩⟩

private noncomputable def omega (M : Model) : M := (omega_exists M).choose

private theorem mem_omega (x : M) : x ∈ omega M ↔ ∀ I : M, InductiveSet I → x ∈ I :=
  (omega_exists M).choose_spec x

private theorem zero_omega (M : Model) : zero M ∈ omega M := (mem_omega _).mpr fun _ h => h.1

private theorem succ_omega {x : M} (h : x ∈ omega M) : succ x ∈ omega M :=
  (mem_omega _).mpr fun I hi => hi.2 _ ((mem_omega _).mp h I hi)

private theorem holds_omega (w : M) : Holds M ![w] isω ↔ w = omega M := by
  have h : Holds M ![w] isω ↔ ∀ x : M, x ∈ w ↔ x ∈ omega M := by
    simp only [isω, Holds, ev_all, ev_iff, ev_imp, ev_app1, holds_inductive, ev_mem_op, tv_bvar, mem_omega]
    have he (x : M) : (∀ I : M, InductiveSet I → x ∈ I) = ((fun x => ∀ I : M, InductiveSet I → x ∈ I) x) := rfl
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private theorem nat_ind {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M)
    (h0 : Holds M (zero M :> e) φ)
    (hs : ∀ x ∈ omega M, Holds M (x :> e) φ → Holds M (succ x :> e) φ) :
    ∀ x ∈ omega M, Holds M (x :> e) φ := by
  obtain ⟨C,hC⟩ := sep φ e (omega M)
  have hI : InductiveSet C := by
    refine ⟨(hC _).mpr ⟨zero_omega M,h0⟩, fun x hx => ?_⟩
    obtain ⟨hx,hh⟩ := (hC x).mp hx
    exact (hC _).mpr ⟨succ_omega hx,hs x hx hh⟩
  exact fun x hx => ((hC x).mp ((mem_omega x).mp hx C hI)).2

private abbrev Ord (a : M) : Prop := Holds M ![a] exIsOrd.choose

private theorem nat_ord {a : M} (h : a ∈ omega M) : Ord a := by
  exact nat_ind exIsOrd.choose ![] (ord_empty not_mem_zero)
    (fun x _ hx => ord_succ hx (mem_add x x)) a h

private def predF : SetTheorySemisentence 2 := “x w. !isEmpty x ∨ ∃ p ∈ w, !isSucc x p”

private theorem holds_pred (x w : M) : Holds M ![x,w] predF ↔
    x = zero M ∨ ∃ p ∈ w, x = succ p := by
  simp only [predF, Holds, ev_or, ev_bexsMem, ev_app1, ev_app2, tv_bvar, hEmpty, hSucc]
  rfl

private theorem nat_cases {a : M} (h : a ∈ omega M) : a = zero M ∨ ∃ p ∈ omega M, a = succ p :=
  (holds_pred a _).mp (nat_ind predF ![omega M] ((holds_pred _ _).mpr (Or.inl rfl))
    (fun x hx _ => (holds_pred _ _).mpr (Or.inr ⟨x,hx,rfl⟩)) a h)

private theorem nat_mem_trans {a b : M} (hb : b ∈ omega M) (ha : a ∈ b) : a ∈ omega M := by
  let φ : SetTheorySemisentence 2 := “x w. !isSubsetOf x w”
  have h (x w : M) : Holds M ![x,w] φ ↔ Sub x w := by
    simp only [φ, ev_app2, hSub]
    rfl
  exact (h b _).mp (nat_ind φ ![omega M] ((h _ _).mpr fun y hy => (not_mem_zero y hy).elim)
    (fun x hx ih => (h _ _).mpr fun y hy => by
      rcases (mem_add _ _ _).mp hy with rfl | hy
      · exact hx
      · exact (h x _).mp ih y hy) b hb) a ha

private def lessSuccF : SetTheorySemisentence 3 := “x v n. x ∈ n ∧ !isSucc v x”

private theorem nat_succ_le {i n : M} (hn : Ord n) (hi : i ∈ n) : succ i ∈ succ n := by
  apply (mem_add _ _ _).mpr
  apply ord_subset_le M.sat (ord_succ (ord_mem hn hi) (mem_add i i)) hn
  intro z hz
  rcases (mem_add _ _ _).mp hz with rfl | hz
  · exact hi
  · exact ((exIsOrd.choose_spec _ _ _).mp hn).1 i hi z hz

private theorem succ_le_of_mem {i j : M} (hj : Ord j) (hi : i ∈ j) : succ i ∈ j ∨ succ i = j := by
  rcases (mem_add _ _ _).mp (nat_succ_le hj hi) with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem succ_inj {a b : M} (h : succ a = succ b) : a = b := by
  have ha := (mem_add a a a).mpr (Or.inl rfl)
  have hb := (mem_add b b b).mpr (Or.inl rfl)
  change a ∈ succ a at ha
  change b ∈ succ b at hb
  rw [h] at ha
  rw [← h] at hb
  rcases (mem_add b b a).mp ha with he | ha
  · exact he
  rcases (mem_add a a b).mp hb with he | hb
  · exact he.symm
  exact (no_two_cycle M.sat ha hb).elim

private theorem succ_ne_zero (a : M) : succ a ≠ zero M := by
  intro h
  exact not_mem_zero a (h ▸ (mem_add a a a).mpr (Or.inl rfl))

private theorem omega_abs {N : Model} (e : TransEmb M N) : e.f (omega M) = omega N := by
  have hI : InductiveSet (e.f (omega M)) := by
    refine ⟨e.zero_eq ▸ e.iff_mem.mpr (zero_omega M), fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.down hx
    rw [← e.succ_eq]
    exact e.iff_mem.mpr (succ_omega (e.iff_mem.mp hx))
  apply extensionality
  intro n
  refine ⟨?_, fun hn => (mem_omega n).mp hn _ hI⟩
  by_contra! h
  let φ : SetTheorySemisentence 2 := “x w. x ∉ w”
  have hφ (x w : N) : Holds N ![x,w] φ ↔ x ∉ w := by
    simp only [φ, Holds, ev_neg, ev_mem_op, tv_bvar]
    rfl
  obtain ⟨B,hB⟩ := sep φ ![omega N] (e.f (omega M))
  have hB' (n : N) : n ∈ B ↔ n ∈ e.f (omega M) ∧ n ∉ omega N := by
    rw [hB, hφ]
  obtain ⟨u,hu,hmin⟩ := zf_found N.sat B ⟨n,(hB' n).mpr h⟩
  obtain ⟨u',rfl⟩ := e.down ((hB' u).mp hu).1
  have hu' := e.iff_mem.mp ((hB' _).mp hu).1
  rcases nat_cases hu' with rfl | ⟨k,hk,rfl⟩
  · exact ((hB' _).mp hu).2 (e.zero_eq ▸ zero_omega N)
  · have hk' : e.f k ∈ e.f (succ k) := e.iff_mem.mpr ((mem_add k k k).mpr (Or.inl rfl))
    have hgood : e.f k ∈ omega N := by
      by_contra hn
      exact hmin _ ((hB' _).mpr ⟨e.iff_mem.mpr hk,hn⟩) hk'
    exact ((hB' _).mp hu).2 ((e.succ_eq k).symm ▸ succ_omega hgood)

private def app {n k : ℕ} (φ : SetTheorySemisentence n) (v : Fin n → Fin k) :
    SetTheorySemisentence k := φ ⇜ (fun i => #(v i))

private theorem hApp {n k : ℕ} (e : Fin k → M) (φ : SetTheorySemisentence n) (v : Fin n → Fin k) :
    Holds M e (app φ v) ↔ Holds M (e ∘ v) φ := by
  unfold Holds app
  rw [ev_subst]
  exact ev_congr _ _ (funext fun i => tv_bvar _ _ _) rfl

private theorem sep_spec {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A : M) :
    ∃! C : M, ∀ x : M, x ∈ C ↔ x ∈ A ∧ Holds M (x :> e) φ := by
  obtain ⟨C,hC⟩ := sep φ e A
  exact ⟨C,hC,fun Y hY => extensionality fun x => (hY x).trans (hC x).symm⟩

private theorem rep_on {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M)
    (A : M) (h : ∀ x ∈ A, ∃! y : M, Holds M (x :> y :> e) φ) :
    ∃ B : M, ∀ y : M, y ∈ B ↔ ∃ x ∈ A, Holds M (x :> y :> e) φ := by
  let v : Fin (n + 2) → Fin (n + 3) := Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ)
  let t : SetTheorySemisentence (n + 3) := Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0,#2]
  let ψ := (t ⋏ app φ v) ⋎ (∼t ⋏ (isEmpty ⇜ ![#1]))
  have he (x y : M) : (x :> y :> A :> e) ∘ v = (x :> y :> e) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  have hψ (x y : M) : Holds M (x :> y :> A :> e) ψ ↔
      (x ∈ A ∧ Holds M (x :> y :> e) φ) ∨ (x ∉ A ∧ y = zero M) := by
    simp only [ψ, t, Holds, ev_or, ev_and, ev_neg, hApp, ev_app1, hEmpty, ev_mem_op, tv_bvar, he]
    rfl
  have hf (x : M) : ∃! y : M, Holds M (x :> y :> A :> e) ψ := by
    by_cases hx : x ∈ A
    · exact (existsUnique_congr fun y => by simp [hψ,hx]).mpr (h x hx)
    · exact ⟨zero M,(hψ _ _).mpr (Or.inr ⟨hx,rfl⟩), fun y hy => by simpa [hψ,hx] using hy⟩
  obtain ⟨B,hB⟩ := rep ψ (A :> e) hf A
  exact ⟨B,fun y => (hB y).trans (exists_congr fun x => by by_cases hx : x ∈ A <;> simp [hψ,hx])⟩

private def Functional (M : Model) (F : SetTheorySemisentence 2) : Prop :=
  ∀ x : M, ∃! y : M, Holds M ![x,y] F

private def Trace (F : SetTheorySemisentence 2) (f n s : M) : Prop :=
  En f (zero M) s ∧
  (∀ q ∈ f, ∃ i ∈ succ n, ∃ v : M, q = kp i v) ∧
  (∀ i ∈ succ n, ∃! v : M, En f i v) ∧
  ∀ i ∈ n, ∀ u v : M, En f i u → En f (succ i) v → Holds M ![u,v] F

private def traceF (F : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “f n s. (∃ z, !isEmpty z ∧ !enF f z s) ∧
    (∀ q ∈ f, ∃ i, (i = n ∨ i ∈ n) ∧ ∃ v, !kpair.dfn q i v) ∧
    (∀ i, (i = n ∨ i ∈ n) → ∃! v, !enF f i v) ∧
    ∀ i ∈ n, ∀ j u v, !isSucc j i → !enF f i u → !enF f j v → !F u v”

private theorem holds_trace (F : SetTheorySemisentence 2) (f n s : M) :
    Holds M ![f,n,s] (traceF F) ↔ Trace F f n s := by
  simp only [traceF, Holds, ev_and, ev_exs, ev_all, ev_ballMem, ev_existsUnique, ev_imp,
    ev_app1, ev_app2, ev_app3, ev_or, ev_eq_op, ev_mem_op, tv_bvar, hEmpty, hSucc, holds_en,
    holds_kpair, Trace, succ, mem_add]
  change ((∃ z : M, z = zero M ∧ En f z s) ∧
      (∀ q ∈ f, ∃ i : M, (i = n ∨ i ∈ n) ∧ ∃ v : M, q = kp i v) ∧
      (∀ i : M, i = n ∨ i ∈ n → ∃! v : M, En f i v) ∧
      ∀ i ∈ n, ∀ j u v : M, j = add i i → En f i u → En f j v → Holds M ![u,v] F) ↔ _
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · simp
  · exact forall_congr' fun i => imp_congr Iff.rfl ⟨fun h u v => h _ u v rfl,
      fun h j u v hj => hj.symm ▸ h u v⟩

private theorem trace_domain {F : SetTheorySemisentence 2} {f n s i u : M}
    (h : Trace F f n s) (hi : En f i u) : i ∈ succ n := by
  obtain ⟨j,hj,v,he⟩ := h.2.1 (kp i u) hi
  exact (kp_inj he).1.symm ▸ hj

private theorem trace_val_unique {F : SetTheorySemisentence 2} {f n s i u v : M}
    (h : Trace F f n s) (hu : En f i u) (hv : En f i v) : u = v := by
  obtain ⟨w,_,hw⟩ := h.2.2.1 i (trace_domain h hu)
  exact (hw u hu).trans (hw v hv).symm

private theorem en_add {q f i v : M} : En (add q f) i v ↔ kp i v = q ∨ En f i v := mem_add _ _ _

private theorem trace_exists (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : ∃ f : M, Trace F f n s := by
  let φ : SetTheorySemisentence 2 := “n s. ∃ f, !(traceF F) f n s”
  have hφ (n : M) : Holds M ![n,s] φ ↔ ∃ f : M, Trace F f n s := by
    simp only [φ, Holds, ev_exs, ev_app3, holds_trace]
    rfl
  apply (hφ n).mp
  refine nat_ind φ ![s] ?_ ?_ n hn
  · apply (hφ _).mpr
    refine ⟨pair (kp (zero M) s) (kp (zero M) s), (mem_pair _ _ _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
    · intro q hq
      have he := ((mem_pair _ _ _).mp hq).elim id id
      exact ⟨zero M,(mem_add _ _ _).mpr (Or.inl rfl),s,he⟩
    · intro i hi
      have e : i = zero M := ((mem_add _ _ _).mp hi).resolve_right (not_mem_zero i)
      subst i
      refine ⟨s,(mem_pair _ _ _).mpr (Or.inl rfl), fun t ht => ?_⟩
      exact (kp_inj (((mem_pair _ _ _).mp ht).elim id id)).2
    · exact fun i hi => (not_mem_zero i hi).elim
  · intro j hj ih
    obtain ⟨f,hf⟩ := (hφ j).mp ih
    obtain ⟨u,hu,_⟩ := hf.2.2.1 j ((mem_add _ _ _).mpr (Or.inl rfl))
    obtain ⟨v,hv,_⟩ := hF u
    have nof : ∀ v : M, ¬ En f (succ j) v := by
      intro w hw
      exact no_self_mem M.sat _ (trace_domain hf hw)
    refine (hφ _).mpr ⟨add (kp (succ j) v) f, en_add.mpr (Or.inr hf.1), ?_, ?_, ?_⟩
    · intro q hq
      rcases (mem_add _ _ _).mp hq with rfl | hq
      · exact ⟨succ j,(mem_add _ _ _).mpr (Or.inl rfl),v,rfl⟩
      · obtain ⟨i,hi,w,he⟩ := hf.2.1 q hq
        exact ⟨i,(mem_add _ _ _).mpr (Or.inr hi),w,he⟩
    · intro i hi
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · refine ⟨v,en_add.mpr (Or.inl rfl),fun w hw => ?_⟩
        exact (kp_inj ((en_add.mp hw).resolve_right (nof w))).2
      · obtain ⟨w,hw,huniq⟩ := hf.2.2.1 i hi
        refine ⟨w,en_add.mpr (Or.inr hw),fun t ht => huniq t ((en_add.mp ht).resolve_left ?_)⟩
        exact fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
    · intro i hi a b ha hb
      have ha' : En f i a := (en_add.mp ha).resolve_left fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · have hb' := (kp_inj ((en_add.mp hb).resolve_right (nof b))).2
        rwa [trace_val_unique hf ha' hu,hb']
      · have hb' : En f (succ i) b := (en_add.mp hb).resolve_left fun h =>
          no_self_mem M.sat j (succ_inj (kp_inj h).1 ▸ hi)
        exact hf.2.2.2 i hi a b ha' hb'

private def disagreeF : SetTheorySemisentence 3 :=
  “i f g. ∃ u v, !enF f i u ∧ !enF g i v ∧ u ≠ v”

private theorem holds_disagree (i f g : M) : Holds M ![i,f,g] disagreeF ↔
    ∃ u v : M, En f i u ∧ En g i v ∧ u ≠ v := by
  simp only [Holds, disagreeF, ev_exs, ev_and, ev_neg, ev_eq_op, tv_bvar, ev_app3, holds_en]
  rfl

private theorem trace_agree {F : SetTheorySemisentence 2} (hF : Functional M F)
    {f g s n k i u v : M} (hn : n ∈ omega M) (hk : k ∈ omega M)
    (hf : Trace F f n s) (hg : Trace F g k s) (hu : En f i u) (hv : En g i v) : u = v := by
  have hi := trace_domain hf hu
  have hi' := trace_domain hg hv
  have hiω := nat_mem_trans (succ_omega hn) hi
  by_contra hne
  obtain ⟨B,hB⟩ := sep disagreeF ![f,g] (succ i)
  have hB' (j : M) : j ∈ B ↔ j ∈ succ i ∧ ∃ a b : M, En f j a ∧ En g j b ∧ a ≠ b := by
    rw [hB, holds_disagree]
  obtain ⟨j,hj,hmin⟩ := zf_found M.sat B
    ⟨i,(hB' i).mpr ⟨(mem_add _ _ _).mpr (Or.inl rfl),u,v,hu,hv,hne⟩⟩
  obtain ⟨hji,a,b,ha,hb,hab⟩ := (hB' j).mp hj
  rcases nat_cases (nat_mem_trans (succ_omega hiω) hji) with e | ⟨p,hp,e⟩
  · subst j
    exact hab ((trace_val_unique hf ha hf.1).trans (trace_val_unique hg hb hg.1).symm)
  · subst j
    have hpp : p ∈ succ p := (mem_add _ _ _).mpr (Or.inl rfl)
    have hp_i : p ∈ succ i := ((exIsOrd.choose_spec _ _ _).mp (nat_ord (succ_omega hiω))).1 _ hji _ hpp
    have down {m : M} (hm : m ∈ omega M) (h : succ p ∈ succ m) : p ∈ m := by
      rcases (mem_add _ _ _).mp h with e | h
      · exact e ▸ hpp
      · exact ((exIsOrd.choose_spec _ _ _).mp (nat_ord hm)).1 _ h _ hpp
    have hpn := down hn (trace_domain hf ha)
    have hpk := down hk (trace_domain hg hb)
    obtain ⟨x,hx,_⟩ := hf.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpn))
    obtain ⟨y,hy,_⟩ := hg.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpk))
    have e : x = y := by
      by_contra hh
      exact hmin p ((hB' p).mpr ⟨hp_i,x,y,hx,hy,hh⟩) hpp
    subst y
    obtain ⟨z,_,hz⟩ := hF x
    exact hab ((hz a (hf.2.2.2 p hpn x a hx ha)).trans (hz b (hg.2.2.2 p hpk x b hy hb)).symm)

private def valueF (F : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “n v s. ∃ f, !(traceF F) f n s ∧ !enF f n v”

private theorem holds_value (F : SetTheorySemisentence 2) (n v s : M) :
    Holds M ![n,v,s] (valueF F) ↔ ∃ f : M, Trace F f n s ∧ En f n v := by
  simp only [valueF, Holds, ev_exs, ev_and, ev_app3, holds_trace, holds_en]
  rfl

private theorem value_exists (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : ∃! v : M, Holds M ![n,v,s] (valueF F) := by
  obtain ⟨f,hf⟩ := trace_exists F hF s n hn
  obtain ⟨v,hv,_⟩ := hf.2.2.1 n ((mem_add _ _ _).mpr (Or.inl rfl))
  refine ⟨v,(holds_value _ _ _ _).mpr ⟨f,hf,hv⟩,fun w hw => ?_⟩
  obtain ⟨g,hg,hw⟩ := (holds_value _ _ _ _).mp hw
  exact trace_agree hF hn hn hg hf hw hv

private noncomputable def stage (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : M := (value_exists F hF s n hn).choose

private theorem stage_spec (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) (v : M) : Holds M ![n,v,s] (valueF F) ↔ v = stage F hF s n hn := by
  obtain ⟨hh,hu⟩ := (value_exists F hF s n hn).choose_spec
  exact ⟨hu v,fun h => h.symm ▸ hh⟩

private theorem stage_in_trace {F : SetTheorySemisentence 2} (hF : Functional M F)
    {f s n i : M} (hn : n ∈ omega M) (ht : Trace F f n s) (hi : i ∈ succ n) :
    En f i (stage F hF s i (nat_mem_trans (succ_omega hn) hi)) := by
  have hiω := nat_mem_trans (succ_omega hn) hi
  obtain ⟨g,hg,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s i hiω _).mpr rfl)
  obtain ⟨v,hv',_⟩ := ht.2.2.1 i hi
  rwa [← trace_agree hF hn hiω ht hg hv' hv]

private theorem stage_zero {F : SetTheorySemisentence 2} (hF : Functional M F) (s : M) :
    stage F hF s (zero M) (zero_omega M) = s := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (zero_omega M) _).mpr rfl)
  exact trace_val_unique hf hv hf.1

private theorem stage_succ {F : SetTheorySemisentence 2} (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : Holds M ![stage F hF s n hn,stage F hF s (succ n) (succ_omega hn)] F := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (succ_omega hn) _).mpr rfl)
  have h := (mem_add n n n).mpr (Or.inl rfl)
  exact hf.2.2.2 n h _ _ (stage_in_trace hF (succ_omega hn) hf ((mem_add _ _ _).mpr (Or.inr h))) hv

private theorem trace_map {N : Model} (e : TransEmb M N) {F : SetTheorySemisentence 2}
    (hF : ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F)
    {f n s : M} (h : Trace F f n s) : Trace F (e.f f) (e.f n) (e.f s) := by
  refine ⟨e.zero_eq ▸ e.en_iff.mpr h.1, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q',rfl⟩ := e.down hq
    obtain ⟨i,hi,v,he⟩ := h.2.1 q' (e.iff_mem.mp hq)
    exact ⟨e.f i,e.succ_eq n ▸ e.iff_mem.mpr hi,e.f v,e.kp_eq _ _ ▸ congrArg e.f he⟩
  · intro i hi
    rw [← e.succ_eq] at hi
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨v,hv,hu⟩ := h.2.2.1 i' (e.iff_mem.mp hi)
    refine ⟨e.f v,e.en_iff.mpr hv,fun w hw => ?_⟩
    obtain ⟨w',rfl⟩ := (e.en_down hw).2
    exact congrArg e.f (hu w' (e.en_iff.mp hw))
  · intro i hi u v hu hv
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨u',rfl⟩ := (e.en_down hu).2
    obtain ⟨v',rfl⟩ := (e.en_down hv).2
    rw [← e.succ_eq] at hv
    exact hF _ _ (h.2.2.2 i' (e.iff_mem.mp hi) u' v' (e.en_iff.mp hu) (e.en_iff.mp hv))

private theorem stage_map {N : Model} (e : TransEmb M N) {F : SetTheorySemisentence 2}
    (hM : Functional M F) (hN : Functional N F)
    (hF : ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F) (s n : M) (hn : n ∈ omega M) :
    e.f (stage F hM s n hn) = stage F hN (e.f s) (e.f n) (omega_abs e ▸ e.iff_mem.mpr hn) := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hM s n hn _).mpr rfl)
  exact (stage_spec F hN _ _ _ _).mp ((holds_value _ _ _ _).mpr ⟨e.f f,trace_map e hF hf,e.en_iff.mpr hv⟩)

private def setF {n : ℕ} (φ : SetTheorySemisentence (n + 1)) : SetTheorySemisentence (n + 1) :=
  ∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0,#1]) 🡘
    app φ (Fin.cases 0 fun j => j.succ.succ))

private theorem hSetF {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (Y : M) :
    Holds M (Y :> e) (setF φ) ↔ ∀ x : M, x ∈ Y ↔ Holds M (x :> e) φ := by
  simp only [setF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, hApp]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    exact Fin.cases rfl (fun _ => rfl) i
  · rfl

private def WO (A R : M) : Prop :=
  (∀ q ∈ R, ∃ a ∈ A, ∃ b ∈ A, q = kp a b) ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ (En R a b ∧ En R b a)) ∧
  ∀ W : M, Sub W A → (∃ w : M, w ∈ W) → ∃ x ∈ W, ∀ y ∈ W, y ≠ x → En R x y

private theorem wo_iff (A R : M) : Holds M ![A,R] exIsWO.choose ↔ WO A R := by
  unfold Holds
  rw [exIsWO.choose_spec]
  simp only [holds_kpair, exists_eq_right, En, WO]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

private theorem WO.least {A R : M} (h : WO A R) {n : ℕ} (φ : SetTheorySemisentence (n + 1))
    (e : Fin n → M) (hne : ∃ a ∈ A, Holds M (a :> e) φ) :
    ∃ a ∈ A, Holds M (a :> e) φ ∧ ∀ b ∈ A, Holds M (b :> e) φ → b ≠ a → En R a b := by
  obtain ⟨B,hB⟩ := sep φ e A
  obtain ⟨x,hx,hmin⟩ := h.2.2 B (fun b hb => ((hB b).mp hb).1)
    (by obtain ⟨a,ha,hφ⟩ := hne; exact ⟨a,(hB a).mpr ⟨ha,hφ⟩⟩)
  exact ⟨x,((hB x).mp hx).1,((hB x).mp hx).2,fun b hb hφ hne => hmin b ((hB b).mpr ⟨hb,hφ⟩) hne⟩

private noncomputable def cut {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A : M) : M :=
  (sep φ e A).choose

private theorem mem_cut {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A x : M) :
    x ∈ cut φ e A ↔ x ∈ A ∧ Holds M (x :> e) φ := (sep φ e A).choose_spec x

private theorem cut_map {N : Model} (i : TransEmb M N) {n : ℕ} (φ : SetTheorySemisentence (n + 1))
    (e : Fin n → M) (A : M) (h : ∀ x ∈ A, Holds M (x :> e) φ ↔ Holds N (i.f x :> (i.f ∘ e)) φ) :
    i.f (cut φ e A) = cut φ (i.f ∘ e) (i.f A) := by
  apply i.by_mem
  · intro x
    rw [mem_cut, mem_cut, i.iff_mem]
    exact and_congr_right fun hx => (h x hx).symm
  · intro x hx
    exact i.down ((mem_cut _ _ _ _).mp hx).1

private def relCond {n : ℕ} (φ : SetTheorySemisentence (n + 2)) : SetTheorySemisentence (n + 1) :=
  ∃¹ ∃¹ ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏ app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ)))

private theorem hRelCond {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (q : M) :
    Holds M (q :> e) (relCond φ) ↔ ∃ a b : M, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  simp only [relCond, Holds, ev_exs, ev_and, ev_app3, holds_kpair, hApp]
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · rfl

private noncomputable def rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A : M) : M :=
  cut (relCond φ) e (prod A A)

private theorem mem_rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A q : M) :
    q ∈ rel φ e A ↔ ∃ a ∈ A, ∃ b ∈ A, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  rw [rel, mem_cut, hRelCond, mem_prod]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,x,y,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨a,ha,b,hb,rfl,hφ⟩
  · rintro ⟨a,ha,b,hb,rfl,h⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩,a,b,rfl,h⟩

private theorem en_rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A a b : M) :
    En (rel φ e A) a b ↔ a ∈ A ∧ b ∈ A ∧ Holds M (a :> b :> e) φ := by
  unfold En
  rw [mem_rel]
  constructor
  · rintro ⟨x,hx,y,hy,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨hx,hy,hφ⟩
  · exact fun ⟨ha,hb,hφ⟩ => ⟨a,ha,b,hb,rfl,hφ⟩

private def relF {n : ℕ} (φ : SetTheorySemisentence (n + 2)) : SetTheorySemisentence (n + 2) :=
  setF (Semiformula.bexsMem #1 (Semiformula.bexsMem #2 ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏
      app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ)))))

private theorem hRelF {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A T : M) :
    Holds M (T :> A :> e) (relF φ) ↔ T = rel φ e A := by
  unfold relF
  rw [hSetF]
  have he (q : M) : Holds M (q :> A :> e)
      (Semiformula.bexsMem #1 (Semiformula.bexsMem #2 ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏
        app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ))))) ↔ q ∈ rel φ e A := by
    rw [mem_rel]
    simp only [Holds, ev_bexsMem, ev_and, ev_app3, holds_kpair, tv_bvar, hApp]
    refine exists_congr fun a => and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply ev_congr
    · funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    · rfl
  simp only [he]
  exact ⟨extensionality,fun h x => h ▸ Iff.rfl⟩

private theorem rel_map {N : Model} (i : TransEmb M N) {n : ℕ} (φ : SetTheorySemisentence (n + 2))
    (e : Fin n → M) (A : M) (h : ∀ x ∈ A, ∀ y ∈ A,
      Holds M (x :> y :> e) φ ↔ Holds N (i.f x :> i.f y :> (i.f ∘ e)) φ) :
    i.f (rel φ e A) = rel φ (i.f ∘ e) (i.f A) := by
  have back (q : N) (hq : q ∈ rel φ (i.f ∘ e) (i.f A)) :
      ∃ a ∈ A, ∃ b ∈ A, q = i.f (kp a b) ∧ Holds M (a :> b :> e) φ := by
    obtain ⟨a,ha,b,hb,rfl,ht⟩ := (mem_rel _ _ _ _).mp hq
    obtain ⟨x,rfl⟩ := i.down ha
    obtain ⟨y,rfl⟩ := i.down hb
    have hx := i.iff_mem.mp ha
    have hy := i.iff_mem.mp hb
    exact ⟨x,hx,y,hy,(i.kp_eq _ _).symm,(h x hx y hy).mpr ht⟩
  apply i.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,he,hφ⟩ := back _ hz
      exact (mem_rel _ _ _ _).mpr ⟨a,ha,b,hb,i.inj he,hφ⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl,hφ⟩ := (mem_rel _ _ _ _).mp hz
      exact (mem_rel _ _ _ _).mpr ⟨i.f a,i.iff_mem.mpr ha,i.f b,i.iff_mem.mpr hb,i.kp_eq _ _,(h a ha b hb).mp hφ⟩
  · intro z hz
    obtain ⟨a,_,b,_,h,_⟩ := back _ hz
    exact ⟨kp a b,h.symm⟩

private def lexCond : SetTheorySemisentence 4 :=
  “x y R S. ∃ a b c d, !kpair.dfn x a b ∧ !kpair.dfn y c d ∧ (!enF R a c ∨ (a = c ∧ !enF S b d))”

private theorem hLexCond (x y R S : M) : Holds M ![x,y,R,S] lexCond ↔
    ∃ a b c d : M, x = kp a b ∧ y = kp c d ∧ (En R a c ∨ (a = c ∧ En S b d)) := by
  simp only [lexCond, Holds, ev_exs, ev_and, ev_or, ev_eq_op, tv_bvar, ev_app3, holds_kpair, holds_en]
  rfl

private theorem lex_eval {R S a b c d : M} : Holds M ![kp a b,kp c d,R,S] lexCond ↔
    En R a c ∨ a = c ∧ En S b d := by
  rw [hLexCond]
  refine ⟨?_,fun h => ⟨a,b,c,d,rfl,rfl,h⟩⟩
  rintro ⟨x,y,u,v,h1,h2,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h1
  obtain ⟨rfl,rfl⟩ := kp_inj h2
  exact h

private noncomputable def lexOrder (A R B S : M) : M := rel lexCond ![R,S] (prod A B)

private def lexF : SetTheorySemisentence 5 :=
  “o A R B S. ∃ D, !prod.dfn D A B ∧ !(relF lexCond) o D R S”

private theorem hLex (o A R B S : M) : Holds M ![o,A,R,B,S] lexF ↔ o = lexOrder A R B S := by
  simp only [lexF, Holds, ev_exs, ev_and, ev_app3, hProd]
  simp only [ev_app4 (M := M), hRelF lexCond]
  change (∃ D : M, D = prod A B ∧ o = rel lexCond ![R,S] D) ↔ _
  simp [lexOrder]

private theorem en_lex {A R B S a b c d : M} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B) :
    En (lexOrder A R B S) (kp a b) (kp c d) ↔ En R a c ∨ a = c ∧ En S b d := by
  rw [lexOrder, en_rel, lex_eval]
  exact ⟨fun h => h.2.2, fun h => ⟨kp_mem_prod.mpr ⟨ha,hb⟩,kp_mem_prod.mpr ⟨hc,hd⟩,h⟩⟩

private def fiberCond : SetTheorySemisentence 3 := “b W a. !enF W a b”

private theorem hFiberCond (b W a : M) : Holds M ![b,W,a] fiberCond ↔ En W a b := by
  simp only [fiberCond, ev_app3, holds_en]
  rfl

private theorem wo_lex {A R B S : M} (hR : WO A R) (hS : WO B S) : WO (prod A B) (lexOrder A R B S) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro x hx y hy h
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
    have h1 := (en_lex ha hb hc hd).mp h.1
    have h2 := (en_lex hc hd ha hb).mp h.2
    rcases h1 with h1 | ⟨rfl,h1⟩
    · rcases h2 with h2 | ⟨rfl,_⟩
      · exact hR.2.1 a ha c hc ⟨h1,h2⟩
      · exact hR.2.1 c ha c ha ⟨h1,h1⟩
    · rcases h2 with h2 | ⟨_,h2⟩
      · exact hR.2.1 a ha a ha ⟨h2,h2⟩
      · exact hS.2.1 b hb d hd ⟨h1,h2⟩
  · intro W hW hn
    have hw {a b : M} (h : En W a b) : a ∈ A ∧ b ∈ B := kp_mem_prod.mp (hW _ h)
    have hne : ∃ x : M, x ∈ fst W := by
      obtain ⟨q,hq⟩ := hn
      obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
      exact ⟨a,mem_fst.mpr ⟨b,hq⟩⟩
    obtain ⟨a,ha,hmin⟩ := hR.2.2 _ (fun x hx => (hw (mem_fst.mp hx).choose_spec).1) hne
    obtain ⟨b0,hb0⟩ := mem_fst.mp ha
    obtain ⟨b,hb,hab,hmin'⟩ := hS.least fiberCond ![W,a] ⟨b0,(hw hb0).2,(hFiberCond _ _ _).mpr hb0⟩
    have hab := (hFiberCond _ _ _).mp hab
    refine ⟨kp a b,hab,fun q hq hne => ?_⟩
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
    apply (en_lex (hw hab).1 hb hc hd).mpr
    by_cases h : a = c
    · subst c
      exact Or.inr ⟨rfl,hmin' d hd ((hFiberCond _ _ _).mpr hq) (fun e => hne (e ▸ rfl))⟩
    · exact Or.inl (hmin c (mem_fst.mpr ⟨d,hq⟩) (Ne.symm h))

private theorem lex_map {N : Model} (e : TransEmb M N) (A R B S : M) :
    e.f (lexOrder A R B S) = lexOrder (e.f A) (e.f R) (e.f B) (e.f S) := by
  unfold lexOrder
  rw [rel_map e, e.prod_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
  rw [show e.f ∘ ![R,S] = ![e.f R,e.f S] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![kp a b,kp c d,R,S] lexCond ↔ Holds N ![e.f (kp a b),e.f (kp c d),e.f R,e.f S] lexCond
  rw [e.kp_eq,e.kp_eq,lex_eval,lex_eval,e.en_iff,e.en_iff,e.inj.eq_iff]

private def minPreF : SetTheorySemisentence 4 :=
  “x y G R. !enF G x y ∧ ∀ z, !enF G z y → (z = x ∨ !enF R x z)”

private def MinPre (G R x y : M) : Prop := En G x y ∧ ∀ z : M, En G z y → z = x ∨ En R x z

private theorem hMinPre (x y G R : M) : Holds M ![x,y,G,R] minPreF ↔ MinPre G R x y := by
  simp only [minPreF, Holds, ev_and, ev_all, ev_imp, ev_or, ev_eq_op, tv_bvar, ev_app3, holds_en]
  rfl

private def imLtF : SetTheorySemisentence 4 :=
  “a b G R. ∃ x z, !minPreF x a G R ∧ !minPreF z b G R ∧ !enF R x z”

private theorem hImLt (a b G R : M) : Holds M ![a,b,G,R] imLtF ↔
    ∃ x z : M, MinPre G R x a ∧ MinPre G R z b ∧ En R x z := by
  simp only [imLtF, Holds, ev_exs, ev_and, ev_app4 (M := M), ev_app3, hMinPre, holds_en]
  rfl

private noncomputable def imageOrder (G R : M) : M := rel imLtF ![G,R] (snd G)

private def imageOrderF : SetTheorySemisentence 3 :=
  “O G R. ∃ B, !sndF B G ∧ !(relF imLtF) O B G R”

private theorem hImageOrder (O G R : M) : Holds M ![O,G,R] imageOrderF ↔ O = imageOrder G R := by
  simp only [imageOrderF, Holds, ev_exs, ev_and, ev_app2, hSnd, ev_app4 (M := M), hRelF imLtF]
  change (∃ B : M, B = snd G ∧ O = rel imLtF ![G,R] B) ↔ _
  simp [imageOrder]

private theorem wo_image {A R G : M} (hR : WO A R)
    (hdom : ∀ a b : M, En G a b → a ∈ A)
    (hfunc : ∀ a b c : M, En G a b → En G a c → b = c) : WO (snd G) (imageOrder G R) := by
  have hn {a x z : M} (hx : MinPre G R x a) (hz : MinPre G R z a) : x = z := by
    by_contra h
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1)
      ⟨(hx.2 z hz.1).resolve_left (Ne.symm h),(hz.2 x hx.1).resolve_left h⟩
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    obtain ⟨x,z,hx,hz,hxz⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₁).2.2
    obtain ⟨z',x',hz',hx',hzx⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₂).2.2
    rw [← hn hx hx', ← hn hz hz'] at hzx
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1) ⟨hxz,hzx⟩
  · intro W hW hw
    let φ : SetTheorySemisentence 3 := “x G W. ∃ y ∈ W, !enF G x y”
    have hφ (x : M) : Holds M ![x,G,W] φ ↔ ∃ y ∈ W, En G x y := by
      simp only [φ, Holds, ev_bexsMem, tv_bvar, ev_app3, holds_en]
      rfl
    obtain ⟨b,hb⟩ := hw
    obtain ⟨x,hx⟩ := mem_snd.mp (hW b hb)
    obtain ⟨a,ha,ha',hmin⟩ := hR.least φ ![G,W] ⟨x,hdom _ _ hx,(hφ _).mpr ⟨b,hb,hx⟩⟩
    obtain ⟨y,hy,hay⟩ := (hφ _).mp ha'
    have hmy : MinPre G R a y := ⟨hay,fun z hz => by
      by_cases h : z = a
      · exact Or.inl h
      · exact Or.inr (hmin z (hdom _ _ hz) ((hφ _).mpr ⟨y,hy,hz⟩) h)⟩
    refine ⟨y,hy,fun z hz hne => ?_⟩
    obtain ⟨p,hp⟩ := mem_snd.mp (hW z hz)
    let ψ : SetTheorySemisentence 3 := “x G y. !enF G x y”
    have hψ (x b : M) : Holds M ![x,G,b] ψ ↔ En G x b := by
      simp only [ψ,ev_app3,holds_en]
      rfl
    obtain ⟨q,hq,hq',hl⟩ := hR.least ψ ![G,z] ⟨p,hdom _ _ hp,(hψ _ _).mpr hp⟩
    have hqz := (hψ _ _).mp hq'
    have hmz : MinPre G R q z := ⟨hqz,fun t ht => by
      by_cases h : t = q
      · exact Or.inl h
      · exact Or.inr (hl t (hdom _ _ ht) ((hψ _ _).mpr ht) h)⟩
    refine (en_rel _ _ _ _ _).mpr ⟨hW _ hy,hW _ hz,(hImLt _ _ _ _).mpr ⟨a,q,hmy,hmz,?_⟩⟩
    exact hmin q hq ((hφ _).mpr ⟨z,hz,hqz⟩) (fun h => hne (hfunc _ _ _ (h ▸ hqz) hay))

private theorem minPre_map {N : Model} (e : TransEmb M N) {G R a b : M} :
    MinPre (e.f G) (e.f R) (e.f a) (e.f b) ↔ MinPre G R a b := by
  unfold MinPre
  rw [e.en_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h z hz
    simpa only [e.en_iff,e.inj.eq_iff] using h (e.f z) (e.en_iff.mpr hz)
  · intro h z hz
    obtain ⟨t,rfl⟩ := (e.en_down hz).1
    simpa only [e.en_iff,e.inj.eq_iff] using h t (e.en_iff.mp hz)

private theorem imageOrder_map {N : Model} (e : TransEmb M N) (G R : M) :
    e.f (imageOrder G R) = imageOrder (e.f G) (e.f R) := by
  unfold imageOrder
  rw [rel_map e, e.snd_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro a ha b hb
  rw [show e.f ∘ ![G,R] = ![e.f G,e.f R] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![a,b,G,R] imLtF ↔ Holds N ![e.f a,e.f b,e.f G,e.f R] imLtF
  rw [hImLt,hImLt]
  constructor
  · rintro ⟨x,z,hx,hz,hxz⟩
    exact ⟨e.f x,e.f z,(minPre_map e).mpr hx,(minPre_map e).mpr hz,e.en_iff.mpr hxz⟩
  · rintro ⟨x,z,hx,hz,hxz⟩
    obtain ⟨u,rfl⟩ := (e.en_down hx.1).1
    obtain ⟨v,rfl⟩ := (e.en_down hz.1).1
    exact ⟨u,v,(minPre_map e).mp hx,(minPre_map e).mp hz,e.en_iff.mp hxz⟩

private theorem hUnion (o A B : M) : Holds M ![o,A,B] union.dfn ↔ o = upair A B := by
  simp only [union.dfn, Holds, ev_all, ev_imp, ev_app3, ev_app2, hPair, hJoin]
  change (∀ z : M, z = pair A B → o = join z) ↔ _
  simp [upair]

private def extCond : SetTheorySemisentence 5 :=
  “a b A R S. (a ∈ A ∧ b ∈ A ∧ !enF R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ !enF S a b)”

private theorem hExtCond (a b A R S : M) : Holds M ![a,b,A,R,S] extCond ↔
    (a ∈ A ∧ b ∈ A ∧ En R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b) := by
  simp only [extCond, Holds, ev_or, ev_and, ev_neg, ev_mem_op, tv_bvar, ev_app3, holds_en]
  rfl

private noncomputable def extOrder (A R B S : M) : M := rel extCond ![A,R,S] (upair A B)

private def extOrderF : SetTheorySemisentence 5 :=
  “o A R B S. ∃ C, !union.dfn C A B ∧ !(relF extCond) o C A R S”

private theorem hExtOrder (o A R B S : M) : Holds M ![o,A,R,B,S] extOrderF ↔ o = extOrder A R B S := by
  simp only [extOrderF, Holds, ev_exs, ev_and, ev_app3, hUnion, ev_app5 (M := M), hRelF extCond]
  change (∃ C : M, C = upair A B ∧ o = rel extCond ![A,R,S] C) ↔ _
  simp [extOrder]

private def Ext (A R B S : M) : Prop := Sub A B ∧ Sub R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → En S a b

private theorem ext_refl (A R : M) : Ext A R A R := ⟨fun _ h => h,fun _ h => h,fun _ _ _ h hn => (hn h).elim⟩

private theorem ext_trans {A R B S C T : M} (h : Ext A R B S) (k : Ext B S C T) : Ext A R C T := by
  refine ⟨fun a ha => k.1 a (h.1 a ha),fun q hq => k.2.1 q (h.2.1 q hq),fun a ha b hb hba => ?_⟩
  by_cases hb' : b ∈ B
  · exact k.2.1 _ (h.2.2 _ ha _ hb' hba)
  · exact k.2.2 _ (h.1 _ ha) _ hb hb'

private theorem extend_wo {A R B S : M} (hR : WO A R) (hS : WO B S) :
    WO (upair A B) (extOrder A R B S) ∧ Ext A R (upair A B) (extOrder A R B S) := by
  have hEn {a b : M} : En (extOrder A R B S) a b ↔
      a ∈ upair A B ∧ b ∈ upair A B ∧ ((a ∈ A ∧ b ∈ A ∧ En R a b) ∨
        (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b)) :=
    (en_rel _ _ _ _ _).trans (and_congr_right fun _ => and_congr_right fun _ => hExtCond _ _ _ _ _)
  have subA : Sub A (upair A B) := fun z hz => (mem_upair _ _ _).mpr (Or.inl hz)
  refine ⟨⟨?_,?_,?_⟩,subA,?_,fun a ha b hb hba => hEn.mpr ⟨subA _ ha,hb,Or.inr (Or.inl ⟨ha,hba⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    have h₁ := (hEn.mp h₁).2.2
    have h₂ := (hEn.mp h₂).2.2
    rw [mem_upair] at ha hb
    have hr := hR.2.1 a
    have hs := hS.2.1 a
    rcases h₁ with ⟨ha',hb',hr'⟩ | ⟨ha',hb'⟩ | ⟨ha',hb',hs'⟩
    · exact (h₂.elim (fun h => hr ha' b hb' ⟨hr',h.2.2⟩) (by tauto))
    · tauto
    · have haB := ha.resolve_left ha'
      have hbB := hb.resolve_left hb'
      exact (h₂.elim (by tauto) (fun h => h.elim (by tauto) (fun h => hs haB b hbB ⟨hs',h.2.2⟩)))
  · intro W hW hne
    have H (z w : M) : Holds M ![z,w] (“x W. x ∈ W”) ↔ z ∈ w := by
      simp only [Holds, ev_mem_op, tv_bvar]
      rfl
    by_cases h : ∃ w ∈ W, w ∈ A
    · obtain ⟨x,hx,hx',hm⟩ := hR.least (“x W. x ∈ W”) ![W] (by
        obtain ⟨w,hw,ha⟩ := h
        exact ⟨w,ha,(H _ _).mpr hw⟩)
      have hxW := (H _ _).mp hx'
      refine ⟨x,hxW,fun y hy hne => hEn.mpr ⟨hW _ hxW,hW _ hy,?_⟩⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hx,hyA,hm y hyA ((H _ _).mpr hy) hne⟩
      · exact Or.inr (Or.inl ⟨hx,hyA⟩)
    · have hnot (x : M) (hx : x ∈ W) : x ∉ A := fun ha => h ⟨x,hx,ha⟩
      have hB : Sub W B := fun x hx => ((mem_upair _ _ _).mp (hW x hx)).resolve_left (hnot _ hx)
      obtain ⟨x,hx,hm⟩ := hS.2.2 W hB hne
      exact ⟨x,hx,fun y hy hne => hEn.mpr ⟨hW _ hx,hW _ hy,Or.inr (Or.inr ⟨hnot _ hx,hnot _ hy,hm y hy hne⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact hEn.mpr ⟨subA _ ha,subA _ hb,Or.inl ⟨ha,hb,hq⟩⟩

private theorem extOrder_map {N : Model} (i : TransEmb M N) (A R B S : M) :
    i.f (extOrder A R B S) = extOrder (i.f A) (i.f R) (i.f B) (i.f S) := by
  unfold extOrder
  rw [rel_map i]
  · have he : i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] := by funext j; fin_cases j <;> rfl
    rw [he]
    simp only [upair,i.join_eq,i.pair_eq]
  · intro x hx y hy
    rw [show i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] from funext (fun j => by fin_cases j <;> rfl)]
    change Holds M ![x,y,A,R,S] extCond ↔ Holds N ![i.f x,i.f y,i.f A,i.f R,i.f S] extCond
    simp only [hExtCond,i.en_iff,i.iff_mem]

private theorem TransEmb.kp_down {N : Model} (e : TransEmb M N) {s : M} {a b : N}
    (h : e.f s = kp a b) : ∃ x y : M, e.f x = a ∧ e.f y = b ∧ s = kp x y := by
  have ha : pair a a ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inl rfl)
  have hb : pair a b ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inr rfl)
  obtain ⟨u,hu⟩ := e.down ha
  obtain ⟨v,hv⟩ := e.down hb
  obtain ⟨x,hx⟩ := e.down (hu.symm ▸ (mem_pair a a a).mpr (Or.inl rfl))
  obtain ⟨y,hy⟩ := e.down (hv.symm ▸ (mem_pair a b b).mpr (Or.inr rfl))
  exact ⟨x,y,hx,hy,e.inj (by rw [e.kp_eq,hx,hy,h])⟩

private structure Recipe where
  form : SetTheorySemisentence 4
  run : (M : Model) → M → M → M → M
  spec : ∀ (M : Model) (a b c y : M), Holds M ![a,b,c,y] form ↔ y = run M a b c
  map : ∀ {M N : Model} (e : TransEmb M N) (a b c : M), e.f (run M a b c) = run N (e.f a) (e.f b) (e.f c)

private def runCodeF (r : Recipe) : SetTheorySemisentence 2 :=
  “x y. ∃ a b c d, !kpair.dfn x a d ∧ !kpair.dfn d b c ∧ !(r.form) a b c y”

private theorem hRunCode (r : Recipe) (q y : M) : Holds M ![q,y] (runCodeF r) ↔
    ∃ a b c : M, q = kp a (kp b c) ∧ y = r.run M a b c := by
  simp only [runCodeF, Holds, ev_exs, ev_and, ev_app3, ev_app4 (M := M), holds_kpair, r.spec]
  change (∃ a b c d : M, q = kp a d ∧ d = kp b c ∧ y = r.run M a b c) ↔ _
  aesop

private theorem runCode_eq (r : Recipe) (a b c y : M) :
    Holds M ![kp a (kp b c),y] (runCodeF r) ↔ y = r.run M a b c := by
  rw [hRunCode]
  refine ⟨?_,fun h => ⟨a,b,c,rfl,h⟩⟩
  rintro ⟨x,z,w,h,hy⟩
  have hx := kp_inj h
  have hz := kp_inj hx.2
  rw [← hx.1, ← hz.1, ← hz.2] at hy
  exact hy

private noncomputable def tripleDom (A : M) := prod A (prod A A)

private theorem triple_cases {A q : M} (h : q ∈ tripleDom A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, q = kp a (kp b c) := by
  obtain ⟨a,ha,d,hd,rfl⟩ := (mem_prod _ _ _).mp h
  obtain ⟨b,hb,c,hc,rfl⟩ := (mem_prod _ _ _).mp hd
  exact ⟨a,ha,b,hb,c,hc,rfl⟩

private def graphCond (r : Recipe) : SetTheorySemisentence 2 :=
  “x q. ∃ y, !(runCodeF r) x y ∧ !kpair.dfn q x y”

private theorem hGraphCond (r : Recipe) (x q : M) : Holds M ![x,q] (graphCond r) ↔
    ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  simp only [graphCond, Holds, ev_exs, ev_and, ev_app2, ev_app3, holds_kpair]
  rfl

private theorem graph_exists (r : Recipe) (A : M) : ∃ G : M, ∀ q : M,
    q ∈ G ↔ ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  obtain ⟨G,hG⟩ := rep_on (graphCond r) ![] (tripleDom A) (by
    intro x hx
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    refine ⟨kp (kp a (kp b c)) (r.run M a b c),(hGraphCond _ _ _).mpr ⟨_,(runCode_eq _ _ _ _ _).mpr rfl,rfl⟩,?_⟩
    intro q hq
    obtain ⟨y,hy,hq⟩ := (hGraphCond _ _ _).mp hq
    rwa [(runCode_eq _ _ _ _ _).mp hy] at hq)
  exact ⟨G,fun q => (hG q).trans (exists_congr fun x => and_congr_right fun _ => hGraphCond _ _ _)⟩

private noncomputable def graph (r : Recipe) (A : M) : M := (graph_exists r A).choose

private theorem graph_mem (r : Recipe) (A q : M) : q ∈ graph r A ↔
    ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := (graph_exists r A).choose_spec q

private theorem en_graph (r : Recipe) (A x y : M) : En (graph r A) x y ↔
    x ∈ tripleDom A ∧ Holds M ![x,y] (runCodeF r) := by
  unfold En
  rw [graph_mem]
  refine ⟨?_,fun ⟨hx,hy⟩ => ⟨x,hx,y,hy,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

private def graphF (r : Recipe) : SetTheorySemisentence 2 :=
  “G A. ∃ D E, !prod.dfn E A A ∧ !prod.dfn D A E ∧
    ∀ q, q ∈ G ↔ ∃ x ∈ D, ∃ y, !(runCodeF r) x y ∧ !kpair.dfn q x y”

private theorem hGraph (r : Recipe) (G A : M) : Holds M ![G,A] (graphF r) ↔ G = graph r A := by
  simp only [graphF, Holds, ev_exs, ev_and, ev_all, ev_iff, ev_bexsMem, ev_mem_op, tv_bvar,
    ev_app3, ev_app2, hProd, holds_kpair]
  change (∃ D E : M, E = prod A A ∧ D = prod A E ∧
    ∀ q : M, q ∈ G ↔ ∃ x ∈ D, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y) ↔ _
  refine ⟨?_,?_⟩
  · rintro ⟨D,E,rfl,rfl,h⟩
    exact extensionality fun q => (h q).trans (graph_mem r A q).symm
  · rintro rfl
    exact ⟨tripleDom A,prod A A,rfl,rfl,graph_mem r A⟩

private theorem graph_map {N : Model} (i : TransEmb M N) (r : Recipe) (A : M) :
    i.f (graph r A) = graph r (i.f A) := by
  have hm {q : M} (h : q ∈ graph r A) : i.f q ∈ graph r (i.f A) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    rw [runCode_eq] at hy
    subst y
    apply (graph_mem _ _ _).mpr
    refine ⟨kp (i.f a) (kp (i.f b) (i.f c)),kp_mem_prod.mpr ⟨i.iff_mem.mpr ha,
      kp_mem_prod.mpr ⟨i.iff_mem.mpr hb,i.iff_mem.mpr hc⟩⟩,r.run N (i.f a) (i.f b) (i.f c),
      (runCode_eq _ _ _ _ _).mpr rfl,?_⟩
    simp only [i.kp_eq,r.map]
  have hr {q : N} (h : q ∈ graph r (i.f A)) : ∃ w ∈ graph r A, i.f w = q := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    obtain ⟨a',rfl⟩ := i.down ha
    obtain ⟨b',rfl⟩ := i.down hb
    obtain ⟨c',rfl⟩ := i.down hc
    rw [runCode_eq] at hy
    subst y
    refine ⟨kp (kp a' (kp b' c')) (r.run M a' b' c'),(en_graph _ _ _ _).mpr ⟨kp_mem_prod.mpr
      ⟨i.iff_mem.mp ha,kp_mem_prod.mpr ⟨i.iff_mem.mp hb,i.iff_mem.mp hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩,?_⟩
    simp only [i.kp_eq,r.map]
  exact i.by_mem (fun z => ⟨fun h => by obtain ⟨w,hw,he⟩ := hr h; exact i.inj he ▸ hw,hm⟩)
    (fun z hz => by obtain ⟨w,_,he⟩ := hr hz; exact ⟨w,he⟩)

private noncomputable def imageCarrier (r : Recipe) (A : M) : M := snd (graph r A)
private noncomputable def codeOrder (A R : M) : M := lexOrder A R (prod A A) (lexOrder A R A R)
private noncomputable def stepOrder (r : Recipe) (A R : M) : M :=
  extOrder A R (imageCarrier r A) (imageOrder (graph r A) (codeOrder A R))

private def stepPairF (r : Recipe) : SetTheorySemisentence 4 :=
  “A R B S. ∃ G E P Q T U, !((graphF r)) G A ∧ !sndF E G ∧ !prod.dfn P A A ∧
    !lexF Q A R A R ∧ !lexF T A R P Q ∧ !imageOrderF U G T ∧ !union.dfn B A E ∧ !extOrderF S A R E U”

private theorem hStepPair (r : Recipe) (A R B S : M) : Holds M ![A,R,B,S] (stepPairF r) ↔
    B = upair A (imageCarrier r A) ∧ S = stepOrder r A R := by
  simp only [stepPairF, Holds, ev_exs, ev_and, ev_app2, ev_app3, ev_app5 (M := M), hGraph, hSnd,
    hProd, hLex, hImageOrder, hUnion, hExtOrder]
  change (∃ G E P Q T U : M, G = graph r A ∧ E = snd G ∧ P = prod A A ∧ Q = lexOrder A R A R ∧
    T = lexOrder A R P Q ∧ U = imageOrder G T ∧ B = upair A E ∧ S = extOrder A R E U) ↔ _
  simp [imageCarrier,codeOrder,stepOrder]

private theorem step_good (r : Recipe) {A R : M} (h : WO A R) :
    WO (upair A (imageCarrier r A)) (stepOrder r A R) ∧ Ext A R (upair A (imageCarrier r A)) (stepOrder r A R) := by
  apply extend_wo h
  refine wo_image (wo_lex h (wo_lex h h)) (fun a b hab => ((en_graph _ _ _ _).mp hab).1) ?_
  intro x y z hy hz
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases ((en_graph _ _ _ _).mp hy).1
  exact ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hy).2).trans
    ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hz).2).symm

private theorem step_closed (r : Recipe) {A : M} (a b c : M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    r.run M a b c ∈ upair A (imageCarrier r A) :=
  (mem_upair _ _ _).mpr (Or.inr (mem_snd.mpr ⟨kp a (kp b c),(en_graph _ _ _ _).mpr
    ⟨kp_mem_prod.mpr ⟨ha,kp_mem_prod.mpr ⟨hb,hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩⟩))

private def stepF (r : Recipe) : SetTheorySemisentence 2 :=
  “x y. (∃ A R B S, !kpair.dfn x A R ∧ !kpair.dfn y B S ∧ !(stepPairF r) A R B S) ∨
    ((∀ A R, ¬ !kpair.dfn x A R) ∧ !isEmpty y)”

private theorem hStep (r : Recipe) (x y : M) : Holds M ![x,y] (stepF r) ↔
    (∃ A R : M, x = kp A R ∧ y = kp (upair A (imageCarrier r A)) (stepOrder r A R)) ∨
    ((∀ A R : M, x ≠ kp A R) ∧ y = zero M) := by
  simp only [stepF, Holds, ev_or, ev_exs, ev_and, ev_all, ev_neg, ev_app3, ev_app4 (M := M),
    ev_app1, holds_kpair, hStepPair, hEmpty]
  change ((∃ A R B S : M, x = kp A R ∧ y = kp B S ∧ B = upair A (imageCarrier r A) ∧ S = stepOrder r A R) ∨
    ((∀ A R : M, x ≠ kp A R) ∧ y = zero M)) ↔ _
  aesop

private theorem hStep_kp (r : Recipe) (A R y : M) : Holds M ![kp A R,y] (stepF r) ↔
    y = kp (upair A (imageCarrier r A)) (stepOrder r A R) := by
  rw [hStep]
  refine ⟨?_,fun h => Or.inl ⟨A,R,rfl,h⟩⟩
  rintro (⟨B,S,h,h'⟩ | ⟨h,_⟩)
  · obtain ⟨rfl,rfl⟩ := kp_inj h
    exact h'
  · exact (h A R rfl).elim

private theorem step_func (r : Recipe) : Functional M (stepF r) := by
  intro x
  by_cases hx : ∃ A R : M, x = kp A R
  · obtain ⟨A,R,rfl⟩ := hx
    exact ⟨_,(hStep_kp _ _ _ _).mpr rfl,fun _ => (hStep_kp _ _ _ _).mp⟩
  · refine ⟨zero M,(hStep _ _ _).mpr (Or.inr ⟨fun a b h => hx ⟨a,b,h⟩,rfl⟩),?_⟩
    intro y hy
    rcases (hStep _ _ _).mp hy with ⟨a,b,h,_⟩ | ⟨_,h⟩
    · exact (hx ⟨a,b,h⟩).elim
    · exact h

private theorem step_map {N : Model} (e : TransEmb M N) (r : Recipe) {x y : M}
    (h : Holds M ![x,y] (stepF r)) : Holds N ![e.f x,e.f y] (stepF r) := by
  apply (hStep _ _ _).mpr
  rcases (hStep _ _ _).mp h with ⟨A,R,rfl,rfl⟩ | ⟨hn,rfl⟩
  · refine Or.inl ⟨e.f A,e.f R,e.kp_eq _ _,?_⟩
    simp only [stepOrder,codeOrder,imageCarrier,e.kp_eq,upair,e.join_eq,e.pair_eq,extOrder_map,
      imageOrder_map,graph_map,e.snd_eq,lex_map,e.prod_eq]
  · exact Or.inr ⟨fun A R he => by obtain ⟨a,b,_,_,he'⟩ := e.kp_down he; exact hn a b he',e.zero_eq⟩

private noncomputable def kpRecipe : Recipe where
  form := “a b c y. !kpair.dfn y a b”
  run := fun M a b _ => kp (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,holds_kpair]
    rfl
  map i a b c := i.kp_eq a b

private noncomputable def singletonRecipe : Recipe where
  form := “a b c y. !doubleton.dfn y a a”
  run := fun M a _ _ => pair (M := M) a a
  spec := by
    intro M a b c y
    simp only [ev_app3,hPair]
    rfl
  map i a b c := i.pair_eq a a

private noncomputable def prodRecipe : Recipe where
  form := “a b c y. !prod.dfn y a b”
  run := fun M a b _ => prod (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hProd]
    rfl
  map i a b c := i.prod_eq a b

private noncomputable def unionRecipe : Recipe where
  form := “a b c y. !union.dfn y a b”
  run := fun M a b _ => upair (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hUnion]
    rfl
  map i a b c := by simp only [upair,i.join_eq,i.pair_eq]

private noncomputable def sndRecipe : Recipe where
  form := “a b c y. !sndF y a”
  run := fun M a _ _ => snd (M := M) a
  spec := by
    intro M a b c y
    simp only [ev_app2,hSnd]
    rfl
  map i a b c := i.snd_eq a

private def Absolute4 (φ : SetTheorySemisentence 4) : Prop :=
  ∀ {M N : Model} (i : TransEmb M N) (x a b c : M),
    Holds M ![x,a,b,c] φ ↔ Holds N ![i.f x,i.f a,i.f b,i.f c] φ

private noncomputable def cutRecipe (φ : SetTheorySemisentence 4) (hφ : Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. x ∈ a ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] a
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x : M) : Holds M ![x,a,b,c] (“x a b c. x ∈ a ∧ !φ x a b c”) ↔
        x ∈ a ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_mem_op,tv_bvar,ev_app4 (M := M)]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] a x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] a x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

private noncomputable def prodCutRecipe (φ : SetTheorySemisentence 4) (hφ : Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. !prodCond x a b ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] (prod a b)
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x : M) : Holds M ![x,a,b,c] (“x a b c. !prodCond x a b ∧ !φ x a b c”) ↔
        x ∈ prod a b ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_app3,ev_app4 (M := M),hProdCond,← mem_prod]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] (prod a b) x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] (prod a b) x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i, i.prod_eq]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

private def diffCond : SetTheorySemisentence 4 := “x a b c. x ∉ b”
private theorem hDiffCond (x a b c : M) : Holds M ![x,a,b,c] diffCond ↔ x ∉ b := by
  simp only [diffCond,Holds,ev_neg,ev_mem_op,tv_bvar]
  rfl
private noncomputable def diffRecipe : Recipe := cutRecipe diffCond (by
  intro M N i x a b c
  simp only [hDiffCond,i.iff_mem])

private def sliceCond : SetTheorySemisentence 4 := “x a b c. !enF b x c”
private theorem hSliceCond (x a b c : M) : Holds M ![x,a,b,c] sliceCond ↔ En b x c := by
  simp only [sliceCond,ev_app3,holds_en]
  rfl
private noncomputable def sliceRecipe : Recipe := cutRecipe sliceCond (by
  intro M N i x a b c
  simp only [hSliceCond,i.en_iff])

private def headCond : SetTheorySemisentence 4 :=
  “q A X c. ∃ d a t, !kpair.dfn q d a ∧ !kpair.dfn d a t”
private theorem hHeadCond (q A X c : M) : Holds M ![q,A,X,c] headCond ↔ ∃ a t : M, q = kp (kp a t) a := by
  simp only [headCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ d a t : M, q = kp d a ∧ d = kp a t) ↔ _
  aesop
private noncomputable def headRecipe : Recipe := prodCutRecipe headCond (by
  intro M N i q A X c
  rw [hHeadCond,hHeadCond]
  constructor
  · rintro ⟨a,t,rfl⟩
    exact ⟨i.f a,i.f t,by simp only [i.kp_eq]⟩
  · rintro ⟨a,t,h⟩
    obtain ⟨d,a',hd,ha,hq⟩ := i.kp_down h
    obtain ⟨b,t',hb,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',by rw [hq,hd',i.inj (hb.trans ha.symm)]⟩)

private def liftCond : SetTheorySemisentence 4 :=
  “q A X G. ∃ d u a t, !kpair.dfn q d u ∧ !kpair.dfn d a t ∧ !enF G t u”
private theorem hLiftCond (q A X G : M) : Holds M ![q,A,X,G] liftCond ↔
    ∃ a t u : M, q = kp (kp a t) u ∧ En G t u := by
  simp only [liftCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair,holds_en]
  change (∃ d u a t : M, q = kp d u ∧ d = kp a t ∧ En G t u) ↔ _
  aesop
private noncomputable def liftRecipe : Recipe := prodCutRecipe liftCond (by
  intro M N i q A X G
  rw [hLiftCond,hLiftCond]
  constructor
  · rintro ⟨a,t,u,rfl,h⟩
    exact ⟨i.f a,i.f t,i.f u,by simp only [i.kp_eq],i.en_iff.mpr h⟩
  · rintro ⟨a,t,u,h,he⟩
    obtain ⟨d,u',hd,hu,hq⟩ := i.kp_down h
    obtain ⟨a',t',ha,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',u',hq.trans (congrArg (fun d => kp d u') hd'),i.en_iff.mp (ht.symm ▸ hu.symm ▸ he)⟩)

private def atomCond (equality : Bool) : SetTheorySemisentence 4 :=
  if equality then “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u = v”
  else “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u ∈ v”

private theorem hAtomCond (equality : Bool) (x A G H : M) : Holds M ![x,A,G,H] (atomCond equality) ↔
    ∃ u v : M, En G x u ∧ En H x v ∧ (if equality then u = v else u ∈ v) := by
  cases equality <;> simp only [atomCond,Bool.false_eq_true,if_false,if_true,Holds,ev_exs,ev_and,
    ev_app3,holds_en,ev_eq_op,ev_mem_op,tv_bvar] <;> rfl

private noncomputable def atomRecipe (equality : Bool) : Recipe := cutRecipe (atomCond equality) (by
  intro M N i x A G H
  rw [hAtomCond,hAtomCond]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    refine ⟨i.f u,i.f v,i.en_iff.mpr hu,i.en_iff.mpr hv,?_⟩
    cases equality
    · exact i.iff_mem.mpr h
    · exact congrArg i.f h
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨a,rfl⟩ := (i.en_down hu).2
    obtain ⟨b,rfl⟩ := (i.en_down hv).2
    refine ⟨a,b,i.en_iff.mp hu,i.en_iff.mp hv,?_⟩
    cases equality
    · exact i.iff_mem.mp h
    · exact i.inj h)

private noncomputable def recipes : List Recipe := [kpRecipe,singletonRecipe,prodRecipe,unionRecipe,sndRecipe,
  diffRecipe,sliceRecipe,headRecipe,liftRecipe,atomRecipe true,atomRecipe false]

private def Closed (C : M) : Prop :=
  ∀ r ∈ recipes, ∀ {a b c : M}, a ∈ C → b ∈ C → c ∈ C → r.run M a b c ∈ C

private abbrev Elem (X : M) := {u : M // u ∈ X}

private noncomputable def domain (X : M) : ℕ → M
  | 0 => pair (zero M) (zero M)
  | n+1 => prod X (domain X n)

private noncomputable def tuple (X : M) : ∀ {n : ℕ}, (Fin n → Elem X) → M
  | 0, _ => zero M
  | n+1, e => kp (e 0).1 (tuple X (fun i : Fin n => e i.succ))

private theorem tuple_in_domain (X : M) {n : ℕ} (e : Fin n → Elem X) : tuple X e ∈ domain X n := by
  induction n with
  | zero => exact (mem_pair _ _ _).mpr (Or.inl rfl)
  | succ n ih => exact kp_mem_prod.mpr ⟨(e 0).2,ih _⟩

private theorem domain_closed {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C) (n : ℕ) :
    domain X n ∈ C := by
  induction n with
  | zero => exact h singletonRecipe (by simp [recipes]) h0 h0 h0
  | succ n ih => exact h prodRecipe (by simp [recipes]) hX ih h0

private theorem tuple_closed {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : Sub X C)
    {n : ℕ} (e : Fin n → Elem X) : tuple X e ∈ C := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h kpRecipe (by simp [recipes]) (hX _ (e 0).2) (ih _) h0

private theorem coordinate {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C)
    {n : ℕ} (i : Fin n) : ∃ G ∈ C, ∀ (e : Fin n → Elem X) (u : M), En G (tuple X e) u ↔ u = (e i).1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      let G := headRecipe.run M (domain X (n+1)) X (zero M)
      refine ⟨G,h headRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX h0,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut headCond ![domain X (n+1),X,zero M] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hHeadCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,he⟩
        exact (kp_inj he).2.trans (kp_inj (kp_inj he).1).1.symm
      · subst u
        exact ⟨⟨tuple_in_domain X e,(e 0).2⟩,(e 0).1,tuple X (fun j => e j.succ),rfl⟩
    | succ i =>
      obtain ⟨H,hH,hH'⟩ := ih i
      let G := liftRecipe.run M (domain X (n+1)) X H
      refine ⟨G,h liftRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX hH,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut liftCond ![domain X (n+1),X,H] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hLiftCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,v,he,ht⟩
        have hw := kp_inj he
        have hs := kp_inj hw.1
        rw [← hs.2, ← hw.2] at ht
        exact (hH' (fun j => e j.succ) u).mp ht
      · exact ⟨⟨tuple_in_domain X e,he.symm ▸ (e i.succ).2⟩,(e 0).1,tuple X (fun j => e j.succ),u,rfl,
          (hH' (fun j => e j.succ) u).mpr he⟩

private noncomputable def minus (A B : M) : M := diffRecipe.run M A B (zero M)
private theorem mem_minus {A B x : M} : x ∈ minus A B ↔ x ∈ A ∧ x ∉ B := by
  change x ∈ cut diffCond ![A,B,zero M] A ↔ _
  rw [mem_cut,hDiffCond]

private abbrev SatOn (X : M) {n : ℕ} (e : Fin n → Elem X) (φ : SetTheorySemisentence n) : Prop :=
  exEv.choose (fun a b : Elem X => a.1 ∈ b.1) e Empty.elim φ

private def TruthTable {X : M} {n : ℕ} (φ : SetTheorySemisentence n) (A : M) : Prop :=
  Sub A (domain X n) ∧ ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ SatOn X e φ

private theorem var_index {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) : ∃ i : Fin n, t = #i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar v => exact v.elim
  | func f _ => exact f.elim

private theorem truth_table {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C)
    {n : ℕ} (φ : SetTheorySemisentence n) : ∃ A ∈ C, TruthTable (X := X) φ A := by
  have merge {A B : M} (ha : A ∈ C) (hb : B ∈ C) : upair A B ∈ C :=
    h unionRecipe (by simp [recipes]) ha hb h0
  have remove {A B : M} (ha : A ∈ C) (hb : B ∈ C) : minus A B ∈ C :=
    h diffRecipe (by simp [recipes]) ha hb h0
  have proj {A : M} (ha : A ∈ C) : snd A ∈ C := h sndRecipe (by simp [recipes]) ha h0 h0
  have hsnd {n : ℕ} {A : M} (hd : Sub A (domain X (n+1))) : Sub (snd A) (domain X n) := by
    intro q hq
    obtain ⟨a,ha⟩ := mem_snd.mp hq
    exact (kp_mem_prod.mp (hd _ ha)).2
  have qeval {n : ℕ} {A : M} (hd : Sub A (domain X (n+1))) (e : Fin n → Elem X) :
      tuple X e ∈ snd A ↔ ∃ x : Elem X, tuple X (x :> e) ∈ A := by
    rw [mem_snd]
    refine ⟨?_,fun ⟨x,hx⟩ => ⟨x.1,hx⟩⟩
    rintro ⟨x,hx⟩
    exact ⟨⟨x,(kp_mem_prod.mp (hd _ hx)).1⟩,hx⟩
  have atom {n : ℕ} (r : Bool) (i j : Fin n) : ∃ A ∈ C, Sub A (domain X n) ∧
      ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ if r then (e i).1 = (e j).1 else (e i).1 ∈ (e j).1 := by
    obtain ⟨G,hG,hG'⟩ := coordinate h h0 hX i
    obtain ⟨H,hH,hH'⟩ := coordinate h h0 hX j
    let A := (atomRecipe r).run M (domain X n) G H
    have H₀ (x : M) : x ∈ A ↔ x ∈ domain X n ∧ Holds M ![x,domain X n,G,H] (atomCond r) :=
      mem_cut _ _ _ _
    refine ⟨A,h _ (by cases r <;> simp [recipes]) (domain_closed h h0 hX n) hG hH,
      fun x hx => ((H₀ x).mp hx).1,fun e => ?_⟩
    rw [H₀,hAtomCond,iff_true_intro (tuple_in_domain X e),true_and]
    simp only [hG',hH']
    exact ⟨fun ⟨u,v,hu,hv,hh⟩ => hu ▸ hv ▸ hh,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  induction φ with
  | verum =>
    refine ⟨domain X _,domain_closed h h0 hX _,fun x hx => hx,fun e => ?_⟩
    exact iff_of_true (tuple_in_domain X e) ((exEv.choose_spec.1 _ _ _).mpr trivial)
  | falsum =>
    refine ⟨zero M,h0,fun x hx => (not_mem_zero x hx).elim,fun e => ?_⟩
    exact iff_of_false (not_mem_zero _) (exEv.choose_spec.2.1 _ _ _ |>.mp)
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.1,hi,hj,tv_bvar,tv_bvar]
      exact Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      rfl
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      exact not_congr Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      rfl
  | and φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨minus A (minus A B),remove hA (remove hA hB),fun x hx => hDA _ (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,mem_minus,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.1]
    tauto
  | or φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨upair A B,merge hA hB,fun x hx => ((mem_upair _ _ _).mp hx).elim (hDA x) (hDB x),fun e => ?_⟩
    unfold SatOn
    rw [mem_upair,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.2.1]
  | exs φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    refine ⟨snd A,proj hA,hsnd hDA,fun e => ?_⟩
    unfold SatOn
    rw [qeval hDA e,exEv.choose_spec.2.2.2.2.2.2.2.2.2]
    exact exists_congr fun x => hA' (x :> e)
  | @all n φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    let B := minus (domain X (n+1)) A
    have hB : B ∈ C := remove (domain_closed h h0 hX (n+1)) hA
    have hDB : Sub B (domain X (n+1)) := fun x hx => (mem_minus.mp hx).1
    refine ⟨minus (domain X _) (snd B),remove (domain_closed h h0 hX _) (proj hB),
      fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,qeval hDB e,exEv.choose_spec.2.2.2.2.2.2.2.2.1]
    simp only [B,mem_minus,tuple_in_domain X _,true_and,hA',not_exists,not_not]

private theorem def_in_closure {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C) (hXC : Sub X C)
    {n : ℕ} (φ : SetTheorySemisentence (n+1)) (p : Fin n → Elem X) :
    ∃ Z ∈ C, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨A,hA,hD,hA'⟩ := truth_table h h0 hX φ
  let Z := sliceRecipe.run M X A (tuple X p)
  refine ⟨Z,h sliceRecipe (by simp [recipes]) hX hA (tuple_closed h h0 hXC p),fun u => ?_⟩
  change u ∈ cut sliceCond ![X,A,tuple X p] X ↔ _
  rw [mem_cut,hSliceCond]
  exact ⟨fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mp hh⟩,
    fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mpr hh⟩⟩

private noncomputable def chainF : List Recipe → SetTheorySemisentence 2
  | [] => “x y. x = y”
  | r :: rs => “x y. ∃ z, !(stepF r) x z ∧ !(chainF rs) z y”

private theorem hChainNil (x y : M) : Holds M ![x,y] (chainF []) ↔ x = y := by
  simp only [chainF,Holds,ev_eq_op,tv_bvar]
  rfl

private theorem hChainCons (r : Recipe) (rs : List Recipe) (x y : M) :
    Holds M ![x,y] (chainF (r :: rs)) ↔ ∃ z : M, Holds M ![x,z] (stepF r) ∧ Holds M ![z,y] (chainF rs) := by
  simp only [chainF,Holds,ev_exs,ev_and,ev_app2]
  rfl

private theorem chain_func (rs : List Recipe) : Functional M (chainF rs) := by
  induction rs with
  | nil => exact fun x => ⟨x,(hChainNil _ _).mpr rfl,fun _ hy => ((hChainNil _ _).mp hy).symm⟩
  | cons r rs ih =>
    intro x
    obtain ⟨z,hz,hzu⟩ := step_func (M := M) r x
    obtain ⟨y,hy,hyu⟩ := ih z
    refine ⟨y,(hChainCons _ _ _ _).mpr ⟨z,hz,hy⟩,fun w hw => ?_⟩
    obtain ⟨v,hv,hw⟩ := (hChainCons _ _ _ _).mp hw
    exact hyu w (hzu v hv ▸ hw)

private theorem chain_map {N : Model} (e : TransEmb M N) (rs : List Recipe) {x y : M}
    (h : Holds M ![x,y] (chainF rs)) : Holds N ![e.f x,e.f y] (chainF rs) := by
  induction rs generalizing x y with
  | nil => exact (hChainNil _ _).mpr (congrArg e.f ((hChainNil _ _).mp h))
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    exact (hChainCons _ _ _ _).mpr ⟨e.f z,step_map e r hz,ih hy⟩

private theorem chain_result (rs : List Recipe) {A R y : M} (h : Holds M ![kp A R,y] (chainF rs)) :
    ∃ B S : M, y = kp B S ∧ Sub A B ∧
      (WO A R → WO B S ∧ Ext A R B S) ∧
      ∀ r ∈ rs, ∀ {a b c : M}, a ∈ A → b ∈ A → c ∈ A → r.run M a b c ∈ B := by
  induction rs generalizing A R y with
  | nil => exact ⟨A,R,((hChainNil _ _).mp h).symm,fun _ h => h,fun h => ⟨h,ext_refl _ _⟩,by simp⟩
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    rw [hStep_kp] at hz
    subst z
    obtain ⟨B,S,he,hsub,hgood,hnew⟩ := ih hy
    have H : Sub A (upair A (imageCarrier r A)) := fun a ha => (mem_upair _ _ _).mpr (Or.inl ha)
    refine ⟨B,S,he,fun a ha => hsub a (H a ha),fun h => ?_,fun d hd a b c ha hb hc => ?_⟩
    · have h₁ := step_good r h
      have h₂ := hgood h₁.1
      exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hsub _ (step_closed _ _ _ _ ha hb hc)
      · exact hnew _ hd (H _ ha) (H _ hb) (H _ hc)

private noncomputable def stepAll := chainF recipes
private theorem stepAll_func : Functional M stepAll := chain_func recipes

private noncomputable def seedCarrier (X : M) : M := upair (upair X (pair X X)) (pair (zero M) (zero M))
private noncomputable def seedOrder (X R : M) : M :=
  extOrder (upair X (pair X X)) (extOrder X R (pair X X) (zero M)) (pair (zero M) (zero M)) (zero M)
private noncomputable def seed (X R : M) : M := kp (seedCarrier X) (seedOrder X R)

private def seedF : SetTheorySemisentence 3 :=
  “s X R. ∃ z A B C D S T, !isEmpty z ∧ !doubleton.dfn A X X ∧ !doubleton.dfn B z z ∧
    !union.dfn C X A ∧ !union.dfn D C B ∧ !extOrderF S X R A z ∧
    !extOrderF T C S B z ∧ !kpair.dfn s D T”

private theorem hSeed (s X R : M) : Holds M ![s,X,R] seedF ↔ s = seed X R := by
  simp only [seedF,Holds,ev_exs,ev_and,ev_app1,ev_app3,ev_app5 (M := M),hEmpty,hPair,hUnion,hExtOrder,holds_kpair]
  change (∃ z A B C D S T : M, z = zero M ∧ A = pair X X ∧ B = pair z z ∧
    C = upair X A ∧ D = upair C B ∧ S = extOrder X R A z ∧ T = extOrder C S B z ∧ s = kp D T) ↔ _
  simp [seed,seedCarrier,seedOrder]

private theorem singleton_wo (a : M) : WO (pair a a) (zero M) := by
  refine ⟨fun q h => (not_mem_zero q h).elim,fun x _ y _ h => not_mem_zero _ h.1,?_⟩
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  exact ⟨x,hx,fun y hy hne => (hne ((((mem_pair _ _ _).mp (hW _ hy)).elim id id).trans
    (((mem_pair _ _ _).mp (hW _ hx)).elim id id).symm)).elim⟩

private theorem seed_good {X R : M} (h : WO X R) : WO (seedCarrier X) (seedOrder X R) ∧ Ext X R (seedCarrier X) (seedOrder X R) := by
  have h₁ := extend_wo h (singleton_wo X)
  have h₂ := extend_wo h₁.1 (singleton_wo (zero M))
  exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩

private theorem seed_map {N : Model} (i : TransEmb M N) (X R : M) : i.f (seed X R) = seed (i.f X) (i.f R) := by
  simp only [seed,seedCarrier,seedOrder,i.kp_eq,extOrder_map,upair,i.join_eq,i.pair_eq,i.zero_eq]

private noncomputable def atStage (s n : M) (hn : n ∈ omega M) := stage stepAll stepAll_func s n hn

private theorem stages_exists (s : M) : ∃ U : M, ∀ x : M, x ∈ U ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn := by
  obtain ⟨U,hU⟩ := rep_on (valueF stepAll) ![s] (omega M) (fun n hn => value_exists _ stepAll_func s n hn)
  refine ⟨U,fun x => (hU x).trans ?_⟩
  exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
    fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩

private noncomputable def stages (s : M) : M := (stages_exists s).choose

private theorem mem_stages (s x : M) : x ∈ stages s ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn :=
  (stages_exists s).choose_spec x

private noncomputable def stagesF : SetTheorySemisentence 3 :=
  “U w s. ∀ p, p ∈ U ↔ ∃ n ∈ w, !(valueF stepAll) n p s”

private theorem hStages (s U : M) : Holds M ![U,omega M,s] stagesF ↔ U = stages s := by
  simp only [stagesF,Holds,ev_all,ev_iff,ev_bexsMem,ev_mem_op,tv_bvar,ev_app3]
  change (∀ x : M, x ∈ U ↔ ∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ _
  have H (x : M) : (∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ x ∈ stages s := by
    rw [mem_stages]
    exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
      fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩
  simp only [H]
  exact ⟨extensionality,fun h z => h ▸ Iff.rfl⟩

private theorem atStage_map {N : Model} (i : TransEmb M N) (s n : M) (hn : n ∈ omega M) :
    i.f (atStage s n hn) = atStage (i.f s) (i.f n) (omega_abs i ▸ i.iff_mem.mpr hn) :=
  stage_map i stepAll_func stepAll_func (fun _ _ => chain_map i recipes) s n hn

private theorem stages_map {N : Model} (i : TransEmb M N) (s : M) : i.f (stages s) = stages (i.f s) := by
  have h (x : N) (hx : x ∈ stages (i.f s)) : ∃ z ∈ stages s, i.f z = x := by
    obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hx
    have h' : n ∈ i.f (omega M) := (omega_abs i).symm ▸ hn
    obtain ⟨m,rfl⟩ := i.down h'
    exact ⟨atStage s m (i.iff_mem.mp h'),(mem_stages _ _).mpr ⟨m,_,rfl⟩,atStage_map _ _ _ _⟩
  refine i.by_mem (fun z => ⟨fun hz => ?_,fun hz => ?_⟩) (fun x hx => by obtain ⟨z,_,he⟩ := h x hx; exact ⟨z,he⟩)
  · obtain ⟨w,hw,he⟩ := h _ hz
    exact i.inj he ▸ hw
  · obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hz
    exact (mem_stages _ _).mpr ⟨i.f n,_,atStage_map _ _ _ _⟩

private noncomputable def carrier (s : M) := join (fst (stages s))
private noncomputable def ordering (s : M) := join (snd (stages s))

private theorem carrier_spec (s x : M) : x ∈ carrier s ↔ ∃ (n : M) (hn : n ∈ omega M) (A R : M),
    atStage s n hn = kp A R ∧ x ∈ A := by
  simp only [carrier,mem_join,mem_fst,En,mem_stages]
  exact ⟨fun ⟨a,⟨b,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨a,⟨b,n,hn,h.symm⟩,hx⟩⟩

private theorem ordering_spec (s q : M) : q ∈ ordering s ↔ ∃ (n : M) (hn : n ∈ omega M) (A R : M),
    atStage s n hn = kp A R ∧ q ∈ R := by
  simp only [ordering,mem_join,mem_snd,En,mem_stages]
  exact ⟨fun ⟨b,⟨a,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨b,⟨a,n,hn,h.symm⟩,hx⟩⟩

private def subsetCond : SetTheorySemisentence 2 := isSubsetOf
private def restrictCond : SetTheorySemisentence 3 := “a b T. !enF T a b”
private theorem hRestrict (a b T : M) : Holds M ![a,b,T] restrictCond ↔ En T a b := by
  simp only [restrictCond,ev_app3,holds_en]
  rfl

private noncomputable def outSet (X R : M) : M := cut subsetCond ![X] (carrier (seed X R))
private noncomputable def outOrder (X R : M) : M := rel restrictCond ![ordering (seed X R)] (outSet X R)

private noncomputable def operatorF : SetTheorySemisentence 4 :=
  “X R Y S. ∃ s w U A B C T, !seedF s X R ∧ !isω w ∧ !stagesF U w s ∧
    !fstF A U ∧ !sndF B U ∧ !sUnion.dfn C A ∧ !sUnion.dfn T B ∧
    (∀ x, x ∈ Y ↔ x ∈ C ∧ !isSubsetOf x X) ∧ !(relF restrictCond) S Y T”

private theorem hOperator (X R Y S : M) : Holds M ![X,R,Y,S] operatorF ↔ Y = outSet X R ∧ S = outOrder X R := by
  simp only [operatorF,Holds,ev_exs,ev_and,ev_all,ev_iff,ev_mem_op,tv_bvar,ev_app2,ev_app1,hSeed,
    holds_omega,hFst,hSnd,hJoin,hSub,ev_app3 (M := M),hRelF restrictCond]
  change (∃ s w U A B C T : M, s = seed X R ∧ w = omega M ∧ Holds M ![U,w,s] stagesF ∧
    A = fst U ∧ B = snd U ∧ C = join A ∧ T = join B ∧ (∀ x : M, x ∈ Y ↔ x ∈ C ∧ Sub x X) ∧ S = rel restrictCond ![T] Y) ↔ _
  have h : (∀ x : M, x ∈ Y ↔ x ∈ carrier (seed X R) ∧ Sub x X) ↔ Y = outSet X R := by
    have hs (x : M) : x ∈ outSet X R ↔ x ∈ carrier (seed X R) ∧ Sub x X := by
      rw [outSet,mem_cut,subsetCond,hSub]
    simp only [← hs]
    exact ⟨extensionality,fun e x => e ▸ Iff.rfl⟩
  constructor
  · rintro ⟨s,w,U,A,B,C,T,rfl,rfl,hU,rfl,rfl,rfl,rfl,hY,hS⟩
    rw [hStages] at hU
    subst U
    have he := h.mp hY
    refine ⟨he,?_⟩
    change S = rel restrictCond ![ordering (seed X R)] (outSet X R)
    rw [← he]
    exact hS
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,(hStages _ _).mpr rfl,rfl,rfl,rfl,rfl,h.mpr rfl,rfl⟩

private theorem outSet_map {N : Model} (i : TransEmb M N) (X R : M) :
    i.f (outSet X R) = outSet (i.f X) (i.f R) := by
  unfold outSet
  rw [cut_map i]
  · unfold carrier
    simp only [i.join_eq,i.fst_eq,stages_map,seed_map]
    congr 1
    funext j
    fin_cases j; rfl
  · intro x hx
    change Holds M ![x,X] isSubsetOf ↔ Holds N (i.f x :> i.f ∘ ![X]) isSubsetOf
    rw [show i.f ∘ ![X] = ![i.f X] from funext (fun j => by fin_cases j; rfl)]
    simp only [hSub,i.subset_iff]

private theorem outOrder_map {N : Model} (i : TransEmb M N) (X R : M) :
    i.f (outOrder X R) = outOrder (i.f X) (i.f R) := by
  unfold outOrder
  rw [rel_map i, outSet_map i]
  · have H : i.f (ordering (seed X R)) = ordering (seed (i.f X) (i.f R)) := by
      simp only [ordering,i.join_eq,i.snd_eq,stages_map,seed_map]
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl),H]
  · intro a ha b hb
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl)]
    simp only [hRestrict,i.en_iff]

private def extF : SetTheorySemisentence 4 :=
  “A R B S. !isSubsetOf A B ∧ !isSubsetOf R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → !enF S a b”

private theorem hExt (A R B S : M) : Holds M ![A,R,B,S] extF ↔ Ext A R B S := by
  simp only [extF,Holds,ev_and,ev_ballMem,tv_bvar,ev_app2,hSub,ev_imp,ev_neg,ev_mem_op,ev_app3,holds_en]
  rfl

private noncomputable def pairValF : SetTheorySemisentence 4 :=
  “n A R s. ∃ v, !kpair.dfn v A R ∧ !(valueF stepAll) n v s”

private theorem hPairVal (n A R s : M) : Holds M ![n,A,R,s] pairValF ↔ Holds M ![n,kp A R,s] (valueF stepAll) := by
  simp only [pairValF,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ v : M, v = kp A R ∧ Holds M ![n,v,s] (valueF stepAll)) ↔ _
  simp

private noncomputable def invF : SetTheorySemisentence 2 :=
  “n s. ∃ A R, !pairValF n A R s ∧ !(exIsWO.choose) A R ∧
    ∀ j ∈ n, ∀ B T, !pairValF j B T s → !extF B T A R”

private theorem hInv (n s : M) : Holds M ![n,s] invF ↔
    ∃ A R : M, Holds M ![n,A,R,s] pairValF ∧ WO A R ∧
      ∀ j ∈ n, ∀ B T : M, Holds M ![j,B,T,s] pairValF → Ext B T A R := by
  simp only [invF,Holds,ev_exs,ev_and,ev_app2,wo_iff,ev_ballMem,tv_bvar,ev_all,ev_imp,
    ev_app4 (M := M),hExt]
  rfl

private theorem stage_inv {A R : M} (h : WO A R) {n : M} (hn : n ∈ omega M) :
    ∃ B T : M, atStage (kp A R) n hn = kp B T ∧ WO B T ∧
      ∀ j ∈ n, ∀ C S : M, Holds M ![j,C,S,kp A R] pairValF → Ext C S B T := by
  let s := kp A R
  have stage_eq (i : M) (hi : i ∈ omega M) (B T : M) :
      Holds M ![i,B,T,s] pairValF ↔ atStage s i hi = kp B T :=
    (hPairVal _ _ _ _).trans ((stage_spec _ _ _ _ hi _).trans eq_comm)
  have P := nat_ind (M := M) invF ![s] ?_ ?_ n hn
  · obtain ⟨B,T,he,hwo,hext⟩ := (hInv n s).mp P
    exact ⟨B,T,(stage_eq _ hn _ _).mp he,hwo,hext⟩
  · apply (hInv _ _).mpr
    exact ⟨A,R,(stage_eq _ (zero_omega M) _ _).mpr (stage_zero _ _),h,fun j hj => (not_mem_zero j hj).elim⟩
  · intro j hj ih
    obtain ⟨B,T,he,hwo,hm⟩ := (hInv _ _).mp ih
    have H := stage_succ stepAll_func s j hj
    change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at H
    rw [(stage_eq _ hj _ _).mp he] at H
    obtain ⟨C,S,hC,_,hwo',_⟩ := chain_result recipes H
    obtain ⟨hwo',hExt'⟩ := hwo' hwo
    refine (hInv _ _).mpr ⟨C,S,(stage_eq _ (succ_omega hj) _ _).mpr hC,hwo',fun i hi D U hD => ?_⟩
    rcases (mem_add _ _ _).mp hi with rfl | hi
    · have hEq := kp_inj (((stage_eq _ hj _ _).mp hD).symm.trans ((stage_eq _ hj _ _).mp he))
      exact hEq.1.symm ▸ hEq.2.symm ▸ hExt'
    · exact ext_trans (hm i hi _ _ hD) hExt'

private theorem mem_outSet (X R z : M) : z ∈ outSet X R ↔ z ∈ carrier (seed X R) ∧ Sub z X := by
  rw [outSet,mem_cut,subsetCond,hSub]

private theorem en_outOrder (X R a b : M) : En (outOrder X R) a b ↔
    a ∈ outSet X R ∧ b ∈ outSet X R ∧ En (ordering (seed X R)) a b := by
  rw [outOrder,en_rel,hRestrict]

private theorem union_stage_results {A R : M} (h : WO A R) :
    WO (carrier (kp A R)) (ordering (kp A R)) ∧ Ext A R (carrier (kp A R)) (ordering (kp A R)) ∧
      Closed (carrier (kp A R)) := by
  let s := kp A R
  have liftC {n U T a : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) (ha : a ∈ U) : a ∈ carrier s :=
    (carrier_spec _ _).mpr ⟨n,hn,U,T,he,ha⟩
  have liftR {n U T q : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) (hq : q ∈ T) : q ∈ ordering s :=
    (ordering_spec _ _).mpr ⟨n,hn,U,T,he,hq⟩
  have good {n U T : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) : WO U T := by
    obtain ⟨B,S,hB,hW,_⟩ := stage_inv h hn
    obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hB)
    exact hW
  have mono {n m U T B S : M} (hn : n ∈ omega M) (hm : m ∈ omega M)
      (he : atStage s n hn = kp U T) (hf : atStage s m hm = kp B S) (hle : n = m ∨ n ∈ m) : Ext U T B S := by
    rcases hle with rfl | hnm
    · obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hf)
      exact ext_refl _ _
    · obtain ⟨C,V,hC,_,hmon⟩ := stage_inv h hm
      obtain ⟨rfl,rfl⟩ := kp_inj (hf.symm.trans hC)
      exact hmon n hnm U T ((hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm))
  have hWO : WO (carrier s) (ordering s) := by
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨n,hn,U,T,he,hq⟩ := (ordering_spec _ _).mp hq
      obtain ⟨a,ha,b,hb,e⟩ := (good hn he).1 q hq
      exact ⟨a,liftC hn he ha,b,liftC hn he hb,e⟩
    · intro a ha b hb ⟨hab,hba⟩
      obtain ⟨n,hn,U,T,he,h₁⟩ := (ordering_spec _ _).mp hab
      obtain ⟨m,hm,B,S,hf,h₂⟩ := (ordering_spec _ _).mp hba
      have asym {V W : M} (hwo : WO V W) (h1 : En W a b) (h2 : En W b a) : False := by
        obtain ⟨x,hx,y,hy,he⟩ := hwo.1 _ h1
        obtain ⟨rfl,rfl⟩ := kp_inj he
        exact hwo.2.1 _ hx _ hy ⟨h1,h2⟩
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with hnm | hnm | hmn
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inl hnm)).2.1 _ h₁) h₂
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inr hnm)).2.1 _ h₁) h₂
      · exact asym (good hn he) h₁ ((mono hm hn hf he (Or.inr hmn)).2.1 _ h₂)
    · intro W hW hw
      let φ : SetTheorySemisentence 3 := “n s W. ∃ U T, !pairValF n U T s ∧ ∃ x ∈ W, x ∈ U”
      have H (n : M) : Holds M ![n,s,W] φ ↔ ∃ U T : M, Holds M ![n,U,T,s] pairValF ∧ ∃ x ∈ W, x ∈ U := by
        simp only [φ,Holds,ev_exs,ev_and,ev_app4 (M := M),ev_bexsMem,tv_bvar,ev_mem_op]
        rfl
      obtain ⟨I,hI⟩ := sep φ ![s,W] (omega M)
      have IH {n : M} : n ∈ I ↔ ∃ (hn : n ∈ omega M) (U T : M), atStage s n hn = kp U T ∧ ∃ x ∈ W, x ∈ U := by
        rw [hI,H]
        exact ⟨fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,((stage_spec _ _ _ _ hn _).mp ((hPairVal _ _ _ _).mp he)).symm,hW⟩,
          fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,(hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm),hW⟩⟩
      obtain ⟨z,hz⟩ := hw
      obtain ⟨j,hj,B,S,hj',hz'⟩ := (carrier_spec _ _).mp (hW z hz)
      obtain ⟨n,hnI,hmin⟩ := zf_found M.sat I ⟨j,IH.mpr ⟨hj,B,S,hj',z,hz,hz'⟩⟩
      obtain ⟨hn,U,T,he,x,hx,hx'⟩ := IH.mp hnI
      let χ : SetTheorySemisentence 2 := “x W. x ∈ W”
      have Hχ (x : M) : Holds M ![x,W] χ ↔ x ∈ W := by
        simp only [χ,Holds,ev_mem_op,tv_bvar]
        rfl
      obtain ⟨a,ha,ha',hleast⟩ := (good hn he).least χ ![W] ⟨x,hx',(Hχ x).mpr hx⟩
      refine ⟨a,(Hχ a).mp ha',fun b hb hne => ?_⟩
      by_cases hbu : b ∈ U
      · exact liftR hn he (hleast b hbu ((Hχ b).mpr hb) hne)
      · obtain ⟨m,hm,B,S,hf,hb'⟩ := (carrier_spec _ _).mp (hW b hb)
        have hle : n = m ∨ n ∈ m := by
          rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hmin m (IH.mpr ⟨hm,B,S,hf,b,hb,hb'⟩) h).elim
        exact liftR hm hf ((mono hn hm he hf hle).2.2 a ha b hb' hbu)
  refine ⟨hWO,?_,?_⟩
  · have e0 : atStage s (zero M) (zero_omega M) = kp A R := stage_zero _ _
    refine ⟨fun a ha => liftC (zero_omega M) e0 ha,fun q hq => liftR (zero_omega M) e0 hq,fun a ha b hb hn => ?_⟩
    obtain ⟨n,hn',U,T,he,hb⟩ := (carrier_spec _ _).mp hb
    have hz : zero M = n ∨ zero M ∈ n := by
      rcases ord_trichotomy M.sat (zero M) n (nat_ord (zero_omega M)) (nat_ord hn') with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (not_mem_zero n h).elim
    exact liftR hn' he ((mono (zero_omega M) hn' e0 he hz).2.2 a ha b hb hn)
  · intro r hr a b c ha hb hc
    have together {a b : M} (ha : a ∈ carrier s) (hb : b ∈ carrier s) :
        ∃ (n : M) (hn : n ∈ omega M) (U T : M), atStage s n hn = kp U T ∧ a ∈ U ∧ b ∈ U := by
      obtain ⟨n,hn,U,T,he,ha⟩ := (carrier_spec _ _).mp ha
      obtain ⟨m,hm,B,S,hf,hb⟩ := (carrier_spec _ _).mp hb
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inl h)).1 _ ha,hb⟩
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inr h)).1 _ ha,hb⟩
      · exact ⟨n,hn,U,T,he,ha,(mono hm hn hf he (Or.inr h)).1 _ hb⟩
    obtain ⟨n,hn,U,T,he,ha,hb⟩ := together ha hb
    obtain ⟨m,hm,B,S,hf,hc⟩ := (carrier_spec _ _).mp hc
    have finish {j U T : M} (hj : j ∈ omega M) (he : atStage s j hj = kp U T)
        (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : r.run M a b c ∈ carrier s := by
      have hh := stage_succ stepAll_func s j hj
      change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at hh
      rw [he] at hh
      obtain ⟨V,Z,hV,_,_,hp⟩ := chain_result recipes hh
      exact liftC (succ_omega hj) hV (hp r hr ha hb hc)
    rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
    · have k := (mono hn hm he hf (Or.inl h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · have k := (mono hn hm he hf (Or.inr h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · exact finish hn he ha hb ((mono hm hn hf he (Or.inr h)).1 _ hc)

private theorem out_good {X R : M} (htr : ∀ a ∈ X, Sub a X) (hR : WO X R) :
    (∀ a ∈ outSet X R, Sub a X) ∧ WO (outSet X R) (outOrder X R) ∧
      Ext X R (outSet X R) (outOrder X R) ∧
      ∀ (k : ℕ) (φ : SetTheorySemisentence (k+1)) (p : Fin k → Elem X),
        ∃ Z ∈ outSet X R, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨hSeed,hSeedExt⟩ := seed_good hR
  obtain ⟨hWO,hExt,hClosed⟩ := union_stage_results hSeed
  have hExtAll := ext_trans hSeedExt hExt
  have hXY : Sub X (outSet X R) := fun x hx => (mem_outSet _ _ _).mpr ⟨hExtAll.1 _ hx,htr _ hx⟩
  have hYC : Sub (outSet X R) (carrier (seed X R)) := fun x hx => ((mem_outSet _ _ _).mp hx).1
  refine ⟨fun a ha => ((mem_outSet _ _ _).mp ha).2,⟨?_,?_,?_⟩,⟨hXY,?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h1,h2⟩
    exact hWO.2.1 a (hYC _ ha) b (hYC _ hb) ⟨((en_outOrder _ _ _ _).mp h1).2.2,((en_outOrder _ _ _ _).mp h2).2.2⟩
  · intro W hW hw
    obtain ⟨a,ha,hmin⟩ := hWO.2.2 W (fun b hb => hYC _ (hW _ hb)) hw
    exact ⟨a,ha,fun b hb hne => (en_outOrder _ _ _ _).mpr ⟨hW _ ha,hW _ hb,hmin b hb hne⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hXY _ hb,hExtAll.2.1 _ hq⟩
  · intro a ha b hb hba
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hb,hExtAll.2.2 a ha b (hYC _ hb) hba⟩
  · intro k φ p
    have hz : zero M ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))
    have hx : X ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inl ((mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))))
    obtain ⟨Z,hZ,hφ⟩ := def_in_closure hClosed (hExt.1 _ hz) (hExt.1 _ hx) hExtAll.1 φ p
    exact ⟨Z,(mem_outSet _ _ _).mpr ⟨hZ,fun u hu => ((hφ u).mp hu).choose⟩,hφ⟩

private abbrev rawEv {V : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
    (φ : SetTheorySemisentence n) : Prop :=
  let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
    @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
  let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
    @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
      (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
  @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
    (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
    (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
    (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e

private theorem raw_holds {n : ℕ} (e : Fin n → M) (φ : SetTheorySemisentence n) : rawEv M.mem e φ ↔ Holds M e φ :=
  (ev_eq_raw M.mem φ e).symm

private abbrev rawLT {V : Type} (m : V → V → Prop) (R a b : V) :=
  ∃ q, m q R ∧ rawEv m ![q,a,b] kpair.dfn

private abbrev rawWO {V : Type} (m : V → V → Prop) (X R : V) :=
  (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ rawEv m ![q,a,b] kpair.dfn) ∧
  (∀ a b, m a X → m b X → ¬ (rawLT m R a b ∧ rawLT m R b a)) ∧
  ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → rawLT m R x y

private theorem raw_kp (q a b : M) : rawEv M.mem ![q,a,b] kpair.dfn ↔ q = kp a b :=
  (raw_holds _ _).trans (holds_kpair _ _ _)

private theorem raw_lt (R a b : M) : rawLT M.mem R a b ↔ En R a b := by
  unfold rawLT En
  simp only [raw_kp (M := M),exists_eq_right]
  rfl

private theorem raw_wo (X R : M) : rawWO M.mem X R ↔ WO X R := by
  unfold rawWO WO
  simp only [raw_kp (M := M), raw_lt (M := M)]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

private theorem assemble (φOp : SetTheorySemisentence 4)
    (hφ : ∀ (M : Model) (X R Y S : M), Holds M ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R) :
    OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H1
  refine ⟨φOp,?_⟩
  intro V m hz
  let M : Model := ⟨V,m,fun ψ hp => (ev_eq_raw m ψ Fin.elim0).mpr (hz ψ hp)⟩
  have hOp (X R Y S : M) : rawEv M.mem ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R :=
    (raw_holds _ _).trans (hφ M X R Y S)
  refine ⟨?_,?_,?_⟩
  · intro X R
    change ∃! p : M × M, rawEv M.mem ![X,R,p.1,p.2] φOp
    refine ⟨(outSet (M := M) X R,outOrder (M := M) X R),(hOp X R _ _).mpr ⟨rfl,rfl⟩,fun p hp => ?_⟩
    exact Prod.ext ((hOp X R p.1 p.2).mp hp).1 ((hOp X R p.1 p.2).mp hp).2
  · intro X R Y S htr hwo hop
    change rawWO M.mem X R at hwo
    change rawEv M.mem ![X,R,Y,S] φOp at hop
    have h := (hOp X R Y S).mp hop
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨hsub,hwo',hext,hdef⟩ := out_good (M := M) (X := X) (R := R) (fun a ha b hb => htr b a ha hb)
      ((raw_wo (M := M) X R).mp hwo)
    refine ⟨(fun u v hu hv => hsub u hu v hv),(raw_wo (M := M) _ _).mpr hwo',hext.2.1,fun a b ha hb hba => (raw_lt (M := M) _ _ _).mpr (hext.2.2 a ha b hb hba),?_⟩
    intro k φ p
    obtain ⟨Z,hZ,h⟩ := hdef k φ p
    refine ⟨Z,hZ,fun u => (h u).trans (exists_congr fun hu => ?_)⟩
    exact ev_eq_raw (fun a b : Elem (M := M) X => M.mem a.1 b.1) φ (⟨u,hu⟩ :> p)
  · intro P hP mP hZFI X R Y S
    let N : Model := ⟨{x : V // P x},fun a b => m a.1 b.1,fun ψ hp => (ev_eq_raw _ ψ Fin.elim0).mpr (hZFI ψ hp)⟩
    let i : TransEmb N M := ⟨Subtype.val,Subtype.val_injective,Iff.rfl,fun {a b} h => ⟨⟨b,hP b a.1 a.2 h⟩,rfl⟩⟩
    change rawEv N.mem ![X,R,Y,S] φOp ↔ rawEv M.mem ![i.f X,i.f R,i.f Y,i.f S] φOp
    have hn : rawEv N.mem ![X,R,Y,S] φOp ↔ Y = outSet (M := N) X R ∧ S = outOrder (M := N) X R :=
      (raw_holds (M := N) _ _).trans (hφ N X R Y S)
    rw [hn, hOp (i.f X) (i.f R) (i.f Y) (i.f S), ← outSet_map i X R, ← outOrder_map i X R, i.inj.eq_iff, i.inj.eq_iff]

end OMA.Constant14Step

open OMA.Constant14Step

theorem Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_case1Proof : OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact assemble operatorF (fun M => @hOperator M)

end OMACombCase1


namespace OMACombCase2


/-!
Proof of Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1.H2:
Every ZF-definable cumulative, continuous, mem-linear, transitive, upward-covering,
Def-closed hierarchy phiS in a normal model (V, mem) of ZF generates a transitive
inner model ({x // P x}, mem) satisfying all schemas and set-existence rules of ZF,
proved via Scott-trick Levy-Montague reflection along omega^V chains together with
Def-closure verification of Empty, Extensionality, Pairing, Union, Separation,
Infinity (via Delta_0 finite ordinals), Power Set, Foundation, and Replacement.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

namespace Refl

private def tv {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm ℒₛₑₜ ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => f.elim

private def ev {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => tv e ε (v 0) = tv e ε (v 1)
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => mem (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => tv e ε (v 0) ≠ tv e ε (v 1)
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ mem (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => ev mem e ε φ ∧ ev mem e ε ψ
  | _, e, ε, Semiformula.or φ ψ => ev mem e ε φ ∨ ev mem e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, ev mem (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, ev mem (d :> e) ε φ

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    ev mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    ev mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ ⋏ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ := Iff.rfl

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ ⋎ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ := Iff.rfl

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∀¹ φ) ↔ ∀ d : V, ev mem (d :> e) ε φ := Iff.rfl

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∃¹ φ) ↔ ∃ d : V, ev mem (d :> e) ε φ := Iff.rfl

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      ev mem e Empty.elim φ ↔
        let tv' {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv' e' (w 0) = tv' e' (w 1)) (fun w => mem (tv' e' (w 0)) (tv' e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv' e' (w 0) = tv' e' (w 1)) (fun w => mem (tv' e' (w 0)) (tv' e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      tv e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact Iff.rfl
  | falsum => intro e; exact Iff.rfl
  | rel r v =>
    intro e
    cases r with
    | eq => simp only [ev, htv]
    | mem => simp only [ev, htv]
  | nrel r v =>
    intro e
    cases r with
    | eq => simp only [ev, htv]
    | mem => simp only [ev, htv]
  | and φ ψ ih1 ih2 => intro e; exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => intro e; exact or_congr (ih1 e) (ih2 e)
  | all φ ih => intro e; exact forall_congr' fun d => ih (d :> e)
  | exs φ ih => intro e; exact exists_congr fun d => ih (d :> e)

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (∼φ) ↔ ¬ ev mem e ε φ
  | _, _, _, Semiformula.verum => by change False ↔ ¬ True; simp
  | _, _, _, Semiformula.falsum => by change True ↔ ¬ False; simp
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change ev mem e ε (∼φ) ∨ ev mem e ε (∼ψ) ↔ ¬ (ev mem e ε φ ∧ ev mem e ε ψ)
      rw [ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change ev mem e ε (∼φ) ∧ ev mem e ε (∼ψ) ↔ ¬ (ev mem e ε φ ∨ ev mem e ε ψ)
      rw [ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, ev mem (d :> e) ε (∼φ)) ↔ ¬ ∀ d, ev mem (d :> e) ε φ
      simp_rw [ev_neg mem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, ev mem (d :> e) ε (∼φ)) ↔ ¬ ∃ d, ev mem (d :> e) ε φ
      simp_rw [ev_neg mem _ ε φ]
      exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ 🡒 ψ) ↔ (ev mem e ε φ → ev mem e ε ψ) := by
  change ev mem e ε (∼φ) ∨ ev mem e ε ψ ↔ _
  rw [ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ 🡘 ψ) ↔ (ev mem e ε φ ↔ ev mem e ε ψ) := by
  change (ev mem e ε (φ 🡒 ψ) ∧ ev mem e ε (ψ 🡒 φ)) ↔ _
  rw [ev_imp, ev_imp]
  exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    tv e ε (ω t) = tv (fun i => tv e ε (ω #i)) (fun x => tv e ε (ω &x)) t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact f.elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    tv (d :> e) ε (Rew.bShift t) = tv e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact f.elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    ev mem e₁ ε₁ φ ↔ ev mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      ev mem e ε (ω ▹ φ) ↔
        ev mem (fun i => tv e ε (ω #i)) (fun x => tv e ε (ω &x)) φ
  | _, _, _, _, _, Semiformula.verum => Iff.rfl
  | _, _, _, _, _, Semiformula.falsum => Iff.rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change tv e ε (ω (v 0)) = tv e ε (ω (v 1)) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change mem (tv e ε (ω (v 0))) (tv e ε (ω (v 1))) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change tv e ε (ω (v 0)) ≠ tv e ε (ω (v 1)) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change ¬ mem (tv e ε (ω (v 0))) (tv e ε (ω (v 1))) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.and φ ψ =>
      and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ =>
      or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change (∀ d, ev mem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact tv_bShift d e ε (ω #i)
      · funext x
        exact tv_bShift d e ε (ω &x)
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change (∃ d, ev mem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact tv_bShift d e ε (ω #i)
      · funext x
        exact tv_bShift d e ε (ω &x)

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    ev mem e ε (φ ⇜ v) ↔ ev mem (fun i => tv e ε (v i)) ε φ := by
  change ev mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]
  exact ev_congr mem φ rfl rfl

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    ev mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      tv e ε t = tv e ε u := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    ev mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (tv e ε t) (tv e ε u) := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (tv e ε t) → ev mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball
  rw [ev_all]
  refine forall_congr' fun d => ?_
  rw [ev_imp, ev_mem_op, tv_bShift]
  rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (tv e ε t) ∧ ev mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs
  rw [ev_exs]
  refine exists_congr fun d => ?_
  rw [ev_and, ev_mem_op, tv_bShift]
  rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∃¹! φ) ↔ ∃! d : V, ev mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) =>
      tv (y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op]
  have h2 : (fun i : Fin (n + 1) =>
      tv (z :> y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h2]
  rfl

private lemma ev_isSubsetOf {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
      ∀ z : V, mem z (tv e Empty.elim t) → mem z (tv e Empty.elim u) := by
  rw [ev_subst]
  unfold isSubsetOf
  rw [ev_ballMem]
  refine forall_congr' fun z => imp_congr Iff.rfl ?_
  rw [ev_mem_op]
  rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (tv e Empty.elim t) := by
  rw [ev_subst]
  unfold isEmpty
  rw [ev_all]
  refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op]
  rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (tv e Empty.elim t) := by
  rw [ev_subst]
  unfold isNonempty
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_mem_op]
  rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (tv e Empty.elim t) ↔ z = tv e Empty.elim u ∨ mem z (tv e Empty.elim u) := by
  rw [ev_subst]
  unfold isSucc
  rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]
  rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (ev mem e ε₁ φ ↔ ev mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → tv e ε₁ t = tv e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rfl
    | fvar x => exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; exact Iff.rfl
  | falsum => intro _ _ _ _; exact Iff.rfl
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [ev, hvi 0, hvi 1]
    | mem => simp only [ev, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [ev, hvi 0, hvi 1]
    | mem => simp only [ev, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      ev mem e Empty.elim (φ.toEmpty h) ↔ ev mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      tv e Empty.elim (t.toEmpty ht) = tv e ε t := by
    intro m t ht e ε
    cases t with
    | bvar i => rfl
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ _ _; exact Iff.rfl
  | falsum => intro _ _ _; exact Iff.rfl
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change tv e Empty.elim ((v 0).toEmpty (hvi 0)) = tv e Empty.elim ((v 1).toEmpty (hvi 1)) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
    | mem =>
      change mem (tv e Empty.elim ((v 0).toEmpty (hvi 0))) (tv e Empty.elim ((v 1).toEmpty (hvi 1))) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change tv e Empty.elim ((v 0).toEmpty (hvi 0)) ≠ tv e Empty.elim ((v 1).toEmpty (hvi 1)) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
    | mem =>
      change ¬ mem (tv e Empty.elim ((v 0).toEmpty (hvi 0))) (tv e Empty.elim ((v 1).toEmpty (hvi 1))) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
  | and φ ψ ih1 ih2 =>
    intro h e ε
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      ev mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, ev mem b ε φ
  | 0, φ, ε => by
    constructor
    · intro h b
      have hb : b = Fin.elim0 := funext fun i => i.elim0
      rw [hb]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ, ε => by
    change ev mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb]
      exact h (fun i => b i.succ) (b 0)
    · intro h b d
      exact h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _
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

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    ev mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, ev mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl
  rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'
  rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val)
    rw [ev_rew] at hb
    have hcongr : ev mem Fin.elim0
        (fun x => tv (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔
        ev mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt]
      exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b
    rw [ev_rew]
    exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private def pAt0 (φP : SetTheorySemisentence 1) {ξ : Type} {m : ℕ} :
    Semiformula ℒₛₑₜ ξ (m + 1) :=
  Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP

private def relativize (φP : SetTheorySemisentence 1) {ξ : Type} :
    ∀ {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m
  | _, Semiformula.verum => ⊤
  | _, Semiformula.falsum => ⊥
  | _, Semiformula.rel r v => Semiformula.rel r v
  | _, Semiformula.nrel r v => Semiformula.nrel r v
  | _, Semiformula.and φ ψ => relativize φP φ ⋏ relativize φP ψ
  | _, Semiformula.or φ ψ => relativize φP φ ⋎ relativize φP ψ
  | _, Semiformula.all φ => ∀¹ (∼pAt0 φP ⋎ relativize φP φ)
  | _, Semiformula.exs φ => ∃¹ (pAt0 φP ⋏ relativize φP φ)

private lemma ev_pAt0 {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP)
    {ξ : Type} {m : ℕ} (d : V) (e : Fin m → V) (ε : ξ → V) :
    ev mem (d :> e) ε (pAt0 φP) ↔ P d := by
  unfold pAt0
  rw [ev_rew]
  have he1 : (fun i : Fin 1 => tv (d :> e) ε
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim #i)) = ![d] := by
    funext i; fin_cases i; rfl
  have hε1 : (fun x : Empty => tv (d :> e) ε
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim &x)) = Empty.elim := by
    funext x; exact x.elim
  rw [he1, hε1, ← hP d]

private lemma ev_relativize {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP)
    {ξ : Type} :
    ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (ψ : Semiformula ℒₛₑₜ ξ m),
      ev mem (fun i => (e i).1) (fun x => (ε x).1) (relativize φP ψ) ↔
      ev (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  have htv : ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      tv (fun i => (e i).1) (fun x => (ε x).1) t = (tv e ε t).1 := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact f.elim
  intro m e ε ψ
  induction ψ with
  | verum => exact Iff.rfl
  | falsum => exact Iff.rfl
  | rel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) =
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) = tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), Subtype.ext_iff]
    | mem =>
      change mem (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) ≠
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) ≠ tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem =>
      change ¬ mem (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | and ψ₁ ψ₂ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change (∀ d : V, ev mem (d :> fun i => (e i).1) (fun x => (ε x).1) (∼pAt0 φP ⋎ relativize φP ψ₁)) ↔ _
    constructor
    · intro h d
      have hd := h d.1
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP] at hd
      rcases hd with hnp | hrel
      · exact False.elim (hnp d.2)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change (∃ d : V, ev mem (d :> fun i => (e i).1) (fun x => (ε x).1) (pAt0 φP ⋏ relativize φP ψ₁)) ↔ _
    constructor
    · rintro ⟨d, hd⟩
      rw [ev_and, ev_pAt0 mem φP P hP] at hd
      obtain ⟨hdP, hrel⟩ := hd
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, ?_⟩
      rw [ev_and, ev_pAt0 mem φP P hP]
      refine ⟨d.2, ?_⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons]
      exact (ih (d :> e)).mpr hd

private lemma ev_relativize_congr_fv {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP) :
    ∀ {m : ℕ} (ψ : Semiproposition ℒₛₑₜ m) (e : Fin m → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ ψ.freeVariables, ε₁ x = ε₂ x) →
      (ev mem e ε₁ (relativize φP ψ) ↔ ev mem e ε₂ (relativize φP ψ)) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → tv e ε₁ t = tv e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rfl
    | fvar x => exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro m ψ
  induction ψ with
  | verum => intro _ _ _ _; exact Iff.rfl
  | falsum => intro _ _ _ _; exact Iff.rfl
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine forall_congr' fun d => ?_
    rw [ev_or, ev_or, ev_neg, ev_neg, ev_pAt0 mem φP P hP, ev_pAt0 mem φP P hP]
    exact or_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)
  | exs ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine exists_congr fun d => ?_
    rw [ev_and, ev_and, ev_pAt0 mem φP P hP, ev_pAt0 mem φP P hP]
    exact and_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)

private def finSuccN {n : ℕ} (idx : Fin n) : ∀ m : ℕ, Fin (n + m)
  | 0 => idx
  | m + 1 => (finSuccN idx m).succ

private def finCastL (n : ℕ) {m : ℕ} (i : Fin m) : Fin (n + m) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left m n)⟩

private def vecPrepend {V : Type} : ∀ {n m : ℕ}, (Fin m → V) → (Fin n → V) → (Fin (n + m) → V)
  | _, 0, _, e => e
  | _, _ + 1, a, e => a 0 :> vecPrepend (fun i => a i.succ) e

private lemma vecPrepend_finSuccN {V : Type} {n : ℕ} (idx : Fin n) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V),
      vecPrepend a e (finSuccN idx m) = e idx
  | 0, _, _ => rfl
  | _ + 1, a, e => vecPrepend_finSuccN idx (fun i => a i.succ) e

private lemma vecPrepend_finCastL {V : Type} (n : ℕ) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V) (i : Fin m),
      vecPrepend a e (finCastL n i) = a i
  | 0, _, _, i => i.elim0
  | m + 1, a, e, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vecPrepend_finCastL n (fun k => a k.succ) e j

private def ballMemMany {ξ : Type} :
    ∀ {n : ℕ}, Fin n → (m : ℕ) → Semiformula ℒₛₑₜ ξ (n + m) → Semiformula ℒₛₑₜ ξ n
  | _, _, 0, φ => φ
  | _, idx, m + 1, φ =>
    ballMemMany idx m (Semiformula.ballMem (#(finSuccN idx m)) φ)

private lemma ev_ballMemMany {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (idx : Fin n) :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + m)),
      ev mem e ε (ballMemMany idx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (e idx)) → ev mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemMany]
    rw [ev_ballMemMany mem idx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      have h2 := h1 (a 0)
      change mem (a 0) (vecPrepend (fun i => a i.succ) e (finSuccN idx m)) → _ at h2
      rw [vecPrepend_finSuccN] at h2
      exact h2 (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      change mem d (vecPrepend a e (finSuccN idx m)) at hd
      rw [vecPrepend_finSuccN] at hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private def ballMemFvar (kx : ℕ) :
    ∀ {n : ℕ} (m : ℕ), SetTheorySemiproposition (n + m) → SetTheorySemiproposition n
  | _, 0, φ => φ
  | _, m + 1, φ => ballMemFvar kx m (Semiformula.ballMem (&kx) φ)

private lemma ev_ballMemFvar {V : Type} (mem : V → V → Prop) (kx : ℕ) {n : ℕ} :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ℕ → V) (φ : SetTheorySemiproposition (n + m)),
      ev mem e ε (ballMemFvar kx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (ε kx)) → ev mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemFvar]
    rw [ev_ballMemFvar mem kx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      exact h1 (a 0) (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h
  rw [ev_exs] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩
  rw [ev_all] at he
  have hy := he y
  rw [ev_neg, ev_mem_op] at hy
  exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_iff, ev_eq_op, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op]
  rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_exs] at hxy
  obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩
  rw [ev_all] at hz
  have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op] at hw
  exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op]
  rfl

private lemma zf_inf {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ I : V, (∀ e : V, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x : V, mem x I → ∀ x' : V, (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I, hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x hx
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op] at h2x'
    exact h2x' hx'

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h
  rw [ev_all] at h
  intro x hx
  have h1 := h x
  rw [ev_imp, ev_isNonempty, ev_bexsMem] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩
  rw [ev_ballMem] at hymin
  have hmin := hymin z hz
  rw [ev_neg, ev_mem_op] at hmin
  exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ ev mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_all] at h1
  have h2 := h1 x
  rw [ev_exs] at h2
  obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i; rfl

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, ev mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ ev mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_imp] at h1
  have hdom : ev mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]
    intro x
    rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only
      rw [ev_subst]
      refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> rfl
    · dsimp only at hz
      rw [ev_subst] at hz
      apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> rfl
  have h2 := h1 hdom
  rw [ev_all] at h2
  have h3 := h2 X
  rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3
  refine ⟨Y, fun y => ?_⟩
  rw [ev_all] at hY
  have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> rfl

private lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

private lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {x y : V}
    (hxy : mem x y) : ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

private lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    ev mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF
  have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      ev mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c
    unfold SetTheory.doubleton.dfn
    rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op]
    rfl
  have hSng : ∀ a b : V,
      ev mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b
    unfold SetTheory.singleton.dfn
    rw [ev_subst]
    have h1 : (fun i : Fin 3 => tv ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> rfl
    rw [h1, hDbl]
    exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn
  rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x
    have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s
    rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => tv (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> rfl
    rw [h1v, hSng] at h1
    have h2 := h1 hs'
    rw [ev_all] at h2
    have h3 := h2 d
    rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => tv (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) =
        ![d, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [h3v, hDbl] at h3
    have h4 := h3 hd
    rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => tv (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) =
        ![p, s, d] := by
      funext i; fin_cases i <;> rfl
    rw [h4v, hDbl] at h4
    exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => tv (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> rfl
    rw [h1v, hSng]
    intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm
    subst hs_eq
    rw [ev_all]
    intro d'
    rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => tv (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) =
        ![d', x, y] := by
      funext i; fin_cases i <;> rfl
    rw [h3v, hDbl]
    intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm
    subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => tv (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) =
        ![p, s', d'] := by
      funext i; fin_cases i <;> rfl
    rw [h4v, hDbl]
    exact hp

private lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, ev mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

private lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : ev mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : ev mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩
  subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm)
    subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl
    · exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
    · exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    have hd1p : mem d₁ p := (hp₁ d₁).mpr (Or.inr rfl)
    rcases (hp₂ d₁).mp hd1p with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

private def isInω : SetTheorySemisentence 1 :=
  ∀¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ SetTheory.IsInductive.dfn) 🡒
      Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])

private lemma ev_isInω {V : Type} {mem : V → V → Prop} (x : V) :
    ev mem ![x] Empty.elim isInω ↔
      ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
  unfold isInω
  rw [ev_all]
  refine forall_congr' fun J => ?_
  rw [ev_imp, ev_rew, ev_mem_op]
  refine imp_congr ?_ Iff.rfl
  have hJ : (fun i : Fin 1 => tv (J :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![J] := by
    funext i; fin_cases i; rfl
  have hJε : (fun z : Empty => tv (J :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
    funext z; exact z.elim
  rw [hJ, hJε]
  unfold SetTheory.IsInductive.dfn
  rw [ev_and]
  refine and_congr ?_ ?_
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_isEmpty, ev_mem_op]; rfl
  · rw [ev_ballMem]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun u' => ?_
    rw [ev_imp, ev_isSucc, ev_mem_op]; rfl

private lemma exists_omega {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ ωV : V,
      (∀ x : V, mem x ωV ↔ ev mem ![x] Empty.elim isInω) ∧
      (∀ e : V, (∀ y, ¬ mem y e) → mem e ωV) ∧
      (∀ u : V, mem u ωV → ∀ u' : V, (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' ωV) ∧
      (∀ J : V, (∀ e, (∀ y, ¬ mem y e) → mem e J) →
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) →
        ∀ x : V, mem x ωV → mem x J) := by
  obtain ⟨eV, _⟩ := zf_empty hZF
  obtain ⟨I₀, hI₀_emp, hI₀_succ⟩ := zf_inf hZF
  obtain ⟨ωV, hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eV) I₀
  have hemb : ∀ x : V, ev mem ![x] (fun _ : ℕ => eV) (Rew.emb ▹ isInω) ↔ ev mem ![x] Empty.elim isInω := by
    intro x
    rw [ev_rew]
    refine ev_congr mem isInω (funext fun i => by fin_cases i; rfl) (funext fun z => z.elim)
  have hω_iff : ∀ x : V, mem x ωV ↔ ev mem ![x] Empty.elim isInω := by
    intro x
    rw [hωV, hemb]
    exact ⟨fun h => h.2, fun h => ⟨(ev_isInω x).mp h I₀ ⟨hI₀_emp, hI₀_succ⟩, h⟩⟩
  refine ⟨ωV, hω_iff, ?_, ?_, ?_⟩
  · intro e he; exact (hω_iff e).mpr ((ev_isInω e).mpr fun J hJ => hJ.1 e he)
  · intro u hu u' hu'
    exact (hω_iff u').mpr ((ev_isInω u').mpr fun J hJ => hJ.2 u ((ev_isInω u).mp ((hω_iff u).mp hu) J hJ) u' hu')
  · intro J hJ1 hJ2 x hx
    exact (ev_isInω x).mp ((hω_iff x).mp hx) J ⟨hJ1, hJ2⟩

private lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩
  rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

private lemma stage_sup {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {X Y : V} (hX : S X) (hY : S Y) :
    ∃ Z : V, (Z = X ∨ Z = Y) ∧ S Z ∧ (∀ u, mem u X → mem u Z) ∧ (∀ u, mem u Y → mem u Z) := by
  rcases hTrichS X Y hX hY with rfl | hXY | hYX
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun _ h => h⟩
  · exact ⟨Y, Or.inr rfl, hY, fun u hu => hTransS Y hY u X hXY hu, fun _ h => h⟩
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun u hu => hTransS X hX u Y hYX hu⟩

private lemma stage_sup_fin {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {C : V} (hCS : ∀ X, mem X C → S X) {X₀ : V} (hX₀C : mem X₀ C) :
    ∀ {m : ℕ} (q : Fin m → V), (∀ i : Fin m, ∃ Z, mem Z C ∧ mem (q i) Z) →
      ∃ Z : V, mem Z C ∧ ∀ i : Fin m, mem (q i) Z
  | 0, _, _ => ⟨X₀, hX₀C, fun i => i.elim0⟩
  | m + 1, q, hq => by
    obtain ⟨Z₁, hZ₁C, hZ₁⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i : Fin m => q i.succ) (fun i => hq i.succ)
    obtain ⟨Z₀, hZ₀C, hq0⟩ := hq 0
    obtain ⟨Z, hZeq, _, hsub0, hsub1⟩ := stage_sup hTransS hTrichS (hCS Z₀ hZ₀C) (hCS Z₁ hZ₁C)
    refine ⟨Z, ?_, fun i => ?_⟩
    · rcases hZeq with rfl | rfl <;> assumption
    · cases i using Fin.cases with
      | zero => exact hsub0 (q 0) hq0
      | succ j => exact hsub1 (q j.succ) (hZ₁ j)

private def scottLeast {ξ : Type} (Φ : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  let ΦW : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let ΦE : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let isEmp1 : Semiformula ℒₛₑₜ ξ 2 := Rew.bind ![#1] Empty.elim ▹ isEmpty
  (Φ ⋏ Semiformula.ballMem #1 (∼ΦW)) ⋎ ((∼(∃¹ ΦE)) ⋏ isEmp1)

private lemma ev_scottLeast {V : Type} {mem : V → V → Prop} {ξ : Type}
    (Φ : Semiformula ℒₛₑₜ ξ 2) (ε : ξ → V) (X Z : V) :
    ev mem ![X, Z] ε (scottLeast Φ) ↔
      (ev mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ ev mem ![X, W] ε Φ) ∨
      ((¬ ∃ W : V, ev mem ![X, W] ε Φ) ∧ ∀ y : V, ¬ mem y Z) := by
  unfold scottLeast
  rw [ev_or, ev_and, ev_and, ev_ballMem, ev_neg, ev_exs, ev_rew]
  have hEmp : ev mem ![X, Z] ε (Rew.bind ![#1] Empty.elim ▹ isEmpty) ↔ ∀ y : V, ¬ mem y Z := by
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => tv ![X, Z] ε (Rew.bind ![#1] Empty.elim #i)) = ![Z] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv ![X, Z] ε (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]
    unfold isEmpty
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_neg, ev_mem_op]; rfl
  refine or_congr (and_congr Iff.rfl (forall_congr' fun W => imp_congr Iff.rfl ?_))
    (and_congr (not_congr (exists_congr fun W => ?_)) ?_)
  · rw [ev_neg, ev_rew]
    refine not_congr (ev_congr mem Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl))
  · rw [ev_rew]
    exact ev_congr mem Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl)
  · exact (ev_rew mem ![X, Z] ε (Rew.bind ![#1] Empty.elim) isEmpty).symm.trans hEmp

private lemma scottLeast_unique {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    (Φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hΦS : ∀ X Z : V, ev mem ![X, Z] ε Φ → S Z) (X : V) :
    (∃! Z : V, ev mem ![X, Z] ε (scottLeast Φ)) ∧
    ((∃ Z₀ : V, ev mem ![X, Z₀] ε Φ) →
      ∀ Z : V, ev mem ![X, Z] ε (scottLeast Φ) → ev mem ![X, Z] ε Φ) := by
  have hExt := zf_ext hZF
  have hFound := zf_found hZF
  by_cases hex : ∃ Z₀ : V, ev mem ![X, Z₀] ε Φ
  · obtain ⟨Z₀, hZ₀⟩ := hex
    let K : ℕ := Φ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else ε j
    let ΦX : SetTheorySemiproposition 1 := Rew.bind ![&K, #0] (fun j => &j) ▹ Φ
    have hΦX : ∀ W : V, ev mem ![W] ε' ΦX ↔ ev mem ![X, W] ε Φ := by
      intro W
      dsimp only [ΦX]
      rw [ev_rew]
      have he1 : (fun i : Fin 2 => tv ![W] ε' (Rew.bind ![&K, #0] (fun j => &j) #i)) = ![X, W] := by
        funext i; fin_cases i
        · exact if_pos rfl
        · rfl
      rw [he1]
      refine ev_congr_fv mem Φ ![X, W] _ ε fun j hj => ?_
      exact if_neg (ne_of_lt (lt_fvSup_of_mem hj))
    obtain ⟨B, hB⟩ := zf_sep hZF ΦX ε' Z₀
    have hB_iff : ∀ W : V, mem W B ↔ mem W Z₀ ∧ ev mem ![X, W] ε Φ := by
      intro W; rw [hB, hΦX]
    have hMin : ∃ Z : V, ev mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ ev mem ![X, W] ε Φ := by
      by_cases hBne : ∃ W, mem W B
      · obtain ⟨Z, hZB, hZmin⟩ := hFound B hBne
        obtain ⟨hZZ₀, hZΦ⟩ := (hB_iff Z).mp hZB
        refine ⟨Z, hZΦ, fun W hWZ hWΦ => ?_⟩
        have hWZ₀ : mem W Z₀ := hTransS Z₀ (hΦS X Z₀ hZ₀) W Z hZZ₀ hWZ
        exact hZmin W ((hB_iff W).mpr ⟨hWZ₀, hWΦ⟩) hWZ
      · refine ⟨Z₀, hZ₀, fun W hWZ₀ hWΦ => hBne ⟨W, (hB_iff W).mpr ⟨hWZ₀, hWΦ⟩⟩⟩
    obtain ⟨Z, hZΦ, hZmin⟩ := hMin
    have hZls : ev mem ![X, Z] ε (scottLeast Φ) :=
      (ev_scottLeast Φ ε X Z).mpr (Or.inl ⟨hZΦ, hZmin⟩)
    refine ⟨⟨Z, hZls, fun Z' hZ' => ?_⟩, fun _ Z' hZ' => ?_⟩
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, hZ'min⟩ | ⟨hno, _⟩
      · rcases hTrichS Z' Z (hΦS X Z' hZ'Φ) (hΦS X Z hZΦ) with rfl | h1 | h2
        · rfl
        · exact False.elim (hZmin Z' h1 hZ'Φ)
        · exact False.elim (hZ'min Z h2 hZΦ)
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨hno, _⟩
      · exact hZ'Φ
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
  · obtain ⟨eV, heV⟩ := zf_empty hZF
    refine ⟨⟨eV, (ev_scottLeast Φ ε X eV).mpr (Or.inr ⟨hex, heV⟩), fun Z' hZ' => ?_⟩,
      fun h => False.elim (hex h)⟩
    rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨_, hZ'emp⟩
    · exact False.elim (hex ⟨Z', hZ'Φ⟩)
    · exact (hExt Z' eV).mpr fun w => ⟨fun h => False.elim (hZ'emp w h), fun h => False.elim (heV w h)⟩

private lemma exists_closed_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1)
    (hTransS : ∀ X, ev mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, ev mem ![X] Empty.elim φS → ev mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → ev mem ![X] Empty.elim φS) →
      ∃ U, ev mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X) :
    let S : V → Prop := fun X => ev mem ![X] Empty.elim φS
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ (m : ℕ) (χ : SetTheorySemiproposition (m + 1)) (ε : ℕ → {x // P x}) (X : V) (hSX : S X),
      ∃ Z : V, S Z ∧ (∀ u, mem u X → mem u Z) ∧
        ∀ a : Fin m → {x // mem x X},
          (∃ d : {x // P x}, ev (fun x y : {x // P x} => mem x.1 y.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ) →
          ∃ d : {x // mem x Z}, ∃ hZ : S Z,
            ev (fun x y : {x // P x} => mem x.1 y.1)
              (⟨d.1, ⟨Z, hZ, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ := by
  intro S P m
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i : Fin 1 => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]; rfl
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction m with
  | zero =>
    intro χ ε X hSX
    by_cases hex : ∃ d : {x // P x}, ev memP (d :> fun i : Fin 0 => i.elim0) ε χ
    · obtain ⟨d, hd⟩ := hex
      obtain ⟨W, hSW, hdW⟩ := d.2
      obtain ⟨Z, _, hSZ, hXZ, hWZ⟩ := stage_sup hTransS hTrichS hSX hSW
      refine ⟨Z, hSZ, hXZ, fun a _ => ⟨⟨d.1, hWZ d.1 hdW⟩, hSZ, ?_⟩⟩
      refine (ev_congr memP χ ?_ rfl).mp hd
      funext i
      cases i using Fin.cases with
      | zero => exact Subtype.ext rfl
      | succ j => exact j.elim0
    · refine ⟨X, hSX, fun _ h => h, fun a h => False.elim (hex ?_)⟩
      obtain ⟨d, hd⟩ := h
      refine ⟨d, (ev_congr memP χ ?_ rfl).mp hd⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  | succ m ih =>
    intro χ ε X hSX
    let K : ℕ := χ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else (ε j).1
    let relChi : SetTheorySemiproposition ((2 + m) + 1) :=
      Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
        fun i : Fin m => #((finCastL 2 i).succ)) (fun j => &j) ▹ relativize φP χ
    let body : SetTheorySemiproposition (2 + m) :=
      (∃¹ (pAt0 φP ⋏ relChi)) 🡒
        Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi)
    let φGood : SetTheorySemiproposition 2 :=
      (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
        ((Rew.bind ![&K, #1] Empty.elim ▹ isSubsetOf) ⋏
          ballMemFvar K m body)
    have hGood_iff : ∀ u Z : V, ev mem ![u, Z] ε' φGood ↔
        S Z ∧ (∀ w, mem w X → mem w Z) ∧
        ∀ a : Fin m → V, (∀ i, mem (a i) X) →
          (∃ d : V, P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) →
          (∃ d : V, mem d Z ∧ P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) := by
      intro u Z
      dsimp only [φGood]
      rw [ev_and, ev_and, ev_rew, ev_rew, ev_ballMemFvar]
      have hS1 : ev mem (fun i => tv ![u, Z] ε' (Rew.bind ![#1] Empty.elim #i))
          (fun w => tv ![u, Z] ε' (Rew.bind ![#1] Empty.elim &w)) φS ↔ S Z := by
        exact ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
      have hSub1 : ev mem (fun i => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim #i))
          (fun w => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim &w)) isSubsetOf ↔
          ∀ w, mem w X → mem w Z := by
        have he1 : (fun i : Fin 2 => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim #i)) = ![X, Z] := by
          funext i; fin_cases i
          · exact if_pos rfl
          · rfl
        have hε1 : (fun w : Empty => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]
        unfold isSubsetOf
        rw [ev_ballMem]
        refine forall_congr' fun w => imp_congr Iff.rfl ?_
        rw [ev_mem_op]; rfl
      rw [hS1, hSub1]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => ?_))
      have hεK : ε' K = X := if_pos rfl
      rw [hεK]
      refine imp_congr Iff.rfl ?_
      dsimp only [body]
      rw [ev_imp, ev_exs, ev_bexsMem]
      have hZslot : tv (vecPrepend a ![u, Z]) ε' (#(finSuccN (1 : Fin 2) m)) = Z := by
        change vecPrepend a ![u, Z] (finSuccN (1 : Fin 2) m) = Z
        exact vecPrepend_finSuccN (1 : Fin 2) a ![u, Z]
      rw [hZslot]
      have hInner : ∀ d : V,
          ev mem (d :> vecPrepend a ![u, Z]) ε' (pAt0 φP ⋏ relChi) ↔
            P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ) := by
        intro d
        rw [ev_and, ev_pAt0 mem φP P hφP]
        refine and_congr Iff.rfl ?_
        dsimp only [relChi]
        rw [ev_rew]
        have hev : (fun i : Fin (m + 2) =>
            tv (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) #i)) =
            (d :> u :> a) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero =>
              change vecPrepend a ![u, Z] (finSuccN (0 : Fin 2) m) = u
              exact vecPrepend_finSuccN (0 : Fin 2) a ![u, Z]
            | succ j =>
              change vecPrepend a ![u, Z] (finCastL 2 j) = a j
              exact vecPrepend_finCastL 2 a ![u, Z] j
        have hεv : (fun j : ℕ =>
            tv (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) &j)) = ε' := by
          funext j; rfl
        rw [hev, hεv]
        exact ev_relativize_congr_fv mem φP P hφP χ (d :> u :> a) ε' (fun j => (ε j).1)
          fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      exact imp_congr (exists_congr fun d => hInner d)
        (exists_congr fun d => and_congr Iff.rfl (hInner d))
    have hΦS : ∀ u Z : V, ev mem ![u, Z] ε' φGood → S Z := fun u Z h => ((hGood_iff u Z).mp h).1
    have hFunc : ∀ u : V, ∃! Z : V, ev mem ![u, Z] ε' (scottLeast φGood) :=
      fun u => (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).1
    obtain ⟨C, hC⟩ := zf_rep hZF (scottLeast φGood) ε' hFunc X
    have hGood_of_mem : ∀ u : V, mem u X → ∃ Z₀ : V, ev mem ![u, Z₀] ε' φGood := by
      intro u huX
      have huP : P u := ⟨X, hSX, huX⟩
      let ε_u : ℕ → {x // P x} := fun j => if j = K then ⟨u, huP⟩ else ε j
      let χ_u : SetTheorySemiproposition (m + 1) :=
        Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun i : Fin m => #(i.succ)) (fun j => &j) ▹ χ
      obtain ⟨Z₀, hSZ₀, hXZ₀, hWit₀⟩ := ih χ_u ε_u X hSX
      refine ⟨Z₀, (hGood_iff u Z₀).mpr ⟨hSZ₀, hXZ₀, fun a haX ⟨d, hdP, hdRel⟩ => ?_⟩⟩
      let aX : Fin m → {x // mem x X} := fun i => ⟨a i, haX i⟩
      have hvec1 : (fun i : Fin (m + 2) =>
          ((⟨d, hdP⟩ :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (d :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [← hvec1] at hdRel
      have hdP_eval := (ev_relativize mem φP P hφP _ ε χ).mp hdRel
      have hχu_iff : ∀ d' : {x // P x},
          ev memP (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u χ_u ↔
          ev memP (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) ε χ := by
        intro d'
        dsimp only [χ_u]
        rw [ev_rew]
        have he1 : (fun i : Fin (m + 2) =>
            tv (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) #i)) =
            (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => exact if_pos rfl
            | succ j => rfl
        have hε1 : (fun j : ℕ =>
            tv (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) &j)) = ε_u := by
          funext j; rfl
        rw [he1, hε1]
        exact ev_congr_fv memP χ _ ε_u ε fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      obtain ⟨dZ, hSZ₀', hdZ⟩ := hWit₀ aX ⟨⟨d, hdP⟩, (hχu_iff ⟨d, hdP⟩).mpr hdP_eval⟩
      have hdZ_eval := (hχu_iff ⟨dZ.1, ⟨Z₀, hSZ₀', dZ.2⟩⟩).mp hdZ
      have hdZ_rel := (ev_relativize mem φP P hφP _ ε χ).mpr hdZ_eval
      have hvec2 : (fun i : Fin (m + 2) =>
          ((⟨dZ.1, ⟨Z₀, hSZ₀', dZ.2⟩⟩ :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (dZ.1 :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [hvec2] at hdZ_rel
      exact ⟨dZ.1, dZ.2, ⟨Z₀, hSZ₀', dZ.2⟩, hdZ_rel⟩
    obtain ⟨sX, hsX⟩ := zf_pair hZF X X
    obtain ⟨dCX, hdCX⟩ := zf_pair hZF sX C
    obtain ⟨C', hC'⟩ := zf_union hZF dCX
    have hC'_iff : ∀ W : V, mem W C' ↔ W = X ∨ mem W C := by
      intro W
      rw [hC']
      constructor
      · rintro ⟨B, hBd, hWB⟩
        rcases (hdCX B).mp hBd with rfl | rfl
        · rcases (hsX W).mp hWB with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hWB
      · rintro (rfl | hWC)
        · exact ⟨sX, (hdCX sX).mpr (Or.inl rfl), (hsX _).mpr (Or.inl rfl)⟩
        · exact ⟨C, (hdCX C).mpr (Or.inr rfl), hWC⟩
    have hC'S : ∀ W : V, mem W C' → S W := by
      intro W hWC'
      rcases (hC'_iff W).mp hWC' with rfl | hWC
      · exact hSX
      · obtain ⟨u, huX, hls⟩ := (hC W).mp hWC
        exact hΦS u W ((scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).2 (hGood_of_mem u huX) W hls)
    obtain ⟨U, hSU, hU⟩ := hUnionS C' hC'S
    refine ⟨U, hSU, fun w hwX => (hU w).mpr ⟨X, (hC'_iff X).mpr (Or.inl rfl), hwX⟩, fun a ⟨d, hd⟩ => ?_⟩
    obtain ⟨Zu, hZu_ls, _⟩ := hFunc (a 0).1
    have hZuC : mem Zu C := (hC Zu).mpr ⟨(a 0).1, (a 0).2, hZu_ls⟩
    have hZuGood : ev mem ![(a 0).1, Zu] ε' φGood :=
      (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS (a 0).1).2
        (hGood_of_mem (a 0).1 (a 0).2) Zu hZu_ls
    obtain ⟨_, _, hZuWit⟩ := (hGood_iff (a 0).1 Zu).mp hZuGood
    have hdRel := (ev_relativize mem φP P hφP _ ε χ).mpr hd
    have hvec1 : (fun i : Fin (m + 2) =>
        ((d :> fun j : Fin (m + 1) => ⟨(a j).1, ⟨X, hSX, (a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d.1 :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [hvec1] at hdRel
    obtain ⟨d', hd'Zu, hd'P, hd'Rel⟩ := hZuWit (fun j => (a j.succ).1) (fun j => (a j.succ).2) ⟨d.1, d.2, hdRel⟩
    have hd'U : mem d' U := (hU d').mpr ⟨Zu, (hC'_iff Zu).mpr (Or.inr hZuC), hd'Zu⟩
    refine ⟨⟨d', hd'U⟩, hSU, ?_⟩
    have hvec2 : (fun i : Fin (m + 2) =>
        ((⟨d', ⟨U, hSU, hd'U⟩⟩ :> fun j : Fin (m + 1) => ⟨(a j).1, ⟨X, hSX, (a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d' :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [← hvec2] at hd'Rel
    exact (ev_relativize mem φP P hφP _ ε χ).mp hd'Rel

private def witnessList : {m : ℕ} → SetTheorySemisentence m → List (Σ k : ℕ, SetTheorySemisentence (k + 1))
  | _, Semiformula.verum => []
  | _, Semiformula.falsum => []
  | _, Semiformula.rel _ _ => []
  | _, Semiformula.nrel _ _ => []
  | _, Semiformula.and φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | _, Semiformula.or φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | k, Semiformula.all φ => ⟨k, ∼φ⟩ :: witnessList φ
  | k, Semiformula.exs φ => ⟨k, φ⟩ :: witnessList φ

private def closedOne (φP : SetTheorySemisentence 1) {m : ℕ} (χ : SetTheorySemisentence (m + 1)) :
    SetTheorySemisentence 2 :=
  let relChi : SetTheorySemisentence ((2 + m) + 1) :=
    Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ
  ballMemMany (0 : Fin 2) m
    ((∃¹ (pAt0 φP ⋏ relChi)) 🡒
      Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi))

private def closedAll (φP : SetTheorySemisentence 1) :
    List (Σ k : ℕ, SetTheorySemisentence (k + 1)) → SetTheorySemisentence 2
  | [] => ⊤
  | ⟨_, χ⟩ :: rest => closedOne φP χ ⋏ closedAll φP rest

private lemma ev_closedOne {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    {m : ℕ} (χ : SetTheorySemisentence (m + 1)) (X Y : V) (hSX : ev mem ![X] Empty.elim φS)
    (hSY : ev mem ![Y] Empty.elim φS) :
    ev mem ![X, Y] Empty.elim (closedOne φP χ) ↔
      ∀ a : Fin m → {x // mem x X},
        (∃ d : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ) →
        ∃ d : {x // mem x Y},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ := by
  let S : V → Prop := fun W => ev mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  unfold closedOne
  rw [ev_ballMemMany]
  have hInner : ∀ (a : Fin m → V) (ha : ∀ i, mem (a i) X) (d : V),
      ev mem (d :> vecPrepend a ![X, Y]) Empty.elim
        (pAt0 φP ⋏ (Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ)) ↔
      ∃ hdP : P d, ev memP (⟨d, hdP⟩ :> fun i => ⟨a i, ⟨X, hSX, ha i⟩⟩) Empty.elim χ := by
    intro a ha d
    rw [ev_and, ev_pAt0 mem φP P hφP, ev_rew]
    have hev : (fun i : Fin (m + 1) =>
        tv (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim #i)) = (d :> a) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change vecPrepend a ![X, Y] (finCastL 2 j) = a j
        exact vecPrepend_finCastL 2 a ![X, Y] j
    have hεv : (fun w : Empty =>
        tv (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [hev, hεv]
    constructor
    · rintro ⟨hdP, hrel⟩
      refine ⟨hdP, ?_⟩
      have hvec : (fun i : Fin (m + 1) =>
          ((⟨d, hdP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w : Empty => (Empty.elim w : {x // P x}).1) = Empty.elim := funext fun w => w.elim
      rw [← hvec, ← hεe] at hrel
      exact (ev_relativize mem φP P hφP _ Empty.elim χ).mp hrel
    · rintro ⟨hdP, hPev⟩
      refine ⟨hdP, ?_⟩
      have hvec : (fun i : Fin (m + 1) =>
          ((⟨d, hdP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w : Empty => (Empty.elim w : {x // P x}).1) = Empty.elim := funext fun w => w.elim
      rw [← hvec, ← hεe]
      exact (ev_relativize mem φP P hφP _ Empty.elim χ).mpr hPev
  constructor
  · intro h a ⟨d, hd⟩
    have h1 := h (fun i => (a i).1) (fun i => (a i).2)
    rw [ev_imp, ev_exs, ev_bexsMem] at h1
    have hYslot : tv (vecPrepend (fun i => (a i).1) ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1 : Fin 2) (fun i => (a i).1) ![X, Y]
    rw [hYslot] at h1
    obtain ⟨d', hd'Y, hd'in⟩ := h1 ⟨d.1, (hInner (fun i => (a i).1) (fun i => (a i).2) d.1).mpr ⟨d.2, hd⟩⟩
    obtain ⟨_, hd'ev⟩ := (hInner (fun i => (a i).1) (fun i => (a i).2) d').mp hd'in
    exact ⟨⟨d', hd'Y⟩, hd'ev⟩
  · intro h a ha
    rw [ev_imp, ev_exs, ev_bexsMem]
    have hYslot : tv (vecPrepend a ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1 : Fin 2) a ![X, Y]
    rw [hYslot]
    rintro ⟨d, hdin⟩
    obtain ⟨hdP, hdev⟩ := (hInner a ha d).mp hdin
    obtain ⟨d', hd'ev⟩ := h (fun i => ⟨a i, ha i⟩) ⟨⟨d, hdP⟩, hdev⟩
    exact ⟨d'.1, d'.2, (hInner a ha d'.1).mpr ⟨⟨Y, hSY, d'.2⟩, hd'ev⟩⟩

private lemma ev_closedAll {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X Y : V)
    (hSX : ev mem ![X] Empty.elim φS) (hSY : ev mem ![Y] Empty.elim φS) :
    ev mem ![X, Y] Empty.elim (closedAll φP L) ↔
      ∀ p ∈ L, ∀ a : Fin p.1 → {x // mem x X},
        (∃ d : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2 := by
  induction L with
  | nil =>
    simp only [closedAll, ev_verum, List.not_mem_nil, false_implies, forall_const]
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Y hSX hSY, ih]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact h2 p htl
    · intro h
      exact ⟨h ⟨m, χ⟩ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private lemma exists_closedAll_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    (hTransS : ∀ X, ev mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, ev mem ![X] Empty.elim φS → ev mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → ev mem ![X] Empty.elim φS) →
      ∃ U, ev mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X : V) (hSX : ev mem ![X] Empty.elim φS) :
    ∃ Z : V, ev mem ![Z] Empty.elim φS ∧ (∀ u, mem u X → mem u Z) ∧
      ev mem ![X, Z] Empty.elim (closedAll φP L) := by
  let S : V → Prop := fun W => ev mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction L with
  | nil => exact ⟨X, hSX, fun _ h => h, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    obtain ⟨Z₁, hSZ₁, hXZ₁, hCl₁⟩ := ih
    have hZ₂_ex : ∃ Z₂ : V, S Z₂ ∧ (∀ u, mem u X → mem u Z₂) ∧
        ev mem ![X, Z₂] Empty.elim (closedOne φP χ) := by
      by_cases hPne : ∃ p0 : V, P p0
      · obtain ⟨p0, hp0⟩ := hPne
        let ε0 : ℕ → {x // P x} := fun _ => ⟨p0, hp0⟩
        obtain ⟨Z₂, hSZ₂, hXZ₂, hWit⟩ :=
          exists_closed_stage hZF φS hTransS hTrichS hUnionS m (Rew.emb ▹ χ) ε0 X hSX
        refine ⟨Z₂, hSZ₂, hXZ₂, (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mpr fun a ⟨d, hd⟩ => ?_⟩
        have hemb : ∀ d' : {x // P x},
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε0 (Rew.emb ▹ χ) ↔
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ := by
          intro d'
          rw [ev_rew]
          exact ev_congr memP χ (funext fun i => rfl) (funext fun w => w.elim)
        obtain ⟨dZ, _, hdZ⟩ := hWit a ⟨d, (hemb d).mpr hd⟩
        exact ⟨dZ, (hemb ⟨dZ.1, ⟨Z₂, hSZ₂, dZ.2⟩⟩).mp hdZ⟩
      · refine ⟨X, hSX, fun _ h => h, (ev_closedOne φS φP hφP χ X X hSX hSX).mpr fun _ ⟨d, _⟩ => ?_⟩
        exact False.elim (hPne ⟨d.1, d.2⟩)
    obtain ⟨Z₂, hSZ₂, hXZ₂, hCl₂⟩ := hZ₂_ex
    obtain ⟨Z, _, hSZ, hZ₁Z, hZ₂Z⟩ := stage_sup hTransS hTrichS hSZ₁ hSZ₂
    refine ⟨Z, hSZ, fun u hu => hZ₁Z u (hXZ₁ u hu), ?_⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Z hSX hSZ, ev_closedAll φS φP hφP tl X Z hSX hSZ]
    refine ⟨fun a h => ?_, fun p hp a h => ?_⟩
    · obtain ⟨d, hd⟩ := (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mp hCl₂ a h
      exact ⟨⟨d.1, hZ₂Z d.1 d.2⟩, hd⟩
    · obtain ⟨d, hd⟩ := (ev_closedAll φS φP hφP tl X Z₁ hSX hSZ₁).mp hCl₁ p hp a h
      exact ⟨⟨d.1, hZ₁Z d.1 d.2⟩, hd⟩

private def isAttempt (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  let cBase : SetTheorySemiproposition 2 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ isEmpty) 🡒
      Semiformula.bexsMem #1 (Rew.bind ![#0, #1, (&0 : Semiterm ℒₛₑₜ ℕ 4)] Empty.elim ▹ SetTheory.kpair.dfn))
  let cStep : SetTheorySemiproposition 2 :=
    Semiformula.ballMem #1
      (∀¹ ((Semiformula.bexsMem #2 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (∀¹ ((Rew.bind ![#0, #2] Empty.elim ▹ isSucc) 🡒
          (∀¹ ((Rew.bind ![#2, #0] Empty.elim ▹ φNext) 🡒
            Semiformula.bexsMem #4 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))
  let cUniq : SetTheorySemiproposition 2 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2])) 🡒
      ∀¹ (∀¹ ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0])))
  cBase ⋏ (cStep ⋏ cUniq)

private lemma ev_isAttempt {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ f n : V) :
    ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ↔
      (∀ e : V, (∀ y, ¬ mem y e) → ∃ p, mem p f ∧ ev mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, mem k n → ∀ y : V, (∃ p, mem p f ∧ ev mem ![p, k, y] Empty.elim SetTheory.kpair.dfn) →
        ∀ k' : V, (∀ z, mem z k' ↔ z = k ∨ mem z k) →
        ∀ y' : V, ev mem ![y, y'] Empty.elim φNext →
          ∃ p', mem p' f ∧ ev mem ![p', k', y'] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, (k = n ∨ mem k n) → ∀ y₁ y₂ : V,
        (∃ p, mem p f ∧ ev mem ![p, k, y₁] Empty.elim SetTheory.kpair.dfn) →
        (∃ p, mem p f ∧ ev mem ![p, k, y₂] Empty.elim SetTheory.kpair.dfn) → y₁ = y₂) := by
  unfold isAttempt
  rw [ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_bexsMem]
    refine imp_congr ?_ (exists_congr fun p => and_congr Iff.rfl ?_)
    · have he1 : (fun i : Fin 1 => tv (e :> ![f, n]) (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim #i)) = ![e] := by
        funext i; fin_cases i; rfl
      have hε1 : (fun w : Empty => tv (e :> ![f, n]) (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op]; rfl
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  · rw [ev_ballMem]
    refine forall_congr' fun k => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_imp, ev_bexsMem]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) ?_
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
    · rw [ev_all]
      refine forall_congr' fun k' => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr ?_ ?_
      · have he1 : (fun i : Fin 2 => tv (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim #i)) = ![k', k] := by funext i; fin_cases i <;> rfl
        have hε1 : (fun w : Empty => tv (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]
        unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
        rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]; rfl
      · rw [ev_all]
        refine forall_congr' fun y' => ?_
        rw [ev_imp, ev_rew, ev_bexsMem]
        refine imp_congr (ev_congr mem φNext (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim))
          (exists_congr fun p' => and_congr Iff.rfl ?_)
        rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  · rw [ev_all]
    refine forall_congr' fun k => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op]
    refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun y₁ => ?_
    rw [ev_all]; refine forall_congr' fun y₂ => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)

private def φIter (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  ∃¹ ((Rew.bind ![#0, #1] (fun j => &j) ▹ isAttempt φNext) ⋏
      Semiformula.bexsMem #0 (Rew.bind ![#0, #2, #3] Empty.elim ▹ SetTheory.kpair.dfn))

private lemma ev_φIter {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ n y : V) :
    ev mem ![n, y] (fun _ => X₀) (φIter φNext) ↔
      ∃ f : V, ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        ∃ p : V, mem p f ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn := by
  unfold φIter
  rw [ev_exs]
  refine exists_congr fun f => ?_
  rw [ev_and, ev_rew, ev_bexsMem]
  refine and_congr (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
    (exists_congr fun p => and_congr Iff.rfl ?_)
  rw [ev_rew]
  exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)

private def φInd (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) :
    SetTheorySemiproposition 1 :=
  ∃¹ (∃¹ (
    (Rew.bind ![#1, #2] (fun j => &j) ▹ isAttempt φNext) ⋏
    (Semiformula.ballMem #1
      (∃¹ (∃¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #5]) ⋎
                (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #5])) ⋏
               (Rew.bind ![#2, #1, #0] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋏
    (Semiformula.bexsMem #1 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
    (Rew.bind ![#0] Empty.elim ▹ φS) ⋏
    (∀¹ ((Rew.bind ![#0, #3] (fun j => &j) ▹ isAttempt φNext) 🡒
      ((Semiformula.bexsMem #0 (Rew.bind ![#0, #4, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (∀¹ ((Semiformula.bexsMem #1 (Rew.bind ![#0, #5, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
         Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])))))))

private lemma ev_φInd {V : Type} {mem : V → V → Prop}
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) (X₀ n : V) :
    ev mem ![n] (fun _ => X₀) (φInd φS φNext) ↔
      ∃ f y : V,
        ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        (∀ p, mem p f → ∃ k w, (k = n ∨ mem k n) ∧ ev mem ![p, k, w] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ p, mem p f ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
        ev mem ![y] Empty.elim φS ∧
        (∀ f', ev mem ![f', n] (fun _ => X₀) (isAttempt φNext) →
          (∃ p, mem p f' ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
          (∀ y', (∃ p, mem p f' ∧ ev mem ![p, n, y'] Empty.elim SetTheory.kpair.dfn) → y' = y)) := by
  unfold φInd
  rw [ev_exs]; refine exists_congr fun f => ?_
  rw [ev_exs]; refine exists_congr fun y => ?_
  rw [ev_and, ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [ev_rew]
    exact ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl)
  · rw [ev_ballMem]; refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [ev_exs]; refine exists_congr fun k => ?_
    rw [ev_exs]; refine exists_congr fun w => ?_
    rw [ev_and, ev_or, ev_eq_op, ev_mem_op, ev_rew]
    exact and_congr Iff.rfl (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim))
  · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)
  · rw [ev_rew]
    exact ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun z => z.elim)
  · rw [ev_all]; refine forall_congr' fun f' => ?_
    rw [ev_imp, ev_rew, ev_and]
    refine imp_congr
      (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
      (and_congr ?_ ?_)
    · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)
    · rw [ev_all]; refine forall_congr' fun y' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)

private lemma iter_omega_chain {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2)
    (hNextFunc : ∀ X : V, ∃! Y : V, ev mem ![X, Y] Empty.elim φNext)
    (hNextStage : ∀ X Y : V, ev mem ![X] Empty.elim φS → ev mem ![X, Y] Empty.elim φNext →
      ev mem ![Y] Empty.elim φS)
    (X₀ : V) (hX₀ : ev mem ![X₀] Empty.elim φS) :
    ∃ C : V, mem X₀ C ∧ (∀ Z : V, mem Z C → ev mem ![Z] Empty.elim φS) ∧
      (∀ Z Y : V, mem Z C → ev mem ![Z, Y] Empty.elim φNext → mem Y C) := by
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  obtain ⟨ωV, hω_iff, hω_emp, hω_succ, hω_ind⟩ := exists_omega hZF
  obtain ⟨J, hJ⟩ := zf_sep hZF (φInd φS φNext) (fun _ => X₀) ωV
  have hJ_iff : ∀ n : V, mem n J ↔ mem n ωV ∧ ev mem ![n] (fun _ => X₀) (φInd φS φNext) := hJ
  have hJ_emp : ∀ e : V, (∀ y, ¬ mem y e) → mem e J := by
    intro e he
    refine (hJ_iff e).mpr ⟨hω_emp e he, (ev_φInd φS φNext X₀ e).mpr ?_⟩
    obtain ⟨p0, hp0⟩ := kpair_exists hZF e X₀
    obtain ⟨f0, hf0⟩ := zf_pair hZF p0 p0
    have hf0_iff : ∀ q : V, mem q f0 ↔ q = p0 := fun q => (hf0 q).trans or_self_iff
    have hf0_att : ev mem ![f0, e] (fun _ => X₀) (isAttempt φNext) := by
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e' he'
        have heq : e' = e := (hExt e' e).mpr fun z => ⟨fun h => False.elim (he' z h), fun h => False.elim (he z h)⟩
        subst heq
        exact ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩
      · intro k hk; exact False.elim (he k hk)
      · intro k _ y₁ y₂ ⟨p1, hp1, hk1⟩ ⟨p2, hp2, hk2⟩
        rw [(hf0_iff p1).mp hp1] at hk1
        rw [(hf0_iff p2).mp hp2] at hk2
        exact (kpair_inj hZF hk1 hk2).2
    refine ⟨f0, X₀, hf0_att, ?_, ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩, hX₀, ?_⟩
    · intro p hp
      rw [(hf0_iff p).mp hp]
      exact ⟨e, X₀, Or.inl rfl, hp0⟩
    · intro f' hf'
      obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f' e).mp hf'
      have h0 : ∃ p, mem p f' ∧ ev mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn := hBase e he
      exact ⟨h0, fun y' hy' => hUniq e (Or.inl rfl) y' X₀ hy' h0⟩
  have hJ_succ : ∀ n : V, mem n J → ∀ n' : V, (∀ z, mem z n' ↔ z = n ∨ mem z n) → mem n' J := by
    intro n hnJ n' hn'
    obtain ⟨hnω, hnInd⟩ := (hJ_iff n).mp hnJ
    obtain ⟨f, y, hf_att, hf_dom, ⟨pn, hpnf, hpnk⟩, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp hnInd
    obtain ⟨y', hy'Next, hy'Uniq⟩ := hNextFunc y
    have hy'S : ev mem ![y'] Empty.elim φS := hNextStage y y' hyS hy'Next
    have hn'_ne_n : n' ≠ n := fun h => no_self_mem hZF n (h ▸ (hn' n).mpr (Or.inl rfl))
    have hn'_nmem_n : ¬ mem n' n := no_two_cycle hZF ((hn' n).mpr (Or.inl rfl))
    obtain ⟨p', hp'k⟩ := kpair_exists hZF n' y'
    obtain ⟨sp', hsp'⟩ := zf_pair hZF p' p'
    obtain ⟨dfp, hdfp⟩ := zf_pair hZF sp' f
    obtain ⟨f', hf'⟩ := zf_union hZF dfp
    have hf'_iff : ∀ q : V, mem q f' ↔ q = p' ∨ mem q f := by
      intro q
      rw [hf']
      constructor
      · rintro ⟨w, hwd, hqw⟩
        rcases (hdfp w).mp hwd with rfl | rfl
        · rcases (hsp' q).mp hqw with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hqw
      · rintro (rfl | hqf)
        · exact ⟨sp', (hdfp sp').mpr (Or.inl rfl), (hsp' _).mpr (Or.inl rfl)⟩
        · exact ⟨f, (hdfp f).mpr (Or.inr rfl), hqf⟩
    have hf'_att : ev mem ![f', n'] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f n).mp hf_att
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨p, hpf, hpk⟩ := hBase e he
        exact ⟨p, (hf'_iff p).mpr (Or.inr hpf), hpk⟩
      · intro k hkn' u ⟨p, hpf', hpk⟩ k' hk' u' hu'Next
        have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
        have hpf : mem p f := by
          rcases (hf'_iff p).mp hpf' with rfl | hpf
          · exact False.elim (hk_ne_n' (kpair_inj hZF hpk hp'k).1)
          · exact hpf
        rcases (hn' k).mp hkn' with rfl | hkn
        · have hu_eq : u = y := hUniq k (Or.inl rfl) u y ⟨p, hpf, hpk⟩ ⟨pn, hpnf, hpnk⟩
          subst hu_eq
          have hk'_eq : k' = n' := (hExt k' n').mpr fun z => (hk' z).trans (hn' z).symm
          subst hk'_eq
          have hu'_eq : u' = y' := hy'Uniq u' hu'Next
          subst hu'_eq
          exact ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩
        · obtain ⟨q, hqf, hqk⟩ := hStep k hkn u ⟨p, hpf, hpk⟩ k' hk' u' hu'Next
          exact ⟨q, (hf'_iff q).mpr (Or.inr hqf), hqk⟩
      · intro k hkn' u₁ u₂ ⟨p1, hp1f', hp1k⟩ ⟨p2, hp2f', hp2k⟩
        rcases hkn' with rfl | hkn'
        · have hp1_eq : p1 = p' := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · rfl
            · obtain ⟨k0, w0, hk0, hp1k0⟩ := hf_dom p1 hp1f
              have hkeq : k = k0 := (kpair_inj hZF hp1k hp1k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          have hp2_eq : p2 = p' := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · rfl
            · obtain ⟨k0, w0, hk0, hp2k0⟩ := hf_dom p2 hp2f
              have hkeq : k = k0 := (kpair_inj hZF hp2k hp2k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          subst hp1_eq hp2_eq
          exact (kpair_inj hZF hp1k hp2k).2
        · have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
          have hp1f : mem p1 f := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp1k hp'k).1)
            · exact hp1f
          have hp2f : mem p2 f := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp2k hp'k).1)
            · exact hp2f
          exact hUniq k ((hn' k).mp hkn') u₁ u₂ ⟨p1, hp1f, hp1k⟩ ⟨p2, hp2f, hp2k⟩
    refine (hJ_iff n').mpr ⟨hω_succ n hnω n' hn', (ev_φInd φS φNext X₀ n').mpr ?_⟩
    refine ⟨f', y', hf'_att, ?_, ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩, hy'S, ?_⟩
    · intro p hp
      rcases (hf'_iff p).mp hp with rfl | hpf
      · exact ⟨n', y', Or.inl rfl, hp'k⟩
      · obtain ⟨k0, w0, hk0, hpk0⟩ := hf_dom p hpf
        exact ⟨k0, w0, Or.inr ((hn' k0).mpr hk0), hpk0⟩
    · intro g hg_att
      have hg_att_n : ev mem ![g, n] (fun _ => X₀) (isAttempt φNext) := by
        obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
        rw [ev_isAttempt]
        exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
          fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
      obtain ⟨hgn, _⟩ := hUniqN g hg_att_n
      obtain ⟨_, hStepG, hUniqG⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
      have hgn' : ∃ p, mem p g ∧ ev mem ![p, n', y'] Empty.elim SetTheory.kpair.dfn :=
        hStepG n ((hn' n).mpr (Or.inl rfl)) y hgn n' hn' y' hy'Next
      exact ⟨hgn', fun z hz => hUniqG n' (Or.inl rfl) z y' hz hgn'⟩
  have hω_ind_all : ∀ n : V, mem n ωV → ev mem ![n] (fun _ => X₀) (φInd φS φNext) :=
    fun n hn => ((hJ_iff n).mp (hω_ind J hJ_emp hJ_succ n hn)).2
  let φChain : SetTheorySemiproposition 2 :=
    ((Rew.bind ![#0] Empty.elim ▹ isInω) ⋏ φIter φNext) ⋎
    ((∼(Rew.bind ![#0] Empty.elim ▹ isInω)) ⋏ (Rew.bind ![#1] Empty.elim ▹ isEmpty))
  have hChain_iff : ∀ n y : V, ev mem ![n, y] (fun _ => X₀) φChain ↔
      (mem n ωV ∧ ev mem ![n, y] (fun _ => X₀) (φIter φNext)) ∨
      (¬ mem n ωV ∧ ∀ z : V, ¬ mem z y) := by
    intro n y
    dsimp only [φChain]
    rw [ev_or, ev_and, ev_and, ev_neg, ev_rew, ev_rew]
    have hIn : ev mem (fun i => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim #i))
        (fun w => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim &w)) isInω ↔ mem n ωV := by
      rw [hω_iff]
      exact ev_congr mem isInω (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
    have hEmp : ev mem (fun i => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim #i))
        (fun w => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim &w)) isEmpty ↔
        ∀ z : V, ¬ mem z y := by
      have he1 : (fun i : Fin 1 => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim #i)) = ![y] := by
        funext i; fin_cases i; rfl
      have hε1 : (fun w : Empty => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op]; rfl
    rw [hIn, hEmp]
  have hChainFunc : ∀ n : V, ∃! y : V, ev mem ![n, y] (fun _ => X₀) φChain := by
    intro n
    by_cases hnω : mem n ωV
    · obtain ⟨f, y, hf_att, _, hfy, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
      refine ⟨y, (hChain_iff n y).mpr (Or.inl ⟨hnω, (ev_φIter φNext X₀ n y).mpr ⟨f, hf_att, hfy⟩⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨_, hIter⟩ | ⟨hno, _⟩
      · obtain ⟨f', hf'_att, hfz⟩ := (ev_φIter φNext X₀ n z).mp hIter
        exact (hUniqN f' hf'_att).2 z hfz
      · exact False.elim (hno hnω)
    · refine ⟨eV, (hChain_iff n eV).mpr (Or.inr ⟨hnω, heV⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨hyes, _⟩ | ⟨_, hzEmp⟩
      · exact False.elim (hnω hyes)
      · exact (hExt z eV).mpr fun w => ⟨fun h => False.elim (hzEmp w h), fun h => False.elim (heV w h)⟩
  obtain ⟨C, hC⟩ := zf_rep hZF φChain (fun _ => X₀) hChainFunc ωV
  have hC_iff : ∀ Z : V, mem Z C ↔ ∃ n : V, mem n ωV ∧ ev mem ![n, Z] (fun _ => X₀) (φIter φNext) := by
    intro Z
    rw [hC]
    refine exists_congr fun n => ?_
    constructor
    · rintro ⟨hnω, hCh⟩
      rcases (hChain_iff n Z).mp hCh with ⟨_, hIt⟩ | ⟨hno, _⟩
      · exact ⟨hnω, hIt⟩
      · exact False.elim (hno hnω)
    · rintro ⟨hnω, hIt⟩
      exact ⟨hnω, (hChain_iff n Z).mpr (Or.inl ⟨hnω, hIt⟩)⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · 
    have heω : mem eV ωV := hω_emp eV heV
    obtain ⟨f, y, hf_att, _, hfy, _, _⟩ := (ev_φInd φS φNext X₀ eV).mp (hω_ind_all eV heω)
    obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f eV).mp hf_att
    have hyX₀ : y = X₀ := hUniq eV (Or.inl rfl) y X₀ hfy (hBase eV heV)
    rw [← hyX₀]
    exact (hC_iff y).mpr ⟨eV, heω, (ev_φIter φNext X₀ eV y).mpr ⟨f, hf_att, hfy⟩⟩
  · 
    intro Z hZC
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨_, y, _, _, _, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨f', hf'_att, hf'Z⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy : Z = y := (hUniqN f' hf'_att).2 Z hf'Z
    rw [hZy]; exact hyS
  · 
    intro Z Y hZC hNextZY
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨n', hn'⟩ := exists_succ hZF n
    have hn'ω : mem n' ωV := hω_succ n hnω n' hn'
    obtain ⟨f', y', hf'_att, _, _, _, _⟩ := (ev_φInd φS φNext X₀ n').mp (hω_ind_all n' hn'ω)
    have hf'_att_n : ev mem ![f', n] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
      rw [ev_isAttempt]
      exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
        fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
    obtain ⟨_, y0, _, _, _, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨fZ, hfZ_att, hfZZ⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy0 : Z = y0 := (hUniqN fZ hfZ_att).2 Z hfZZ
    subst hZy0
    have hf'Z : ∃ p, mem p f' ∧ ev mem ![p, n, Z] Empty.elim SetTheory.kpair.dfn := (hUniqN f' hf'_att_n).1
    obtain ⟨_, hStep', _⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
    have hf'Y : ∃ p, mem p f' ∧ ev mem ![p, n', Y] Empty.elim SetTheory.kpair.dfn :=
      hStep' n ((hn' n).mpr (Or.inl rfl)) Z hf'Z n' hn' Y hNextZY
    exact (hC_iff Y).mpr ⟨n', hn'ω, (ev_φIter φNext X₀ n' Y).mpr ⟨f', hf'_att, hf'Y⟩⟩

private lemma tarski_vaught {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (Y : V) (hY : S Y) :
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ {m : ℕ} (φ : SetTheorySemisentence m),
      (∀ p ∈ witnessList φ, ∀ q : Fin p.1 → {x // mem x Y},
        (∃ d : {x // P x}, ev (fun a b : {x // P x} => mem a.1 b.1)
          (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y}, ev (fun a b : {x // P x} => mem a.1 b.1)
          (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
      ∀ q : Fin m → {x // mem x Y},
        ev (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim φ ↔
        ev (fun a b : {x // P x} => mem a.1 b.1)
          (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ := by
  intro P
  let memY : {x // mem x Y} → {x // mem x Y} → Prop := fun a b => mem a.1 b.1
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  have htv : ∀ {m : ℕ} (q : Fin m → {x // mem x Y}) (t : Semiterm ℒₛₑₜ Empty m),
      (tv q Empty.elim t).1 = (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim t).1 := by
    intro m q t
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ _; exact Iff.rfl
  | falsum => intro _ _; exact Iff.rfl
  | rel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q Empty.elim (v 0) = tv q Empty.elim (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0) =
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)
      rw [Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change mem (tv q Empty.elim (v 0)).1 (tv q Empty.elim (v 1)).1 ↔
        mem (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0)).1
            (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | nrel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q Empty.elim (v 0) ≠ tv q Empty.elim (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0) ≠
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)
      rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change ¬ mem (tv q Empty.elim (v 0)).1 (tv q Empty.elim (v 1)).1 ↔
        ¬ mem (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0)).1
              (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | and φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact and_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | or φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact or_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | all φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // mem x Y},
        ev memY (d :> q) Empty.elim φ₁ ↔
        ev memP (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · intro hAll d
      by_contra hnd
      have hneg : ev memP (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim (∼φ₁) :=
        (ev_neg memP _ Empty.elim φ₁).mpr hnd
      obtain ⟨dY, hdY⟩ := hw ⟨_, ∼φ₁⟩ (List.mem_cons_self ..) q ⟨d, hneg⟩
      have hndY : ¬ ev memP (⟨dY.1, ⟨Y, hY, dY.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ :=
        (ev_neg memP _ Empty.elim φ₁).mp hdY
      exact hndY ((hih dY).mp (hAll dY))
    · intro hAll d
      exact (hih d).mpr (hAll ⟨d.1, ⟨Y, hY, d.2⟩⟩)
  | exs φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // mem x Y},
        ev memY (d :> q) Empty.elim φ₁ ↔
        ev memP (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨⟨d.1, ⟨Y, hY, d.2⟩⟩, (hih d).mp hd⟩
    · rintro ⟨d, hd⟩
      obtain ⟨dY, hdY⟩ := hw ⟨_, φ₁⟩ (List.mem_cons_self ..) q ⟨d, hd⟩
      exact ⟨dY, (hih dY).mpr hdY⟩

private def ReflProp : Prop :=
  let ev (V : Type) (mem : V → V → Prop) {m : ℕ} (e : Fin m → V)
      (φ : SetTheorySemisentence m) : Prop :=
    let tv {n : ℕ} (e : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
      @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
      (fun _ => True) (fun _ => False)
      (fun r v e => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => mem (tv e (w 0)) (tv e (w 1))) _ r v)
      (fun r v e => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => mem (tv e (w 0)) (tv e (w 1))) _ r v)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) m φ e
  ∀ (V : Type) (mem : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V mem Fin.elim0 ψ) →
    ∀ φS : SetTheorySemisentence 1,
      let S (X : V) : Prop := ev V mem ![X] φS
      let P (x : V) : Prop := ∃ X, S X ∧ mem x X
      (∀ X, S X → ∀ u v, mem v X → mem u v → mem u X) →
      (∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X) →
      (∀ C, (∀ X, mem X C → S X) → ∃ U, S U ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X) →
      (∀ A, (∀ a, mem a A → P a) → ∃ X, S X ∧ ∀ a, mem a A → mem a X) →
      ∀ (k : ℕ) (ψ : SetTheorySemisentence k) (X₀ : V), S X₀ →
        ∃ Y, ∃ hY : S Y, (∀ u, mem u X₀ → mem u Y) ∧
          ∀ q : Fin k → {x // mem x Y},
            ev {x // mem x Y} (fun a b => mem a.1 b.1) q ψ ↔
            ev {x // P x} (fun a b => mem a.1 b.1)
              (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) ψ

private theorem refl_main : ReflProp := by
  intro V mem hZF_sat φS S_raw P_raw hTransS_raw hTrichS_raw hUnionS_raw _ k ψ X₀ hX₀_raw
  have hZF : ∀ σ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim σ := fun σ hσ =>
    (ev_eq_raw mem σ Fin.elim0).mpr (hZF_sat σ hσ)
  let S : V → Prop := fun X => ev mem ![X] Empty.elim φS
  let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
  have hS_raw : ∀ X : V, S X ↔ S_raw X := fun X => ev_eq_raw mem φS ![X]
  have hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X :=
    fun X hX => hTransS_raw X ((hS_raw X).mp hX)
  have hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X :=
    fun X Y hX hY => hTrichS_raw X Y ((hS_raw X).mp hX) ((hS_raw Y).mp hY)
  have hUnionS : ∀ C, (∀ X, mem X C → S X) → ∃ U, S U ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X := by
    intro C hC
    obtain ⟨U, hU, hUz⟩ := hUnionS_raw C fun X hXC => (hS_raw X).mp (hC X hXC)
    exact ⟨U, (hS_raw U).mpr hU, hUz⟩
  have hX₀ : S X₀ := (hS_raw X₀).mpr hX₀_raw
  
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i : Fin 1 => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]; rfl
  let L := witnessList ψ
  let φGood : SetTheorySemisentence 2 :=
    (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
      ((Rew.bind ![#0, #1] Empty.elim ▹ isSubsetOf) ⋏ closedAll φP L)
  have hGood_iff : ∀ X Z : V, ev mem ![X, Z] Empty.elim φGood ↔
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ ev mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z
    dsimp only [φGood]
    rw [ev_and, ev_and, ev_rew, ev_rew]
    have hS1 : ev mem (fun i => tv ![X, Z] Empty.elim (Rew.bind ![#1] Empty.elim #i))
        (fun w => tv ![X, Z] Empty.elim (Rew.bind ![#1] Empty.elim &w)) φS ↔ S Z :=
      ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
    have hSub1 : ev mem (fun i => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSubsetOf ↔
        ∀ u, mem u X → mem u Z := by
      have he1 : (fun i : Fin 2 => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![X, Z] := by
        funext i; fin_cases i <;> rfl
      have hε1 : (fun w : Empty => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isSubsetOf; rw [ev_ballMem]
      refine forall_congr' fun u => imp_congr Iff.rfl ?_
      rw [ev_mem_op]; rfl
    rw [hS1, hSub1]
  let φNext : SetTheorySemisentence 2 := scottLeast φGood
  have hGoodEmb : ∀ X Z : V,
      ev mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) ↔ ev mem ![X, Z] Empty.elim φGood := by
    intro X Z
    rw [ev_rew]
    exact ev_congr mem φGood (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  have hNextEmb : ∀ X Z : V,
      ev mem ![X, Z] (fun _ : ℕ => X₀) (scottLeast (Rew.emb ▹ φGood)) ↔
      ev mem ![X, Z] Empty.elim φNext := by
    intro X Z
    rw [ev_scottLeast, ev_scottLeast]
    simp_rw [hGoodEmb]
  have hΦS : ∀ X Z : V, ev mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) → S Z :=
    fun X Z h => ((hGood_iff X Z).mp ((hGoodEmb X Z).mp h)).1
  have hNextFunc : ∀ X : V, ∃! Z : V, ev mem ![X, Z] Empty.elim φNext := by
    intro X
    obtain ⟨Z, hZ, hUniq⟩ := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).1
    exact ⟨Z, (hNextEmb X Z).mp hZ, fun Z' hZ' => hUniq Z' ((hNextEmb X Z').mpr hZ')⟩
  have hNextProps : ∀ X Z : V, S X → ev mem ![X, Z] Empty.elim φNext →
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ ev mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z hSX hNext
    obtain ⟨Z₀, hSZ₀, hXZ₀, hCl₀⟩ := exists_closedAll_stage hZF φS φP hφP hTransS hTrichS hUnionS L X hSX
    have hex : ∃ Z₀ : V, ev mem ![X, Z₀] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) :=
      ⟨Z₀, (hGoodEmb X Z₀).mpr ((hGood_iff X Z₀).mpr ⟨hSZ₀, hXZ₀, hCl₀⟩)⟩
    have hG := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).2
      hex Z ((hNextEmb X Z).mpr hNext)
    exact (hGood_iff X Z).mp ((hGoodEmb X Z).mp hG)
  
  obtain ⟨C, hX₀C, hCS, hCNext⟩ :=
    iter_omega_chain hZF φS φNext hNextFunc (fun X Z hSX hN => (hNextProps X Z hSX hN).1) X₀ hX₀
  obtain ⟨Y, hSY, hY_iff⟩ := hUnionS C hCS
  have hY_raw := (hS_raw Y).mp hSY
  refine ⟨Y, hY_raw, fun u hu => (hY_iff u).mpr ⟨X₀, hX₀C, hu⟩, fun q => ?_⟩
  
  have hWitY : ∀ p ∈ L, ∀ q' : Fin p.1 → {x // mem x Y},
      (∃ d : {x // P x}, ev (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2) →
      ∃ d : {x // mem x Y}, ev (fun a b : {x // P x} => mem a.1 b.1)
        (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2 := by
    intro p hp q' ⟨d, hd⟩
    obtain ⟨Z, hZC, hqZ⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i => (q' i).1) (fun i => (hY_iff (q' i).1).mp (q' i).2)
    have hSZ : S Z := hCS Z hZC
    obtain ⟨Z', hNextZZ', _⟩ := hNextFunc Z
    have hZ'C : mem Z' C := hCNext Z Z' hZC hNextZZ'
    obtain ⟨hSZ', _, hCl'⟩ := hNextProps Z Z' hSZ hNextZZ'
    have hAll := (ev_closedAll φS φP hφP L Z Z' hSZ hSZ').mp hCl' p hp
      (fun i => ⟨(q' i).1, hqZ i⟩)
    have hdZ : ev (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Z, hSZ, hqZ i⟩⟩) Empty.elim p.2 := by
      refine (ev_congr _ p.2 ?_ rfl).mp hd
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Subtype.ext rfl
    obtain ⟨d', hd'⟩ := hAll ⟨d, hdZ⟩
    have hd'Y : mem d'.1 Y := (hY_iff d'.1).mpr ⟨Z', hZ'C, d'.2⟩
    refine ⟨⟨d'.1, hd'Y⟩, ?_⟩
    refine (ev_congr _ p.2 ?_ rfl).mp hd'
    funext i; cases i using Fin.cases with
    | zero => exact Subtype.ext rfl
    | succ j => exact Subtype.ext rfl
  have hTV := tarski_vaught Y hSY ψ hWitY q
  have hP_eq : P = P_raw :=
    funext fun x => propext (exists_congr fun X => and_congr (hS_raw X) Iff.rfl)
  have hRawP : ∀ (Q : V → Prop) (hQ : P = Q) (hYQ : ∀ i : Fin k, Q (q i).1),
      ev (fun a b : {x // P x} => mem a.1 b.1)
        (fun i => ⟨(q i).1, ⟨Y, hSY, (q i).2⟩⟩) Empty.elim ψ ↔
      (let tv' {n : ℕ} (e : Fin n → {x // Q x}) : Semiterm ℒₛₑₜ Empty n → {x // Q x} :=
        @Semiterm.rec ℒₛₑₜ Empty n (fun _ => {x // Q x}) e Empty.elim (fun {_} f _ _ => f.elim)
       @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → {x // Q x}) → Prop)
        (fun _ => True) (fun _ => False)
        (fun r v e => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
          (fun w => tv' e (w 0) = tv' e (w 1)) (fun w => mem (tv' e (w 0)).1 (tv' e (w 1)).1) _ r v)
        (fun r v e => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
          (fun w => tv' e (w 0) = tv' e (w 1)) (fun w => mem (tv' e (w 0)).1 (tv' e (w 1)).1) _ r v)
        (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
        (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) k ψ
          (fun i => ⟨(q i).1, hYQ i⟩)) := by
    intro Q hQ hYQ
    subst hQ
    exact ev_eq_raw (fun a b : {x // P x} => mem a.1 b.1) ψ _
  exact ((ev_eq_raw (fun a b : {x // mem x Y} => mem a.1 b.1) ψ q).symm.trans hTV).trans
    (hRawP P_raw hP_eq (fun i => ⟨Y, hY_raw, (q i).2⟩))

end Refl

namespace ZFClosure

private lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

private lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

private lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True)
        (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True :=
  exEv.choose_spec.1 mem e ε

private lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True :=
  exEv.choose_spec.1 mem e ε

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 mem e ε

private lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 mem e ε

private lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) :=
  exEv.choose_spec.2.2.1 mem e ε v

private lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) :=
  exEv.choose_spec.2.2.2.1 mem e ε v

private lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) :=
  exEv.choose_spec.2.2.2.2.1 mem e ε v

private lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) :=
  exEv.choose_spec.2.2.2.2.2.1 mem e ε v

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔
      exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔
      exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔
      exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔
      exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      exEv.choose mem e Empty.elim φ ↔
        let tv {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact tv_bvar e' Empty.elim i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw mem e Empty.elim
  | falsum => intro e; exact ev_falsum_raw mem e Empty.elim
  | rel r v =>
    intro e
    cases r with
    | eq => simp only [ev_rel_eq, htv]
    | mem => simp only [ev_rel_mem, htv]
  | nrel r v =>
    intro e
    cases r with
    | eq => simp only [ev_nrel_eq, htv]
    | mem => simp only [ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 =>
    intro e
    exact (ev_and_raw mem e Empty.elim φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 =>
    intro e
    exact (ev_or_raw mem e Empty.elim φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih =>
    intro e
    exact (ev_all_raw mem e Empty.elim φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih =>
    intro e
    exact (ev_exs_raw mem e Empty.elim φ).trans (exists_congr fun d => ih (d :> e))

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by
      change exEv.choose mem e ε Semiformula.falsum ↔ _
      rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by
      change exEv.choose mem e ε Semiformula.verum ↔ _
      rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _
      rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _
      rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _
      rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _
      rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _
      rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _
      rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _
      rw [ev_exs_raw, ev_all_raw]
      simp_rw [ev_neg mem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _
      rw [ev_all_raw, ev_exs_raw]
      simp_rw [ev_neg mem _ ε φ]
      exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _
  rw [ev_or, ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]
  exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i))
          (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by
      change exEv.choose mem e ε Semiformula.verum ↔ _
      rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by
      change exEv.choose mem e ε Semiformula.falsum ↔ _
      rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]
      exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]
      exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i =>
          change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i)
          exact tv_bShift d e ε _
      · funext x
        change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x)
        exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i =>
          change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i)
          exact tv_bShift d e ε _
      · funext x
        change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x)
        exact tv_bShift d e ε _

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔
      exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]
  refine ev_congr mem φ rfl ?_
  funext x
  exact tv_fvar e ε x

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]
  rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]
  rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball
  rw [ev_all]
  refine forall_congr' fun d => ?_
  rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]
  rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs
  rw [ev_exs]
  refine exists_congr fun d => ?_
  rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]
  rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) =>
      exTv.choose (y :> e) ε
        ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) =>
      exTv.choose (z :> y :> e) ε
        ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]
  rfl

private lemma ev_isSubsetOf {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) → mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]
  unfold isSubsetOf
  rw [ev_ballMem]
  refine forall_congr' fun z => imp_congr (by rw [tv_bvar]; rfl) ?_
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔
      ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]
  unfold isEmpty
  rw [ev_all]
  refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔
      ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]
  unfold isNonempty
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]
  unfold isSucc
  rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
  rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) →
      exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x =>
      rw [tv_fvar, tv_fvar]
      exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro e ε₁ ε₂ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro e ε₁ ε₂ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    rw [ev_and_raw, ev_and_raw]
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    rw [ev_or_raw, ev_or_raw]
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih =>
    intro e ε₁ ε₂ h
    rw [ev_all_raw, ev_all_raw]
    exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih =>
    intro e ε₁ ε₂ h
    rw [ev_exs_raw, ev_exs_raw]
    exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε
    cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _
      rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem =>
      change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _
      rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem =>
      change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _
    rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _
    rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _
    rw [ev_all_raw, ev_all_raw]
    exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => by
    constructor
    · intro h b
      have hb : b = Fin.elim0 := funext fun i => i.elim0
      rw [hb]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb]
      exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b
      exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _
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

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl
  rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'
  rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val)
    rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔
        exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]
      exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b
    rw [ev_rew]
    exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private lemma exCloseFvars (φ : SetTheorySemiproposition 1) :
    ∃ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)),
      ∀ (W : Type) (mW : W → W → Prop) (ε : ℕ → W) (z : W),
        exEv.choose mW (z :> fun i : Fin k => ε i.val) Empty.elim ψ ↔
        exEv.choose mW ![z] ε φ := by
  refine ⟨φ.fvSup,
    Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty (φ.fvSup + 1)))
      (fun x : ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) ▹ φ, ?_⟩
  intro W mW ε z
  rw [ev_rew]
  have he : (fun i : Fin 1 => exTv.choose (z :> fun i : Fin φ.fvSup => ε i.val) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty (φ.fvSup + 1)))
        (fun x : ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) #i)) = ![z] := by
    funext i; fin_cases i; exact tv_bvar _ Empty.elim 0
  rw [he]
  refine ev_congr_fv mW φ ![z] _ ε ?_
  intro x hx
  have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
  change exTv.choose (z :> fun i : Fin φ.fvSup => ε i.val) Empty.elim
    (if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) = ε x
  rw [dif_pos hlt, tv_bvar]
  rfl

private lemma exRelativize (φP : SetTheorySemisentence 1) :
    ∃ rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m,
      ∀ {V : Type} (mem : V → V → Prop) (P : V → Prop),
        (∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP) →
        ∀ {ξ : Type} {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x})
          (ψ : Semiformula ℒₛₑₜ ξ m),
          exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ (m + 1) :=
    fun {ξ} {m} => Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP
  let rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => Semiformula ℒₛₑₜ ξ n)
        Semiformula.verum
        Semiformula.falsum
        (fun r v => Semiformula.rel r v)
        (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b)
        (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a))
        (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V : Type} (P : V → Prop) {ξ : Type} {m : ℕ}
      (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel, ?_⟩
  intro V mem P hP ξ m e ε ψ
  induction ψ with
  | verum =>
    change exEv.choose mem _ _ Semiformula.verum ↔ _
    rw [ev_verum_raw, ev_verum_raw]
  | falsum =>
    change exEv.choose mem _ _ Semiformula.falsum ↔ _
    rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq =>
      change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _
      rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem =>
      change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _
      rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq =>
      change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem =>
      change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 =>
    change exEv.choose mem _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _
    rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 =>
    change exEv.choose mem _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _
    rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    constructor
    · intro h d
      have hd := (ev_or mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      have hp0 : exEv.choose mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) pAt0 := by
        dsimp only [pAt0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d.1] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1]
        exact (hP d.1).mp d.2
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg mem _ _ _).mp hnp hp0)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · left
        intro hp0
        dsimp only [pAt0] at hp0
        rw [ev_rew] at hp0
        have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1] at hp0
        exact hd ((hP d).mpr hp0)
  | exs ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ev_and mem _ _ _ _).mp hd with ⟨hp0, hrel⟩
      dsimp only [pAt0] at hp0
      rw [ev_rew] at hp0
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1] at hp0
      have hdP : P d := (hP d).mpr hp0
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, (ev_and mem _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pAt0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d.1] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1]
        exact (hP d.1).mp d.2
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (d :> e)).mpr hd

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h
  rw [ev_exs] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩
  rw [ev_all] at he
  have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy
  exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
  rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_exs] at hxy
  obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩
  rw [ev_all] at hz
  have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw
  exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma zf_power {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∀ u : V, mem u z → mem u x := by
  have h := hZF Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar] at hz
  exact hz

private lemma zf_inf {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ I : V, (∀ e : V, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x : V, mem x I → ∀ x' : V, (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I, hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x (by rw [tv_bvar]; exact hx)
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at h2x'
    exact h2x' hx'

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h
  rw [ev_all] at h
  intro x hx
  have h1 := h x
  rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩
  rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin
  exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_all] at h1
  have h2 := h1 x
  rw [ev_exs] at h2
  obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i; exact tv_bvar _ _ 0

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]
    intro x
    rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only
      rw [ev_subst]
      refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz
      rw [ev_subst] at hz
      apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom
  rw [ev_all] at h2
  have h3 := h2 X
  rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3
  refine ⟨Y, fun y => ?_⟩
  rw [ev_all] at hY
  have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

private lemma v_finset_of_pred {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    {P : V → Prop} {k : ℕ} (p : Fin k → {x // P x}) :
    ∃ A : V, ∀ a : V, mem a A ↔ ∃ i : Fin k, a = (p i).1 := by
  induction k with
  | zero =>
    obtain ⟨e, he⟩ := zf_empty hZF
    exact ⟨e, fun a => ⟨fun h => False.elim (he a h), fun ⟨i, _⟩ => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨A₀, hA₀⟩ := ih (fun i => p i.succ)
    obtain ⟨s0, hs0⟩ := zf_pair hZF (p 0).1 (p 0).1
    obtain ⟨d, hd⟩ := zf_pair hZF s0 A₀
    obtain ⟨U, hU⟩ := zf_union hZF d
    refine ⟨U, fun a => ?_⟩
    rw [hU]
    constructor
    · rintro ⟨w, hw, haw⟩
      rcases (hd w).mp hw with rfl | rfl
      · rcases (hs0 a).mp haw with rfl | rfl <;> exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := (hA₀ a).mp haw
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact ⟨s0, (hd s0).mpr (Or.inl rfl), (hs0 _).mpr (Or.inl rfl)⟩
      | succ j => exact ⟨A₀, (hd A₀).mpr (Or.inr rfl), (hA₀ _).mpr ⟨j, rfl⟩⟩

private lemma exIsFinOrd :
    ∃ φFO : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φFO ↔
          ((∀ a, mem a x → ∀ b, mem b a → mem b x) ∧
           (∀ a, mem a x → ∀ b, mem b a → ∀ c, mem c b → mem c a)) ∧
          (((∀ a, ¬ mem a x) ∨
            ∃ y, mem y x ∧ (∀ z, mem z x → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z x)) ∧
           (∀ u, mem u x →
            (∀ a, ¬ mem a u) ∨
            ∃ y, mem y u ∧ (∀ z, mem z u → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z u))) := by
  let isTr : SetTheorySemisentence 1 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #0
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))
  let isO : SetTheorySemisentence 1 :=
    isTr ⋏
      (Semiformula.ballMem #0
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isTr))
  let isZS : SetTheorySemisentence 1 :=
    (Semiformula.ballMem #0 ⊥) ⋎
      (Semiformula.bexsMem #0
        ((Semiformula.ballMem #1
            ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
              (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]))) ⋏
          (Semiformula.ballMem #0
            (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))))
  let φFO : SetTheorySemisentence 1 :=
    isO ⋏
      (isZS ⋏
        (Semiformula.ballMem #0
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isZS)))
  have hTr : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isTr ↔ ∀ a, mem a u → ∀ b, mem b a → mem b u := by
    intro V mem u
    dsimp only [isTr]
    rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, tv_bvar, tv_bvar]
    rfl
  have hZS : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isZS ↔
        (∀ a, ¬ mem a u) ∨
        ∃ y, mem y u ∧ (∀ z, mem z u → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z u) := by
    intro V mem u
    dsimp only [isZS]
    rw [ev_or]
    refine or_congr ?_ ?_
    · rw [ev_ballMem, tv_bvar]
      refine forall_congr' fun a => imp_congr Iff.rfl (ev_falsum mem _ _)
    · rw [ev_bexsMem, tv_bvar]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_mem_op, tv_bvar, tv_bvar]
        rfl
  refine ⟨φFO, fun V mem x => ?_⟩
  dsimp only [φFO, isO]
  rw [ev_and, ev_and, ev_and]
  refine and_congr (and_congr (hTr V mem x) ?_) (and_congr (hZS V mem x) ?_)
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => exTv.choose (a :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![a] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (a :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact hTr V mem a
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => exTv.choose (u :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![u] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (u :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact hZS V mem u

private lemma isFinOrd_abs_trans {V : Type} {mem : V → V → Prop} (T : V → Prop)
    (hT : ∀ u v, T v → mem u v → T u) (x : V) (hx : T x) :
    exEv.choose (fun a b : {v // T v} => mem a.1 b.1) ![⟨x, hx⟩] Empty.elim exIsFinOrd.choose ↔
    exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
  rw [exIsFinOrd.choose_spec {v // T v} (fun a b => mem a.1 b.1) ⟨x, hx⟩,
    exIsFinOrd.choose_spec V mem x]
  have hZS_abs : ∀ (u : V) (hu : T u),
      ((∀ a : {v // T v}, ¬ mem a.1 u) ∨
        ∃ y : {v // T v}, mem y.1 u ∧
          (∀ z : {v // T v}, mem z.1 u → z = y ∨ mem z.1 y.1) ∧
          (∀ z : {v // T v}, mem z.1 y.1 → mem z.1 u)) ↔
      ((∀ a : V, ¬ mem a u) ∨
        ∃ y : V, mem y u ∧
          (∀ z : V, mem z u → z = y ∨ mem z y) ∧
          (∀ z : V, mem z y → mem z u)) := by
    intro u hu
    refine or_congr ?_ ?_
    · exact ⟨fun h a ha => h ⟨a, hT a u hu ha⟩ ha, fun h a ha => h a.1 ha⟩
    · constructor
      · rintro ⟨y, hyu, h1, h2⟩
        refine ⟨y.1, hyu, fun z hz => ?_, fun z hz => h2 ⟨z, hT z y.1 y.2 hz⟩ hz⟩
        rcases h1 ⟨z, hT z u hu hz⟩ hz with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro ⟨y, hyu, h1, h2⟩
        have hyT : T y := hT y u hu hyu
        refine ⟨⟨y, hyT⟩, hyu, fun z hz => ?_, fun z hz => h2 z.1 hz⟩
        rcases h1 z.1 hz with hEq | hMem
        · exact Or.inl (Subtype.ext hEq)
        · exact Or.inr hMem
  refine and_congr (and_congr ?_ ?_) (and_congr (hZS_abs x hx) ?_)
  · exact ⟨fun h a ha b hb => h ⟨a, hT a x hx ha⟩ ha ⟨b, hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a, haT⟩ ha ⟨b, hbT⟩ hb ⟨c, hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩
  · constructor
    · intro h u hu
      exact (hZS_abs u (hT u x hx hu)).mp (h ⟨u, hT u x hx hu⟩ hu)
    · intro h u hu
      exact (hZS_abs u.1 u.2).mpr (h u.1 hu)

private lemma normal_eq_axioms {W : Type} (mW : W → W → Prop) :
    ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, exEv.choose mW Fin.elim0 Empty.elim φ := by
  intro φ hφ
  cases hφ with
  | refl =>
    unfold Theory.Eq.refl
    rw [ev_all]
    intro x
    rw [ev_eq_op, tv_bvar]
  | symm =>
    unfold Theory.Eq.symm
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_imp, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar]
    exact Eq.symm
  | trans =>
    unfold Theory.Eq.trans
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_all]; intro z
    rw [ev_imp, ev_imp, ev_eq_op, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
    exact Eq.trans
  | funcExt f => exact f.elim
  | relExt r =>
    unfold Theory.Eq.relExt
    rw [ev_allClosure_iff mW]
    intro b
    rw [ev_imp, ev_imp]
    cases r with
    | eq =>
      intro hconj hrel
      rw [ev_rel_eq] at hrel ⊢
      change exEv.choose mW b Empty.elim
        (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((0 : Fin 2).addCast 2), #((0 : Fin 2).addNat 2)] ⋏
         (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((1 : Fin 2).addCast 2), #((1 : Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hconj
      rw [tv_bvar, tv_bvar] at hrel ⊢
      have h0 : b ((0 : Fin 2).addCast 2) = b ((0 : Fin 2).addNat 2) := hconj.1
      have h1 : b ((1 : Fin 2).addCast 2) = b ((1 : Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel
    | mem =>
      intro hconj hrel
      rw [ev_rel_mem] at hrel ⊢
      change exEv.choose mW b Empty.elim
        (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((0 : Fin 2).addCast 2), #((0 : Fin 2).addNat 2)] ⋏
         (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((1 : Fin 2).addCast 2), #((1 : Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hconj
      rw [tv_bvar, tv_bvar] at hrel ⊢
      have h0 : b ((0 : Fin 2).addCast 2) = b ((0 : Fin 2).addNat 2) := hconj.1
      have h1 : b ((1 : Fin 2).addCast 2) = b ((1 : Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel

end ZFClosure

end OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.ZFClosure in
theorem Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_case2Proof : OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V mem hZF_sat φS S P hTransS hSTrich hSUnion hCoverS hSDef
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ := fun ψ hψ =>
    (ev_eq_raw mem ψ Fin.elim0).mpr (hZF_sat ψ hψ)
  have hDefS : ∀ X, S X → ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
      ∃ Y, S Y ∧ ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
        ∃ hu : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, hu⟩ :> p) Empty.elim ψ := by
    intro X hX k ψ p
    obtain ⟨Y, hY, Z, hZY, hZ⟩ := hSDef X hX k ψ p
    refine ⟨Y, hY, Z, hZY, fun u => (hZ u).trans ?_⟩
    exact exists_congr fun hu => (ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p)).symm
  have hReflS : ∀ (k : ℕ) (ψ : SetTheorySemisentence k) (X₀ : V), S X₀ →
      ∃ Y, ∃ hY : S Y, (∀ u, mem u X₀ → mem u Y) ∧
        ∀ q : Fin k → {x // mem x Y},
          exEv.choose (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim ψ ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
            (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim ψ := by
    intro k ψ X₀ hX₀
    obtain ⟨Y, hY, hsub, hrefl⟩ :=
      OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.refl_main V mem hZF_sat φS hTransS hSTrich hSUnion hCoverS k ψ X₀ hX₀
    refine ⟨Y, hY, hsub, fun q => ?_⟩
    rw [ev_eq_raw (fun a b : {x // mem x Y} => mem a.1 b.1) ψ q,
        ev_eq_raw (fun a b : {x // P x} => mem a.1 b.1) ψ _]
    exact hrefl q
  have hPTrans : ∀ x y : V, P y → mem x y → P x := by
    rintro x y ⟨X, hSX, hyX⟩ hxy
    exact ⟨X, hSX, hTransS X hSX x y hyX hxy⟩
  have hExtV := zf_ext hZF
  have hPairV := zf_pair hZF
  have hUnionV := zf_union hZF
  have hPowerV := zf_power hZF
  have hFoundV := zf_found hZF
  
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0]))
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
    have he1 : (fun i : Fin 1 => exTv.choose (X :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![X] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (X :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact and_congr (ev_eq_raw mem φS ![X]).symm Iff.rfl
  
  have hCoverFin : ∀ {k : ℕ} (p : Fin k → {x // P x}),
      ∃ X : V, S X ∧ ∀ i : Fin k, mem (p i).1 X := by
    intro k p
    obtain ⟨A, hA⟩ := v_finset_of_pred hZF p
    obtain ⟨X, hSX, hAX⟩ := hCoverS A (fun a ha => let ⟨i, hi⟩ := (hA a).mp ha; hi ▸ (p i).2)
    exact ⟨X, hSX, fun i => hAX (p i).1 ((hA (p i).1).mpr ⟨i, rfl⟩)⟩
  
  have hStageInP : ∀ X : V, S X → P X := by
    intro X hSX
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊤ Fin.elim0
    have hZX : Z = X := (hExtV Z X).mpr fun u =>
      (hZ u).trans ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, (ev_verum _ _ _).mpr trivial⟩⟩
    rw [hZX] at hZY
    exact ⟨Y, hSY, hZY⟩
  
  let memL : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  
  have hEmptyL : ∃ e : {x // P x}, ∀ y : {x // P x}, ¬ memL y e := by
    obtain ⟨eV, heV⟩ := zf_empty hZF
    obtain ⟨X, hSX, _⟩ := hCoverS eV (fun a ha => False.elim (heV a ha))
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊥ Fin.elim0
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun y hy => ?_⟩
    obtain ⟨_, hbot⟩ := (hZ y.1).mp hy
    exact (ev_falsum _ _ _).mp hbot
  obtain ⟨eL, heL⟩ := hEmptyL
  have heL_V : ∀ y : V, ¬ mem y eL.1 := fun y hy => heL ⟨y, hPTrans y eL.1 eL.2 hy⟩ hy
  
  have hExtL : ∀ x y : {x // P x}, x = y ↔ ∀ z : {x // P x}, memL z x ↔ memL z y := by
    intro x y
    refine ⟨fun h => by subst h; intro _; exact Iff.rfl, fun h => Subtype.ext ?_⟩
    exact (hExtV x.1 y.1).mpr fun z =>
      ⟨fun hzx => (h ⟨z, hPTrans z x.1 x.2 hzx⟩).mp hzx,
       fun hzy => (h ⟨z, hPTrans z y.1 y.2 hzy⟩).mpr hzy⟩
  
  have hPairL : ∀ x y : {x // P x}, ∃ z : {x // P x}, ∀ w : {x // P x}, memL w z ↔ w = x ∨ w = y := by
    intro x y
    obtain ⟨X, hSX, hxyX⟩ := hCoverFin ![x, y]
    let ψPair : SetTheorySemisentence 3 :=
      (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
      (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])
    let p : Fin 2 → {u // mem u X} := ![⟨x.1, hxyX 0⟩, ⟨y.1, hxyX 1⟩]
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 2 ψPair p
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun w => ?_⟩
    change mem w.1 Z ↔ w = x ∨ w = y
    rw [hZ w.1]
    constructor
    · rintro ⟨hwX, hdisj⟩
      dsimp only [ψPair] at hdisj
      rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar] at hdisj
      rcases hdisj with h1 | h2
      · change (⟨w.1, hwX⟩ : {u // mem u X}) = ⟨x.1, hxyX 0⟩ at h1
        exact Or.inl (Subtype.ext (congrArg (fun q : {u // mem u X} => q.1) h1))
      · change (⟨w.1, hwX⟩ : {u // mem u X}) = ⟨y.1, hxyX 1⟩ at h2
        exact Or.inr (Subtype.ext (congrArg (fun q : {u // mem u X} => q.1) h2))
    · rintro (rfl | rfl)
      · refine ⟨hxyX 0, ?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
        exact Or.inl rfl
      · refine ⟨hxyX 1, ?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
        exact Or.inr rfl
  
  have hUnionL : ∀ x : {x // P x}, ∃ y : {x // P x}, ∀ z : {x // P x},
      memL z y ↔ ∃ w : {x // P x}, memL w x ∧ memL z w := by
    intro x
    obtain ⟨X, hSX, hxX⟩ := x.2
    let ψUn : SetTheorySemisentence 2 :=
      Semiformula.bexsMem #1
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 ψUn ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∃ w : {x // P x}, mem w.1 x.1 ∧ mem z.1 w.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX, hUn⟩
      dsimp only [ψUn] at hUn
      rw [ev_bexsMem, tv_bvar] at hUn
      obtain ⟨w, hwx, hzw⟩ := hUn
      rw [ev_mem_op, tv_bvar, tv_bvar] at hzw
      exact ⟨⟨w.1, ⟨X, hSX, w.2⟩⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      have hwX : mem w.1 X := hTransS X hSX w.1 x.1 hxX hwx
      have hzX : mem z.1 X := hTransS X hSX z.1 w.1 hwX hzw
      refine ⟨hzX, ?_⟩
      dsimp only [ψUn]
      rw [ev_bexsMem, tv_bvar]
      refine ⟨⟨w.1, hwX⟩, hwx, ?_⟩
      rw [ev_mem_op, tv_bvar, tv_bvar]
      exact hzw
  
  have hSepL : ∀ (φ : SetTheorySemiproposition 1) (ε : ℕ → {x // P x}) (a : {x // P x}),
      ∃ y : {x // P x}, ∀ z : {x // P x}, memL z y ↔ memL z a ∧ exEv.choose memL ![z] ε φ := by
    intro φ ε a
    obtain ⟨k, ψ, hψ⟩ := exCloseFvars φ
    let pP : Fin (k + 1) → {x // P x} := a :> fun i : Fin k => ε i.val
    obtain ⟨X₀, hSX₀, hcov⟩ := hCoverFin pP
    obtain ⟨Y, hSY, hsub, hrefl⟩ := hReflS (k + 1) ψ X₀ hSX₀
    have haY : mem a.1 Y := hsub a.1 (hcov 0)
    have hpY : ∀ i : Fin k, mem (ε i.val).1 Y := fun i => hsub (ε i.val).1 (hcov i.succ)
    let ψ' : SetTheorySemisentence (k + 2) :=
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]) ⋏
      (Rew.bind (#0 :> fun i : Fin k => (#(i.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim ▹ ψ)
    let paramsY : Fin (k + 1) → {u // mem u Y} := ⟨a.1, haY⟩ :> fun i : Fin k => ⟨(ε i.val).1, hpY i⟩
    obtain ⟨W, hSW, Z, hZW, hZ⟩ := hDefS Y hSY (k + 1) ψ' paramsY
    refine ⟨⟨Z, ⟨W, hSW, hZW⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ mem z.1 a.1 ∧ exEv.choose memL ![z] ε φ
    rw [hZ z.1]
    constructor
    · rintro ⟨hzY, hand⟩
      dsimp only [ψ'] at hand
      rw [ev_and, ev_mem_op, tv_bvar, tv_bvar, ev_rew] at hand
      refine ⟨hand.1, ?_⟩
      let qY : Fin (k + 1) → {u // mem u Y} := ⟨z.1, hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1, hpY j⟩
      have harg : (fun i : Fin (k + 1) =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ 0
        | succ j => exact tv_bvar _ _ j.succ.succ
      have hε0 : (fun x : Empty =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim &x)) =
          Empty.elim := by funext x; exact x.elim
      rw [harg, hε0] at hand
      have hL := (hrefl qY).mp hand.2
      have hqL : (fun i : Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y, hSY, (qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [hqL] at hL
      exact (hψ {x // P x} memL ε z).mp hL
    · rintro ⟨hza, hφz⟩
      have hzY : mem z.1 Y := hTransS Y hSY z.1 a.1 haY hza
      refine ⟨hzY, ?_⟩
      dsimp only [ψ']
      rw [ev_and, ev_mem_op, tv_bvar, tv_bvar, ev_rew]
      refine ⟨hza, ?_⟩
      let qY : Fin (k + 1) → {u // mem u Y} := ⟨z.1, hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1, hpY j⟩
      have harg : (fun i : Fin (k + 1) =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ 0
        | succ j => exact tv_bvar _ _ j.succ.succ
      have hε0 : (fun x : Empty =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim &x)) =
          Empty.elim := by funext x; exact x.elim
      rw [harg, hε0]
      have hL := (hψ {x // P x} memL ε z).mpr hφz
      have hqL : (fun i : Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y, hSY, (qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [← hqL] at hL
      exact (hrefl qY).mpr hL
  
  have hInfL : ∃ I : {x // P x},
      (∀ e : {x // P x}, (∀ y : {x // P x}, ¬ memL y e) → memL e I) ∧
      (∀ x : {x // P x}, memL x I → ∀ x' : {x // P x},
        (∀ z : {x // P x}, memL z x' ↔ z = x ∨ memL z x) → memL x' I) := by
    obtain ⟨I₀, hI₀_emp, hI₀_succ⟩ := zf_inf hZF
    
    let isInω : SetTheorySemisentence 1 :=
      ∀¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ SetTheory.IsInductive.dfn) 🡒
          Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
    obtain ⟨ωV, hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eL.1) I₀
    have hω_eval : ∀ x : V,
        exEv.choose mem ![x] (fun _ : ℕ => eL.1) (Rew.emb ▹ isInω) ↔
          ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
            (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
      intro x
      rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
          (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
          (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
        funext z; exact z.elim
      rw [he1, hε1]
      dsimp only [isInω]
      rw [ev_all]
      refine forall_congr' fun J => ?_
      rw [ev_imp, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
      refine imp_congr ?_ Iff.rfl
      have hJ : (fun i : Fin 1 => exTv.choose (J :> ![x]) Empty.elim
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![J] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hJε : (fun z : Empty => exTv.choose (J :> ![x]) Empty.elim
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
        funext z; exact z.elim
      rw [hJ, hJε]
      unfold SetTheory.IsInductive.dfn
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_all]
        refine forall_congr' fun e => ?_
        rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_
        rw [ev_all]
        refine forall_congr' fun u' => ?_
        rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
        rfl
    have hω_iff : ∀ x : V, mem x ωV ↔
        ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
      intro x
      rw [hωV, hω_eval]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h I₀ ⟨hI₀_emp, hI₀_succ⟩, h⟩⟩
    have hω_emp : ∀ e : V, (∀ y, ¬ mem y e) → mem e ωV :=
      fun e he => (hω_iff e).mpr fun J hJ => hJ.1 e he
    have hω_succ : ∀ u : V, mem u ωV → ∀ u' : V, (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' ωV :=
      fun u hu u' hu' => (hω_iff u').mpr fun J hJ => hJ.2 u ((hω_iff u).mp hu J hJ) u' hu'
    
    have hω_sub_P : ∀ x : V, mem x ωV → P x := by
      obtain ⟨J, hJ⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, mem x J ↔ mem x ωV ∧ P x := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff x]
      have hJ_ind : (∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he, ?_⟩, fun u hu u' hu' => ?_⟩
        · have heq : e = eL.1 := (hExtV e eL.1).mpr fun z => ⟨fun h => False.elim (he z h), fun h => False.elim (heL_V z h)⟩
          rw [heq]; exact eL.2
        · obtain ⟨huω, huP⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu', ?_⟩
          obtain ⟨sL, hsL⟩ := hPairL ⟨u, huP⟩ ⟨u, huP⟩
          obtain ⟨dL, hdL⟩ := hPairL sL ⟨u, huP⟩
          obtain ⟨u'L, hu'L⟩ := hUnionL dL
          have heq : u' = u'L.1 := (hExtV u' u'L.1).mpr fun z => by
            rw [hu' z]
            constructor
            · rintro (rfl | hzu)
              · exact (hu'L ⟨z, huP⟩).mpr ⟨sL, (hdL sL).mpr (Or.inl rfl), (hsL ⟨z, huP⟩).mpr (Or.inl rfl)⟩
              · exact (hu'L ⟨z, hPTrans z u huP hzu⟩).mpr ⟨⟨u, huP⟩, (hdL ⟨u, huP⟩).mpr (Or.inr rfl), hzu⟩
            · intro hz
              obtain ⟨w, hwd, hzw⟩ := (hu'L ⟨z, hPTrans z u'L.1 u'L.2 hz⟩).mp hz
              rcases (hdL w).mp hwd with rfl | rfl
              · rcases (hsL ⟨z, hPTrans z u'L.1 u'L.2 hz⟩).mp hzw with h1 | h1 <;>
                  exact Or.inl (congrArg Subtype.val h1)
              · exact Or.inr hzw
          rw [heq]; exact u'L.2
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2
    
    have hω_to_FO : ∀ x : V, mem x ωV → exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
      obtain ⟨J, hJ⟩ := zf_sep hZF (Rew.emb ▹ exIsFinOrd.choose) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, mem x J ↔ mem x ωV ∧ exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1]
      have hJ_ind : (∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he, ?_⟩, fun u hu u' hu' => ?_⟩
        · rw [exIsFinOrd.choose_spec]
          exact ⟨⟨fun a ha => False.elim (he a ha), fun a ha => False.elim (he a ha)⟩,
            ⟨Or.inl he, fun a ha => False.elim (he a ha)⟩⟩
        · obtain ⟨huω, huFO⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu', ?_⟩
          rw [exIsFinOrd.choose_spec] at huFO ⊢
          rcases huFO with ⟨⟨hTrU, hElTrU⟩, ⟨hZSU, hElZSU⟩⟩
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · intro a ha b hb
            rcases (hu' a).mp ha with rfl | hau
            · exact (hu' b).mpr (Or.inr hb)
            · exact (hu' b).mpr (Or.inr (hTrU a hau b hb))
          · intro a ha b hb c hc
            rcases (hu' a).mp ha with rfl | hau
            · exact hTrU b hb c hc
            · exact hElTrU a hau b hb c hc
          · exact Or.inr ⟨u, (hu' u).mpr (Or.inl rfl), fun z hz => (hu' z).mp hz,
              fun z hz => (hu' z).mpr (Or.inr hz)⟩
          · intro v hv
            rcases (hu' v).mp hv with rfl | hvu
            · exact hZSU
            · exact hElZSU v hvu
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2
    
    have hFO_to_ω : ∀ x : V, exEv.choose mem ![x] Empty.elim exIsFinOrd.choose → mem x ωV := by
      intro x hxFO
      by_contra hxnω
      obtain ⟨sx, hsx⟩ := hPairV x x
      obtain ⟨dx, hdx⟩ := hPairV sx x
      obtain ⟨x', hx'⟩ := hUnionV dx
      have hx'_iff : ∀ z : V, mem z x' ↔ z = x ∨ mem z x := by
        intro z
        rw [hx']
        constructor
        · rintro ⟨w, hwd, hzw⟩
          rcases (hdx w).mp hwd with rfl | rfl
          · rcases (hsx z).mp hzw with rfl | rfl <;> exact Or.inl rfl
          · exact Or.inr hzw
        · rintro (rfl | hzx)
          · exact ⟨sx, (hdx sx).mpr (Or.inl rfl), (hsx _).mpr (Or.inl rfl)⟩
          · exact ⟨x, (hdx x).mpr (Or.inr rfl), hzx⟩
      obtain ⟨B, hB⟩ := zf_sep hZF (∼(Rew.emb ▹ isInω)) (fun _ => eL.1) x'
      have hB_iff : ∀ u : V, mem u B ↔ (u = x ∨ mem u x) ∧ ¬ mem u ωV := by
        intro u
        rw [hB, hx'_iff, ev_neg, hω_eval, ← hω_iff u]
      have hBne : ∃ u, mem u B := ⟨x, (hB_iff x).mpr ⟨Or.inl rfl, hxnω⟩⟩
      obtain ⟨m, hmB, hmMin⟩ := hFoundV B hBne
      obtain ⟨hmx, hmnω⟩ := (hB_iff m).mp hmB
      rw [exIsFinOrd.choose_spec] at hxFO
      rcases hxFO with ⟨⟨hTrX, _⟩, ⟨hZSX, hElZSX⟩⟩
      have hZSm : (∀ a, ¬ mem a m) ∨
          ∃ y, mem y m ∧ (∀ z, mem z m → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z m) := by
        rcases hmx with rfl | hmx'
        · exact hZSX
        · exact hElZSX m hmx'
      rcases hZSm with hmEmp | ⟨y, hym, h1, h2⟩
      · exact hmnω (hω_emp m hmEmp)
      · have hyx : mem y x := by
          rcases hmx with rfl | hmx'
          · exact hym
          · exact hTrX m hmx' y hym
        have hyω : mem y ωV := by
          by_contra hynω
          exact hmMin y ((hB_iff y).mpr ⟨Or.inr hyx, hynω⟩) hym
        have hmSucc : ∀ z, mem z m ↔ z = y ∨ mem z y :=
          fun z => ⟨h1 z, fun h => by rcases h with rfl | hzy; exact hym; exact h2 z hzy⟩
        exact hmnω (hω_succ y hyω m hmSucc)
    
    obtain ⟨X, hSX, hωX⟩ := hCoverS ωV hω_sub_P
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 exIsFinOrd.choose Fin.elim0
    have hZω : Z = ωV := (hExtV Z ωV).mpr fun u => by
      rw [hZ u]
      constructor
      · rintro ⟨huX, hFO⟩
        have hFO_V := (isFinOrd_abs_trans (fun v => mem v X) (hTransS X hSX) u huX).mp
          ((ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mp hFO)
        exact hFO_to_ω u hFO_V
      · intro huω
        have huX : mem u X := hωX u huω
        refine ⟨huX, ?_⟩
        have hFO_X := (isFinOrd_abs_trans (fun v => mem v X) (hTransS X hSX) u huX).mpr
          (hω_to_FO u huω)
        exact (ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mpr hFO_X
    rw [hZω] at hZY
    have hωP : P ωV := ⟨Y, hSY, hZY⟩
    refine ⟨⟨ωV, hωP⟩, ?_, ?_⟩
    · intro e he
      exact hω_emp e.1 (fun y hy => he ⟨y, hPTrans y e.1 e.2 hy⟩ hy)
    · intro x hx x' hx'
      refine hω_succ x.1 hx x'.1 fun z => ?_
      constructor
      · intro hzx'
        rcases (hx' ⟨z, hPTrans z x'.1 x'.2 hzx'⟩).mp hzx' with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro (rfl | hzx)
        · exact (hx' x).mpr (Or.inl rfl)
        · exact (hx' ⟨z, hPTrans z x.1 x.2 hzx⟩).mpr (Or.inr hzx)
  
  have hPowerL : ∀ x : {x // P x}, ∃ y : {x // P x},
      ∀ z : {x // P x}, memL z y ↔ ∀ u : {x // P x}, memL u z → memL u x := by
    intro x
    obtain ⟨pV, hpV⟩ := hPowerV x.1
    obtain ⟨A, hA⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) pV
    have hA_iff : ∀ z : V, mem z A ↔ (∀ u : V, mem u z → mem u x.1) ∧ P z := by
      intro z
      rw [hA, hpV, ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose ![z] (fun _ : ℕ => eL.1)
          (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![z] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose ![z] (fun _ : ℕ => eL.1)
          (Rew.emb (&w : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1, ← hφP_iff z]
    obtain ⟨sx, hsx⟩ := hPairV x.1 x.1
    obtain ⟨d, hd⟩ := hPairV sx A
    obtain ⟨Ax, hAx⟩ := hUnionV d
    have hAx_P : ∀ a : V, mem a Ax → P a := by
      intro a ha
      obtain ⟨w, hwd, haw⟩ := (hAx a).mp ha
      rcases (hd w).mp hwd with rfl | rfl
      · rcases (hsx a).mp haw with rfl | rfl <;> exact x.2
      · exact ((hA_iff a).mp haw).2
    obtain ⟨X, hSX, hAxX⟩ := hCoverS Ax hAx_P
    have hxX : mem x.1 X := hAxX x.1 ((hAx x.1).mpr ⟨sx, (hd sx).mpr (Or.inl rfl), (hsx x.1).mpr (Or.inl rfl)⟩)
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 isSubsetOf ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∀ u : {x // P x}, mem u.1 z.1 → mem u.1 x.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX, hsub⟩ u huz
      unfold isSubsetOf at hsub
      rw [ev_ballMem, tv_bvar] at hsub
      have h1 := hsub ⟨u.1, hTransS X hSX u.1 z.1 hzX huz⟩ huz
      rw [ev_mem_op, tv_bvar, tv_bvar] at h1
      exact h1
    · intro hsub
      have hsubV : ∀ u : V, mem u z.1 → mem u x.1 := fun u huz => hsub ⟨u, hPTrans u z.1 z.2 huz⟩ huz
      have hzA : mem z.1 A := (hA_iff z.1).mpr ⟨hsubV, z.2⟩
      have hzX : mem z.1 X := hAxX z.1 ((hAx z.1).mpr ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩)
      refine ⟨hzX, ?_⟩
      unfold isSubsetOf
      rw [ev_ballMem, tv_bvar]
      intro u huz
      rw [ev_mem_op, tv_bvar, tv_bvar]
      exact hsubV u.1 huz
  
  have hRepL : ∀ (φ : SetTheorySemiproposition 2) (ε : ℕ → {x // P x}),
      (∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ) →
      ∀ A : {x // P x}, ∃ Y : {x // P x},
        ∀ y : {x // P x}, memL y Y ↔ ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
    obtain ⟨rel, hrel⟩ := exRelativize φP
    intro φ ε hfunc A
    let φP0 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ φP
    let φP1 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ φP
    let isEmp1 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ isEmpty
    let ψRep : SetTheorySemiproposition 2 :=
      (φP0 ⋏ (φP1 ⋏ rel φ)) ⋎ ((∼φP0) ⋏ isEmp1)
    have hψRep_iff : ∀ x y : V,
        exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep ↔
          (∃ hx : P x, ∃ hy : P y, exEv.choose memL ![⟨x, hx⟩, ⟨y, hy⟩] ε φ) ∨
          (¬ P x ∧ ∀ z : V, ¬ mem z y) := by
      intro x y
      dsimp only [ψRep]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg]
      have h0 : exEv.choose mem ![x, y] (fun j => (ε j).1) φP0 ↔ P x := by
        dsimp only [φP0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff x]
      have h1 : exEv.choose mem ![x, y] (fun j => (ε j).1) φP1 ↔ P y := by
        dsimp only [φP1]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![y] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff y]
      have hemp : exEv.choose mem ![x, y] (fun j => (ε j).1) isEmp1 ↔ ∀ z : V, ¬ mem z y := by
        dsimp only [isEmp1]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![y] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1]
        unfold isEmpty
        rw [ev_all]
        refine forall_congr' fun z => ?_
        rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      rw [h0, h1, hemp]
      refine or_congr ?_ Iff.rfl
      constructor
      · rintro ⟨hx, hy, hr⟩
        refine ⟨hx, hy, ?_⟩
        have hvec : (fun i : Fin 2 => ((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → {v // P v}) i).1) = ![x, y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec] at hr
        exact (hrel mem P hφP_iff ![⟨x, hx⟩, ⟨y, hy⟩] ε φ).mp hr
      · rintro ⟨hx, hy, hr⟩
        refine ⟨hx, hy, ?_⟩
        have hvec : (fun i : Fin 2 => ((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → {v // P v}) i).1) = ![x, y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec]
        exact (hrel mem P hφP_iff ![⟨x, hx⟩, ⟨y, hy⟩] ε φ).mpr hr
    have hfuncV : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep := by
      intro x
      by_cases hx : P x
      · obtain ⟨yL, hyL, huniq⟩ := hfunc ⟨x, hx⟩
        refine ⟨yL.1, (hψRep_iff x yL.1).mpr (Or.inl ⟨hx, yL.2, hyL⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨_, hzP, hrz⟩ | ⟨hnx, _⟩
        · exact congrArg Subtype.val (huniq ⟨z, hzP⟩ hrz)
        · exact False.elim (hnx hx)
      · refine ⟨eL.1, (hψRep_iff x eL.1).mpr (Or.inr ⟨hx, heL_V⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨hx', _, _⟩ | ⟨_, hzEmp⟩
        · exact False.elim (hx hx')
        · exact (hExtV z eL.1).mpr fun w =>
            ⟨fun hw => False.elim (hzEmp w hw), fun hw => False.elim (heL_V w hw)⟩
    obtain ⟨B, hB⟩ := zf_rep hZF ψRep (fun j => (ε j).1) hfuncV A.1
    have hBP : ∀ y : V, mem y B → P y := by
      intro y hy
      obtain ⟨x, hxA, hxy⟩ := (hB y).mp hy
      have hxP : P x := hPTrans x A.1 A.2 hxA
      rcases (hψRep_iff x y).mp hxy with ⟨_, hyP, _⟩ | ⟨hnx, _⟩
      · exact hyP
      · exact False.elim (hnx hxP)
    obtain ⟨X, hSX, hBX⟩ := hCoverS B hBP
    have hXP : P X := hStageInP X hSX
    let K : ℕ := φ.fvSup
    let ε' : ℕ → {x // P x} := fun j => if j = K then A else ε j
    let φImg : SetTheorySemiproposition 1 :=
      Semiformula.bexsMem (&K : Semiterm ℒₛₑₜ ℕ 1) φ
    obtain ⟨Y, hY⟩ := hSepL φImg ε' ⟨X, hXP⟩
    refine ⟨Y, fun y => ?_⟩
    rw [hY y]
    have hImg_iff : exEv.choose memL ![y] ε' φImg ↔
        ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
      dsimp only [φImg]
      rw [ev_bexsMem, tv_fvar]
      have hK : ε' K = A := if_pos rfl
      rw [hK]
      refine exists_congr fun x => and_congr Iff.rfl ?_
      have he2 : (x :> ![y]) = ![x, y] := by funext i; fin_cases i <;> rfl
      rw [he2]
      refine ev_congr_fv memL φ ![x, y] ε' ε fun j hj => ?_
      have hne : j ≠ K := ne_of_lt (lt_fvSup_of_mem hj)
      exact if_neg hne
    rw [hImg_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hxA, hxy⟩
      have hyB : mem y.1 B :=
        (hB y.1).mpr ⟨x.1, hxA, (hψRep_iff x.1 y.1).mpr (Or.inl ⟨x.2, y.2, hxy⟩)⟩
      exact ⟨hBX y.1 hyB, ⟨x, hxA, hxy⟩⟩
  intro ψ hψZF
  refine (ev_eq_raw memL ψ Fin.elim0).mp ?_
  cases hψZF with
  | axiom_of_equality _ hφ => exact normal_eq_axioms memL ψ hφ
  | axiom_of_empty_set =>
    unfold Axiom.empty
    rw [ev_exs]
    refine ⟨eL, ?_⟩
    rw [ev_all]
    intro y
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact heL y
  | axiom_of_extentionality =>
    unfold Axiom.extentionality
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all]
    refine (hExtL x y).trans (forall_congr' fun z => ?_)
    rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
    rfl
  | axiom_of_pairing =>
    unfold Axiom.pairing
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_exs]
    obtain ⟨z, hz⟩ := hPairL x y
    refine ⟨z, ?_⟩
    rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]
    exact hz w
  | axiom_of_union =>
    unfold Axiom.union
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hUnionL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar]
    rfl
  | axiom_of_power_set =>
    unfold Axiom.power
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hPowerL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar]
    exact hy z
  | axiom_of_infinity =>
    unfold Axiom.infinity
    rw [ev_exs]
    obtain ⟨I, hIemp, hIsucc⟩ := hInfL
    refine ⟨I, ?_⟩
    rw [ev_and]
    refine ⟨?_, ?_⟩
    · rw [ev_all]; intro e
      rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
      exact hIemp e
    · rw [ev_ballMem, tv_bvar]; intro x hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      exact hIsucc x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation
    rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar]
    rintro ⟨y0, hy0⟩
    obtain ⟨y, hyx, hymin⟩ := hFoundV x.1 ⟨y0.1, hy0⟩
    refine ⟨⟨y, hPTrans y x.1 x.2 hyx⟩, hyx, ?_⟩
    rw [ev_ballMem, tv_bvar]; intro z hz
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact hymin z.1 hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_all]; intro a
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hSepL φ ε a
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (and_congr Iff.rfl ?_)
    refine ev_congr memL φ ?_ rfl
    funext i; fin_cases i; exact (tv_bvar (z :> y :> a :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_imp]
    intro hdom
    have hfunc : ∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ := by
      intro x
      rw [ev_all] at hdom
      have hx := hdom x
      rw [ev_existsUnique] at hx
      obtain ⟨y, hy, huniq⟩ := hx
      refine ⟨y, ?_, fun z hz => ?_⟩
      · rw [ev_subst] at hy
        refine (ev_congr memL φ ?_ rfl).mp hy
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      · apply huniq z
        rw [ev_subst]
        refine (ev_congr memL φ ?_ rfl).mpr hz
        funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [ev_all]; intro A
    rw [ev_exs]
    obtain ⟨Y, hY⟩ := hRepL φ ε hfunc A
    refine ⟨Y, ?_⟩
    rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hY y).trans (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [ev_subst]
    refine ev_congr memL φ ?_ rfl
    funext i
    fin_cases i
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 0).symm
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 1).symm

end OMACombCase2


theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_case1Proof OMACombCase2.Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_case2Proof
