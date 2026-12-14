import OMAStatements.S_mo_327466
import Mathlib

namespace Pre0Mo327466
open OMA.S_mo_327466

universe u v

theorem part1 {A : Type u} (G : Set A) (R : (n : ℕ) → (Fin n → A) → A → Prop) (a : A) :
    Nonempty (ProofTree G R a) ↔
      ∀ C : Set A, G ⊆ C → (∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C) → a ∈ C := by
  constructor
  · rintro ⟨t⟩ C hG hC
    induction t with
    | ax h => exact hG h
    | step hr _ ih => exact hC _ _ _ hr ih
  · intro h
    refine h {b | Nonempty (ProofTree G R b)} ?_ ?_
    · intro b hb
      exact ⟨ProofTree.ax hb⟩
    · intro n p b hr hp
      exact ⟨ProofTree.step hr (fun i => Classical.choice (hp i))⟩

theorem part2a {A : Type u} (G : Set A) {Op : Type v} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) (e : DefExpr G Op arity) :
    Nonempty (ProofTree G (OperationRule act) (e.value act)) := by
  induction e with
  | primitive g => exact ⟨ProofTree.ax g.2⟩
  | apply o f ih =>
    exact ⟨ProofTree.step (OperationRule.intro o _) (fun i => Classical.choice (ih i))⟩

theorem part2b {A : Type u} (G : Set A) {Op : Type v} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) (a : A)
    (t : ProofTree G (OperationRule act) a) :
    ∃ e : DefExpr G Op arity, e.value act = a := by
  induction t with
  | ax h => exact ⟨DefExpr.primitive ⟨_, h⟩, rfl⟩
  | step hr _ ih =>
    cases hr with
    | intro o p =>
      choose f hf using ih
      refine ⟨DefExpr.apply o f, ?_⟩
      show act o (fun i => (f i).value act) = act o p
      congr 1
      exact funext hf

end Pre0Mo327466

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  refine ⟨fun G R a => Pre0Mo327466.part1 G R a, fun G _ _ act a => ?_⟩
  constructor
  · rintro ⟨e, rfl⟩
    exact Pre0Mo327466.part2a G act e
  · rintro ⟨t⟩
    exact Pre0Mo327466.part2b G act a t
