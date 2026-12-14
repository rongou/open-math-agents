import OMAStatements.S_mo_140078
import Mathlib
open OMA.S_mo_140078
private def val {V} : F V → Prop
  | .mem _ _ => True
  | .bot => False
  | .imp p q => val p → val q
  | .all _ _ => False
private theorem sound {V} {G : Set (F V)} (blocked : ∀ x, ∃ q ∈ G, free x q) (hv : ∀ q ∈ G, val q) {p} (d : Der G p) : val p := by
  induction d with
  | hyp h => exact hv _ h
  | k => exact fun a _ => a
  | s => exact fun f g a => f a (g a)
  | dn => exact Classical.byContradiction
  | dist | inst => exact False.elim
  | mp _ _ f a => exact f a
  | gen x h _ _ => obtain ⟨q,hq,hf⟩ := blocked x; exact h q hq hf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140078.main) := by
  intro H
  let s : ℕ → Bool := fun n => decide (n = 1)
  let A : F ℕ := .mem 0 1
  let Q : F ℕ := .imp (.all 0 (.mem 0 0)) .bot
  let G : Set (F ℕ) := {q | q = A ∨ q = .imp A Q}
  have hc : Cardinal.mk Bool < Cardinal.mk ℕ := by rw [Cardinal.mk_nat]; exact Cardinal.mk_lt_aleph0
  have hd : Der G (.all 2 Q) := by
    apply Der.gen
    · intro q hq; rcases hq with rfl|rfl <;> simp [A,Q,free]
    · exact Der.mp (Der.hyp (show F.imp A Q ∈ G by simp [G])) (Der.hyp (show A ∈ G by simp [G]))
  have hs : safe s Q := by simp [Q,safe,free]
  have h := H ℕ Bool hc s G (.all 2 Q) (by simp [safe,Q,free]) (by intro q hq; rcases hq with rfl|rfl <;> simp [safe,hs,A]) hd
  apply sound (p := rename s (.all 2 Q)) _ _ h
  · intro x; refine ⟨rename s A, ⟨A, by simp [G], rfl⟩, ?_⟩; cases x <;> simp [A,s,rename,free]
  · rintro _ ⟨q,hq,rfl⟩; rcases hq with rfl|rfl <;> simp [A,Q,rename,val]

