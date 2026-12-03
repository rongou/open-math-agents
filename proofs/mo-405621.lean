import OMAStatements.S_mo_405621
import Mathlib
open OMA.S_mo_405621
private def Free : Ctx := fun _ => Bool
private def m : T Free 1 := .app (k := 1) true (fun i => .var i)
private def idt {D : Ctx} : T D 1 := .var 0
private def constantTerm {D : Ctx} {n : ℕ} : T D n → Prop
| .a => True
| .var _ => False
| .app _ f => ∀ i, constantTerm (f i)
private theorem plugC {D : Ctx} {k n} (v : Fin k → T D n) (h : ∀ i, constantTerm (v i)) : ∀ t : T D k, constantTerm (plug v t)
| .a => trivial
| .var i => h i
| .app _ f => fun i => plugC v h (f i)
private theorem instC {D E : Ctx} (s : Sub E D) {n} : ∀ t : T D n, constantTerm t → constantTerm (inst s t)
| .a, _ => trivial
| .var _, h => False.elim h
| .app _ f, h => plugC _ (fun i => instC s (f i) (h i)) _
private theorem dich {D : Ctx} (v : T D 0) (hv : v ≠ .a) : ∀ t : T D 1, plug (fun _ => v) t = plug (fun _ => .a) t → constantTerm t
| .a, _ => trivial
| .var _, h => False.elim (hv h)
| .app _ f, h => by
  simp only [plug, T.app.injEq, heq_eq_eq, true_and, and_self, eq_self] at h
  exact fun i => dich v hv (f i) (congrFun h i)
private theorem qcase {D : Ctx} : ∀ q : T D 1, plug (n := 0) (fun _ => .a) q = .a → ∀ (s : Sub Free D), inst s q ≠ m
| .a, _, _ => by intro h; cases h
| .var _, _, _ => by intro h; cases h
| .app _ _, h, _ => by cases h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405621.main) := by
  intro H
  let x : Pair Free := ⟨.a, idt⟩
  let z : Pair Free := ⟨.a, m⟩
  let w : Pair Free := ⟨m, idt⟩
  obtain ⟨E,r,hr,_,hu⟩ := H Free x rfl
  obtain ⟨s,_,hs⟩ := hu Free z rfl ⟨fun k _ => if h : k = 1 then .var ⟨0, by omega⟩ else .a, rfl, rfl⟩
  obtain ⟨t,ht,_⟩ := hu Free w rfl ⟨fun _ _ => .a, rfl, rfl⟩
  by_cases h : plug (n := 0) (fun _ => .a) r.q = .a
  · exact qcase r.q h s hs
  · have hc := instC t r.p (dich _ h r.p hr)
    rw [ht] at hc
    exact hc 0
