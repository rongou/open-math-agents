import Mathlib

/-!
# Internal language of the Sierpiński topos
Source: https://mathoverflow.net/questions/424346

The two stages of a context in the arrow topos are its domain and codomain.
The first stage restricts to the second. The theorem gives the logical
operations by their universal properties on predicates of arbitrary contexts,
and gives power types by classification of predicates with parameters.
-/
namespace OMA.S_mo_424346
universe u

structure Obj where
  A : Type u
  B : Type u
  r : A → B

structure Hom (X Y : Obj.{u}) where
  a : X.A → Y.A
  b : X.B → Y.B
  comm : ∀ x, Y.r (a x) = b (X.r x)

def const (T : Type u) : Obj := ⟨T, T, id⟩
def prod (X Y : Obj.{u}) : Obj.{u} :=
  ⟨X.A × Y.A, X.B × Y.B, fun z => (X.r z.1, Y.r z.2)⟩
def proj (C X : Obj.{u}) : Hom (prod C X) C := ⟨Prod.fst, Prod.fst, fun _ => rfl⟩
def times {C D : Obj.{u}} (g : Hom C D) (X : Obj.{u}) : Hom (prod C X) (prod D X) :=
  ⟨fun z => (g.a z.1, z.2), fun z => (g.b z.1, z.2), fun z => by
    change (D.r (g.a z.1), X.r z.2) = (g.b (C.r z.1), X.r z.2)
    rw [g.comm]⟩

/-- The compatible subsets of a context, i.e. a subobject. -/
structure Pred (C : Obj.{u}) where
  a : C.A → Prop
  b : C.B → Prop
  closed : ∀ c, a c → b (C.r c)

def Entails {C : Obj.{u}} (P Q : Pred C) : Prop :=
  (∀ c, P.a c → Q.a c) ∧ (∀ c, P.b c → Q.b c)
instance {C : Obj.{u}} : LE (Pred C) := ⟨Entails⟩

def pull {C D : Obj.{u}} (g : Hom C D) (P : Pred D) : Pred C :=
  ⟨fun c => P.a (g.a c), fun c => P.b (g.b c), fun c h => g.comm c ▸ P.closed _ h⟩
def truth (C : Obj.{u}) : Pred C := ⟨fun _ => True, fun _ => True, fun _ _ => trivial⟩
def falsity (C : Obj.{u}) : Pred C := ⟨fun _ => False, fun _ => False, fun _ h => h⟩
def conj {C : Obj.{u}} (P Q : Pred C) : Pred C :=
  ⟨fun c => P.a c ∧ Q.a c, fun c => P.b c ∧ Q.b c,
    fun c h => ⟨P.closed c h.1, Q.closed c h.2⟩⟩
def disj {C : Obj.{u}} (P Q : Pred C) : Pred C :=
  ⟨fun c => P.a c ∨ Q.a c, fun c => P.b c ∨ Q.b c,
    fun c h => h.elim (fun hp => Or.inl (P.closed c hp)) (fun hq => Or.inr (Q.closed c hq))⟩
def impl {C : Obj.{u}} (P Q : Pred C) : Pred C :=
  ⟨fun c => (P.a c → Q.a c) ∧ (P.b (C.r c) → Q.b (C.r c)),
    fun c => P.b c → Q.b c, fun _ h => h.2⟩
def ex {C X : Obj.{u}} (P : Pred (prod C X)) : Pred C :=
  ⟨fun c => ∃ x, P.a (c,x), fun c => ∃ x, P.b (c,x),
    fun c ⟨x,h⟩ => ⟨X.r x, P.closed (c,x) h⟩⟩
def univ {C X : Obj.{u}} (P : Pred (prod C X)) : Pred C :=
  ⟨fun c => (∀ x, P.a (c,x)) ∧ (∀ y, P.b (C.r c,y)),
    fun c => ∀ y, P.b (c,y), fun _ h => h.2⟩
def diagonal (X : Obj.{u}) : Pred (prod X X) :=
  ⟨fun z => z.1 = z.2, fun z => z.1 = z.2, fun _ h => congrArg X.r h⟩

/-- At the first stage a subset of X has data at both stages;
    at the second stage it has data just there. -/
def power (X : Obj.{u}) : Obj.{u} := ⟨Pred X, X.B → Prop, Pred.b⟩
def mem (X : Obj.{u}) : Pred (prod (power X) X) :=
  ⟨fun z => z.1.a z.2, fun z => z.1 z.2, fun z => z.1.closed z.2⟩

/-- Higher-order intuitionistic logic in all arrow contexts, including
    quantification over arbitrary arrow types and power types.
    The final clause records the constant-arrow adjunctions. -/
theorem main :
    (∀ (C : Obj.{u}) (P Q R : Pred C),
      falsity C ≤ P ∧ P ≤ truth C ∧
      (R ≤ conj P Q ↔ R ≤ P ∧ R ≤ Q) ∧
      (disj P Q ≤ R ↔ P ≤ R ∧ Q ≤ R) ∧
      (conj R P ≤ Q ↔ R ≤ impl P Q)) ∧
    (∀ (C X : Obj.{u}) (P : Pred (prod C X)) (Q : Pred C),
      (ex P ≤ Q ↔ P ≤ pull (proj C X) Q) ∧
      (pull (proj C X) Q ≤ P ↔ Q ≤ univ P)) ∧
    (∀ (C D X : Obj.{u}) (g : Hom C D) (P : Pred (prod D X)),
      pull g (ex P) = ex (pull (times g X) P) ∧
      pull g (univ P) = univ (pull (times g X) P)) ∧
    (∀ (X : Obj.{u}) (P : Pred (prod X X)), diagonal X ≤ P ↔
      (∀ x, P.a (x,x)) ∧ (∀ x, P.b (x,x))) ∧
    (∀ (C X : Obj.{u}) (P : Pred (prod C X)),
      ∃! g : Hom C (power X), pull (times g X) (mem X) = P) ∧
    (∀ (X : Obj.{u}) (T : Type u),
      (∃ e : Hom X (const T) ≃ (X.B → T), ∀ g, e g = g.b) ∧
      (∃ e : Hom (const T) X ≃ (T → X.A), ∀ g, e g = g.a)) := by
  sorry
end OMA.S_mo_424346
