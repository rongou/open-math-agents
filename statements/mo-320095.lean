import Mathlib

/-!
# Labelled games as hypersets
Source: https://mathoverflow.net/questions/320095

Small sets are modelled by types in universe zero. H is a larger universe
of objects. We use the solution lemma formulation of anti-foundation for
guarded systems of set expressions with parameters. Labels may be atoms.
The pair operation obeys the usual ordered pair laws, with Kuratowski coding.
-/

namespace OMA.S_mo_320095

structure Sets (H : Type 1) where
  collect : (I : Type) → (I → H) → H
  ext : ∀ {I J : Type} (f : I → H) (g : J → H),
    collect I f = collect J g ↔ Set.range f = Set.range g

variable {H : Type 1} {A X Y : Type}

def two (s : Sets H) (x y : H) := s.collect Bool (fun b => if b then x else y)

def pair (s : Sets H) (x y : H) := two s (two s x x) (two s x y)

inductive Expr (X : Type) (H : Type 1) : Type 1 where
  | var (x : X)
  | param (a : H)
  | node (I : Type) (children : I → Expr X H)

def eval (s : Sets H) (f : X → H) : Expr X H → H
  | .var x => f x
  | .param a => a
  | .node I t => s.collect I (fun i => eval s f (t i))

/-- Each right-hand side must form a set. Recursive references can occur
inside its children, so cycles are allowed but bare variable equations are excluded. -/
def AFA (s : Sets H) : Prop :=
  ∀ (X : Type) (t : X → Expr X H),
    (∀ x, ∃ (I : Type) (children : I → Expr X H), t x = Expr.node I children) →
    ∃! f : X → H, ∀ x, f x = eval s f (t x)

def Bounded (κ : Cardinal) (c : X → Set (A × X)) : Prop :=
  ∀ x, Cardinal.mk ↥(c x) < κ

def push (f : X → Y) (b : Set (A × X)) := Prod.map id f '' b

def Hom (c : X → Set (A × X)) (d : Y → Set (A × Y)) (f : X → Y) : Prop :=
  ∀ x, d (f x) = push f (c x)

def Matches (c : X → Set (A × X)) (d : Y → Set (A × Y))
    (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y → ∀ a,
    (∀ u, (a,u) ∈ c x → ∃ v, (a,v) ∈ d y ∧ R u v) ∧
    (∀ v, (a,v) ∈ d y → ∃ u, (a,u) ∈ c x ∧ R u v)

def encode (s : Sets H) (label : A → H) (f : X → H) (b : Set (A × X)) :=
  s.collect ↥b (fun i => pair s (label i.val.1) (f i.val.2))

/-- Every successor-closed subset containing the root contains all nodes. -/
def AccessibleFrom (c : X → Set (A × X)) (x : X) : Prop :=
  ∀ S : Set X, x ∈ S → (∀ u ∈ S, ∀ a v, (a,v) ∈ c u → v ∈ S) → ∀ v, v ∈ S

def Minimal (c : X → Set (A × X)) (x : X) : Prop :=
  AccessibleFrom c x ∧ ∀ R, Matches c c R → ∀ u v, R u v → u = v

/-- The game carrier and the entire bounded powerset have identical extensions
in the hyperset universe. The displayed structure map acts as identity there.
The last clause characterizes pointed games across arbitrary state spaces. -/
theorem main : ∀ (H : Type 1) (s : Sets H), AFA s →
    ∀ (A : Type) (label : A → H), Function.Injective label →
    ∀ κ : Cardinal, ∃ (G : Type) (e : G → H) (d : G → Set (A × G)),
    Function.Injective e ∧ Bounded κ d ∧
    (∀ g, e g = encode s label e (d g)) ∧
    (∀ b : Set (A × G), Cardinal.mk ↥b < κ → ∃! g, d g = b) ∧
    (∀ (X : Type) (c : X → Set (A × X)), Bounded κ c → ∃! f, Hom c d f) ∧
    (Set.range e = {z | ∃ b : Set (A × G), Cardinal.mk ↥b < κ ∧ encode s label e b = z}) ∧
    (∀ g, ∃ (X : Type) (c : X → Set (A × X)) (x : X) (f : X → G),
      Bounded κ c ∧ Hom c d f ∧ f x = g ∧ Minimal c x) ∧
    (∀ (X Y : Type) (c : X → Set (A × X)) (c' : Y → Set (A × Y))
      (f : X → G) (h : Y → G), Hom c d f → Hom c' d h →
      ∀ x y, f x = h y ↔ ∃ R, Matches c c' R ∧ R x y) := by sorry

end OMA.S_mo_320095
