import Mathlib
/-! # What are the finite quotients of the braid group?
https://mathoverflow.net/questions/463703 -/
namespace OMA.S_mo_463703

/-- A finite target with its ordered images of the Artin generators is a quotient
when the braid relations hold and those images generate. -/
def ArtinOnto {n : ℕ} {G : Type} [Group G] (s : Fin (n-1) → G) : Prop :=
  Subgroup.closure (Set.range s) = ⊤ ∧
  (∀ i j, i.val+1 = j.val → s i * s j * s i = s j * s i * s j) ∧
  (∀ i j, i.val+1 < j.val → Commute (s i) (s j))

def PairIdx (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

/-- Indicator column for a basis vector. -/
def b {p : ℕ} (r k : ℕ) : ZMod p := if r = k then 1 else 0

def bur {n p : ℕ} (q : ZMod p) (i : Fin (n-1)) (r k : Fin n) : ZMod p :=
  if k.val = i.val then (1-q)*b r i + q*b r (i.val+1)
  else if k.val = i.val+1 then b r i else b r k

def red {n p : ℕ} (q : ZMod p) (i r k : Fin (n-1)) : ZMod p :=
  if k = i then -q*b r i else b r k + (if k.val+1 = i.val then q else if i.val+1 = k.val then 1 else 0)*b r i

def lk {n p : ℕ} (q t : ZMod p) (i : Fin (n-1)) (r k : PairIdx n) : ZMod p :=
  let a := k.val.1.val
  let c := k.val.2.val
  let e := fun j l => (b r.val.1.val j : ZMod p) * b r.val.2.val l
  if i.val+1 = a then q*e i c + (q^2-q)*e i a + (1-q)*e a c
  else if i.val = a then (if i.val+1 = c then -t*q^2*e a c else e (a+1) c)
  else if i.val+1 = c then q*e a i + (1-q)*e a c - (q^2-q)*t*e i c
  else if i.val = c then e a (c+1) else e a c

/-- A faithful matrix model of the marked quotient, in the specified basis. -/
def Model {n p : ℕ} {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    (s : Fin (n-1) → G) (M : Fin (n-1) → Matrix I I (ZMod p)) : Prop :=
  ∃ f : G →* Matrix I I (ZMod p), Function.Injective f ∧ ∀ i, f (s i) = M i

noncomputable instance (n : ℕ) : Fintype (PairIdx n) := by unfold PairIdx; infer_instance
instance (n : ℕ) : DecidableEq (PairIdx n) := inferInstanceAs (DecidableEq (Subtype _))

theorem main : ∀ (n : ℕ), 2 ≤ n → Even n → ∀ (G : Type) [Group G] [Finite G]
  (s : Fin (n-1) → G), ArtinOnto s → ∃ (p : ℕ) (_ : Nat.Prime p) (q : (ZMod p)ˣ),
  Model s (bur (q : ZMod p)) ∨ Model s (red (q : ZMod p)) ∨
  ∃ t : (ZMod p)ˣ, Model s (lk (n := n) (p := p) (q : ZMod p) (t : ZMod p)) := by sorry
end OMA.S_mo_463703
