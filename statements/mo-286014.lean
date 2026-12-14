import Mathlib

/-! Source: https://mathoverflow.net/questions/286014 -/

namespace OMA.S_mo_286014

inductive Word (ι : Type) where
  | var : ι → Word ι
  | meet : Word ι → Word ι → Word ι
  | join : Word ι → Word ι → Word ι

def Word.eval {ι L : Type} [Lattice L] (v : ι → L) : Word ι → L
  | .var i => v i
  | .meet s t => s.eval v ⊓ t.eval v
  | .join s t => s.eval v ⊔ t.eval v

def Word.substitute {ι κ : Type} (v : ι → Word κ) : Word ι → Word κ
  | .var i => v i
  | .meet s t => .meet (s.substitute v) (t.substitute v)
  | .join s t => .join (s.substitute v) (t.substitute v)

def BoundedVar (n : ℕ) := Option (Option (Fin n))

def boundedVal {L : Type} [Lattice L] [BoundedOrder L] {n : ℕ}
    (v : Fin n → L) : BoundedVar n → L
  | none => ⊥
  | some none => ⊤
  | some (some i) => v i

def Consequence (n : ℕ) (rels : List (Word (BoundedVar n) × Word (BoundedVar n)))
    (s t : Word (BoundedVar n)) : Prop :=
  ∀ (L : Type) [Lattice L] (v : BoundedVar n → L),
    (∀ p ∈ rels, p.1.eval v = p.2.eval v) → s.eval v = t.eval v

def BoundedConsequence (n : ℕ) (rels : List (Word (BoundedVar n) × Word (BoundedVar n)))
    (s t : Word (BoundedVar n)) : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (v : Fin n → L),
    (∀ p ∈ rels, p.1.eval (boundedVal v) = p.2.eval (boundedVal v)) →
      s.eval (boundedVal v) = t.eval (boundedVal v)

def clamp {n : ℕ} : BoundedVar n → Word (BoundedVar n)
  | none => .meet (.var none) (.var (some none))
  | some none => .join (.var none) (.var (some none))
  | some (some i) => .join (.meet (.var none) (.var (some none)))
      (.meet (.var (some (some i))) (.join (.var none) (.var (some none))))

/-- A uniform syntactic reduction from the word problem for finitely presented bounded lattices to the ordinary lattice word problem. -/
theorem main : ∀ n rels (s t : Word (BoundedVar n)),
  BoundedConsequence n rels s t ↔
    Consequence n (rels.map fun p => (p.1.substitute clamp, p.2.substitute clamp))
      (s.substitute clamp) (t.substitute clamp) := by sorry

end OMA.S_mo_286014
