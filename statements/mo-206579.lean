import Mathlib
/-! # How do you use the bits you get back from Bits Back Coding?
https://mathoverflow.net/questions/206579

Exact binary instantaneous-code model (dyadic symbol probabilities).
A sampler reads a Q-codeword from the current stack; failure denotes
insufficient seed bits. Model-code words are prepended for transmission.
-/
namespace OMA.S_mo_206579
abbrev Bits := List Bool
structure Code (A : Type) where
  word : A → Bits
  read : Bits → Option (A × Bits)
  undo : ∀ a s, read (word a ++ s) = some (a,s)
  sound : ∀ s a t, read s = some (a,t) → s = word a ++ t
variable {X Z : Type}
structure Model (X Z : Type) where
  prior : Code Z
  obs : Z → Code X
  post : X → Code Z

def pack (m : Model X Z) (s : Bits) : List X → Option (Bits × ℕ × ℕ)
  | [] => some (s,0,0)
  | x :: xs => do
    let (z,t) ← (m.post x).read s
    let p := m.prior.word z
    let l := (m.obs z).word x
    let (out,g,r) ← pack m (p ++ (l ++ t)) xs
    return (out,p.length + l.length + g,((m.post x).word z).length + r)

def unpack (m : Model X Z) (s : Bits) : ℕ → Option (List X × Bits)
  | 0 => some ([],s)
  | n+1 => do
    let (z,t) ← m.prior.read s
    let (x,u) ← (m.obs z).read t
    let (xs,v) ← unpack m ((m.post x).word z ++ u) n
    return (xs ++ [x],v)

theorem main : ∀ {X Z : Type} (m : Model X Z) (xs : List X) (seed out : Bits) (gross recycled : ℕ),
    pack m seed xs = some (out,gross,recycled) →
    unpack m out xs.length = some (xs,seed) ∧ out.length + recycled = seed.length + gross := by sorry
end OMA.S_mo_206579
