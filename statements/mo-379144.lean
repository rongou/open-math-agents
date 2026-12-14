import Mathlib

/-! # Is the secondary Euler characteristic a categorical trace?
https://mathoverflow.net/questions/379144

Use homogeneous bases for the finite graded cohomology. `I` enumerates the
basis vectors, with degrees `deg`. Tensor coordinates are indexed by pairs;
the dual basis vector to `i` has degree `-deg i`. The four maps below are the
coevaluation, the weighted endomorphism tensored with the identity, the
Koszul symmetry, and evaluation. Arbitrary integral weights include the
identity weight function for the secondary characteristic and binomial
weights for the higher characteristics. -/
namespace OMA.S_mo_379144

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I]

def cup (x : K) : I × I → K := fun p => if p.1 = p.2 then x else 0

def onFirst (deg w : ℤ → ℤ) := w ∘ deg

def weighted (deg : I → ℤ) (w : ℤ → ℤ) (v : I × I → K) : I × I → K :=
  fun p => (w (deg p.1) : K) * v p

def sign (n : ℤ) : ℤ := if Even n then 1 else -1

def braid (deg : I → ℤ) (v : I × I → K) : I × I → K :=
  fun p => (sign ((-deg p.1) * deg p.2) : K) * v (p.2,p.1)

def cap (v : I × I → K) : K := ∑ i, v (i,i)

/-- In each degree `n` take `b n` basis vectors (the Betti number).
The cup–endomorphism–braiding–cap composite acts on the tensor unit by
multiplication by the integral weighted Euler number, mapped to the field.
In particular `K = ℚ` retains the exact integer. -/
theorem main : ∀ (K : Type*) [Field K] (S : Finset ℤ) (b : ℤ → ℕ) (w : ℤ → ℤ) (x : K),
  let I := (n : ↥S) × Fin (b n)
  let deg : I → ℤ := fun i => i.1.val
  cap K I (braid K I deg (weighted K I deg w (cup K I x))) =
    ((∑ n ∈ S, sign n * w n * (b n : ℤ) : ℤ) : K) * x := by sorry

end OMA.S_mo_379144
