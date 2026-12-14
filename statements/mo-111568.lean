import Mathlib

/-!
# Minimum-entropy coding of a circular binary Gibbs field

Alin asks for a bijective encoding of the Gibbs field that minimizes the sum
of the individual output-bit entropies. The number of adjacent pairs of
ones orders the source words by decreasing probability for every positive
temperature. The first identity recovers both neighbor terms of the question.

For each ternary matrix and binary right hand side, form an integer vector
from its column-replacement determinants. Pair source words and output words
by their ranks in the energy and integer-score orders. The finite scan picks
a minimum-entropy code from these permutations. There are at most
2^n times 3^(n*n) candidate permutations, independently of temperature.
If the single-edge Gibbs factor is rational, an alternative construction
compares products of integer powers and also attains the global minimum.

Original question by Alin, MathOverflow, 2012
https://mathoverflow.net/questions/111568/
-/

open scoped BigOperators Classical Matrix
noncomputable section
namespace OMA.S_mo_111568

abbrev Word (n : ℕ) := Fin n → Fin 2

abbrev Pattern (n : ℕ) := (Fin n → Fin n → Fin 3) × (Fin n → Fin 2)

def intMatrix {n : ℕ} (p : Pattern n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((p.1 i j).val : ℤ) - 1

def rhs {n : ℕ} (p : Pattern n) (i : Fin n) : ℤ := (p.2 i).val

def weights {n : ℕ} (p : Pattern n) (i : Fin n) : ℤ :=
  (intMatrix p).det * ((intMatrix p).updateCol i (rhs p)).det

def intScore {n : ℕ} (p : Pattern n) (w : Word n) : ℤ :=
  ∑ i, (w i).val * weights p i

def marginal {n : ℕ} (P : Word n → ℝ) (f : Equiv.Perm (Word n)) (i : Fin n) : ℝ :=
  ∑ x, P x * ((f x i).val : ℝ)

def totalEntropy {n : ℕ} (P : Word n → ℝ) (f : Equiv.Perm (Word n)) : ℝ :=
  ∑ i, Real.binEntropy (marginal P f i)

def sortedWords {n : ℕ} {α : Type*} [LinearOrder α] (key : Word n → α) : Fin (2^n) ≃ Word n :=
  (Tuple.sort (key ∘ finFunctionFinEquiv.symm)).trans finFunctionFinEquiv.symm

def energy {n : ℕ} (w : Word n) : ℕ :=
  ∑ i, (w i).val * (w (finRotate n i)).val

def rawMass {n : ℕ} (T : ℝ) (w : Word n) : ℝ := Real.exp (-(2*(energy w : ℝ))/T)

def partition (n : ℕ) (T : ℝ) : ℝ := ∑ w : Word n, rawMass T w

def gibbs (n : ℕ) (T : ℝ) (w : Word n) : ℝ := rawMass T w / partition n T

def assignment {n : ℕ} (p : Pattern n) : Equiv.Perm (Word n) :=
  (sortedWords (@energy n)).symm.trans (sortedWords (intScore p))

def patterns (n : ℕ) : List (Pattern n) :=
  (List.ofFn fun u : Fin ((3^n)^n) => fun i : Fin n =>
    (finFunctionFinEquiv.symm ((finFunctionFinEquiv.symm u : Fin n → Fin (3^n)) i) : Fin n → Fin 3)).flatMap
    fun a => List.ofFn fun b : Fin (2^n) => (a,(finFunctionFinEquiv.symm b : Word n))

def pick {α β : Type*} [LinearOrder β] (cost : α → β) (a b : α) : α := if cost a ≤ cost b then a else b

def scan {α β : Type*} [LinearOrder β] (cost : α → β) (a : α) (l : List α) : α := l.foldl (pick cost) a

def optimalCode (n : ℕ) (T : ℝ) : Equiv.Perm (Word n) :=
  assignment (scan (fun p => totalEntropy (gibbs n T) (assignment p))
    ((fun _ _ => 0), fun _ => 0) (patterns n))

def countFactor (D s : ℕ) : ℕ := s^s * (D-s)^(D-s)

def countProduct {n : ℕ} (D : ℕ) (s : Fin n → ℕ) : ℕ := ∏ i, countFactor D (s i)

def massTicks {n : ℕ} (a b : ℕ) (w : Word n) : ℕ := a^(energy w) * b^(n-energy w)

def denominator (n a b : ℕ) : ℕ := ∑ w : Word n, massTicks a b w

def numerator {n : ℕ} (a b : ℕ) (f : Equiv.Perm (Word n)) (i : Fin n) : ℕ :=
  ∑ w, massTicks a b w * (f w i).val

def integerCode (n a b : ℕ) : Equiv.Perm (Word n) :=
  assignment (scan (fun p => -(countProduct (denominator n a b) (numerator a b (assignment p)) : ℤ))
    ((fun _ _ => 0),fun _ => 0) (patterns n))

theorem main :
    (∀ {n : ℕ} (w : Word n),
      (∑ i, ((w i).val*(w (finRotate n i)).val + (w i).val*(w ((finRotate n).symm i)).val)) = 2*energy w) ∧
    (∀ n : ℕ, (patterns n).length = 2^n * 3^(n*n)) ∧
    (∀ (n : ℕ) (T : ℝ), 0 < T → ∀ f : Equiv.Perm (Word n),
      totalEntropy (gibbs n T) (optimalCode n T) ≤ totalEntropy (gibbs n T) f) ∧
    ∀ (n a b : ℕ) (T : ℝ), 0 < T → 0 < a → 0 < b → Real.exp (-2/T) = (a:ℝ)/b →
      ∀ f : Equiv.Perm (Word n),
        totalEntropy (gibbs n T) (integerCode n a b) ≤ totalEntropy (gibbs n T) f := by
  sorry

end OMA.S_mo_111568
