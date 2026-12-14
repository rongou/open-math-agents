import Mathlib

/-!
# An adelic Fourier proof of Gallagher’s zero–one law

On the circle, take the points lying within radius δ(n) of a point of
exact order n for infinitely many positive n. For arbitrary real radii
this set has zero or full measure.

Write the frequency of a circle character as a diagonal integer k in the
product of all p-adic integer rings. Invariance under translation by
1/p^e forces every surviving frequency to have zero residue modulo p^e.
For one fixed prime and all e this kills k. For all primes already e=1
kills k. The latter assertion uses the diagonal embedding: the adele
with p-th coordinate p has zero first residue everywhere and is nonzero.

The local condition gives ergodicity of x ↦ px+b, since after e iterations
the map identifies x and x+1/p^e. The global condition handles the
square-divisible denominators. Parseval applied to an indicator gives
the zero–one conclusion. The rational grids of primitive prime-power
order also show that infinitely many radii bounded below by a positive
constant cover the entire circle in the limsup.

The denominator subdivision and thickening argument follow Gallagher
and Oliver Nash’s formalization in mathlib. We use mathlib’s thickening,
finite-order point and Fourier theorems. The spectral and residue
argument supplies both ergodic steps in this proof.

Source: https://mathoverflow.net/questions/440050/is-there-an-adelic-proof-of-gallaghers-ergodic-theorem
Mathlib: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/WellApproximable.lean
-/

noncomputable section
open AddCircle MeasureTheory MeasureTheory.Measure Filter Set Metric Function
open scoped Topology Pointwise
namespace OMA.S_mo_440050

section
local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev IntegralAdeles := (p : Nat.Primes) → ℤ_[p.val]

def diagonal (k : ℤ) : IntegralAdeles := fun _ => k

def residue (p : Nat.Primes) (n : ℕ) (a : IntegralAdeles) : ZMod (p.val^n) :=
  PadicInt.toZModPow n (a p)
end



section


def shift (p : Nat.Primes) (e : ℕ) : UnitAddCircle :=
  (((1:ℝ)/(p.val^e:ℕ):ℝ):UnitAddCircle)
end

section


abbrev unitHaar : Measure UnitAddCircle := haarAddCircle

def eventFunction (s : Set UnitAddCircle) : UnitAddCircle → ℂ := s.indicator (fun _ => 1)
end

section


def affine (p : Nat.Primes) (b x : UnitAddCircle) := p.val • x + b
end





section
local instance primeFull (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem main :
    (∀ δ : ℕ → ℝ, (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle δ) ∨
      ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle δ) ∧
    (∀ p : Nat.Primes, ∀ b : UnitAddCircle, Ergodic (affine p b) volume) ∧
    (∀ (s : Set UnitAddCircle), MeasurableSet s →
      (∀ p : Nat.Primes, ∀ᵐ x ∂unitHaar, eventFunction s (shift p 1+x) = eventFunction s x) →
      unitHaar s=0 ∨ unitHaar s=1) ∧
    (∀ (f : UnitAddCircle → ℂ) (p : Nat.Primes) (e : ℕ),
      (∀ᵐ x ∂unitHaar, f (shift p e+x) = f x) →
      ∀ k : ℤ, fourierCoeff f k ≠ 0 → residue p e (diagonal k) = 0) ∧
    (∀ (k : ℤ) (p : Nat.Primes), (∀ e : ℕ, residue p e (diagonal k)=0) ↔ k=0) ∧
    (∀ k : ℤ, (∀ p : Nat.Primes, residue p 1 (diagonal k)=0) ↔ k=0) ∧
    (∀ (p : Nat.Primes) (a : IntegralAdeles), (∀ e : ℕ, residue p e a=0) ↔ a p=0) ∧
    (∃ a : IntegralAdeles, a ≠ 0 ∧ ∀ p : Nat.Primes, residue p 1 a=0) := by
  sorry
end

end OMA.S_mo_440050
