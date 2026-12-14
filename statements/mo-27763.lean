import Mathlib
/-! # Subrandom walkers
https://mathoverflow.net/questions/27763

A studied variant is the one-dimensional rotor-router of Cooper and Spencer,
*Simulating a Random Walk with Constant Error*. The connection is pathwise:
route individual chips alternately, with either a refreshed initial direction
at every site and time (the question) or the persistent next direction (the
rotor-router). These realize the same balanced-split rule, differing only in
how the tie is broken. Quantification over flip arrays includes every outcome
of the independent coins.
-/
namespace OMA.S_mo_27763
abbrev Conf := ℤ → ℕ
abbrev Dir := ℤ → Bool
/-- Counts (left,right) and next rotor after dispatching chips one at a time. -/
def dispatch : ℕ → Bool → ℕ × ℕ × Bool
  | 0,b => (0,0,b)
  | k+1,b => let (l,r,e) := dispatch k (!b); (l + (if b then 0 else 1), r + (if b then 1 else 0), e)
/-- In fresh mode each round reads a new row of the space-time flip array. -/
def routed (fresh : Bool) (coin : ℕ → Dir) (c : Conf) (d : Dir) : ℕ → Conf × Dir
  | 0 => (c,d)
  | t+1 => let (p,q) := routed fresh coin c d t
           let out := fun n => dispatch (p n) (if fresh then coin t n else q n)
           ((fun n => (out (n-1)).2.1 + (out (n+1)).1), fun n => (out n).2.2)
/-- Bulk update: each neighbour gets half, with an odd remainder to the chosen side. -/
def split (fresh : Bool) (coin : ℕ → Dir) (c : Conf) (d : Dir) : ℕ → Conf × Dir
  | 0 => (c,d)
  | t+1 => let (p,q) := split fresh coin c d t
           let b := fun n => if fresh then coin t n else q n
           ((fun n => (p (n-1)/2 + (if b (n-1) then p (n-1)%2 else 0)) + (p (n+1)/2 + (if b (n+1) then 0 else p (n+1)%2))), fun n => if p n % 2 = 0 then b n else !(b n))
theorem main : ∀ (fresh : Bool) (coin : ℕ → Dir) (c : Conf) (d : Dir) (t : ℕ), routed fresh coin c d t = split fresh coin c d t := by sorry
end OMA.S_mo_27763
