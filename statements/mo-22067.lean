import Mathlib

/-!
# Contact maps of self-avoiding lattice walks

Two walks give the same conformation if the same pairs of nonconsecutive
vertex labels occupy neighboring lattice sites. Here n is the number of steps.
The n+1 sites are labeled from zero. The empty contact map counts as one pattern.

The question asks for bounds on the number of contact maps. In every dimension
at least two, projecting onto contacts at separation three gives exactly the
subsets of the possible starting labels that contain no consecutive labels.
Their count gives a Fibonacci lower bound. Counting all step words gives an
upper bound. In dimension one the empty map is the only possibility.

Hooked asked the question at https://mathoverflow.net/questions/22067 .
Douglas S. Stones pointed out the parity constraint in the discussion.
Vendruscolo, Subramanian, Kanter, Domany and Lebowitz established exponential
growth and studied enumeration in "Statistical Properties of Contact Maps"
(1998 preprint), https://arxiv.org/abs/cond-mat/9810285 .
-/
noncomputable section
namespace OMA.S_mo_22067

abbrev Site (d : ℕ) := Fin d → ℤ

def direction (s : Bool) : ℤ := if s then 1 else -1

def unit {d : ℕ} (i : Fin d) (s : Bool) : Site d := fun j => if j=i then direction s else 0

def Near {d : ℕ} (p q : Site d) : Prop := ∃ (i : Fin d) (s : Bool), q=p+unit i s

def IsWalk {d : ℕ} (n : ℕ) (w : ℕ → Site d) : Prop :=
  w 0=0 ∧ Set.InjOn w (Set.Iic n) ∧ ∀ k<n, Near (w k) (w (k+1))

/-- Pairs are zero-based vertex labels. Consecutive pairs along the chain are excluded. -/
def contacts {d : ℕ} (n : ℕ) (w : ℕ → Site d) : Finset (Fin (n+1) × Fin (n+1)) := by
  classical exact Finset.univ.filter fun p => p.1.val+1<p.2.val ∧ Near (w p.1.val) (w p.2.val)

def conformations (n d : ℕ) : Finset (Finset (Fin (n+1) × Fin (n+1))) := by
  classical exact Finset.univ.filter fun s => ∃ w : ℕ → Site d, IsWalk n w ∧ contacts n w=s

/-- Retain precisely the contacts whose labels are three apart. -/
def projection {n : ℕ} (s : Finset (Fin (n+1) × Fin (n+1))) : Finset ℕ :=
  (s.filter fun p => p.2.val=p.1.val+3).image fun p => p.1.val

def independent (m : ℕ) : Finset (Finset ℕ) := by
  classical exact (Finset.range m).powerset.filter fun s => ∀ i∈s, i+1∉s

theorem main :
    (∀ n : ℕ, (conformations n 1).card = 1) ∧
    ∀ n d : ℕ, 2 ≤ d →
      (conformations n d).image projection = independent (n-2) ∧
      ((conformations n d).image projection).card = Nat.fib (n-2+2) ∧
      Nat.fib (n-2+2) ≤ (conformations n d).card ∧
      (conformations n d).card ≤ (2*d)^n ∧
      (n ≤ 4 → (conformations n d).card = Nat.fib (n-2+2)) := by
  sorry

end OMA.S_mo_22067
