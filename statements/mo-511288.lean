import Mathlib

/-!
# Vanishing entries in the character table of the symmetric group

Source: https://mathoverflow.net/questions/511288 (Jayanta Barman)
Credit: @Eloitor

The post asks for a stronger sufficient condition and how many zeros can be explained.
We extend Stanley's hook test by the sign twist for self-conjugate partitions. For
example, the self-conjugate shape (3,1,1) on cycle type (2,1,1,1) passes the extra
test but does not trigger Stanley's inequality.

For the proportion question we use the precise conjecture discussed in the paper
linked in the comments. Miller and Scheinerman, arXiv:2310.07500, §2.2.5, Conjecture 2,
predict that even the largest-part core test explains asymptotically all zeros.
The denominator matters. Among *all entries* its share is asymptotic to 2 / log n,
as proved by Peluse and Soundararajan, arXiv:2603.28510, Theorem 1. Its share among
*zero entries* tending to one is the conjectural part.
-/

namespace OMA.S_mo_511288

open Filter MvPolynomial

variable {n : ℕ}

/-- Row lengths in decreasing order, indexed from zero and padded with zeros. -/
def row (p : Nat.Partition n) (i : ℕ) : ℕ :=
  (p.parts.sort (· ≥ ·))[i]?.getD 0

/-- Height of column j, also indexed from zero. -/
def col (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun r => j < r)).card

/-- Frobenius character formula. Take the coefficient with exponents λ + (n-1,...,0)
in the Vandermonde times one power sum for each cycle, retaining repeated parts. -/
noncomputable def chi (p q : Nat.Partition n) : ℤ :=
  let delta : MvPolynomial (Fin n) ℤ :=
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X i - X j)
  let powerSum : ℕ → MvPolynomial (Fin n) ℤ := fun k => ∑ i : Fin n, X i ^ k
  let exponent : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => row p i.val + (n - 1 - i.val))
  coeff exponent (delta * (q.parts.map powerSum).prod)

/-- H_t counts cells with hook length divisible by t. Each hook includes the cell once. -/
def hookCount (p : Nat.Partition n) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((Finset.range (row p i)).filter fun j =>
    t ∣ (row p i - (j + 1)) + (col p j - (i + 1)) + 1).card

/-- Type I. The shape is a t-core for the largest part t of the cycle type. -/
def typeI (p q : Nat.Partition n) : Prop :=
  ∃ t ∈ q.parts, (∀ k ∈ q.parts, k ≤ t) ∧ hookCount p t = 0

/-- Stanley's type III criterion, in the form of (1) in arXiv:2603.28510
after multiplying both sides by t. -/
def stanley (p q : Nat.Partition n) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t * hookCount p t < (q.parts.filter (fun k => t ∣ k)).sum

/-- Transposing the shape twists the character by sign. A permutation of cycle
type q has sign (-1)^(n - number of cycles), counting fixed points as cycles. -/
def detected (p q : Nat.Partition n) : Prop :=
  stanley p q ∨ ((∀ i : Fin n, row p i.val = col p i.val) ∧ Odd (n - q.parts.card))

/-- Each ordered pair of partitions contributes once, irrespective of class size. -/
noncomputable def countEntries (n : ℕ) (test : Nat.Partition n → Nat.Partition n → Prop) : ℕ :=
  Nat.card {a : Nat.Partition n × Nat.Partition n // test a.1 a.2}

theorem main :
    (∀ (n : ℕ) (p q : Nat.Partition n), typeI p q → stanley p q) ∧
    (∀ (n : ℕ) (p q : Nat.Partition n), detected p q → chi p q = 0) ∧
    (∃ (n : ℕ) (p q : Nat.Partition n), detected p q ∧ ¬ stanley p q) ∧
    Tendsto (fun n : ℕ =>
      (countEntries n typeI : ℝ) * Real.log n / (Fintype.card (Nat.Partition n) : ℝ) ^ 2)
      atTop (nhds 2) ∧
    Tendsto (fun n : ℕ =>
      (countEntries n typeI : ℝ) / (countEntries n (fun p q => chi p q = 0) : ℝ))
      atTop (nhds 1) := by
  sorry

end OMA.S_mo_511288
