import Mathlib

/-!
# Cochains on Eilenberg–Mac Lane spaces

Source: https://mathoverflow.net/questions/48138 (Jacob Lurie, including the last comment)
Credit: @Eloitor

We state the direct problem in the last two sentences. Fix a prime p, a
commutative ring k with p = 0 in k, and n ≥ 1. Let R be the homotopy pushout
of the free E∞ k-algebra on x in degree -n along x ↦ x - P⁰(x) and the
augmentation. Show directly that π₀ R = k via the
unit and πᵢ R = 0 for i > 0. The requested proof must avoid computing the
other homotopy groups of R. As a condition on the proof this requires human
review. In particular one should not invoke Mandell's identification of R
with cochains on K(ℤ/p,n). See Lurie, DAG XIII, Thm. 2.2.17 and Rmk. 2.2.18.
Lurie's last comment treats n = 0 separately as the start of the induction.
In that case K(ℤ/p,0) is discrete and its degree-zero cohomology is k^p.

We use the normalized Barratt–Eccles chain operad. Resolve the augmentation
by adjoining a cell whose boundary is the free generator. Pushing this free
cell attachment out along Artin–Schreier gives the quasi-free model of R on
x and y with |y| = 1 - n, dx = 0 and dy = x - P⁰(x). This is the construction
of Bₙ in §6 of Mandell, E∞ algebras and p-adic homotopy theory, in homological
grading and over k. The operation on the generator is defined over the prime
field, so the same cell attachment works by extension of scalars.

In arity r the underlying graded module consists of normalized chains on EΣᵣ
tensored over k[Σᵣ] with the r-fold tensor power of k{x,y}. A basis cell
records a simplex and its input letters. Arity zero splits off as k, since
dy has no constant term. Thus both requests together say exactly
that every cycle of nonnegative degree in the positive-arity summand bounds.
The statement only uses the two adjacent differentials at each such degree.

For the cyclic resolution, normalization of P⁰ and explicit simplices see
Kaufmann and Medina-Mardones, Cochain level May–Steenrod operations,
Defs. 5.4–5.6, 6.1 and Thm. 6.2, https://doi.org/10.1515/forum-2020-0296.
-/

namespace OMA.S_mo_48138

noncomputable section

/-- Each row lists the input labels in order. A word of d+1 rows is a d-simplex. -/
abbrev Word := List (List ℕ)

/-- Letters false and true are x and y, respectively. -/
abbrev Cell := List Bool × Word

abbrev Chains (k : Type*) [CommRing k] := Cell →₀ k

def nondegenerate (w : Word) : Bool :=
  (w.zip w.tail).all fun pair => pair.1 != pair.2

/-- In the diagonal symmetric group coinvariants, each orbit has just one
representative with identity first row. No arity-zero cells are included. -/
def isBasisCell (c : Cell) : Prop :=
  c.1 ≠ [] ∧ c.2.head? = some (List.range c.1.length) ∧
  (∀ row ∈ c.2, row.Perm (List.range c.1.length)) ∧ nondegenerate c.2 = true

def dim (w : Word) : ℕ := w.length - 1

def degree (n : ℕ) (c : Cell) : ℤ :=
  (dim c.2 : ℤ) + (c.1.count true : ℤ) - (n : ℤ) * c.1.length

variable {k : Type*} [CommRing k]

def inDegree (n : ℕ) (i : ℤ) (z : Chains k) : Prop :=
  ∀ c ∈ z.support, isBasisCell c ∧ degree n c = i

/-- Parity of a letter in the homological grading. -/
def parity (n : ℕ) (a : Bool) : ℕ := (n + a.toNat) % 2

def oddBefore (n : ℕ) (xs : List Bool) (j : ℕ) : ℕ :=
  ((xs.take j).map (parity n)).sum

/-- Count inversions involving two odd letters. -/
def koszul (n : ℕ) (xs : List Bool) (row : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range row.length, ∑ j ∈ Finset.range row.length,
    let a := row[i]?.getD 0
    let b := row[j]?.getD 0
    if i < j ∧ b < a then
      parity n (xs[a]?.getD false) * parity n (xs[b]?.getD false)
    else 0

/-- Discard degenerate simplices and put the first row back in standard order,
permuting the tensor factors with their Koszul sign. -/
def basis (n : ℕ) (xs : List Bool) (w : Word) : Chains k :=
  match w with
  | [] => 0
  | first :: rest =>
    if nondegenerate (first :: rest) then
      Finsupp.single (first.map fun j => xs[j]?.getD false,
        (first :: rest).map fun row => row.map fun j => first.idxOf j)
        ((-1 : k) ^ koszul n xs first)
    else 0

/-- Cyclically relabel the identity vertex. -/
def rotation (p j : ℕ) : List ℕ :=
  (List.range p).map fun i => (i + j) % p

/-- Summand of the comparison from the periodic cyclic resolution in degree d.
The initial rows are 1 for even d and 1,ρ for odd d. -/
def mayWord (p d : ℕ) (r : Fin (d / 2) → Fin p) : Word :=
  (if d % 2 = 0 then [rotation p 0] else [rotation p 0, rotation p 1]) ++
    (List.finRange (d / 2)).flatMap fun i =>
      [rotation p (r i).val, rotation p ((r i).val + 1)]

/-- May's ν(-n) for odd p, using Fermat inversion in the prime subfield. -/
def factor (p n : ℕ) : k :=
  let m := (p - 1) / 2
  if p = 2 then 1 else
    (-1 : k) ^ (n * (n + 1) * m / 2) * ((m.factorial : k) ^ (p - 2)) ^ n

/-- Partial composition at label j in the permutation operad. -/
def insertRow (j p : ℕ) (outer inner : List ℕ) : List ℕ :=
  outer.flatMap fun i =>
    if i < j then [i]
    else if i = j then inner.map fun b => j + b
    else [i + p - 1]

/-- A shuffle path takes a true step in the outer factor. -/
def steps {l : ℕ} (s : Fin l → Bool) (t : ℕ) : ℕ :=
  ∑ i : Fin l, if i.val < t ∧ s i = true then 1 else 0

def inversions {l : ℕ} (s : Fin l → Bool) : ℕ :=
  ∑ i : Fin l, ∑ j : Fin l, if i < j ∧ s i = false ∧ s j = true then 1 else 0

/-- The Eilenberg–Zilber shuffle followed by pointwise operad composition. -/
def compose (n j p : ℕ) (xs : List Bool) (outer inner : Word) : Chains k :=
  let l := dim outer + dim inner
  ∑ s : Fin l → Bool,
    if steps s l = dim outer then
      let w := (List.range (l + 1)).map fun t =>
        let a := steps s t
        insertRow j p (outer[a]?.getD []) (inner[t - a]?.getD [])
      (-1 : k) ^ inversions s • basis n xs w
    else 0

/-- Insert the p-fold operation in place of y. Its operad degree is d,
so it passes the preceding inputs with sign (-1)^(d times their degree). -/
def insertPower (p n j : ℕ) (xs : List Bool) (w : Word) : Chains k :=
  let d := (p - 1) * n
  let ys := xs.take j ++ List.replicate p false ++ xs.drop (j + 1)
  (factor p n * (-1 : k) ^ (d * oddBefore n xs j)) •
    ∑ r : Fin (d / 2) → Fin p, compose n j p ys w (mayWord p d r)

/-- Alternating faces plus the derivation determined by dy = x - P⁰(x).
The operad factor comes first in the tensor product. -/
def onCell (p n : ℕ) (c : Cell) : Chains k :=
  let xs := c.1
  let w := c.2
  (∑ i ∈ Finset.range w.length, (-1 : k) ^ i • basis n xs (w.eraseIdx i)) +
    ∑ j ∈ Finset.range xs.length,
      if xs[j]?.getD false then
        (-1 : k) ^ (dim w + oddBefore n xs j) •
          (basis n (xs.set j false) w - insertPower p n j xs w)
      else 0

def boundary (p n : ℕ) (z : Chains k) : Chains k :=
  z.sum fun c a => a • onCell p n c

/-- Lurie's direct filling problem in the augmentation ideal of the cofiber. -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (k : Type*) [CommRing k], (p : k) = 0 →
    ∀ (n : ℕ), 0 < n → ∀ (i : ℕ) (z : Chains k),
      inDegree n i z → boundary p n z = 0 →
      ∃ b : Chains k, inDegree n ((i : ℤ) + 1) b ∧ boundary p n b = z := by
  sorry

end

end OMA.S_mo_48138
