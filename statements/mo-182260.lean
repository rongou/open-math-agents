import Mathlib

/-!
# Counting nonnegative solutions of a single linear equation

MathOverflow 182260 asks for the computational complexity of counting all
nonnegative vectors x with the given weighted sum h, with variable dimension.
We use binary input and binary output. For positive coefficients the function
is #P-complete under parsimonious polynomial-time reductions. Given a witness,
its coordinates are at most h and its weighted sum is checkable in polynomial
bit time. For hardness we give an explicit bijection from indexed #SubsetSum,
including repeated or zero subset weights. Its 2n positive coefficients and
target have polynomial binary length, and their defining sums, products and
powers can be computed in polynomial bit time. We use the classical complexity
of #SubsetSum as described on page 6 of Faliszewski and Hemaspaandra.
Lean verifies the bijection and binary length bounds directly.

The table computes the answer with at most n(h+1) additions following the
empty row. A row uses only the previous row and earlier entries of the same
row. The standard iterative implementation stores O(h+1) integer entries.
Each number in the table has O(1+n log(h+1)) bits. This is pseudo-polynomial
in the binary model and polynomial for unary h. #P-completeness does not
give an unconditional optimal exponent. If zero coefficients are allowed,
the algorithm also detects infinite cardinality. If natural-number unknowns
are required to be strictly positive, subtract the sum of weights from the
target before counting, returning zero when the original target is smaller.

Original question by user39115, with the dynamic recurrence in Emil Jerabek's comment.
https://mathoverflow.net/questions/182260/
Piotr Faliszewski and Lane A. Hemaspaandra, The Complexity of Power-Index Comparison.
https://arxiv.org/pdf/0801.4585
-/

noncomputable section
namespace OMA.S_mo_182260

section


def digits {n : ℕ} (B : ℕ) (d : Fin n → ℕ) : ℕ := ∑ i, B^i.val * d i

end

section


def base {n : ℕ} (w : Fin n → ℕ) (h : ℕ) := (n+1)*(h+(∑ i, w i)+1)+2

def skip {n : ℕ} (B : ℕ) (i : Fin n) := B^(n+1)+B*B^i.val

def take {n : ℕ} (B : ℕ) (w : Fin n → ℕ) (i : Fin n) := skip B i + w i

def target (n B h : ℕ) := B^(n+1)*n + B*digits B (fun _ : Fin n => 1) + h

end

section


def weight {n : ℕ} (w x : Fin n → ℕ) := ∑ i, w i * x i

abbrev Solutions {n : ℕ} (w : Fin n → ℕ) (h : ℕ) := {x : Fin n → ℕ // weight w x = h}

end

section


def lookup {k : ℕ} (v : Vector ℕ k) (i : ℕ) : ℕ :=
  if hi : i < k then v[i] else 0

def row (a : ℕ) (prev : ℕ → ℕ) : (k : ℕ) → Vector ℕ k
  | 0 => #v[]
  | k+1 =>
    let r := row a prev k
    r.push (prev k + if ha : 0 < a ∧ a ≤ k then r[k-a]'(by omega) else 0)

def table (H : ℕ) : {n : ℕ} → (Fin n → ℕ) → Vector ℕ (H+1)
  | 0,_ => Vector.ofFn (fun i => if i.val=0 then 1 else 0)
  | _+1,w =>
    let prev := table H (Fin.tail w)
    row (w 0) (lookup prev) (H+1)

end

section


def positiveWeights {n : ℕ} (w : Fin n → ℕ) (h : ℕ) (i : Fin n) :=
  if w i = 0 then h+1 else w i

def countAll {n : ℕ} (w : Fin n → ℕ) (h : ℕ) : Option ℕ :=
  let count := (table h (positiveWeights w h))[h]
  if (∃ i, w i = 0) ∧ 0 < count then none else some count

end

section


def coins {n : ℕ} (w : Fin n → ℕ) (h : ℕ) : Fin (n+n) → ℕ :=
  Fin.append (take (base w h) w) (skip (base w h))

end


theorem main :
    (∀ {n : ℕ} (w : Fin n → ℕ) (h : ℕ),
      (countAll w h = none ↔ Infinite (Solutions w h)) ∧
      (∀ k, countAll w h = some k ↔ Finite (Solutions w h) ∧ Nat.card (Solutions w h) = k)) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (h : ℕ),
      (∀ j (hj : j ≤ h), (table h w)[j] = Nat.card (Solutions w j)) ∧
      (∀ (x : Solutions w h) i, x.val i ≤ h) ∧ Nat.card (Solutions w h) ≤ (h+1)^n) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) (h : ℕ),
      Nonempty ({x : Fin n → ℕ // (∀ i, x i ≤ 1) ∧ weight w x = h} ≃
        Solutions (coins w h) (target n (base w h) h)) ∧
      (∀ j, 0 < coins w h j) ∧
      (∀ L, n ≤ 2^L → h ≤ 2^L → (∀ i, w i ≤ 2^L) →
        target n (base w h) h ≤ 2^((L+1)*4*(n+3)) ∧ ∀ j, coins w h j ≤ 2^((L+1)*4*(n+3)))) ∧
    (∀ {n : ℕ} (w x : Fin n → ℕ), weight w (fun i => x i+1) = weight w x + ∑ i, w i) := by
  sorry

end OMA.S_mo_182260
