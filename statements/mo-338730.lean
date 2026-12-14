import Mathlib

/-!
# How many words have small disjoint minor rank?

H. A. Helfgott asks how often the matrix of a double-occurrence word has only
small nonsingular minors with disjoint row and column letters. The unsigned
entry counts the occurrences of the column letter strictly between the two
occurrences of the row letter. The signed version orients each pair and
subtracts the two contributions. A word records the positions of both
occurrences of each letter. Disjointness and the number of positions force
these endpoints to cover the entire word. A canonical word names letters in
order of first occurrence and is a unique representative up to renaming.

With distinct names counted, exactly n! unsigned words have rank zero.
The theorem also counts the independent orientations of the adjacent pairs
in the signed version. After identifying renamings, there is just one
unsigned word of rank zero. For any fixed rank bound m the canonical count
has an exponential upper bound. If the allowed rank grows, even sublinearly,
there can be more canonical words than any fixed exponential along one
sequence of lengths. At rank at most one tenth of the length in letters,
the count can reach the factorial-to-the-one-tenth scale in the question.

Source: https://mathoverflow.net/questions/338730/words-and-ranks
-/

open scoped Classical
noncomputable section
namespace OMA.S_mo_338730

structure Word (n : ℕ) where
  left : Fin n → Fin (2*n)
  right : Fin n → Fin (2*n)
  ordered : ∀ i, left i < right i
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  separate : ∀ i j, left i ≠ right j
  deriving Fintype

def canonical {n : ℕ} (w : Word n) : Prop := StrictMono w.left

def inside {n : ℕ} (w : Word n) (i : Fin n) (x : Fin (2*n)) : ℤ :=
  if w.left i < x ∧ x < w.right i then 1 else 0

def entry {n : ℕ} (w : Word n) (i j : Fin n) : ℤ :=
  inside w i (w.left j) + inside w i (w.right j)

def minor {n k : ℕ} (w : Word n) (r c : Fin k ↪ Fin n) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => entry w (r i) (c j)

def rankAtMost {n : ℕ} (w : Word n) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k ↪ Fin n), (∀ i j, r i ≠ c j) → (minor w r c).det ≠ 0 → k ≤ m

def labeledCount (n m : ℕ) : ℕ := Fintype.card {w : Word n // rankAtMost w m}

def canonicalCount (n m : ℕ) : ℕ :=
  Fintype.card {w : Word n // canonical w ∧ rankAtMost w m}

def signedEntry {n : ℕ} (w : Word n) (o : Fin n → Bool) (i j : Fin n) : ℤ :=
  (if o i then 1 else -1) * (if o j then 1 else -1) *
    (inside w i (w.left j) - inside w i (w.right j))

def signedRankAtMost {n : ℕ} (w : Word n) (o : Fin n → Bool) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k ↪ Fin n), (∀ i j, r i ≠ c j) →
    (Matrix.of fun i j => signedEntry w o (r i) (c j)).det ≠ 0 → k ≤ m

def signedCount (n m : ℕ) : ℕ :=
  Fintype.card {z : Word n × (Fin n → Bool) // signedRankAtMost z.1 z.2 m}

def relabel {n : ℕ} (w : Word n) (p : Equiv.Perm (Fin n)) : Word n where
  left := w.left ∘ p
  right := w.right ∘ p
  ordered i := w.ordered (p i)
  left_inj := w.left_inj.comp p.injective
  right_inj := w.right_inj.comp p.injective
  separate i j := w.separate (p i) (p j)

theorem main :
    (∀ n, labeledCount n 0 = n.factorial ∧ signedCount n 0 ≥ n.factorial*2^n ∧
      canonicalCount n 0 = 1) ∧
    (∀ n (w : Word n), ∃! p : Equiv.Perm (Fin n), canonical (relabel w p)) ∧
    (∀ n m, canonicalCount n m ≤ (4*m+4)^(2*n)) ∧
    (∀ n a, a ≤ n → a.factorial ≤ canonicalCount n (a/2)) ∧
    (∃ n k : ℕ → ℕ, StrictMono n ∧ ∀ j, (j+1)*k j ≤ n j ∧
          (j+1)^(n j) < canonicalCount (n j) (k j)) ∧
    (∀ t : ℕ, 200 ≤ t → (10*t).factorial ≤ (canonicalCount (10*t) t)^10) := by
  sorry

end OMA.S_mo_338730
