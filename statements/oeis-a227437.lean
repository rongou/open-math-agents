import Mathlib

/-!
# A227437: Longest checkmate in king and 3 knights versus king endgame on an n × n chessboard

Source: https://oeis.org/A227437
Credit: @mbilenko03

## Conjecture (Václav Kotěšovec, Jul 19 2013)

On boards up to 15 × 15 (later extended to 18 × 18), the endgame of king and three knights
versus lone king (K+3N vs K) is a general win. Kotěšovec conjectures that from some larger
board size `n` onward, this ending is drawn (and the sequence of longest forced checkmates for
winning board sizes is finite).

## Formalization notes

* **Board and piece rules:** Following the conventions of the companion endgame statements
  `A225551` and `A225556` on `Fin n × Fin n`, a position consists of the white king `whiteKing`,
  the black king `blackKing`, and a `Finset` of up to three white knights `knights` (allowing
  Black to capture an undefended knight and continue play with the remaining knights). No
  50-move or repetition draw cutoff is imposed (as in Kotěšovec's `n × n` tablebases, where
  e.g. `a(18) = 66 > 50`).
* **Meaning of general win vs. drawn:** The OEIS entry cites John Beasley (*How many knights
  does a king require?*, BESN Special No. 8, Dec 1997, p. 8) and Václav Kotěšovec (*King and
  Two Generalised Knights against King*, ICGA Journal 24(2), 2001, p. 106), where an ending on
  an `n × n` board is regarded as won from a general position when White's pieces clustered
  safely (specifically, king on `a2` and leapers on `a1/b1` in Kotěšovec 2001) can force mate
  against a black king placed on any legal square away from the edge (excluding trivial edge
  stalemates such as `bKa1, wKc2, wNb4/c4/c3`).
  To keep the definition coordinate-free and independent of a particular corner cluster,
  `GeneralWin n` states that `4 ≤ n` and there exists a legal starting placement of White's
  king and three knights from which White (to move) can force checkmate against *every* legal
  interior placement of Black's king (`1 ≤ x < n - 1`, `1 ≤ y < n - 1`, not adjacent to the
  white king and not in check).
  Thus `∃ N, ∀ n ≥ N, ¬ GeneralWin n` states that from some board size `N` onward, no starting
  placement of White's king and three knights can force checkmate against all legal interior
  placements of Black's king—so the ending is drawn in general.
-/

namespace OMA.S_oeis_a227437

abbrev Square (n : ℕ) := Fin n × Fin n

structure Position (n : ℕ) where
  whiteKing : Square n
  blackKing : Square n
  knights : Finset (Square n)

def dist (a b : ℕ) : ℕ := max a b - min a b

def kingStep {n : ℕ} (p q : Square n) : Prop :=
  p ≠ q ∧ dist p.1.val q.1.val ≤ 1 ∧ dist p.2.val q.2.val ≤ 1

def knightStep {n : ℕ} (p q : Square n) : Prop :=
  (dist p.1.val q.1.val = 1 ∧ dist p.2.val q.2.val = 2) ∨
  (dist p.1.val q.1.val = 2 ∧ dist p.2.val q.2.val = 1)

/-- Squares strictly away from the boundary of the `n × n` board. -/
def Interior (n : ℕ) (s : Square n) : Prop :=
  1 ≤ s.1.val ∧ s.1.val + 1 < n ∧ 1 ≤ s.2.val ∧ s.2.val + 1 < n

/-- A legal placement of the two kings and at most three white knights on distinct squares,
with non-adjacent kings. -/
def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧
  ¬ kingStep p.whiteKing p.blackKing ∧
  p.whiteKing ∉ p.knights ∧
  p.blackKing ∉ p.knights ∧
  p.knights.card ≤ 3

/-- The black king is attacked by at least one white knight. -/
def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  ∃ s ∈ p.knights, knightStep s p.blackKing

/-- One legal move by White: either a king step or a knight jump to an unoccupied square. -/
def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
  ((kingStep p.whiteKing q.whiteKing ∧ q.knights = p.knights) ∨
   (q.whiteKing = p.whiteKing ∧
     ∃ s ∈ p.knights, ∃ t : Square n,
       t ∉ p.knights ∧ t ≠ p.whiteKing ∧ t ≠ p.blackKing ∧
       knightStep s t ∧ q.knights = insert t (p.knights.erase s)))

/-- One legal move by Black: a king step onto a square not adjacent to the white king,
capturing any white knight occupying that square, and not landing in check from any remaining
white knight. -/
def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
  q.knights = p.knights.erase q.blackKing ∧
  ¬ q.blackInCheck

/-- Black is checkmated (Black to move, in check, with no legal reply). -/
def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

/-- With White to move in `p`, White can force checkmate within `m` White moves (with no
50-move or repetition draw cutoff; stalemate is a draw). -/
def matesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p =>
      ∃ q, whiteMove p q ∧
        (checkmate q ∨ ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → matesWithin m r))

/-- On the `n × n` board (`n ≥ 4`), K+3N vs K is a general win: there is a legal placement of
White's king and three knights from which White (to move) can force checkmate against every
legal interior placement of Black's king (not in check). -/
def GeneralWin (n : ℕ) : Prop :=
  4 ≤ n ∧
  ∃ (wk : Square n) (knights : Finset (Square n)),
    knights.card = 3 ∧ wk ∉ knights ∧
    ∀ bk : Square n,
      Interior n bk →
      (Position.mk wk bk knights).legal →
      ¬ (Position.mk wk bk knights).blackInCheck →
      ∃ m : ℕ, matesWithin m ⟨wk, bk, knights⟩

/-- Kotěšovec's conjecture (OEIS A227437): from some board size `N` onward, the K+3N vs K
endgame on an `n × n` board is drawn (not a general win). -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ GeneralWin n := by
  sorry

end OMA.S_oeis_a227437
