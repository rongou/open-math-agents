import Mathlib

/-!
# A278832: Maximal material difference at the end of the n-th ply of a chess game

Source: https://oeis.org/A278832
Credit: @mbilenko03

## Conjecture (M. F. Hasler, Nov 29 2016)

Using piece values 1, 3, 3, 5, and 9 for a pawn, knight, bishop, rook, and queen respectively,
let `a(k)` denote the maximum possible value of White's material minus Black's material at the
end of the `k`-th ply (half-move) of a legal chess game (`k ≥ 1`).

The OEIS entry conjectures that, unless Black is forced to capture a white piece in all of the
maximizing positions at ply `2n - 1`, every other term equals the preceding one:
`a(2n) = a(2n - 1)`.

## Formalization notes

* **Chess rules:** Full FIDE Laws of Chess (articles 3, 5, and 9), matching the conventions of
  `OMA.S_wp_first_move_advantage_in_chess`: piece movements, castling, en passant, promotion,
  king safety, checkmate, stalemate, dead position (no checkmate reachable by legal moves),
  fivefold repetition, and the 75-move rule (150 half-moves without a pawn move or capture).
  As noted in the companion entries A278830 and A278831 by the same author (all marked `fini`),
  games terminate automatically once `Ended g` holds, so only finitely many plies are reachable.
* **Exact statement of the conjecture:** For every `n ≥ 1` such that ply `2n` is reachable in
  some legal game, if there exists a reachable non-ended maximizing game `g` at ply `2n - 1`
  from which Black has a legal non-capturing move (neither capturing on the destination square
  nor capturing en passant), then `a (2 * n) = a (2 * n - 1)`.
-/

namespace OMA.S_oeis_a278832

inductive Color where
  | white
  | black
  deriving DecidableEq

def Color.other : Color → Color
  | .white => .black
  | .black => .white

inductive Kind where
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq

abbrev Square := Fin 8 × Fin 8

abbrev Board := Square → Option Piece

def fileOf (s : Square) : ℤ := (s.1.val : ℤ)

def rankOf (s : Square) : ℤ := (s.2.val : ℤ)

def fileDist (a c : Square) : ℕ := (fileOf a - fileOf c).natAbs

def rankDist (a c : Square) : ℕ := (rankOf a - rankOf c).natAbs

def homeRank : Color → Fin 8
  | .white => 0
  | .black => 7

def pawnRank : Color → Fin 8
  | .white => 1
  | .black => 6

def passedRank : Color → Fin 8
  | .white => 2
  | .black => 5

def lastRank : Color → Fin 8
  | .white => 7
  | .black => 0

def forward : Color → ℤ
  | .white => 1
  | .black => -1

def Between (a m c : Square) : Prop :=
  ∃ dx dy k n : ℤ, dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧ 0 < k ∧ k < n ∧
    fileOf m = fileOf a + k * dx ∧ rankOf m = rankOf a + k * dy ∧
    fileOf c = fileOf a + n * dx ∧ rankOf c = rankOf a + n * dy

def Clear (b : Board) (a c : Square) : Prop :=
  ∀ m, Between a m c → b m = none

def RookLine (a c : Square) : Prop :=
  a ≠ c ∧ (fileOf a = fileOf c ∨ rankOf a = rankOf c)

def BishopLine (a c : Square) : Prop :=
  a ≠ c ∧ fileDist a c = rankDist a c

def KnightJump (a c : Square) : Prop :=
  (fileDist a c = 1 ∧ rankDist a c = 2) ∨ (fileDist a c = 2 ∧ rankDist a c = 1)

def KingStep (a c : Square) : Prop :=
  a ≠ c ∧ fileDist a c ≤ 1 ∧ rankDist a c ≤ 1

def PawnDiagonal (col : Color) (a c : Square) : Prop :=
  fileDist a c = 1 ∧ rankOf c = rankOf a + forward col

def Reaches (b : Board) (pc : Piece) (a c : Square) : Prop :=
  match pc.kind with
  | .king => KingStep a c
  | .queen => (RookLine a c ∨ BishopLine a c) ∧ Clear b a c
  | .rook => RookLine a c ∧ Clear b a c
  | .bishop => BishopLine a c ∧ Clear b a c
  | .knight => KnightJump a c
  | .pawn => PawnDiagonal pc.color a c

def Attacked (b : Board) (attacker : Color) (c : Square) : Prop :=
  ∃ a pc, b a = some pc ∧ pc.color = attacker ∧ Reaches b pc a c

def InCheck (b : Board) (col : Color) : Prop :=
  ∃ k, b k = some ⟨col, .king⟩ ∧ Attacked b col.other k

structure Position where
  board : Board
  turn : Color
  castleShort : Color → Bool
  castleLong : Color → Bool
  enPassant : Option Square

structure Move where
  src : Square
  dst : Square
  promotion : Option Kind

def PawnMove (p : Position) (m : Move) : Prop :=
  ((fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + forward p.turn ∧
      p.board m.dst = none) ∨
    (fileOf m.dst = fileOf m.src ∧ m.src.2 = pawnRank p.turn ∧
      rankOf m.dst = rankOf m.src + 2 * forward p.turn ∧
      p.board m.dst = none ∧ p.board (m.src.1, passedRank p.turn) = none) ∨
    (PawnDiagonal p.turn m.src m.dst ∧
      ((∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) ∨ p.enPassant = some m.dst))) ∧
  (if m.dst.2 = lastRank p.turn then
      m.promotion = some .queen ∨ m.promotion = some .rook ∨
        m.promotion = some .bishop ∨ m.promotion = some .knight
    else m.promotion = none)

def CastleShort (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (6, homeRank p.turn) ∧ p.castleShort p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (7, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (5, homeRank p.turn) = none ∧ p.board (6, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (5, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (6, homeRank p.turn)

def CastleLong (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (2, homeRank p.turn) ∧ p.castleLong p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (0, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (1, homeRank p.turn) = none ∧ p.board (2, homeRank p.turn) = none ∧
  p.board (3, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (3, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (2, homeRank p.turn)

def PseudoLegal (p : Position) (m : Move) : Prop :=
  ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧
    (∀ q, p.board m.dst = some q → q.color ≠ p.turn) ∧
    (if pc.kind = .pawn then PawnMove p m
      else m.promotion = none ∧
        (Reaches p.board pc m.src m.dst ∨
          (pc.kind = .king ∧ (CastleShort p m ∨ CastleLong p m))))

def play (p : Position) (m : Move) : Position where
  board :=
    let moved : Option Piece := (p.board m.src).map fun pc =>
      match m.promotion with
      | some k => ⟨pc.color, k⟩
      | none => pc
    let b1 : Board := Function.update (Function.update p.board m.src none) m.dst moved
    let b2 : Board :=
      if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
        Function.update b1 (m.dst.1, m.src.2) none
      else b1
    if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (6, homeRank p.turn) then
      Function.update (Function.update b2 (7, homeRank p.turn) none) (5, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (2, homeRank p.turn) then
      Function.update (Function.update b2 (0, homeRank p.turn) none) (3, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else b2
  turn := p.turn.other
  castleShort := fun col =>
    p.castleShort col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (7, homeRank col) ∧
      m.dst ≠ (7, homeRank col))
  castleLong := fun col =>
    p.castleLong col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (0, homeRank col) ∧
      m.dst ≠ (0, homeRank col))
  enPassant :=
    if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.2 = pawnRank p.turn ∧
        rankDist m.src m.dst = 2 then
      some (m.src.1, passedRank p.turn)
    else none

def Legal (p : Position) (m : Move) : Prop :=
  PseudoLegal p m ∧ ¬ InCheck (play p m).board p.turn

def Checkmate (p : Position) : Prop :=
  InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

def Stalemate (p : Position) : Prop :=
  ¬ InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

def Next (p q : Position) : Prop :=
  ∃ m, Legal p m ∧ play p m = q

def Dead (p : Position) : Prop :=
  ¬ ∃ q, Relation.ReflTransGen Next p q ∧ Checkmate q

def EnPassantPossible (p : Position) (s : Square) : Prop :=
  p.enPassant = some s ∧
    ∃ m, Legal p m ∧ m.dst = s ∧ p.board m.src = some ⟨p.turn, .pawn⟩

def Same (p q : Position) : Prop :=
  p.board = q.board ∧ p.turn = q.turn ∧ p.castleShort = q.castleShort ∧
  p.castleLong = q.castleLong ∧ ∀ s, EnPassantPossible p s ↔ EnPassantPossible q s

structure Game where
  pos : Position
  clock : ℕ
  earlier : List Position

def Game.next (g : Game) (m : Move) : Game where
  pos := play g.pos m
  clock :=
    if g.pos.board m.src = some ⟨g.pos.turn, .pawn⟩ ∨ g.pos.board m.dst ≠ none then 0
    else g.clock + 1
  earlier := g.pos :: g.earlier

def Repeated (n : ℕ) (g : Game) : Prop :=
  ∃ l : List Position, l.Sublist (g.pos :: g.earlier) ∧ l.length = n ∧ ∀ q ∈ l, Same g.pos q

/-- The game has ended automatically under FIDE Laws of Chess (checkmate, stalemate, dead
position, fivefold repetition, or the 75-move rule). -/
def Ended (g : Game) : Prop :=
  Checkmate g.pos ∨ Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock

def backRank (file : Fin 8) : Kind :=
  match file.val with
  | 0 => .rook
  | 1 => .knight
  | 2 => .bishop
  | 3 => .queen
  | 4 => .king
  | 5 => .bishop
  | 6 => .knight
  | _ => .rook

def initialBoard : Board := fun s =>
  if s.2 = 0 then some ⟨.white, backRank s.1⟩
  else if s.2 = 1 then some ⟨.white, .pawn⟩
  else if s.2 = 6 then some ⟨.black, .pawn⟩
  else if s.2 = 7 then some ⟨.black, backRank s.1⟩
  else none

def initial : Game where
  pos :=
    { board := initialBoard
      turn := .white
      castleShort := fun _ => true
      castleLong := fun _ => true
      enPassant := none }
  clock := 0
  earlier := []

/-- `Reachable k g` holds when `g` is reached from the initial position after `k` legal plies
without playing past an ended game. -/
inductive Reachable : ℕ → Game → Prop where
  | zero : Reachable 0 initial
  | step {k : ℕ} {g : Game} (m : Move) :
      Reachable k g → ¬ Ended g → Legal g.pos m → Reachable (k + 1) (g.next m)

/-- Standard piece values used by OEIS A278832: P = 1, N = 3, B = 3, R = 5, Q = 9, K = 0. -/
def pieceValue : Kind → ℤ
  | .pawn => 1
  | .knight => 3
  | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

/-- Signed material contribution of a square (positive for White, negative for Black). -/
def squareValue (b : Board) (s : Square) : ℤ :=
  match b s with
  | none => 0
  | some pc => if pc.color = .white then pieceValue pc.kind else -pieceValue pc.kind

/-- White's material minus Black's material. -/
def materialDiff (b : Board) : ℤ :=
  ∑ s : Square, squareValue b s

/-- A legal move `m` in position `p` captures an opponent's piece (directly or en passant). -/
def IsCapture (p : Position) (m : Move) : Prop :=
  p.board m.dst ≠ none ∨
    (p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none)

/-- OEIS A278832(`k`): the maximal material difference (White minus Black) at the end of the
`k`-th ply of a legal chess game. -/
noncomputable def a (k : ℕ) : ℤ :=
  sSup {d : ℤ | ∃ g : Game, Reachable k g ∧ materialDiff g.pos.board = d}

/-- M. F. Hasler's conjecture (OEIS A278832): for every `n ≥ 1` with ply `2n` reachable, unless
Black is forced to capture a white piece in every non-ended maximizing position at ply `2n - 1`,
one has `a(2n) = a(2n - 1)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∃ g : Game, Reachable (2 * n) g) →
      (∃ g : Game, Reachable (2 * n - 1) g ∧ ¬ Ended g ∧
        materialDiff g.pos.board = a (2 * n - 1) ∧
        ∃ m : Move, Legal g.pos m ∧ ¬ IsCapture g.pos m) →
      a (2 * n) = a (2 * n - 1) := by
  sorry

end OMA.S_oeis_a278832
