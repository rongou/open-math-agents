import Mathlib.Data.List.Basic

/-!
# MathOverflow 420846: Duals of Unipotent Characters of Classical Finite Groups of Lie Type in Terms of Lusztig's Symbols

Let $G$ be a classical finite group of Lie type ($B_n$, $C_n$, $D_n$, or ${}^2D_n$). By Lusztig (1977),
the irreducible unipotent characters of $G$ are parameterized by shift-equivalence classes of
Lusztig symbols $S = \binom{A}{B}$, where $A$ and $B$ are finite strictly increasing sequences of
non-negative integers (ordered for types $B_n, C_n$ with odd defect, and unordered for types
$D_n, {}^2D_n$ with even defect).

We formalize:
- Lusztig symbols, shift equivalence (ordered and unordered), defect, rank, hooks, cohooks, and
  the bi-partition bijection $\Upsilon(S) = (\lambda, \mu)$;
- the explicit combinatorial Alvis-Curtis dual symbol $S^\vee$ obtained by taking complements and
  reversing entries in $\{0, 1, \dots, M\}$ and swapping the two rows;
- well-definedness, shift-invariance, involutivity, preservation of defect, rank, hook counts, and
  cohook counts, the bi-partition formula $\Upsilon(S^\vee) = (\mu', \lambda')$, exact criteria for
  auto-dual (self-dual) symbols in both the ordered and unordered settings, and the canonical
  trivial/Steinberg and cuspidal families.
-/

namespace OMA.S_mo_420846

/-- A Lusztig symbol consists of a top row and a bottom row of natural numbers. -/
structure LusztigSymbol where
  top : List Nat
  bot : List Nat
  deriving DecidableEq

/-- A Lusztig symbol is valid if both rows are strictly increasing. -/
def IsValidSymbol (S : LusztigSymbol) : Prop :=
  S.top.Pairwise (· < ·) ∧ S.bot.Pairwise (· < ·)

/-- Single shift operation on one row of a Lusztig symbol: prepends `0` and increments all entries. -/
def shiftRow (A : List Nat) : List Nat :=
  0 :: A.map (· + 1)

/-- Single shift operation on a Lusztig symbol. -/
def shift (S : LusztigSymbol) : LusztigSymbol :=
  ⟨shiftRow S.top, shiftRow S.bot⟩

/-- Iterated shift operation on a Lusztig symbol. -/
def shiftIter : Nat → LusztigSymbol → LusztigSymbol
  | 0, S => S
  | k + 1, S => shift (shiftIter k S)

/-- Ordered shift equivalence of Lusztig symbols (types $B_n$ and $C_n$). -/
def ShiftEquiv (S T : LusztigSymbol) : Prop :=
  ∃ k1 k2 : Nat, shiftIter k1 S = shiftIter k2 T

/-- Swap the two rows of a Lusztig symbol. -/
def swapRows (S : LusztigSymbol) : LusztigSymbol :=
  ⟨S.bot, S.top⟩

/-- Unordered shift equivalence of Lusztig symbols (types $D_n$ and ${}^2D_n$). -/
def UnorderedShiftEquiv (S T : LusztigSymbol) : Prop :=
  ShiftEquiv S T ∨ ShiftEquiv S (swapRows T)

/-- Signed defect of an ordered Lusztig symbol: `|top| - |bot|`. -/
def signedDefect (S : LusztigSymbol) : Int :=
  (S.top.length : Int) - (S.bot.length : Int)

/-- Unsigned defect of a Lusztig symbol: `||top| - |bot||`. -/
def defect (S : LusztigSymbol) : Nat :=
  if S.top.length ≥ S.bot.length then S.top.length - S.bot.length
  else S.bot.length - S.top.length

/-- Rank of a Lusztig symbol: $\sum A + \sum B - \lfloor ((|A| + |B| - 1)/2)^2 \rfloor$. -/
def rank (S : LusztigSymbol) : Nat :=
  S.top.sum + S.bot.sum - (S.top.length + S.bot.length - 1) ^ 2 / 4

/-- Extract the partition (weakly decreasing list of positive parts) from a symbol row. -/
def rowToPartition (A : List Nat) : List Nat :=
  ((A.zipIdx.map fun p => p.1 - p.2).filter (· > 0)).reverse

/-- Conjugate (transpose) of a partition given as a weakly decreasing list of positive parts. -/
def conjPartition (lam : List Nat) : List Nat :=
  match lam with
  | [] => []
  | m :: _ => (List.range m).map fun j => lam.countP (· > j)

/-- Complement-and-reverse of a row inside `{0, 1, ..., M}`. -/
def compRevRow (M : Nat) (A : List Nat) : List Nat :=
  (List.range (M + 1)).filter fun y => !(M - y ∈ A)

/-- Alvis-Curtis dual of a Lusztig symbol computed at cutoff `M`. -/
def dualSymbolAt (M : Nat) (S : LusztigSymbol) : LusztigSymbol :=
  ⟨compRevRow M S.bot, compRevRow M S.top⟩

/-- Maximum entry occurring in a Lusztig symbol (or `0` if empty). -/
def symbolMax (S : LusztigSymbol) : Nat :=
  max (S.top.foldl max 0) (S.bot.foldl max 0)

/-- Canonical Alvis-Curtis dual symbol $S^\vee$ computed at `symbolMax S`. -/
def dualSymbol (S : LusztigSymbol) : LusztigSymbol :=
  dualSymbolAt (symbolMax S) S

/-- Number of $d$-hooks of a Lusztig symbol. -/
def countHooks (S : LusztigSymbol) (d : Nat) : Nat :=
  S.top.countP (fun x => d ≤ x && !(x - d ∈ S.top)) +
  S.bot.countP (fun x => d ≤ x && !(x - d ∈ S.bot))

/-- Number of $d$-cohooks of a Lusztig symbol. -/
def countCohooks (S : LusztigSymbol) (d : Nat) : Nat :=
  S.top.countP (fun x => d ≤ x && !(x - d ∈ S.bot)) +
  S.bot.countP (fun x => d ≤ x && !(x - d ∈ S.top))

/--
Main theorem for MO 420846: combinatorial Alvis-Curtis duality on Lusztig symbols and
exact characterization of auto-dual unipotent characters of classical finite groups of Lie type.

1. **Well-definedness, shift-invariance, and involutivity**: For every valid symbol $S$ and every
   cutoff $M \ge \mathrm{symbolMax}(S)$, `dualSymbolAt M S` is valid and shift-equivalent to
   `dualSymbol S`; duality descends to shift-equivalence classes and is an involution.
2. **Invariants**: `dualSymbol S` preserves signed defect, unsigned defect, rank, and the numbers
   of $d$-hooks and $d$-cohooks for every $d \ge 1$.
3. **Bi-partition formula and classification**: Under the bi-partition map $\Upsilon(S) = (\lambda, \mu)$,
   $\Upsilon(S^\vee) = (\mu', \lambda')$; the rank satisfies
   $\mathrm{rank}(S) = |\lambda| + |\mu| + \lfloor \mathrm{def}(S)^2 / 4 \rfloor$; and two valid
   symbols are ordered shift-equivalent iff they have the same signed defect and bi-partition.
4. **Auto-dual criterion (ordered symbols: $B_n, C_n$)**: A valid symbol $S$ satisfies
   $S^\vee \sim S$ iff $\mu = \lambda'$ iff all entries of $S$ lie below $|A| + |B|$ and satisfy
   $x \in B \leftrightarrow (|A| + |B| - 1 - x) \notin A$ for all $x < |A| + |B|$; in particular
   $\mathrm{rank}(S) - \lfloor \mathrm{def}(S)^2 / 4 \rfloor = 2 |\lambda|$ is even.
5. **Auto-dual criterion (unordered symbols: $D_n, {}^2D_n$)**: A valid symbol $S$ satisfies
   $S^\vee \sim_{\mathrm{unord}} S$ iff either $\mu = \lambda'$, or $|A| = |B|$ and both $\lambda$
   and $\mu$ are self-conjugate.
6. **Canonical families**: For every $n \ge 1$, the trivial $B_n/C_n$ symbol $\binom{n}{\emptyset}$
   dualizes to the Steinberg symbol $\binom{0, \dots, n}{1, \dots, n}$ (both of rank $n$, defect $1$);
   and every cuspidal symbol $\binom{0, \dots, d-1}{\emptyset}$ is ordered auto-dual of rank
   $\lfloor d^2 / 4 \rfloor$ and defect $d$.
-/
theorem main :
    (∀ S : LusztigSymbol, IsValidSymbol S →
      ∀ M : Nat, symbolMax S ≤ M →
        IsValidSymbol (dualSymbolAt M S) ∧ ShiftEquiv (dualSymbolAt M S) (dualSymbol S)) ∧
    (∀ S T : LusztigSymbol, IsValidSymbol S → IsValidSymbol T →
      ShiftEquiv S T → ShiftEquiv (dualSymbol S) (dualSymbol T)) ∧
    (∀ S : LusztigSymbol, IsValidSymbol S →
      ShiftEquiv (dualSymbol (dualSymbol S)) S) ∧
    (∀ S : LusztigSymbol, IsValidSymbol S →
      signedDefect (dualSymbol S) = signedDefect S ∧
      defect (dualSymbol S) = defect S ∧
      rank (dualSymbol S) = rank S ∧
      (∀ d : Nat, 1 ≤ d → countHooks (dualSymbol S) d = countHooks S d) ∧
      (∀ d : Nat, 1 ≤ d → countCohooks (dualSymbol S) d = countCohooks S d)) ∧
    (∀ S : LusztigSymbol, IsValidSymbol S →
      rowToPartition (dualSymbol S).top = conjPartition (rowToPartition S.bot) ∧
      rowToPartition (dualSymbol S).bot = conjPartition (rowToPartition S.top) ∧
      rank S = (rowToPartition S.top).sum + (rowToPartition S.bot).sum + defect S ^ 2 / 4) ∧
    (∀ S T : LusztigSymbol, IsValidSymbol S → IsValidSymbol T →
      (ShiftEquiv S T ↔
        signedDefect S = signedDefect T ∧
        rowToPartition S.top = rowToPartition T.top ∧
        rowToPartition S.bot = rowToPartition T.bot)) ∧
    (∀ S : LusztigSymbol, IsValidSymbol S →
      (ShiftEquiv (dualSymbol S) S ↔
        rowToPartition S.bot = conjPartition (rowToPartition S.top)) ∧
      (ShiftEquiv (dualSymbol S) S ↔
        (∀ x ∈ S.top, x < S.top.length + S.bot.length) ∧
        (∀ y ∈ S.bot, y < S.top.length + S.bot.length) ∧
        ∀ x : Nat, x < S.top.length + S.bot.length →
          (x ∈ S.bot ↔ S.top.length + S.bot.length - 1 - x ∉ S.top)) ∧
      (ShiftEquiv (dualSymbol S) S →
        rank S - defect S ^ 2 / 4 = 2 * (rowToPartition S.top).sum)) ∧
    (∀ S : LusztigSymbol, IsValidSymbol S →
      (UnorderedShiftEquiv (dualSymbol S) S ↔
        rowToPartition S.bot = conjPartition (rowToPartition S.top) ∨
        (S.top.length = S.bot.length ∧
          conjPartition (rowToPartition S.top) = rowToPartition S.top ∧
          conjPartition (rowToPartition S.bot) = rowToPartition S.bot))) ∧
    (∀ n : Nat, 1 ≤ n →
      let triv : LusztigSymbol := ⟨[n], []⟩
      let stein : LusztigSymbol := ⟨List.range (n + 1), (List.range n).map (· + 1)⟩
      IsValidSymbol triv ∧ IsValidSymbol stein ∧
      dualSymbol triv = stein ∧
      rank triv = n ∧ defect triv = 1 ∧
      rank stein = n ∧ defect stein = 1) ∧
    (∀ d : Nat,
      let cusp : LusztigSymbol := ⟨List.range d, []⟩
      IsValidSymbol cusp ∧
      rank cusp = d ^ 2 / 4 ∧
      defect cusp = d ∧
      ShiftEquiv (dualSymbol cusp) cusp) := by
  sorry

end OMA.S_mo_420846
