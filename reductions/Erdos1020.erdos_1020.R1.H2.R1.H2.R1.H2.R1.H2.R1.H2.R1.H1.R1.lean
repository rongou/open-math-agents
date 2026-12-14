import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 1020, `k = 3`: the two-center bound from `n = 4 r` (Astra 10)

The parent step `H1` asks for the Erdős Matching Conjecture bound with `k = 3` (no three pairwise
disjoint edges), `r ≥ 6` and `3 r < n < 5 r - 3`.

Proved here with no hypothesis (`Astra10.astra10_eq`): for every `r ≥ 3` and every `n ≥ 4 r`,
`f n r 3 = C(n, r) - C(n - 2, r)`. The two-center family (all `r`-sets that meet two fixed
vertices) attains the bound. So the step is closed for `4 r ≤ n`. Two hypotheses remain; the
split point is the boundary `T r = ⌊(11 r + 4) / 3⌋` of Astra 11:

* `H1`: `r ≥ 6`, `3 r < n` and `3 n ≤ 11 r + 1` (that is, `n < T r`);
* `H2`: `r ≥ 6`, `11 r + 2 ≤ 3 n` and `n < 4 r` (that is, `T r ≤ n < 4 r`).

Proof of the boundary case `n = 4 r`. Write `r - 1 = 2 a + e` with `e ≤ 1`. Shift the family and
split its edges by their trace on the four head vertices `0, 1, 2, 3`. Give each of eight labels
a block of `a` tail vertices, and for `e = 1` give each of four tags one padding vertex. For a
permutation of the tail, a singleton cell (head vertex, tag, label pair) or a pair cell (head pair,
label pair) is present when its edge lies in the family. Compress the tags and then the label
rows. The resulting board is closed under the forcing order and has no three disjoint cells. A
finite search tree with 1057 nodes, checked by the kernel (`Astra10.cert_ok`), shows that every
such board satisfies three linear conditions. These are
the Newton coefficients at rank 2 of a quadratic slack, so the slack is nonnegative at every rank
(`Astra10.leaf_ineq`). Averaging over all tail permutations bounds the sections of head size 1
and 2 (`Astra10.board_ineq`). A prefix-crossing count gives two shadow charges:
`r |F_∅| ≤ (2 r - 4) |F_3|` and `|F_i| ≤ 2 |F_23|` for `i = 2, 3` (`Astra10.shadow_gen`). The
deletion and link induction of the merged reduction `Erdos1020.erdos_1020.R2` (copied in
`Astra10.Support2`) carries the bound from `4 r` to every larger `n`, starting from the
Erdős–Gallai bound at rank 2.

The certificate and the proof plan are those of the Astra 10 report (reviewed in Sol review 18).
The checker layout follows the Astra 4 reduction (Opus 22).
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace Astra10

/- ### The eight-label board certificate

A row `ρ < 22` is a head trace with a tag: for `ρ < 16` the singleton head `{ρ / 4}` with the
tag `ρ % 4`, and for `16 ≤ ρ` the pair head number `ρ - 16`. A label pair `d < 28` is two of
the eight labels. A cell `(ρ, d)` is coded `ρ + 32 d`. A set of cells is one natural number:
cell `(ρ, d)` is present when bit `448 ρ + 16 d` is set. Then `x % 65535` counts the cells of
`x`, because each cell sits in its own base-`2^16` digit. -/

/-- The head traces of the 22 rows, as increasing lists. -/
private def rowTab : List (List ℕ) := [
    [0], [0], [0], [0], [1], [1], [1], [1], [2], [2], [2], [2], [3], [3], [3], [3],
    [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]

/-- The 28 label pairs in `{0, …, 7}`, as increasing lists. -/
private def labTab : List (List ℕ) := [
    [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [1, 2], [1, 3], [1, 4], [1, 5],
    [1, 6], [1, 7], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [3, 4], [3, 5], [3, 6], [3, 7],
    [4, 5], [4, 6], [4, 7], [5, 6], [5, 7], [6, 7]]

/-- Coordinatewise `≤` of two increasing lists on their common length. -/
private def leAll : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => true
  | x :: xs, y :: ys => Nat.ble x y && leAll xs ys

/-- The head trace `s` forces the head trace `t`. -/
private def forcesH (s t : List ℕ) : Bool := Nat.ble s.length t.length && leAll t s

/-- The head trace of the row `ρ`. -/
private def hd (ρ : ℕ) : List ℕ := rowTab.getD ρ []

/-- The label pair with index `d`. -/
private def lab (d : ℕ) : List ℕ := labTab.getD d []

/-- The row `ρ` forces the row `ρ'`: head order, and the tag order between singleton rows. -/
private def forcesRow (ρ ρ' : ℕ) : Bool :=
  forcesH (hd ρ) (hd ρ') && (Nat.blt 15 ρ' || Nat.ble (Nat.mod ρ' 4) (Nat.mod ρ 4))

/-- The cell `c` forces the cell `c'`. -/
private def forcesCell (c c' : ℕ) : Bool :=
  forcesRow (Nat.mod c 32) (Nat.mod c' 32) && leAll (lab (Nat.div c' 32)) (lab (Nat.div c 32))

/-- Bit `n` of `m`. -/
private def bit (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

/-- Bit `22 ρ + ρ'`: the row `ρ` forces the row `ρ'` (checked in `rowLe_ok`). -/
private def rowLeT : ℕ := 49167545435669481644136643308161088149667244268007224717186648618520441280759385418771727076336431893484733562776271389379853118988002862536523777

/-- Bit `28 d + d'`: the label pair `d'` is at most the label pair `d` (checked in `labLe_ok`). -/
private def labLeT : ℕ := 101745825507502890925873817518425952480842097060140420313814103428915402928745193967694295765772262439504504688694350498649010835570452512454787237853150756941986490489126577010132448653543586499616394517502263181817615466083171837149185

/-- Bit `22 ρ + ρ'`: the rows `ρ` and `ρ'` have disjoint heads, and distinct tags if both are
singleton rows (checked in `rowDj_ok`). -/
private def rowDjT : ℕ := 783474194708822121217019079545732784400990598103917816686990175141297261467605096782264186763982077328757123510315574900846618740611570699136736

/-- Bit `28 d + d'`: the label pairs `d` and `d'` are disjoint (checked in `labDj_ok`). -/
private def labDjT : ℕ := 1910336760227477687081977095989426217139110192672750901546170635811243856571157676041900996022153523581407162485606555982775326587743412646800430240066091463802736771299887198501708992537069927941574965152056576665931573084641749360640

/-- Bit `16 j` for each label index `j < k` with `p j`. -/
private def rowP (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cond (p k) (Nat.lor (rowP p k) (Nat.shiftLeft 1 (Nat.mul 16 k))) (rowP p k)

/-- A copy of `row` at offset `448 i` for each row `i < k` with `p i`. -/
private def blocks (p : ℕ → Bool) (row : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cond (p k) (Nat.lor (blocks p row k) (Nat.shiftLeft row (Nat.mul 448 k))) (blocks p row k)

/-- All 616 cells. -/
private def fullA : ℕ := blocks (fun _ => true) (rowP (fun _ => true) 28) 22

/-- For each label pair `d`, the label pairs at least `d`, as one row. -/
private def labRowTab : List ℕ :=
  (List.range 28).map (fun d => rowP (fun j => bit labLeT (Nat.add (Nat.mul 28 j) d)) 28)

/-- For each row `ρ`, bit `448 i` for each row `i` that forces `ρ`. -/
private def spreadTab : List ℕ :=
  (List.range 22).map (fun ρ => blocks (fun i => bit rowLeT (Nat.add (Nat.mul 22 i) ρ)) 1 22)

/-- Remove the cell `d` and every cell that forces it. The product of a label row and a row
spread places a copy of the label row at every forcing row. -/
private def removeCell (A d : ℕ) : ℕ :=
  Nat.land A (Nat.xor fullA (Nat.mul (labRowTab.getD (Nat.div d 32) 0) (spreadTab.getD (Nat.mod d 32) 0)))

/-- The rows `ρ` with `lo ≤ ρ < hi`. -/
private def cls (lo hi : ℕ) (ρ : ℕ) : Bool := Nat.ble lo ρ && Nat.blt ρ hi

/-- The cells of the rows `ρ` with `lo ≤ ρ < hi`. -/
private def clsMask (lo hi : ℕ) : ℕ := blocks (cls lo hi) (rowP (fun _ => true) 28) 22

/-- The number of cells of `x`. -/
private def cntA (x : ℕ) : ℕ := Nat.mod x 65535

/-- The linear form `k₁ a + k₂ u + k₃ z + k₄ d + k₅ b`. -/
private def lin5 (k1 k2 k3 k4 k5 a u z d b : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul k1 a) (Nat.mul k2 u)) (Nat.mul k3 z)) (Nat.mul k4 d))
    (Nat.mul k5 b)

/-- The three Newton-coefficient conditions of the leaf inequality (see `leaf_ineq`). -/
private def goodCounts (a u z d b : ℕ) : Bool :=
  Nat.ble (lin5 12 11 11 12 16 a u z d b) 4368 &&
  Nat.ble (lin5 156 143 297 192 288 a u z d b) 61824 &&
  Nat.ble (lin5 36 33 99 48 80 a u z d b) 14784

private def goodA (A : ℕ) : Bool :=
  goodCounts (cntA (Nat.land A (clsMask 0 8))) (cntA (Nat.land A (clsMask 8 12)))
    (cntA (Nat.land A (clsMask 12 16))) (cntA (Nat.land A (clsMask 16 21)))
    (cntA (Nat.land A (clsMask 21 22)))

private def memB (x : ℕ) (l : List ℕ) : Bool := l.any (Nat.beq x)

private def disjL (a b : List ℕ) : Bool := a.all (fun x => !(memB x b))

/-- Two cells with disjoint heads, distinct tags if both are singleton cells, and disjoint label
pairs. -/
private def disjCells (c d : ℕ) : Bool :=
  (disjL (hd (Nat.mod c 32)) (hd (Nat.mod d 32)) &&
    (Nat.blt 15 (Nat.mod c 32) || Nat.blt 15 (Nat.mod d 32) ||
      !(Nat.beq (Nat.mod (Nat.mod c 32) 4) (Nat.mod (Nat.mod d 32) 4)))) &&
    disjL (lab (Nat.div c 32)) (lab (Nat.div d 32))

/-- The cell `c` forces the cell `c'`, read off the tables. -/
private def forcesCellT (c c' : ℕ) : Bool :=
  bit rowLeT (Nat.add (Nat.mul 22 (Nat.mod c 32)) (Nat.mod c' 32)) &&
    bit labLeT (Nat.add (Nat.mul 28 (Nat.div c 32)) (Nat.div c' 32))

/-- Two disjoint cells, read off the tables. -/
private def disjCellsT (c c' : ℕ) : Bool :=
  bit rowDjT (Nat.add (Nat.mul 22 (Nat.mod c 32)) (Nat.mod c' 32)) &&
    bit labDjT (Nat.add (Nat.mul 28 (Nat.div c 32)) (Nat.div c' 32))

private def validCell (c : ℕ) : Bool := Nat.ble (Nat.mod c 32) 21 && Nat.ble (Nat.div c 32) 27

private def pairwiseDisj : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (disjCells x) && pairwiseDisj xs

private def pairwiseDisjT : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (disjCellsT x) && pairwiseDisjT xs

/-- The three cells of a node word. -/
private def unpack (x : ℕ) : List ℕ :=
  [Nat.mod x 1024, Nat.mod (Nat.div x 1024) 1024, Nat.mod (Nat.div x 1048576) 1024]

/-- The cells of a node word that its root mask (bits 30, 31, 32) selects. -/
private def rootsW (x : ℕ) : List ℕ :=
  cond (bit x 30) [Nat.mod x 1024] [] ++ cond (bit x 31) [Nat.mod (Nat.div x 1024) 1024] [] ++
    cond (bit x 32) [Nat.mod (Nat.div x 1048576) 1024] []

/-- A witness: three valid, pairwise disjoint cells, each forced by a selected root. -/
private def witnessOK (x : ℕ) : Bool :=
  (unpack x).all validCell && pairwiseDisjT (unpack x) &&
    (unpack x).all (fun c => (rootsW x).any (fun y => forcesCellT y c))

/-- The stack checker. A node word `0` is a leaf; any other word is a witness of three cells with
a root mask. -/
private def run : List ℕ → List ℕ → Bool
  | [], st => st.isEmpty
  | _ :: _, [] => false
  | w :: rest, A :: st' =>
    cond (Nat.beq w 0) (goodA A && run rest st')
      (witnessOK w && run rest ((rootsW w).map (removeCell A) ++ st'))

/- ### Soundness of the checker -/

lemma testBit_lor' (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_lor x y i

lemma testBit_land' (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_land x y i

lemma testBit_xor' (x y i : ℕ) : (Nat.xor x y).testBit i = (x.testBit i ^^ y.testBit i) :=
  Nat.testBit_xor x y i

lemma testBit_shiftLeft' (x k i : ℕ) :
    (Nat.shiftLeft x k).testBit i = (decide (i ≥ k) && x.testBit (i - k)) := by
  rw [Nat.shiftLeft_eq']
  exact Nat.testBit_shiftLeft x

lemma leAll_nil (l : List ℕ) : leAll [] l = true := rfl

lemma testBit_rowP (p : ℕ → Bool) : ∀ k b, (rowP p k).testBit b = true ↔
    (b % 16 = 0 ∧ b / 16 < k ∧ p (b / 16) = true)
  | 0, b => by simp [rowP]
  | k + 1, b => by
    have ih := testBit_rowP p k b
    simp only [rowP, Nat.mul_eq]
    cases hk : p k
    · simp only [cond_false]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        by_contra hc
        have hb : b / 16 = k := by omega
        rw [hb, hk] at h3
        exact absurd h3 (by decide)
    · simp only [cond_true]
      rw [testBit_lor', Bool.or_eq_true, ih, testBit_shiftLeft', Bool.and_eq_true,
        decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega, h3⟩
        · have hb : b = 16 * k := by omega
          subst hb
          refine ⟨by omega, by omega, ?_⟩
          rwa [show 16 * k / 16 = k by omega]
      · rintro ⟨h1, h2, h3⟩
        by_cases hb : b / 16 = k
        · right
          omega
        · left
          exact ⟨h1, by omega, h3⟩

lemma testBit_blocks (p : ℕ → Bool) (row : ℕ) (hrow : ∀ b, row.testBit b = true → b < 448) :
    ∀ k b, (blocks p row k).testBit b = true ↔
      (b / 448 < k ∧ p (b / 448) = true ∧ row.testBit (b % 448) = true)
  | 0, b => by simp [blocks]
  | k + 1, b => by
    have ih := testBit_blocks p row hrow k b
    simp only [blocks, Nat.mul_eq]
    cases hk : p k
    · simp only [cond_false]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        by_contra hc
        have hb : b / 448 = k := by omega
        rw [hb, hk] at h2
        exact absurd h2 (by decide)
    · simp only [cond_true]
      rw [testBit_lor', Bool.or_eq_true, ih, testBit_shiftLeft', Bool.and_eq_true,
        decide_eq_true_iff]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, h2, h3⟩
        · have hlt := hrow _ h2
          have hq : b / 448 = k := by omega
          have hr : b % 448 = b - 448 * k := by omega
          rw [hq, hr]
          exact ⟨by omega, hk, h2⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hq : b / 448 = k
        · right
          refine ⟨by omega, ?_⟩
          rwa [show b - 448 * k = b % 448 by omega]
        · left
          exact ⟨by omega, h2, h3⟩

lemma rowP_lt (p : ℕ → Bool) (b : ℕ) (h : (rowP p 28).testBit b = true) : b < 448 := by
  rw [testBit_rowP] at h
  omega

lemma one_lt (b : ℕ) (h : (1 : ℕ).testBit b = true) : b < 448 := by
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  omega

lemma testBit_blocks_cell (p q : ℕ → Bool) (i j : ℕ) (hi : i < 22) (hj : j < 28) :
    (blocks p (rowP q 28) 22).testBit (448 * i + 16 * j) = (p i && q j) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_blocks p _ (rowP_lt q) 22, testBit_rowP, Bool.and_eq_true]
  have h1 : (448 * i + 16 * j) / 448 = i := by omega
  have h2 : (448 * i + 16 * j) % 448 = 16 * j := by omega
  rw [h1, h2, show 16 * j % 16 = 0 by omega, show 16 * j / 16 = j by omega]
  constructor
  · rintro ⟨_, hp, _, _, he⟩
    exact ⟨hp, he⟩
  · rintro ⟨hp, he⟩
    exact ⟨hi, hp, rfl, hj, he⟩

lemma lor_shift (X row s : ℕ) (h : X < 2 ^ s) :
    Nat.lor X (Nat.shiftLeft row s) = 2 ^ s * row + X := by
  calc Nat.lor X (Nat.shiftLeft row s) = (row <<< s ||| X) := Nat.lor_comm _ _
    _ = row <<< s + X := (Nat.shiftLeft_add_eq_or_of_lt h row).symm
    _ = 2 ^ s * row + X := by rw [Nat.shiftLeft_eq, Nat.mul_comm]

lemma blocks_succ (p : ℕ → Bool) (row k : ℕ) : blocks p row (k + 1) =
    cond (p k) (Nat.lor (blocks p row k) (Nat.shiftLeft row (448 * k))) (blocks p row k) := rfl

lemma one_le_pow2 (W : ℕ) : 1 ≤ 2 ^ W := Nat.one_le_two_pow

lemma one_lt_pow2 (W : ℕ) (hW : W ≠ 0) : 1 < 2 ^ W := Nat.one_lt_two_pow hW

lemma lt_pow2_of_testBit (x W : ℕ) (h : ∀ i, x.testBit i = true → i < W) : x < 2 ^ W :=
  Nat.lt_pow_two_of_testBit x (fun i hi => by
    cases hx : x.testBit i
    · rfl
    · have := h i hx
      omega)

lemma blocks_lt (p : ℕ → Bool) (row : ℕ) (hrow : row < 2 ^ 448) :
    ∀ k, blocks p row k < 2 ^ (448 * k)
  | 0 => pow_pos (by norm_num) _
  | k + 1 => by
    have ih := blocks_lt p row hrow k
    have hp : 2 ^ (448 * (k + 1)) = 2 ^ (448 * k) * 2 ^ 448 := by
      rw [Nat.mul_succ, pow_add]
    rw [blocks_succ, hp]
    cases p k
    · rw [cond_false]
      calc blocks p row k < 2 ^ (448 * k) := ih
        _ = 2 ^ (448 * k) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (448 * k) * 2 ^ 448 := Nat.mul_le_mul_left _ (one_le_pow2 448)
    · rw [cond_true, lor_shift _ _ _ ih]
      calc 2 ^ (448 * k) * row + blocks p row k < 2 ^ (448 * k) * row + 2 ^ (448 * k) :=
            Nat.add_lt_add_left ih _
        _ = 2 ^ (448 * k) * (row + 1) := by rw [Nat.mul_succ]
        _ ≤ 2 ^ (448 * k) * 2 ^ 448 := Nat.mul_le_mul_left _ hrow

lemma blocks_succ_add (p : ℕ → Bool) (row : ℕ) (hrow : row < 2 ^ 448) (k : ℕ) :
    blocks p row (k + 1) = blocks p row k + cond (p k) (2 ^ (448 * k) * row) 0 := by
  rw [blocks_succ]
  cases p k
  · rw [cond_false, cond_false, Nat.add_zero]
  · rw [cond_true, cond_true, lor_shift _ _ _ (blocks_lt p row hrow k), Nat.add_comm]

/-- A label row times a row spread is the label row at each spread position. -/
lemma mul_blocks (p : ℕ → Bool) (row : ℕ) (hrow : row < 2 ^ 448) :
    ∀ k, row * blocks p 1 k = blocks p row k
  | 0 => Nat.mul_zero row
  | k + 1 => by
    rw [blocks_succ_add p 1 (one_lt_pow2 448 (by norm_num)) k, blocks_succ_add p row hrow k,
      Nat.mul_add, mul_blocks p row hrow k]
    cases p k
    · rw [cond_false, cond_false, Nat.mul_zero]
    · rw [cond_true, cond_true, Nat.mul_one, Nat.mul_comm]

lemma rowP_lt_pow (p : ℕ → Bool) : rowP p 28 < 2 ^ 448 :=
  lt_pow2_of_testBit _ 448 (rowP_lt p)

lemma labRowTab_get (d : ℕ) (hd : d < 28) :
    labRowTab.getD d 0 = rowP (fun j => bit labLeT (Nat.add (Nat.mul 28 j) d)) 28 := by
  simp [labRowTab, List.getD_eq_getElem?_getD, hd]

lemma spreadTab_get (ρ : ℕ) (hρ : ρ < 22) :
    spreadTab.getD ρ 0 = blocks (fun i => bit rowLeT (Nat.add (Nat.mul 22 i) ρ)) 1 22 := by
  simp [spreadTab, List.getD_eq_getElem?_getD, hρ]

lemma cone_eq (d : ℕ) (hv : validCell d = true) :
    Nat.mul (labRowTab.getD (Nat.div d 32) 0) (spreadTab.getD (Nat.mod d 32) 0) =
      blocks (fun i => bit rowLeT (Nat.add (Nat.mul 22 i) (Nat.mod d 32)))
        (rowP (fun j => bit labLeT (Nat.add (Nat.mul 28 j) (Nat.div d 32))) 28) 22 := by
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hv
  rw [labRowTab_get _ (by omega), spreadTab_get _ (by omega), Nat.mul_eq,
    mul_blocks _ _ (rowP_lt_pow _)]

theorem rowLe_ok : ∀ ρ < 22, ∀ ρ' < 22, bit rowLeT (Nat.add (Nat.mul 22 ρ) ρ') = forcesRow ρ ρ' := by
  decide +kernel

theorem labLe_ok : ∀ d < 28, ∀ d' < 28,
    bit labLeT (Nat.add (Nat.mul 28 d) d') = leAll (lab d') (lab d) := by
  decide +kernel

theorem rowDj_ok : ∀ ρ < 22, ∀ ρ' < 22, bit rowDjT (Nat.add (Nat.mul 22 ρ) ρ') =
    (disjL (hd ρ) (hd ρ') && (Nat.blt 15 ρ || Nat.blt 15 ρ' || !(Nat.beq (Nat.mod ρ 4) (Nat.mod ρ' 4)))) := by
  decide +kernel

theorem labDj_ok : ∀ d < 28, ∀ d' < 28,
    bit labDjT (Nat.add (Nat.mul 28 d) d') = disjL (lab d) (lab d') := by
  decide +kernel

lemma forcesCellT_eq (c c' : ℕ) (hc : validCell c = true) (hc' : validCell c' = true) :
    forcesCellT c c' = forcesCell c c' := by
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hc hc'
  unfold forcesCellT forcesCell
  rw [rowLe_ok _ (by omega) _ (by omega), labLe_ok _ (by omega) _ (by omega)]

lemma disjCellsT_eq (c c' : ℕ) (hc : validCell c = true) (hc' : validCell c' = true) :
    disjCellsT c c' = disjCells c c' := by
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hc hc'
  unfold disjCellsT disjCells
  rw [rowDj_ok _ (by omega) _ (by omega), labDj_ok _ (by omega) _ (by omega)]

lemma pairwiseDisjT_eq : ∀ (l : List ℕ), (∀ c ∈ l, validCell c = true) →
    pairwiseDisjT l = pairwiseDisj l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [pairwiseDisjT, pairwiseDisj]
    rw [pairwiseDisjT_eq xs (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    have hx := h x (List.mem_cons_self ..)
    have e : xs.all (disjCellsT x) = xs.all (disjCells x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro h' y hy
        rw [← disjCellsT_eq x y hx (h y (List.mem_cons_of_mem _ hy))]
        exact h' y hy
      · intro h' y hy
        rw [disjCellsT_eq x y hx (h y (List.mem_cons_of_mem _ hy))]
        exact h' y hy
    rw [e]

/-- Bits only at the positions `16 k` with `k < 616`. -/
private def Spread (x : ℕ) : Prop := ∀ b, x.testBit b = true → b % 16 = 0 ∧ b / 16 < 616

lemma spread_blocks (p q : ℕ → Bool) : Spread (blocks p (rowP q 28) 22) := by
  intro b hb
  rw [testBit_blocks p _ (rowP_lt q) 22, testBit_rowP] at hb
  omega

lemma spread_land (x y : ℕ) (hx : Spread x) : Spread (Nat.land x y) := by
  intro b hb
  rw [testBit_land', Bool.and_eq_true] at hb
  exact hx b hb.1

lemma fullA_cell (i j : ℕ) (hi : i < 22) (hj : j < 28) : fullA.testBit (448 * i + 16 * j) = true := by
  unfold fullA
  rw [testBit_blocks_cell _ _ i j hi hj]
  rfl

/-- The number of `k < K` with bit `16 k` set. -/
private def cntBits (K x : ℕ) : ℕ := (List.range K).countP (fun k => x.testBit (16 * k))

lemma testBit_div65536 (x j : ℕ) : (x / 65536).testBit j = x.testBit (j + 16) := by
  rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.testBit_div_two_pow]

lemma cntBits_succ (K x : ℕ) :
    cntBits (K + 1) x = (if x.testBit 0 = true then 1 else 0) + cntBits K (x / 65536) := by
  unfold cntBits
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have hp : ((fun k => x.testBit (16 * k)) ∘ Nat.succ) = (fun k => (x / 65536).testBit (16 * k)) := by
    funext k
    simp only [Function.comp, testBit_div65536]
    congr 1
  rw [hp, Nat.mul_zero, Nat.add_comm]

lemma mod65535 : ∀ K x, (∀ b, x.testBit b = true → b % 16 = 0 ∧ b / 16 < K) →
    x % 65535 = cntBits K x % 65535
  | 0, x, h => by
    have hx : x = 0 := Nat.eq_of_testBit_eq (fun i => by
      rw [Nat.zero_testBit]
      cases hb : x.testBit i
      · rfl
      · have := h i hb
        omega)
    subst hx
    rfl
  | K + 1, x, h => by
    have hb2 : x % 65536 < 2 := by
      have := Nat.lt_pow_two_of_testBit (x % 65536) (n := 1) (fun i hi => by
        rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow]
        cases hxi : x.testBit i
        · simp
        · have := h i hxi
          simp only [Bool.and_true, decide_eq_false_iff_not, not_lt]
          omega)
      simpa using this
    have hb0 : (x % 65536).testBit 0 = x.testBit 0 := by
      rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow]
      simp
    have hlow : x % 65536 = if x.testBit 0 = true then 1 else 0 := by
      rw [← hb0, Nat.testBit_zero]
      split_ifs with hh
      · simp only [decide_eq_true_eq] at hh
        omega
      · simp only [decide_eq_true_eq] at hh
        omega
    have hrec := mod65535 K (x / 65536) (fun b hb => by
      rw [testBit_div65536] at hb
      have := h (b + 16) hb
      omega)
    rw [cntBits_succ]
    generalize cntBits K (x / 65536) = c at hrec ⊢
    generalize (if x.testBit 0 = true then 1 else 0) = B at hlow ⊢
    omega

lemma cntA_eq (x : ℕ) (hx : Spread x) : cntA x = cntBits 616 x := by
  have h1 := mod65535 616 x hx
  have h2 : cntBits 616 x ≤ 616 := by
    unfold cntBits
    exact List.countP_le_length.trans (by simp)
  show x % 65535 = _
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

lemma countP_range_blocks (P : ℕ → Bool) : ∀ m, (List.range (28 * m)).countP P =
    ((List.range m).map (fun i => (List.range 28).countP (fun j => P (28 * i + j)))).sum
  | 0 => by simp
  | m + 1 => by
    rw [show 28 * (m + 1) = 28 * m + 28 by ring, List.range_add, List.countP_append,
      countP_range_blocks P m, List.range_succ (n := m), List.map_append, List.sum_append, List.countP_map]
    simp [Function.comp_def]

/-- The board closed under forcing: a present cell forces present cells. -/
private def Closed (Bd : ℕ → ℕ → Bool) : Prop :=
  ∀ c d, validCell c = true → validCell d = true → Bd (Nat.mod c 32) (Nat.div c 32) = true →
    forcesCell c d = true → Bd (Nat.mod d 32) (Nat.div d 32) = true

/-- No three pairwise disjoint cells of a witness are all present. -/
private def NoConf (Bd : ℕ → ℕ → Bool) : Prop :=
  ∀ w : List ℕ, w.length = 3 → (∀ c ∈ w, validCell c = true) → pairwiseDisj w = true →
    ∃ c ∈ w, Bd (Nat.mod c 32) (Nat.div c 32) = false

/-- The set `A` contains the board. -/
private def Dom (Bd : ℕ → ℕ → Bool) (A : ℕ) : Prop :=
  ∀ i < 22, ∀ j < 28, Bd i j = true → A.testBit (448 * i + 16 * j) = true

private def bdCnt (Bd : ℕ → ℕ → Bool) (i : ℕ) : ℕ := (List.range 28).countP (Bd i)

private def profQ (q : ℕ → Bool) (Bd : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 22).map (fun i => if q i = true then bdCnt Bd i else 0)).sum

private def goodBd (Bd : ℕ → ℕ → Bool) : Prop :=
  goodCounts (profQ (cls 0 8) Bd) (profQ (cls 8 12) Bd) (profQ (cls 12 16) Bd)
    (profQ (cls 16 21) Bd) (profQ (cls 21 22) Bd) = true

lemma goodCounts_mono {a u z d b a' u' z' d' b' : ℕ} (ha : a ≤ a') (hu : u ≤ u') (hz : z ≤ z')
    (hd : d ≤ d') (hb : b ≤ b') (h : goodCounts a' u' z' d' b' = true) :
    goodCounts a u z d b = true := by
  simp only [goodCounts, lin5, Nat.add_eq, Nat.mul_eq, Bool.and_eq_true, Nat.ble_eq] at h ⊢
  omega

lemma cnt_class (A : ℕ) (hA : Spread A) (q : ℕ → Bool) :
    cntA (Nat.land A (blocks q (rowP (fun _ => true) 28) 22)) =
      ((List.range 22).map (fun i => if q i = true then
        (List.range 28).countP (fun j => A.testBit (448 * i + 16 * j)) else 0)).sum := by
  rw [cntA_eq _ (spread_land _ _ hA)]
  unfold cntBits
  rw [show (616 : ℕ) = 28 * 22 by norm_num, countP_range_blocks]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  split_ifs with hq
  · apply List.countP_congr
    intro j hj
    rw [show 16 * (28 * i + j) = 448 * i + 16 * j by ring, testBit_land',
      testBit_blocks_cell q _ i j hi' (List.mem_range.mp hj), hq]
    simp
  · rw [List.countP_eq_zero]
    intro j hj
    rw [show 16 * (28 * i + j) = 448 * i + 16 * j by ring, testBit_land',
      testBit_blocks_cell q _ i j hi' (List.mem_range.mp hj)]
    simp [hq]

lemma leaf_sound (Bd : ℕ → ℕ → Bool) (A : ℕ) (hA : Spread A) (hD : Dom Bd A)
    (hg : goodA A = true) : goodBd Bd := by
  have key : ∀ q : ℕ → Bool, profQ q Bd ≤ cntA (Nat.land A (blocks q (rowP (fun _ => true) 28) 22)) := by
    intro q
    rw [cnt_class A hA q]
    unfold profQ
    apply List.sum_le_sum
    intro i hi
    split_ifs
    · apply List.countP_mono_left
      intro j hj hb
      exact hD i (List.mem_range.mp hi) j (List.mem_range.mp hj) hb
    · exact le_rfl
  unfold goodA clsMask at hg
  exact goodCounts_mono (key (cls 0 8)) (key (cls 8 12)) (key (cls 12 16)) (key (cls 16 21))
    (key (cls 21 22)) hg

lemma dom_removeCell (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (A : ℕ) (hD : Dom Bd A) (d : ℕ)
    (hdv : validCell d = true) (hdn : Bd (Nat.mod d 32) (Nat.div d 32) = false) :
    Dom Bd (removeCell A d) := by
  intro i hi j hj hB
  unfold removeCell
  rw [cone_eq d hdv, testBit_land', hD i hi j hj hB, Bool.true_and, testBit_xor',
    fullA_cell i j hi hj, testBit_blocks_cell _ _ i j hi hj]
  have hdv' := hdv
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hdv'
  rw [rowLe_ok i hi _ (by omega), labLe_ok j hj _ (by omega)]
  cases hf : (forcesRow i (Nat.mod d 32) && leAll (lab (Nat.div d 32)) (lab j))
  · rfl
  · exfalso
    have hm : Nat.mod (i + 32 * j) 32 = i := by
      show (i + 32 * j) % 32 = i
      omega
    have hv : Nat.div (i + 32 * j) 32 = j := by
      show (i + 32 * j) / 32 = j
      omega
    have hcv : validCell (i + 32 * j) = true := by
      simp only [validCell, hm, hv, Bool.and_eq_true, Nat.ble_eq]
      omega
    have hfc : forcesCell (i + 32 * j) d = true := by
      unfold forcesCell
      rw [hm, hv]
      exact hf
    have := hC _ d hcv hdv (by rw [hm, hv]; exact hB) hfc
    rw [this] at hdn
    exact absurd hdn (by decide)

lemma mem_cond {b : Bool} {d v : ℕ} (h : d ∈ cond b [v] []) : d = v := by
  cases b <;> simp_all

lemma rootsW_sub (x d : ℕ) (h : d ∈ rootsW x) : d ∈ unpack x := by
  unfold rootsW at h
  simp only [List.mem_append] at h
  unfold unpack
  rcases h with (h | h) | h <;> rw [mem_cond h] <;> simp

lemma witness_root (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) (x : ℕ)
    (hw : witnessOK x = true) : ∃ d ∈ rootsW x, Bd (Nat.mod d 32) (Nat.div d 32) = false := by
  by_contra hcon
  push Not at hcon
  simp only [witnessOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hw
  obtain ⟨⟨hval, hpd⟩, hcov⟩ := hw
  rw [pairwiseDisjT_eq _ hval] at hpd
  obtain ⟨c, hc, hcB⟩ := hN (unpack x) rfl hval hpd
  obtain ⟨y, hy, hyc⟩ := hcov c hc
  have hyw : y ∈ unpack x := rootsW_sub x y hy
  rw [forcesCellT_eq y c (hval y hyw) (hval c hc)] at hyc
  have hyB : Bd (Nat.mod y 32) (Nat.div y 32) = true := by
    have := hcon y hy
    simpa using this
  have := hC y c (hval y hyw) (hval c hc) hyB hyc
  rw [this] at hcB
  exact absurd hcB (by decide)

theorem run_sound (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) :
    ∀ (nodes st : List ℕ), run nodes st = true → (∀ A ∈ st, Spread A) →
      (∃ A ∈ st, Dom Bd A) → goodBd Bd := by
  intro nodes
  induction nodes with
  | nil =>
    intro st h _ hD
    obtain ⟨A, hA, _⟩ := hD
    cases st with
    | nil => simp at hA
    | cons _ _ => simp [run] at h
  | cons w rest ih =>
    intro st h hS hD
    cases st with
    | nil => simp [run] at h
    | cons A st =>
      obtain ⟨R, hR, hRD⟩ := hD
      have hSst : ∀ r ∈ st, Spread r := fun r hr => hS r (List.mem_cons_of_mem _ hr)
      simp only [run] at h
      cases h0 : Nat.beq w 0
      · rw [h0, cond_false, Bool.and_eq_true] at h
        have hSn : ∀ r ∈ (rootsW w).map (removeCell A) ++ st, Spread r := by
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
            exact spread_land _ _ (hS A (List.mem_cons_self ..))
          · exact hSst r hr
        rcases List.mem_cons.mp hR with rfl | hR'
        · obtain ⟨d, hd, hdn⟩ := witness_root Bd hC hN _ h.1
          have hdv : validCell d = true := by
            have hdw : d ∈ unpack w := rootsW_sub w d hd
            have h1' := h.1
            simp only [witnessOK, Bool.and_eq_true, List.all_eq_true] at h1'
            exact h1'.1.1 d hdw
          refine ih _ h.2 hSn ⟨removeCell R d, ?_, ?_⟩
          · exact List.mem_append_left _ (List.mem_map_of_mem hd)
          · exact dom_removeCell Bd hC R hRD d hdv hdn
        · exact ih _ h.2 hSn ⟨R, List.mem_append_right _ hR', hRD⟩
      · rw [h0, cond_true, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact leaf_sound Bd R (hS R (List.mem_cons_self ..)) hRD h.1
        · exact ih st h.2 hSst ⟨R, hR', hRD⟩

lemma dom_fullA (Bd : ℕ → ℕ → Bool) : Dom Bd fullA :=
  fun i hi j hj _ => fullA_cell i j hi hj

/-- The certificate tree in preorder. A node word is `0` for a leaf, or
`c₁ + 1024 c₂ + 2 ^ 20 c₃ + 2 ^ 30 m` for a witness of the cells `c₁, c₂, c₃` with the root mask `m`. -/
private def certList : List ℕ := [
    2470945856, 3542164964, 7197701160, 3309609441, 7199794212, 6968087616, 3343196577, 3508676036,
    8172709092, 8040588544, 8174806240, 0, 0, 0, 0, 0, 8174740768, 0, 8008241281, 0, 0, 0,
    8272457797, 0, 0, 0, 8170616040, 0, 0, 0, 3511099521, 8273306884, 0, 0, 0, 8141186368,
    8274359552, 0, 0, 0, 8008241281, 0, 0, 0, 8272262404, 0, 0, 0, 3508676036, 8173760737,
    8040588544, 8174806240, 0, 0, 0, 0, 0, 8174740768, 0, 0, 8172839013, 0, 0, 0, 8171664612,
    7972468000, 0, 0, 0, 8272262404, 0, 0, 0, 7973512480, 0, 0, 0, 3511099521, 7202935840,
    8173696288, 0, 0, 0, 8272262404, 0, 0, 0, 8173696288, 8274391265, 0, 0, 0, 8274358529, 0, 0, 0,
    7872783808, 0, 0, 0, 3508676036, 3343196577, 6901011552, 8005956928, 8171664612, 0, 0, 0,
    8140337281, 0, 0, 0, 8037446916, 0, 0, 0, 8038491396, 8039544064, 0, 0, 0, 8172643620, 0, 0, 0,
    8170616040, 0, 0, 0, 6901011552, 8272295140, 8039511328, 0, 0, 0, 8172839013, 0, 0, 0,
    7973512480, 0, 0, 0, 8272295140, 8039511328, 0, 0, 0, 8172708069, 0, 0, 0, 8004969732, 0, 0, 0,
    3343196577, 6901011552, 3511099521, 8272457797, 0, 0, 0, 8272262404, 0, 0, 0, 8172839013, 0, 0,
    0, 6901011552, 3511099521, 6599152896, 8272262404, 0, 0, 0, 0, 6599152896, 8272262404,
    8173696288, 0, 0, 0, 0, 0, 8272262404, 0, 0, 0, 6599152896, 8272262404, 0, 0, 0, 8272262404, 0,
    0, 0, 3508676036, 6901011552, 3343196577, 6964945988, 8039511328, 8171664612, 0, 0, 0,
    8140337281, 0, 0, 0, 8170616040, 0, 0, 0, 8170616040, 0, 0, 0, 6968087616, 8039511328,
    8171664612, 0, 0, 0, 8040587521, 0, 0, 0, 8170616040, 0, 0, 0, 6964945988, 8171664612, 0,
    8039510305, 0, 0, 0, 8004969732, 0, 0, 0, 8170616040, 0, 0, 0, 3343196577, 6964945988,
    8037446916, 0, 8171794533, 0, 0, 0, 0, 6897869924, 8170616040, 0, 0, 0, 8170616040, 0, 0, 0,
    6964945988, 8171663589, 8006022400, 0, 0, 0, 0, 8003925252, 0, 0, 0, 8138141925, 0, 0, 0,
    3511099521, 6968087616, 3343196577, 8171599140, 0, 0, 0, 8039543041, 0, 0, 0, 6599152896,
    3343196577, 0, 0, 0, 3343196577, 6901011552, 6964945988, 8140141888, 0, 0, 0, 0, 6964945988,
    8171599140, 0, 0, 0, 0, 6968087616, 8173696288, 0, 0, 8007001408, 0, 0, 0, 6901011552,
    6599152896, 6964945988, 8039543041, 0, 0, 0, 0, 0, 6599152896, 6964945988, 8039510305, 0, 0, 0,
    0, 0, 7202935840, 3276022465, 3508676036, 8007001408, 8141284576, 0, 8274391265, 0, 0, 0,
    8171664612, 0, 0, 0, 8173695265, 8274326944, 0, 0, 0, 0, 0, 7871772064, 0, 7871738305, 0, 0, 0,
    8172709092, 0, 0, 0, 8173663680, 8274391265, 0, 0, 0, 8174739745, 0, 0, 0, 8005955905, 0, 0, 0,
    3508676036, 8039510305, 8141284576, 0, 8274359552, 0, 0, 0, 8039544064, 0, 0, 0, 7840241248,
    8174740768, 0, 0, 0, 0, 8039445057, 0, 0, 0, 7772153440, 7839294880, 0, 0, 0, 7773196897, 0, 0,
    0, 0, 8140140865, 8173696288, 0, 0, 0, 7840272865, 0, 0, 0, 7839228385, 0, 0, 0, 6901011552,
    3276022465, 3508676036, 7199794212, 7973479744, 8007066880, 8173761760, 0, 0, 0, 8040587521, 0,
    0, 0, 8171664612, 0, 0, 0, 8173695265, 8273502277, 0, 0, 0, 0, 8005955905, 0, 0, 0, 7871739328,
    8171664612, 0, 0, 0, 8172708069, 0, 0, 0, 8139187428, 0, 0, 0, 6968087616, 7973479744,
    8039544064, 0, 0, 0, 8039510305, 0, 0, 0, 7871772064, 0, 0, 0, 8005956928, 8171664612, 0, 0, 0,
    7973478721, 0, 0, 0, 7805740480, 0, 0, 0, 6599152896, 7199794212, 8039510305, 8173696288, 0, 0,
    0, 7840273888, 0, 0, 0, 7806752224, 0, 0, 0, 6968087616, 8039510305, 7873861024, 0, 0, 0,
    7840273888, 0, 0, 0, 3341198660, 0, 0, 8005955905, 3341198660, 0, 0, 0, 0, 7199794212,
    8140141888, 0, 0, 0, 7871738305, 0, 0, 0, 3508676036, 7839229408, 8007065857, 8173761760, 0, 0,
    0, 8173696288, 0, 0, 0, 8171664612, 0, 0, 0, 8140108257, 8141186368, 0, 0, 0, 0, 7672664641, 0,
    0, 0, 7772153440, 7972466977, 0, 0, 0, 0, 7771140673, 0, 0, 0, 6599152896, 7872751168,
    8173696288, 0, 0, 0, 7806751201, 0, 0, 0, 7838152288, 0, 0, 0, 7839196768, 8140141888, 0, 0, 0,
    0, 0, 3508676036, 7199794212, 7839229408, 8171664612, 0, 8039510305, 0, 0, 0, 0, 3276022465,
    8140140865, 0, 0, 0, 7872750145, 8140140865, 0, 0, 0, 0, 0, 7772153440, 8171664612, 0, 0, 0,
    3276022465, 0, 0, 7771140673, 0, 0, 0, 7972434241, 8171664612, 0, 0, 0, 7872783808, 0, 0, 0,
    7805740480, 0, 0, 0, 6599152896, 7199794212, 7872782785, 8272294117, 0, 0, 0, 8039445057, 0, 0,
    0, 7838183905, 0, 0, 0, 8005955905, 0, 0, 0, 7199794212, 7839196768, 8272262404, 0, 0, 0,
    3276022465, 0, 0, 0, 7871738305, 0, 0, 0, 6962852936, 3508676036, 3343196577, 6901011552,
    6964945988, 8038491396, 0, 0, 7972435264, 0, 0, 0, 7972435264, 0, 0, 0, 6964945988, 8037446916,
    0, 0, 0, 6897869924, 8003924229, 0, 0, 0, 7969322280, 0, 0, 0, 6968087616, 3309609441,
    8138240133, 8039511328, 0, 0, 0, 7973512480, 0, 0, 0, 8036398344, 0, 0, 0, 8038491396,
    8005956928, 0, 0, 0, 7872783808, 0, 0, 0, 7973512480, 0, 0, 0, 6901011552, 3309609441,
    6964945988, 8005099653, 0, 8006021377, 0, 0, 0, 0, 8003924229, 0, 0, 0, 8038491396, 7805740480,
    0, 0, 0, 8139285636, 0, 0, 0, 8003924229, 0, 0, 0, 3309609441, 6964945988, 8004969732, 0, 0, 0,
    8003924229, 0, 0, 0, 8038491396, 7871739328, 0, 0, 0, 0, 8003924229, 0, 0, 0, 3309609441,
    6968087616, 3343196577, 3511099521, 0, 8007001408, 0, 0, 0, 3511099521, 0, 8039511328, 0, 0, 0,
    3511099521, 3341198660, 0, 0, 3343196577, 6901011552, 0, 0, 6901011552, 6599152896, 6964945988,
    8037609573, 0, 0, 0, 0, 0, 6599152896, 0, 0, 6968087616, 7872783808, 0, 0, 0, 6901011552,
    6599152896, 7871739328, 0, 0, 0, 8005956928, 0, 0, 0, 6599152896, 7872783808, 0, 0, 0, 0,
    6901011552, 3508676036, 3343196577, 0, 7972466977, 0, 0, 0, 6599152896, 0, 0, 6897869924,
    3343196577, 0, 0, 6895776872, 0, 0, 3309609441, 3544686657, 3709871716, 8175001633, 0, 0, 0,
    3712589825, 0, 0, 6968087616, 3343196577, 3709871716, 3511099521, 8273535013, 0, 0, 0,
    8174936161, 0, 0, 8007196801, 0, 0, 0, 3511099521, 0, 7974719617, 0, 0, 0, 3709871716,
    3511099521, 8174708160, 0, 0, 0, 8274358529, 8274326944, 0, 0, 0, 0, 7873828288, 0, 0, 0,
    3511099521, 0, 8008110337, 0, 0, 0, 3343196577, 6901011552, 3709871716, 3511099521, 0,
    8140337281, 0, 0, 0, 0, 3709871716, 8172708069, 0, 0, 0, 0, 6901011552, 3709871716, 3511099521,
    0, 6599152896, 8173663680, 0, 0, 0, 0, 3511099521, 0, 0, 3709871716, 6599152896, 8173695265, 0,
    0, 0, 0, 0, 6599152896, 6968087616, 3709871716, 3276022465, 8173695265, 8274326944, 0, 0, 0,
    7873860001, 0, 0, 0, 7872782785, 0, 0, 0, 8173662657, 8274326944, 0, 0, 0, 7840272865, 0, 0, 0,
    7672664641, 0, 0, 0, 3276022465, 7974555937, 0, 0, 0, 7806783937, 0, 0, 0, 6901011552,
    3709871716, 3276022465, 8140140865, 8173663680, 0, 0, 0, 0, 0, 7872750145, 8173695265, 0, 0, 0,
    0, 7773196897, 0, 0, 0, 3276022465, 8007000385, 0, 0, 0, 7639142881, 0, 0, 0, 3709871716,
    3276022465, 8140140865, 0, 0, 0, 7872750145, 8140140865, 0, 0, 0, 0, 0, 7639142881, 0, 0, 0,
    3709871716, 6901011552, 3276022465, 8140140865, 0, 0, 0, 8006936160, 0, 0, 0, 6532076832,
    7872750145, 0, 0, 0, 8006936160, 0, 0, 0, 6532076832, 3276022465, 0, 6901011552, 0, 0,
    6465099200, 0, 0]

theorem cert_ok : run certList [fullA] = true := by
  decide +kernel

/-- Every closed board with no three disjoint cells satisfies the three leaf conditions. -/
theorem board_good (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) : goodBd Bd :=
  run_sound Bd hC hN _ [fullA] cert_ok
    (fun A hA => by
      rw [List.mem_singleton] at hA
      subst hA
      exact spread_blocks _ _)
    ⟨fullA, List.mem_singleton_self _, dom_fullA Bd⟩

/- ### Rows of label pairs, their closure and their board

A row function `R T g` gives, for a head trace `T` and a tag `g`, the set of label pairs of the
present cells. Pair rows do not depend on the tag. -/

/-- The head trace of the row `ρ`, as a set of head vertices. -/
private def headSet (ρ : ℕ) : Finset (Fin 4) := Finset.univ.filter (fun z => memB z.val (hd ρ))

/-- The label pair `d`, as a set of labels. -/
private def labSet (d : ℕ) : Finset (Fin 8) := Finset.univ.filter (fun z => memB z.val (lab d))

/-- The tag of the row `ρ`. -/
private def tg (ρ : ℕ) : Fin 4 := ⟨ρ % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The smaller and the larger head vertex of a pair row. -/
private def pa (ρ : ℕ) : ℕ := (hd ρ).getD 0 0

private def pb (ρ : ℕ) : ℕ := (hd ρ).getD 1 0

/-- The smaller and the larger label of a label pair. -/
private def la (d : ℕ) : ℕ := (lab d).getD 0 0

private def lb (d : ℕ) : ℕ := (lab d).getD 1 0

lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl

theorem rows_sing : ∀ ρ < 16, hd ρ = [ρ / 4] := by
  decide +kernel

theorem rows_pair : ∀ ρ < 22, 16 ≤ ρ → hd ρ = [pa ρ, pb ρ] ∧ pa ρ < pb ρ ∧ pb ρ < 4 := by
  decide +kernel

theorem labs_shape : ∀ d < 28, lab d = [la d, lb d] ∧ la d < lb d ∧ lb d < 8 := by
  decide +kernel

/-- The bit mask of the members `z < w` of a list. -/
private def maskL (w : ℕ) (L : List ℕ) : ℕ :=
  ((List.range w).map (fun z => cond (memB z L) (Nat.shiftLeft 1 z) 0)).sum

theorem lab_masks_nodup : ((List.range 28).map (fun d => maskL 8 (lab d))).Nodup := by
  decide +kernel

lemma nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

lemma memB_iff (x : ℕ) (l : List ℕ) : memB x l = true ↔ x ∈ l := by
  simp [memB, List.any_eq_true, Nat.beq_eq]

lemma mem_headSet (ρ : ℕ) (z : Fin 4) : z ∈ headSet ρ ↔ z.val ∈ hd ρ := by
  simp [headSet, memB_iff]

lemma mem_labSet (d : ℕ) (z : Fin 8) : z ∈ labSet d ↔ z.val ∈ lab d := by
  simp [labSet, memB_iff]

lemma headSet_sing (ρ : ℕ) (h : ρ < 16) : headSet ρ = {⟨ρ / 4, by omega⟩} := by
  ext z
  rw [mem_headSet, rows_sing ρ h, Finset.mem_singleton, Fin.ext_iff]
  simp

lemma headSet_pair_aux (ρ a b : ℕ) (hab : a < b) (hb : b < 4) (h : hd ρ = [a, b]) :
    headSet ρ = {⟨a, by omega⟩, ⟨b, hb⟩} := by
  ext z
  rw [mem_headSet, h, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  simp

lemma headSet_pair (ρ : ℕ) (h1 : ρ < 22) (h2 : 16 ≤ ρ) :
    headSet ρ = {⟨pa ρ, by have := rows_pair ρ h1 h2; omega⟩, ⟨pb ρ, (rows_pair ρ h1 h2).2.2⟩} :=
  headSet_pair_aux ρ _ _ (rows_pair ρ h1 h2).2.1 (rows_pair ρ h1 h2).2.2 (rows_pair ρ h1 h2).1

lemma labSet_eq_aux (d a b : ℕ) (hab : a < b) (hb : b < 8) (h : lab d = [a, b]) :
    labSet d = {⟨a, by omega⟩, ⟨b, hb⟩} := by
  ext z
  rw [mem_labSet, h, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  simp

lemma labSet_eq (d : ℕ) (h : d < 28) :
    labSet d = {⟨la d, by have := labs_shape d h; omega⟩, ⟨lb d, (labs_shape d h).2.2⟩} :=
  labSet_eq_aux d _ _ (labs_shape d h).2.1 (labs_shape d h).2.2 (labs_shape d h).1

lemma headSet_card (ρ : ℕ) (h : ρ < 22) : (headSet ρ).card = if ρ < 16 then 1 else 2 := by
  split_ifs with h16
  · rw [headSet_sing ρ h16, Finset.card_singleton]
  · rw [headSet_pair ρ h (by omega), Finset.card_pair]
    intro he
    rw [Fin.ext_iff] at he
    have := rows_pair ρ h (by omega)
    simp only at he
    omega

lemma labSet_card (d : ℕ) (h : d < 28) : (labSet d).card = 2 := by
  rw [labSet_eq d h, Finset.card_pair]
  intro he
  rw [Fin.ext_iff] at he
  have := labs_shape d h
  simp only at he
  omega

/-- The board of a row function `R`: cell `(ρ, d)` is present when the label pair `d` lies in the
row of the head and tag of `ρ`. -/
private def bdOf (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (ρ d : ℕ) : Bool :=
  decide (labSet d ∈ R (headSet ρ) (tg ρ))

/-- Lowering a head vertex keeps a row inside the lowered row. -/
private def ShiftClosed (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Finset (Fin 4)) (g x y : Fin 4), x < y → y ∈ T → x ∉ T → R T g ⊆ R (insert x (T.erase y)) g

/-- A singleton row lies in the row of every pair that contains its head vertex. -/
private def AddClosed (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Finset (Fin 4)) (v g g' : Fin 4), v ∉ T → T.card = 1 → R T g ⊆ R (insert v T) g'

/-- Pair rows do not depend on the tag. -/
private def PairFree (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Finset (Fin 4)) (g g' : Fin 4), T.card = 2 → R T g = R T g'

/-- A singleton row shrinks as its tag grows. -/
private def TagClosed (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Finset (Fin 4)) (g g' : Fin 4), T.card = 1 → g' ≤ g → R T g ⊆ R T g'

private def LabelShifted (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Finset (Fin 4)) (g : Fin 4) (x y : Fin 8), x < y → UV.compression {x} {y} (R T g) = R T g

/-- No three cells with pairwise disjoint heads, pairwise disjoint label pairs, and distinct tags
for two singleton heads. -/
private def NoConfR (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  ∀ (T : Fin 3 → Finset (Fin 4)) (g : Fin 3 → Fin 4) (E : Fin 3 → Finset (Fin 8)),
    (∀ k, E k ∈ R (T k) (g k)) → (∀ k, (T k).Nonempty) →
    (∀ k l, k ≠ l → Disjoint (T k) (T l) ∧ Disjoint (E k) (E l) ∧
      ((T k).card = 1 → (T l).card = 1 → g k ≠ g l)) → False

lemma shift_pair_mem {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : ∀ (x y : Fin m), x < y → UV.compression {x} {y} G = G) (x y z : Fin m) (hxy : x < y)
    (hzx : z ≠ x) (hzy : z ≠ y) (h : ({y, z} : Finset (Fin m)) ∈ G) :
    ({x, z} : Finset (Fin m)) ∈ G := by
  have hx : x ∉ ({y, z} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hxy, fun h' => hzx h'.symm⟩
  have := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.shifted_mem
    G hG _ h x y hxy hx (by simp)
  have he : ((({y, z} : Finset (Fin m)) ∪ {x}) \ {y}) = {x, z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(h1 | h1) | h1, h2⟩
      · exact absurd h1 h2
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact ⟨Or.inr h1, by rw [h1]; exact ne_of_lt hxy⟩
      · exact ⟨Or.inl (Or.inr h1), by rw [h1]; exact hzy⟩
  rwa [he] at this

/-- In a shifted family of pairs, a coordinatewise smaller pair is present. -/
lemma pair_down {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : ∀ (x y : Fin m), x < y → UV.compression {x} {y} G = G) (a b a' b' : ℕ) (hab : a < b)
    (hb : b < m) (hab' : a' < b') (h1 : a' ≤ a) (h2 : b' ≤ b)
    (hmem : ({⟨a, by omega⟩, ⟨b, hb⟩} : Finset (Fin m)) ∈ G) :
    ({⟨a', by omega⟩, ⟨b', by omega⟩} : Finset (Fin m)) ∈ G := by
  have step1 : ({⟨a', by omega⟩, ⟨b, hb⟩} : Finset (Fin m)) ∈ G := by
    rcases Nat.lt_or_ge a' a with h | h
    · exact shift_pair_mem G hG _ _ _ (Fin.mk_lt_mk.mpr h)
        (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega)
        (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega) hmem
    · have : a' = a := by omega
      subst this
      exact hmem
  rcases Nat.lt_or_ge b' b with h | h
  · have e1 : ({⟨a', by omega⟩, ⟨b, hb⟩} : Finset (Fin m)) = {⟨b, hb⟩, ⟨a', by omega⟩} :=
      Finset.pair_comm _ _
    have e2 : ({⟨a', by omega⟩, ⟨b', by omega⟩} : Finset (Fin m)) =
        {⟨b', by omega⟩, ⟨a', by omega⟩} := Finset.pair_comm _ _
    rw [e1] at step1
    rw [e2]
    exact shift_pair_mem G hG _ _ _ (Fin.mk_lt_mk.mpr h)
      (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega)
      (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega) step1
  · have : b' = b := by omega
    subst this
    exact step1

lemma pair_closure (G : Finset (Finset (Fin 8)))
    (hG : ∀ (x y : Fin 8), x < y → UV.compression {x} {y} G = G) (j f : ℕ) (hj : j < 28)
    (hf : f < 28) (hle : leAll (lab f) (lab j) = true) (hmem : labSet j ∈ G) : labSet f ∈ G := by
  have sj := labs_shape j hj
  have sf := labs_shape f hf
  rw [sj.1, sf.1] at hle
  simp only [leAll, Bool.and_eq_true, Nat.ble_eq, Bool.and_true] at hle
  rw [labSet_eq j hj] at hmem
  rw [labSet_eq f hf]
  exact pair_down G hG _ _ _ _ sj.2.1 sj.2.2 sf.2.1 hle.1 hle.2 hmem

/-- Lowering one vertex of a pair head. -/
lemma pair_shift (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hS : ShiftClosed R)
    (g : Fin 4) (a b a' : ℕ) (hab : a < b) (hb : b < 4) (h1 : a' ≤ a) :
    R {⟨a, by omega⟩, ⟨b, hb⟩} g ⊆ R {⟨a', by omega⟩, ⟨b, hb⟩} g := by
  rcases Nat.lt_or_ge a' a with h | h
  · have hx : (⟨a', by omega⟩ : Fin 4) ∉ ({⟨a, by omega⟩, ⟨b, hb⟩} : Finset (Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have := hS {⟨a, by omega⟩, ⟨b, hb⟩} g ⟨a', by omega⟩ ⟨a, by omega⟩ (Fin.mk_lt_mk.mpr h)
      (by simp) hx
    have he : insert (⟨a', by omega⟩ : Fin 4) (({⟨a, by omega⟩, ⟨b, hb⟩} : Finset (Fin 4)).erase
        ⟨a, by omega⟩) = {⟨a', by omega⟩, ⟨b, hb⟩} := by
      rw [Finset.erase_insert (by simp only [Finset.mem_singleton, Fin.mk.injEq]; omega)]
    rwa [he] at this
  · have : a' = a := by omega
    subst this
    exact Finset.Subset.refl _

lemma pair_shift2 (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hS : ShiftClosed R)
    (g : Fin 4) (a b b' : ℕ) (hab : a < b') (hb : b < 4) (h1 : b' ≤ b) :
    R {⟨a, by omega⟩, ⟨b, hb⟩} g ⊆ R {⟨a, by omega⟩, ⟨b', by omega⟩} g := by
  rcases Nat.lt_or_ge b' b with h | h
  · have hx : (⟨b', by omega⟩ : Fin 4) ∉ ({⟨a, by omega⟩, ⟨b, hb⟩} : Finset (Fin 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have := hS {⟨a, by omega⟩, ⟨b, hb⟩} g ⟨b', by omega⟩ ⟨b, hb⟩ (Fin.mk_lt_mk.mpr h)
      (by simp) hx
    have he : insert (⟨b', by omega⟩ : Fin 4) (({⟨a, by omega⟩, ⟨b, hb⟩} : Finset (Fin 4)).erase
        ⟨b, hb⟩) = {⟨a, by omega⟩, ⟨b', by omega⟩} := by
      rw [Finset.erase_insert_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega),
        Finset.erase_singleton, Finset.pair_comm]
      rfl
    rwa [he] at this
  · have : b' = b := by omega
    subst this
    exact Finset.Subset.refl _

lemma sing_shift (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hS : ShiftClosed R)
    (g : Fin 4) (i i' : ℕ) (hi : i < 4) (h1 : i' ≤ i) :
    R {⟨i, hi⟩} g ⊆ R {⟨i', by omega⟩} g := by
  rcases Nat.lt_or_ge i' i with h | h
  · have := hS {⟨i, hi⟩} g ⟨i', by omega⟩ ⟨i, hi⟩ (Fin.mk_lt_mk.mpr h) (by simp)
      (by simp only [Finset.mem_singleton, Fin.ext_iff]; omega)
    have he : insert (⟨i', by omega⟩ : Fin 4) (({⟨i, hi⟩} : Finset (Fin 4)).erase ⟨i, hi⟩) =
        {⟨i', by omega⟩} := by
      rw [Finset.erase_singleton]
      rfl
    rwa [he] at this
  · have : i' = i := by omega
    subst this
    exact Finset.Subset.refl _

/-- The row of `ρ` lies in the row of every row that `ρ` forces. -/
lemma row_closure (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hS : ShiftClosed R)
    (hA : AddClosed R) (hP : PairFree R) (hT : TagClosed R) (ρ ρ' : ℕ) (h : ρ < 22) (h' : ρ' < 22)
    (hf : forcesRow ρ ρ' = true) : R (headSet ρ) (tg ρ) ⊆ R (headSet ρ') (tg ρ') := by
  simp only [forcesRow, forcesH, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, nmod] at hf
  obtain ⟨⟨hlen, hle⟩, htag⟩ := hf
  by_cases h16 : ρ < 16
  · rw [headSet_sing ρ h16]
    rw [rows_sing ρ h16] at hlen hle
    by_cases h16' : ρ' < 16
    · rw [headSet_sing ρ' h16']
      rw [rows_sing ρ' h16'] at hle
      simp only [leAll, Nat.ble_eq, Bool.and_true] at hle
      have ht : ρ' % 4 ≤ ρ % 4 := by omega
      refine (sing_shift R hS (tg ρ) (ρ / 4) (ρ' / 4) (by omega) hle).trans ?_
      exact hT _ _ _ (Finset.card_singleton _) (Fin.mk_le_mk.mpr ht)
    · have hp := rows_pair ρ' h' (by omega)
      rw [headSet_pair ρ' h' (by omega)]
      rw [hp.1] at hle
      simp only [leAll, Nat.ble_eq, Bool.and_true] at hle
      refine (sing_shift R hS (tg ρ) (ρ / 4) (pa ρ') (by omega) hle).trans ?_
      have hv : (⟨pb ρ', hp.2.2⟩ : Fin 4) ∉ ({⟨pa ρ', by omega⟩} : Finset (Fin 4)) := by
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      have := hA {⟨pa ρ', by omega⟩} ⟨pb ρ', hp.2.2⟩ (tg ρ) (tg ρ') hv (Finset.card_singleton _)
      rwa [Finset.pair_comm] at this
  · have hp := rows_pair ρ h (by omega)
    rw [hp.1] at hlen hle
    by_cases h16' : ρ' < 16
    · rw [rows_sing ρ' h16'] at hlen
      simp at hlen
    · have hp' := rows_pair ρ' h' (by omega)
      rw [hp'.1] at hle
      simp only [leAll, Bool.and_eq_true, Nat.ble_eq, Bool.and_true] at hle
      rw [headSet_pair ρ h (by omega), headSet_pair ρ' h' (by omega)]
      have c2 : ({⟨pa ρ', by omega⟩, ⟨pb ρ', hp'.2.2⟩} : Finset (Fin 4)).card = 2 := by
        rw [Finset.card_pair]
        simp only [ne_eq, Fin.ext_iff]
        omega
      rw [hP _ (tg ρ') (tg ρ) c2]
      refine (pair_shift R hS (tg ρ) (pa ρ) (pb ρ) (pa ρ') hp.2.1 hp.2.2 hle.1).trans ?_
      exact pair_shift2 R hS (tg ρ) (pa ρ') (pb ρ) (pb ρ') hp'.2.1 hp.2.2 hle.2

lemma closed_bdOf (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hS : ShiftClosed R)
    (hA : AddClosed R) (hP : PairFree R) (hT : TagClosed R) (hL : LabelShifted R) :
    Closed (bdOf R) := by
  intro c d hc hd hB hf
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hc hd
  simp only [forcesCell, Bool.and_eq_true] at hf
  simp only [bdOf, decide_eq_true_eq] at hB ⊢
  have h1 := row_closure R hS hA hP hT _ _ (by omega) (by omega) hf.1 hB
  exact pair_closure _ (hL _ _) _ _ (by omega) (by omega) hf.2 h1

lemma pairwiseDisj_iff (l : List ℕ) :
    pairwiseDisj l = true ↔ l.Pairwise (fun a b => disjCells a b = true) := by
  induction l with
  | nil => simp [pairwiseDisj]
  | cons x xs ih =>
    simp only [pairwiseDisj, Bool.and_eq_true, List.all_eq_true, ih, List.pairwise_cons]

lemma disjoint_of_disjL {w : ℕ} {a b : List ℕ} (h : disjL a b = true) :
    Disjoint ((Finset.univ : Finset (Fin w)).filter (fun z => memB z.val a))
      (Finset.univ.filter (fun z => memB z.val b)) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hza hzb
  simp only [disjL, List.all_eq_true, Bool.not_eq_true'] at h
  have := h z.val ((memB_iff _ _).mp hza)
  rw [hzb] at this
  exact absurd this (by decide)

lemma cell_facts (c c' : ℕ) (hc : c % 32 < 22) (hc' : c' % 32 < 22) (h : disjCells c c' = true) :
    Disjoint (headSet (c % 32)) (headSet (c' % 32)) ∧ Disjoint (labSet (c / 32)) (labSet (c' / 32)) ∧
      ((headSet (c % 32)).card = 1 → (headSet (c' % 32)).card = 1 → tg (c % 32) ≠ tg (c' % 32)) := by
  simp only [disjCells, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', nbeq,
    decide_eq_false_iff_not, nmod, ndiv] at h
  refine ⟨disjoint_of_disjL h.1.1, disjoint_of_disjL h.2, fun c1 c2 => ?_⟩
  rw [headSet_card _ hc] at c1
  rw [headSet_card _ hc'] at c2
  split_ifs at c1 c2 with h1 h2 <;> try omega
  intro he
  simp only [tg, Fin.mk.injEq] at he
  rcases h.1.2 with (h3 | h3) | h3
  · omega
  · omega
  · exact h3 he

lemma cell_swap {c c' : ℕ}
    (h : Disjoint (headSet (c % 32)) (headSet (c' % 32)) ∧ Disjoint (labSet (c / 32)) (labSet (c' / 32)) ∧
      ((headSet (c % 32)).card = 1 → (headSet (c' % 32)).card = 1 → tg (c % 32) ≠ tg (c' % 32))) :
    Disjoint (headSet (c' % 32)) (headSet (c % 32)) ∧ Disjoint (labSet (c' / 32)) (labSet (c / 32)) ∧
      ((headSet (c' % 32)).card = 1 → (headSet (c % 32)).card = 1 → tg (c' % 32) ≠ tg (c % 32)) :=
  ⟨h.1.symm, h.2.1.symm, fun h1 h2 => (h.2.2 h2 h1).symm⟩

lemma noConf_bdOf (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hN : NoConfR R) :
    NoConf (bdOf R) := by
  intro w hlen hval hpd
  by_contra hcon
  push Not at hcon
  match w, hlen with
  | [c0, c1, c2], _ =>
    simp only [pairwiseDisj, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpd
    have hv : ∀ c ∈ [c0, c1, c2], c % 32 < 22 := by
      intro c hc
      have := hval c hc
      simp only [validCell, Bool.and_eq_true, Nat.ble_eq, nmod, ndiv] at this
      omega
    have hb : ∀ c ∈ [c0, c1, c2], labSet (c / 32) ∈ R (headSet (c % 32)) (tg (c % 32)) := by
      intro c hc
      have := hcon c hc
      simpa [bdOf, nmod, ndiv] using this
    have v0 := hv c0 (by simp)
    have v1 := hv c1 (by simp)
    have v2 := hv c2 (by simp)
    have f01 := cell_facts c0 c1 v0 v1 hpd.1.1
    have f02 := cell_facts c0 c2 v0 v2 hpd.1.2
    have f12 := cell_facts c1 c2 v1 v2 hpd.2
    have ne : ∀ c, c % 32 < 22 → (headSet (c % 32)).Nonempty := by
      intro c hc
      rw [← Finset.card_pos, headSet_card _ hc]
      split_ifs <;> omega
    apply hN (fun k => headSet (![c0, c1, c2] k % 32)) (fun k => tg (![c0, c1, c2] k % 32))
      (fun k => labSet (![c0, c1, c2] k / 32))
    · intro k
      fin_cases k
      · exact hb c0 (by simp)
      · exact hb c1 (by simp)
      · exact hb c2 (by simp)
    · intro k
      fin_cases k
      · exact ne c0 v0
      · exact ne c1 v1
      · exact ne c2 v2
    · intro k l hkl
      fin_cases k <;> fin_cases l
      all_goals first
        | exact absurd rfl hkl
        | exact f01
        | exact cell_swap f01
        | exact f02
        | exact cell_swap f02
        | exact f12
        | exact cell_swap f12

/- ### Compression of the tags and of the labels -/

/-- The rows of a board: label pairs only, no three disjoint cells, closed under head moves, and
pair rows free of the tag. -/
private def RowsOK (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  (∀ T g, R T g ⊆ Finset.powersetCard 2 Finset.univ) ∧ NoConfR R ∧ ShiftClosed R ∧ AddClosed R ∧
    PairFree R

/-- Two row functions with the same tag sums for each head, and the same rows of size two. -/
private def SameCnt (R R' : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  (∀ T, ∑ g, (R' T g).card = ∑ g, (R T g).card) ∧ (∀ T g, T.card ≠ 1 → (R' T g).card = (R T g).card)

lemma sameCnt_trans {R R' R'' : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))}
    (h1 : SameCnt R R') (h2 : SameCnt R' R'') : SameCnt R R'' :=
  ⟨fun T => (h2.1 T).trans (h1.1 T), fun T g hT => (h2.2 T g hT).trans (h1.2 T g hT)⟩

/-- The tag compression of the tags `x < y`: on singleton heads the row of `x` becomes the union
and the row of `y` the intersection of the two rows. -/
private def tagC (x y : Fin 4) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) :
    Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)) := fun T g =>
  if T.card = 1 then (if g = x then R T x ∪ R T y else if g = y then R T x ∩ R T y else R T g)
  else R T g

lemma tagC_x {x y : Fin 4} {R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))} {T : Finset (Fin 4)}
    (hT : T.card = 1) : tagC x y R T x = R T x ∪ R T y := by
  unfold tagC
  rw [if_pos hT, if_pos rfl]

lemma tagC_y {x y : Fin 4} {R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))} {T : Finset (Fin 4)}
    (hT : T.card = 1) (hxy : x ≠ y) : tagC x y R T y = R T x ∩ R T y := by
  unfold tagC
  rw [if_pos hT, if_neg hxy.symm, if_pos rfl]

lemma tagC_o {x y g : Fin 4} {R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))} {T : Finset (Fin 4)}
    (hgx : g ≠ x) (hgy : g ≠ y) : tagC x y R T g = R T g := by
  unfold tagC
  split_ifs <;> rfl

lemma tagC_n {x y g : Fin 4} {R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))} {T : Finset (Fin 4)}
    (hT : T.card ≠ 1) : tagC x y R T g = R T g := by
  unfold tagC
  rw [if_neg hT]

lemma tagC_sub (x y : Fin 4) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (T : Finset (Fin 4))
    (g : Fin 4) : tagC x y R T g ⊆ R T x ∪ R T y ∪ R T g := by
  unfold tagC
  intro E hE
  split_ifs at hE with h1 h2 h3
  · simp only [Finset.mem_union] at hE ⊢
    tauto
  · simp only [Finset.mem_inter] at hE
    simp only [Finset.mem_union]
    tauto
  · simp only [Finset.mem_union]
    tauto
  · simp only [Finset.mem_union]
    tauto

lemma tagC_mono (x y : Fin 4) {R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))}
    (T T' : Finset (Fin 4)) (hc : T.card = T'.card) (h : ∀ g, R T g ⊆ R T' g) (g : Fin 4) :
    tagC x y R T g ⊆ tagC x y R T' g := by
  unfold tagC
  rw [hc]
  split_ifs
  · exact Finset.union_subset_union (h x) (h y)
  · exact Finset.inter_subset_inter (h x) (h y)
  · exact h g
  · exact h g

lemma noConf_tagC (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hN : NoConfR R)
    (x y : Fin 4) : NoConfR (tagC x y R) := by
  intro T g E hf hne hd
  by_cases hall : ∀ k, E k ∈ R (T k) (g k)
  · exact hN T g E hall hne hd
  push Not at hall
  obtain ⟨k0, hk0⟩ := hall
  have hc0 : (T k0).card = 1 := by
    by_contra hc
    have := hf k0
    simp only [tagC, if_neg hc] at this
    exact hk0 this
  have hg0 : g k0 = x := by
    have := hf k0
    simp only [tagC, if_pos hc0] at this
    split_ifs at this with h1 h2
    · exact h1
    · exact absurd (Finset.mem_inter.mp this).2 (by rw [← h2]; exact hk0)
    · exact absurd this hk0
  have hy0 : E k0 ∈ R (T k0) y := by
    have := hf k0
    simp only [tagC, if_pos hc0, if_pos hg0, Finset.mem_union] at this
    rcases this with h | h
    · rw [hg0] at hk0
      exact absurd h hk0
    · exact h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap x y
  apply hN T (fun k => if (T k).card = 1 then σ (g k) else g k) E
  · intro k
    by_cases hk1 : (T k).card = 1
    · simp only [if_pos hk1]
      have hk := hf k
      simp only [tagC, if_pos hk1] at hk
      by_cases hgx : g k = x
      · by_cases hkk : k = k0
        · subst hkk
          rw [hgx, Equiv.swap_apply_left]
          exact hy0
        · exfalso
          have := (hd k k0 hkk).2.2 hk1 hc0
          rw [hgx, hg0] at this
          exact this rfl
      · by_cases hgy : g k = y
        · rw [if_neg hgx, if_pos hgy] at hk
          rw [hgy, Equiv.swap_apply_right]
          exact (Finset.mem_inter.mp hk).1
        · rw [if_neg hgx, if_neg hgy] at hk
          rw [Equiv.swap_apply_of_ne_of_ne hgx hgy]
          exact hk
    · simp only [if_neg hk1]
      have hk := hf k
      simp only [tagC, if_neg hk1] at hk
      exact hk
  · exact hne
  · intro k l hkl
    refine ⟨(hd k l hkl).1, (hd k l hkl).2.1, fun c1 c2 => ?_⟩
    simp only [if_pos c1, if_pos c2]
    exact fun h => (hd k l hkl).2.2 c1 c2 (σ.injective h)

lemma rowsOK_tagC (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (h : RowsOK R)
    (x y : Fin 4) : RowsOK (tagC x y R) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, noConf_tagC R h2 x y, ?_, ?_, ?_⟩
  · intro T g E hE
    have := tagC_sub x y R T g hE
    simp only [Finset.mem_union] at this
    rcases this with (h | h) | h <;> exact h1 _ _ h
  · intro T g a b hab hb ha
    have hcard : (insert a (T.erase b)).card = T.card := by
      rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hb]
      have := Finset.card_pos.mpr ⟨b, hb⟩
      omega
    exact tagC_mono x y T _ hcard.symm (fun g' => h3 T g' a b hab hb ha) g
  · intro T v g g' hv hc E hE
    have hc2 : (insert v T).card = 2 := by rw [Finset.card_insert_of_notMem hv, hc]
    have hE' := tagC_sub x y R T g hE
    simp only [tagC, hc2, show (2 : ℕ) ≠ 1 by norm_num, if_false]
    simp only [Finset.mem_union] at hE'
    rcases hE' with (h | h) | h <;> exact h4 T v _ g' hv hc h
  · intro T g g' hT
    simp only [tagC, hT, show (2 : ℕ) ≠ 1 by norm_num, if_false]
    exact h5 T g g' hT

lemma sum_split (x y : Fin 4) (hxy : x ≠ y) (f : Fin 4 → ℕ) :
    ∑ g, f g = f x + f y + ∑ g ∈ (Finset.univ.erase x).erase y, f g := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  ring

lemma sum_rest (x y : Fin 4) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)))
    (T : Finset (Fin 4)) (f : Fin 4 → ℕ → ℕ) :
    ∑ g ∈ (Finset.univ.erase x).erase y, f g (tagC x y R T g).card =
      ∑ g ∈ (Finset.univ.erase x).erase y, f g (R T g).card := by
  apply Finset.sum_congr rfl
  intro g hg
  rw [tagC_o (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)) (Finset.ne_of_mem_erase hg)]

lemma sum_tagC (x y : Fin 4) (hxy : x ≠ y) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)))
    (T : Finset (Fin 4)) : ∑ g, (tagC x y R T g).card = ∑ g, (R T g).card := by
  by_cases hT : T.card = 1
  · rw [sum_split x y hxy, sum_split x y hxy (fun g => (R T g).card),
      sum_rest x y R T (fun _ c => c), tagC_x hT, tagC_y hT hxy]
    have := Finset.card_union_add_card_inter (R T x) (R T y)
    omega
  · apply Finset.sum_congr rfl
    intro g _
    rw [tagC_n hT]

lemma sameCnt_tagC (x y : Fin 4) (hxy : x ≠ y) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) :
    SameCnt R (tagC x y R) :=
  ⟨fun T => sum_tagC x y hxy R T, fun T g hT => by rw [tagC_n hT]⟩

/-- The tag weight of the singleton rows. -/
private def tagWt (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : ℕ :=
  ∑ T : Finset (Fin 4), ∑ g : Fin 4, if T.card = 1 then g.val * (R T g).card else 0

lemma tagWt_lt (x y : Fin 4) (hxy : x < y) (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)))
    (T0 : Finset (Fin 4)) (hT0 : T0.card = 1) (hne : ¬ R T0 y ⊆ R T0 x) :
    tagWt (tagC x y R) < tagWt R := by
  have hxy' : x ≠ y := ne_of_lt hxy
  have key : ∀ T, (∑ g : Fin 4, if T.card = 1 then g.val * (tagC x y R T g).card else 0) +
      (if T.card = 1 then (y.val - x.val) * (R T y \ R T x).card else 0) =
      ∑ g : Fin 4, if T.card = 1 then g.val * (R T g).card else 0 := by
    intro T
    by_cases hT : T.card = 1
    · simp only [if_pos hT]
      rw [sum_split x y hxy', sum_split x y hxy' (fun g => g.val * (R T g).card),
        sum_rest x y R T (fun g c => g.val * c), tagC_x hT, tagC_y hT hxy']
      have h1 := Finset.card_union_add_card_inter (R T x) (R T y)
      have h2 : (R T x ∪ R T y).card = (R T x).card + (R T y \ R T x).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      have hxv : x.val < y.val := hxy
      generalize (R T y \ R T x).card = D at h2 ⊢
      generalize (R T x ∪ R T y).card = U at h1 h2 ⊢
      generalize (R T x ∩ R T y).card = I at h1 ⊢
      generalize (R T x).card = A at h1 h2 ⊢
      generalize (R T y).card = B at h1 ⊢
      generalize ∑ g ∈ (Finset.univ.erase x).erase y, g.val * (R T g).card = S
      generalize x.val = xv at hxv ⊢
      generalize y.val = yv at hxv ⊢
      have hU : U = A + D := h2
      have hI : I = B - D := by omega
      have hDB : D ≤ B := by omega
      subst hU hI
      obtain ⟨t, rfl⟩ : ∃ t, yv = xv + t := ⟨yv - xv, by omega⟩
      obtain ⟨B', rfl⟩ : ∃ B', B = D + B' := ⟨B - D, by omega⟩
      rw [show D + B' - D = B' by omega, show xv + t - xv = t by omega]
      ring
    · simp only [if_neg hT]
      simp
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Finset (Fin 4)))) rfl (fun T _ => key T)
  rw [Finset.sum_add_distrib] at hsum
  unfold tagWt
  rw [← hsum]
  have hpos : 0 < ∑ T : Finset (Fin 4), (if T.card = 1 then (y.val - x.val) * (R T y \ R T x).card else 0) := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun T : Finset (Fin 4) =>
      if T.card = 1 then (y.val - x.val) * (R T y \ R T x).card else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ T0))
    simp only [if_pos hT0]
    have hxv : x.val < y.val := hxy
    have : 0 < (R T0 y \ R T0 x).card := by
      rw [Finset.card_pos]
      obtain ⟨E, hE1, hE2⟩ := Finset.not_subset.mp hne
      exact ⟨E, Finset.mem_sdiff.mpr ⟨hE1, hE2⟩⟩
    exact Nat.mul_pos (by omega) this
  omega

lemma exists_tagClosed : ∀ m (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))), tagWt R = m →
    RowsOK R → ∃ R', RowsOK R' ∧ SameCnt R R' ∧ TagClosed R' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro R hm hR
    by_cases hs : ∀ (T : Finset (Fin 4)) (x y : Fin 4), T.card = 1 → x < y → R T y ⊆ R T x
    · refine ⟨R, hR, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
      intro T g g' hT hle
      rcases lt_or_eq_of_le hle with h | h
      · exact hs T g' g hT h
      · rw [h]
    · push Not at hs
      obtain ⟨T0, x, y, hT0, hxy, hne⟩ := hs
      obtain ⟨R', hR', hc, hsh⟩ := ih _ (hm ▸ tagWt_lt x y hxy R T0 hT0 hne) (tagC x y R) rfl
        (rowsOK_tagC R hR x y)
      exact ⟨R', hR', sameCnt_trans (sameCnt_tagC x y (ne_of_lt hxy) R) hc, hsh⟩

lemma compression_mono {G G' : Finset (Finset (Fin 8))} (x y : Fin 8) (h : G ⊆ G') :
    UV.compression {x} {y} G ⊆ UV.compression {x} {y} G' := by
  intro A hA
  rw [UV.mem_compression] at hA ⊢
  rcases hA with ⟨hAG, hcA⟩ | ⟨hAG, B, hB, rfl⟩
  · exact Or.inl ⟨h hAG, h hcA⟩
  · by_cases hc : UV.compress {x} {y} B ∈ G'
    · left
      exact ⟨hc, by rw [UV.compress_idem]; exact hc⟩
    · right
      exact ⟨hc, B, h hB, rfl⟩

lemma noConf_compress (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hN : NoConfR R)
    (x y : Fin 8) : NoConfR (fun T g => UV.compression {x} {y} (R T g)) := by
  intro T g E hf hne hd
  by_cases hall : ∀ k, E k ∈ R (T k) (g k)
  · exact hN T g E hall hne hd
  push Not at hall
  obtain ⟨k0, hk0⟩ := hall
  have hC0 := hf k0
  have hx0 : x ∈ E k0 :=
    Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hC0 hk0)
  have hy0 : y ∉ E k0 :=
    Finset.disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hC0 hk0)
  apply hN T g (fun k => (E k).map (Equiv.swap x y).toEmbedding)
  · intro k
    by_cases hk : k = k0
    · subst hk
      rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.swap_map_of_mem_notMem
        x y _ hx0 hy0]
      have := UV.sup_sdiff_mem_of_mem_compression_of_notMem hC0 hk0
      simpa using this
    · have hdis := (hd k k0 hk).2.1
      have hxk : x ∉ E k := fun h => Finset.disjoint_left.mp hdis h hx0
      by_cases hyk : y ∈ E k
      · rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.swap_map_of_notMem_mem
          x y _ hxk hyk]
        have := UV.sup_sdiff_mem_of_mem_compression (hf k) (Finset.singleton_subset_iff.mpr hyk)
          (Finset.disjoint_singleton_left.mpr hxk)
        simpa using this
      · rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.swap_map_of_notMem_notMem
          x y _ hxk hyk]
        by_contra hR
        exact hxk (Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem (hf k) hR))
  · exact hne
  · intro k l hkl
    exact ⟨(hd k l hkl).1, by rw [Finset.disjoint_map]; exact (hd k l hkl).2.1, (hd k l hkl).2.2⟩

/-- The rows of a board with tag closure. -/
private def RowsOK2 (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : Prop :=
  RowsOK R ∧ TagClosed R

lemma rowsOK2_compress (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (h : RowsOK2 R)
    (x y : Fin 8) : RowsOK2 (fun T g => UV.compression {x} {y} (R T g)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨⟨?_, noConf_compress R h2 x y, ?_, ?_, ?_⟩, ?_⟩
  · intro T g A hA
    have hsz : ((R T g : Finset (Finset (Fin 8))) : Set (Finset (Fin 8))).Sized 2 :=
      fun B hB => (Finset.mem_powersetCard.mp (h1 T g hB)).2
    have := hsz.uvCompression (u := {x}) (v := {y}) (by simp)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, this hA⟩
  · intro T g a b hab hb ha
    exact compression_mono x y (h3 T g a b hab hb ha)
  · intro T v g g' hv hc
    exact compression_mono x y (h4 T v g g' hv hc)
  · intro T g g' hT
    simp only [h5 T g g' hT]
  · intro T g g' hT hle
    exact compression_mono x y (h6 T g g' hT hle)

/-- The total label weight of the rows. -/
private def rowWt (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) : ℕ :=
  ∑ T : Finset (Fin 4), ∑ g : Fin 4, ∑ A ∈ R T g, ∑ z ∈ A, (z : ℕ)

lemma exists_labelShifted : ∀ m (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))), rowWt R = m →
    RowsOK2 R → ∃ R', RowsOK2 R' ∧ (∀ T g, (R' T g).card = (R T g).card) ∧ LabelShifted R' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro R hm hR
    by_cases hs : LabelShifted R
    · exact ⟨R, hR, fun _ _ => rfl, hs⟩
    · unfold LabelShifted at hs
      push Not at hs
      obtain ⟨T0, g0, x, y, hxy, hne⟩ := hs
      let R1 : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)) :=
        fun T g => UV.compression {x} {y} (R T g)
      have hlt : rowWt R1 < rowWt R := by
        unfold rowWt
        apply Finset.sum_lt_sum
        · intro T _
          apply Finset.sum_le_sum
          intro g _
          by_cases hT : UV.compression {x} {y} (R T g) = R T g
          · show ∑ A ∈ UV.compression {x} {y} (R T g), ∑ z ∈ A, (z : ℕ) ≤ _
            rw [hT]
          · exact le_of_lt
              (OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.weight_lt
                x y hxy (R T g) hT)
        · refine ⟨T0, Finset.mem_univ _, ?_⟩
          apply Finset.sum_lt_sum
          · intro g _
            by_cases hT : UV.compression {x} {y} (R T0 g) = R T0 g
            · show ∑ A ∈ UV.compression {x} {y} (R T0 g), ∑ z ∈ A, (z : ℕ) ≤ _
              rw [hT]
            · exact le_of_lt
                (OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.weight_lt
                  x y hxy (R T0 g) hT)
          · exact ⟨g0, Finset.mem_univ _,
              OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.weight_lt
                x y hxy (R T0 g0) hne⟩
      obtain ⟨R', hR', hc, hsh⟩ := ih _ (hm ▸ hlt) R1 rfl (rowsOK2_compress R hR x y)
      exact ⟨R', hR', fun T g => (hc T g).trans (UV.card_compression _ _ _), hsh⟩

/-- From board rows to a closed board with no three disjoint cells and the same counts. -/
lemma exists_good_rows (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hR : RowsOK R) :
    ∃ R', RowsOK R' ∧ SameCnt R R' ∧ Closed (bdOf R') ∧ NoConf (bdOf R') := by
  obtain ⟨R1, hR1, hc1, hT1⟩ := exists_tagClosed _ R rfl hR
  obtain ⟨R2, hR2, hc2, hL2⟩ := exists_labelShifted _ R1 rfl ⟨hR1, hT1⟩
  have hsame : SameCnt R1 R2 := ⟨fun T => by simp only [hc2], fun T g _ => hc2 T g⟩
  exact ⟨R2, hR2.1, sameCnt_trans hc1 hsame,
    closed_bdOf R2 hR2.1.2.2.1 hR2.1.2.2.2.1 hR2.1.2.2.2.2 hR2.2 hL2, noConf_bdOf R2 hR2.1.2.1⟩

/- ### Counting the board by rows -/

lemma maskL_congr {w : ℕ} {L L' : List ℕ} (h : ∀ z < w, memB z L = memB z L') :
    maskL w L = maskL w L' := by
  unfold maskL
  congr 1
  apply List.map_congr_left
  intro z hz
  rw [h z (List.mem_range.mp hz)]

lemma labSet_inj (j j' : ℕ) (hj : j < 28) (hj' : j' < 28) (h : labSet j = labSet j') : j = j' := by
  have hm : maskL 8 (lab j) = maskL 8 (lab j') := maskL_congr (fun z hz => by
    have h1 := mem_labSet j ⟨z, hz⟩
    have h2 := mem_labSet j' ⟨z, hz⟩
    rw [h] at h1
    rw [← memB_iff] at h1 h2
    cases e1 : memB z (lab j) <;> cases e2 : memB z (lab j') <;> simp_all)
  exact List.inj_on_of_nodup_map lab_masks_nodup (List.mem_range.mpr hj) (List.mem_range.mpr hj') hm

lemma countP_range_eq_sum (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ∑ j ∈ Finset.range n, if p j = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

lemma sum_map_range (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma labSet_mem_powerset (j : ℕ) (hj : j < 28) :
    labSet j ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)) := by
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, labSet_card j hj⟩

lemma labs_image : (Finset.range 28).image labSet = Finset.powersetCard 2 Finset.univ := by
  apply Finset.eq_of_subset_of_card_le
  · intro E hE
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
    exact labSet_mem_powerset j (Finset.mem_range.mp hj)
  · rw [Finset.card_image_of_injOn (fun j hj j' hj' h => labSet_inj j j'
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h)]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_range]
    decide

lemma count_pairs (X : Finset (Finset (Fin 8)))
    (hX : X ⊆ Finset.powersetCard 2 Finset.univ) :
    (List.range 28).countP (fun j => decide (labSet j ∈ X)) = X.card := by
  have hinj : Set.InjOn labSet (((Finset.range 28).filter (fun j => labSet j ∈ X)) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj hj'
    exact labSet_inj j j' hj.1 hj'.1 h
  have h2 : X = ((Finset.range 28).filter (fun j => labSet j ∈ X)).image labSet := by
    ext E
    constructor
    · intro hE
      have hE' : E ∈ (Finset.range 28).image labSet := by
        rw [labs_image]
        exact hX hE
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE'
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hE⟩, rfl⟩
    · intro hE
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
      exact (Finset.mem_filter.mp hj).2
  have h3 := congrArg Finset.card h2
  rw [Finset.card_image_of_injOn hinj, Finset.card_filter] at h3
  rw [countP_range_eq_sum, h3]
  simp only [decide_eq_true_eq]

lemma profQ_bdOf (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8)))
    (hR : ∀ T g, R T g ⊆ Finset.powersetCard 2 Finset.univ) (lo hi : ℕ) (hhi : hi ≤ 22) :
    profQ (cls lo hi) (bdOf R) = ∑ ρ ∈ Finset.Ico lo hi, (R (headSet ρ) (tg ρ)).card := by
  unfold profQ
  rw [sum_map_range]
  have hsub : Finset.Ico lo hi ⊆ Finset.range 22 := by
    intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub (fun ρ _ hρ => by
    rw [Finset.mem_Ico] at hρ
    simp only [cls, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    rw [if_neg (by omega)])]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [Finset.mem_Ico] at hρ
  simp only [cls, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  rw [if_pos (by omega)]
  unfold bdCnt bdOf
  exact count_pairs _ (hR _ _)

lemma sum_fin4 (f : Fin 4 → ℕ) : ∑ g, f g = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_four]

lemma tg_eq (ρ k : ℕ) (hk : k < 4) (h : ρ % 4 = k) : tg ρ = ⟨k, hk⟩ := by
  unfold tg
  simp only [h]

lemma sing_block (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (i lo hi : ℕ) (hi4 : i < 4)
    (hlo : lo = 4 * i) (hhi : hi = 4 * i + 4) :
    ∑ ρ ∈ Finset.Ico lo hi, (R (headSet ρ) (tg ρ)).card = ∑ g, (R {⟨i, hi4⟩} g).card := by
  subst hlo hhi
  rw [Finset.sum_Ico_eq_sum_range, show 4 * i + 4 - 4 * i = 4 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    sum_fin4]
  have hs : ∀ k, k < 4 → headSet (4 * i + k) = {⟨i, hi4⟩} := by
    intro k hk
    rw [headSet_sing _ (by omega)]
    congr 2
    omega
  rw [hs 0 (by norm_num), hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num),
    tg_eq _ 0 (by norm_num) (by omega), tg_eq _ 1 (by norm_num) (by omega),
    tg_eq _ 2 (by norm_num) (by omega), tg_eq _ 3 (by norm_num) (by omega)]
  simp only [Nat.zero_add]
  rfl

/-- The five board counts of a row function, read off the rows. -/
theorem good_rows (R : Finset (Fin 4) → Fin 4 → Finset (Finset (Fin 8))) (hR : RowsOK R) :
    goodCounts (∑ g, (R {0} g).card + ∑ g, (R {1} g).card) (∑ g, (R {2} g).card)
      (∑ g, (R {3} g).card) (∑ ρ ∈ Finset.Ico 16 21, (R (headSet ρ) (tg ρ)).card)
      (∑ ρ ∈ Finset.Ico 21 22, (R (headSet ρ) (tg ρ)).card) = true := by
  obtain ⟨R', hR', hc, hC, hN⟩ := exists_good_rows R hR
  have hg := board_good (bdOf R') hC hN
  unfold goodBd at hg
  rw [profQ_bdOf R' hR'.1 0 8 (by norm_num), profQ_bdOf R' hR'.1 8 12 (by norm_num),
    profQ_bdOf R' hR'.1 12 16 (by norm_num), profQ_bdOf R' hR'.1 16 21 (by norm_num),
    profQ_bdOf R' hR'.1 21 22 (by norm_num)] at hg
  have e01 : ∑ ρ ∈ Finset.Ico 0 8, (R' (headSet ρ) (tg ρ)).card =
      ∑ g, (R' {0} g).card + ∑ g, (R' {1} g).card := by
    rw [← Finset.sum_Ico_consecutive _ (show 0 ≤ 4 by norm_num) (show 4 ≤ 8 by norm_num),
      sing_block R' 0 0 4 (by norm_num) (by norm_num) (by norm_num),
      sing_block R' 1 4 8 (by norm_num) (by norm_num) (by norm_num)]
    rfl
  have e2 := sing_block R' 2 8 12 (by norm_num) (by norm_num) (by norm_num)
  have e3 := sing_block R' 3 12 16 (by norm_num) (by norm_num) (by norm_num)
  rw [e01, e2, e3] at hg
  have hp : ∀ lo hi, 16 ≤ lo → hi ≤ 22 →
      ∑ ρ ∈ Finset.Ico lo hi, (R' (headSet ρ) (tg ρ)).card =
        ∑ ρ ∈ Finset.Ico lo hi, (R (headSet ρ) (tg ρ)).card := by
    intro lo hi hlo hhi
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    apply hc.2
    rw [headSet_card ρ (by omega), if_neg (by omega)]
    norm_num
  rw [hp 16 21 le_rfl (by norm_num), hp 21 22 (by norm_num) le_rfl, hc.1, hc.1, hc.1, hc.1] at hg
  exact hg

/- ### The board of a shifted family at `n = 4 r`

The ground set is `Fin (N + 4)` with `N = 8 a + 4 e` and `r = 2 a + e + 1`. The head is
`{0, 1, 2, 3}` and the tail is `{4, …, N + 3}`, a copy of `Fin N`. Label `x` owns the tail block
`x a, …, x a + a - 1`. For `e = 1` the tag `g` owns the padding vertex `8 a + g`. A singleton
cell `({i}, g, E)` has the tail: the blocks of `E` and the padding vertex of `g`. A pair cell
`(V, E)` has the tail: the blocks of `E`, less the first vertex of the smaller label for `e = 0`. -/

/-- The tail vertices of label `x`. -/
private def block (a N : ℕ) (x : Fin 8) : Finset (Fin N) :=
  Finset.univ.filter (fun y => x.val * a ≤ y.val ∧ y.val < x.val * a + a)

/-- The padding vertex of the tag `g`, for `e = 1`. -/
private def pad (a e N : ℕ) (g : Fin 4) : Finset (Fin N) :=
  Finset.univ.filter (fun y => e = 1 ∧ y.val = 8 * a + g.val)

private def minLab (E : Finset (Fin 8)) : ℕ := if h : E.Nonempty then (E.min' h).val else 0

/-- The tail of a singleton cell. -/
private def Us (a e N : ℕ) (E : Finset (Fin 8)) (g : Fin 4) : Finset (Fin N) :=
  E.biUnion (block a N) ∪ pad a e N g

/-- The tail of a pair cell. -/
private def Up (a e N : ℕ) (E : Finset (Fin 8)) : Finset (Fin N) :=
  (E.biUnion (block a N)).filter (fun y => e = 1 ∨ y.val ≠ minLab E * a)

/-- The tail of a cell with head trace `T`. -/
private def tailOf (a e N : ℕ) (T : Finset (Fin 4)) (g : Fin 4) (E : Finset (Fin 8)) : Finset (Fin N) :=
  if T.card = 1 then Us a e N E g else Up a e N E

lemma mem_block {a N : ℕ} {x : Fin 8} {y : Fin N} :
    y ∈ block a N x ↔ x.val * a ≤ y.val ∧ y.val < x.val * a + a := by
  simp [block]

lemma card_block (a N : ℕ) (x : Fin 8) (hN : 8 * a ≤ N) : (block a N x).card = a := by
  unfold block
  have hx := x.isLt
  have h1 : x.val * a + a ≤ N := by nlinarith
  rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico
    (x.val * a) (x.val * a + a) (by omega) h1]
  omega

lemma block_label {a N : ℕ} {x : Fin 8} {y : Fin N} (h : y ∈ block a N x) :
    y.val / a = x.val := by
  rw [mem_block] at h
  apply Nat.div_eq_of_lt_le
  · nlinarith [h.1]
  · nlinarith [h.2]

lemma block_lt {a N : ℕ} {x : Fin 8} {y : Fin N} (h : y ∈ block a N x) : y.val < 8 * a := by
  rw [mem_block] at h
  have hx := x.isLt
  have : x.val * a + a ≤ 8 * a := by nlinarith
  omega

lemma mem_pad {a e N : ℕ} {g : Fin 4} {y : Fin N} :
    y ∈ pad a e N g ↔ e = 1 ∧ y.val = 8 * a + g.val := by
  simp [pad]

lemma card_pad (a e N : ℕ) (he : e ≤ 1) (hN : N = 8 * a + 4 * e) (g : Fin 4) :
    (pad a e N g).card = e := by
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · have : e = 0 := by omega
    subst this
    simp [pad]
  · have he1 : e = 1 := by omega
    subst he1
    have hg := g.isLt
    rw [Finset.card_eq_one]
    refine ⟨⟨8 * a + g.val, by omega⟩, ?_⟩
    ext y
    simp [pad, Fin.ext_iff]

lemma biUnion_disj (a N : ℕ) (E E' : Finset (Fin 8)) (hd : Disjoint E E') :
    Disjoint (E.biUnion (block a N)) (E'.biUnion (block a N)) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨x', hx', hy'⟩ := Finset.mem_biUnion.mp h2
  have hxx : x = x' := Fin.ext ((block_label hy).symm.trans (block_label hy'))
  subst hxx
  exact Finset.disjoint_left.mp hd hx hx'

lemma card_biUnion_block (a N : ℕ) (hN : 8 * a ≤ N) (E : Finset (Fin 8)) (hE : E.card = 2) :
    (E.biUnion (block a N)).card = 2 * a := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun x _ => card_block a N x hN), Finset.sum_const, hE, smul_eq_mul]
  · intro x _ x' _ hxx'
    show Disjoint (block a N x) (block a N x')
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact hxx' (Fin.ext ((block_label h1).symm.trans (block_label h2)))

lemma card_Us (a e N : ℕ) (he : e ≤ 1) (hN : N = 8 * a + 4 * e) (E : Finset (Fin 8))
    (hE : E.card = 2) (g : Fin 4) : (Us a e N E g).card = 2 * a + e := by
  unfold Us
  have hdisj : Disjoint (E.biUnion (block a N)) (pad a e N g) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h1
    have := block_lt hx
    rw [mem_pad] at h2
    omega
  rw [Finset.card_union_of_disjoint hdisj, card_biUnion_block a N (by omega) E hE,
    card_pad a e N he hN g]

lemma minLab_mem (E : Finset (Fin 8)) (hE : E.Nonempty) : ∃ x ∈ E, x.val = minLab E := by
  refine ⟨E.min' hE, E.min'_mem hE, ?_⟩
  unfold minLab
  rw [dif_pos hE]

/-- A pair tail is a singleton tail less one vertex. -/
lemma Up_step (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e) (E : Finset (Fin 8))
    (hE : E.card = 2) (g : Fin 4) : ∃ w ∈ Us a e N E g, Up a e N E = (Us a e N E g).erase w := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · have he0 : e = 0 := by omega
    subst he0
    obtain ⟨x, hx, hxv⟩ := minLab_mem E hne
    have hxl := x.isLt
    have hlt : minLab E * a < N := by nlinarith
    refine ⟨⟨minLab E * a, hlt⟩, ?_, ?_⟩
    · unfold Us
      rw [Finset.mem_union]
      left
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      rw [mem_block]
      simp only
      rw [hxv]
      omega
    · unfold Us Up
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, mem_pad, ne_eq,
        Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · omega
        · exact ⟨h2, Or.inl h1⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h2, Or.inr h1⟩
        · omega
  · have he1 : e = 1 := by omega
    subst he1
    have hg := g.isLt
    refine ⟨⟨8 * a + g.val, by omega⟩, ?_, ?_⟩
    · unfold Us
      rw [Finset.mem_union, mem_pad]
      right
      exact ⟨rfl, rfl⟩
    · unfold Us Up
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, mem_pad, ne_eq,
        Fin.ext_iff, true_or, and_true, true_and]
      constructor
      · intro h1
        obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h1
        have := block_lt hx
        exact ⟨by omega, Or.inl h1⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · omega

lemma card_Up (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e) (E : Finset (Fin 8))
    (hE : E.card = 2) : (Up a e N E).card + 1 = 2 * a + e := by
  obtain ⟨w, hw, hstep⟩ := Up_step a e N ha he hN E hE 0
  rw [hstep, Finset.card_erase_of_mem hw, card_Us a e N he hN E hE]
  omega

lemma card_tailOf (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (T : Finset (Fin 4)) (hT : T.card = 1 ∨ T.card = 2) (g : Fin 4) (E : Finset (Fin 8))
    (hE : E.card = 2) : (tailOf a e N T g E).card + T.card = 2 * a + e + 1 := by
  unfold tailOf
  rcases hT with h | h
  · rw [if_pos h, card_Us a e N he hN E hE, h]
  · rw [if_neg (by omega), h]
    have := card_Up a e N ha he hN E hE
    omega

lemma Us_disj (a e N : ℕ) (E E' : Finset (Fin 8)) (g g' : Fin 4) (hd : Disjoint E E')
    (hg : g ≠ g') : Disjoint (Us a e N E g) (Us a e N E' g') := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  unfold Us at h1 h2
  rw [Finset.mem_union] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Finset.disjoint_left.mp (biUnion_disj a N E E' hd) h1 h2
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h1
    have := block_lt hx
    rw [mem_pad] at h2
    omega
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h2
    have := block_lt hx
    rw [mem_pad] at h1
    omega
  · rw [mem_pad] at h1 h2
    exact hg (Fin.ext (by omega))

lemma Up_sub (a e N : ℕ) (E : Finset (Fin 8)) : Up a e N E ⊆ E.biUnion (block a N) :=
  Finset.filter_subset _ _

lemma Us_sub (a e N : ℕ) (E : Finset (Fin 8)) (g : Fin 4) :
    Us a e N E g ⊆ E.biUnion (block a N) ∪ pad a e N g := Finset.Subset.refl _

lemma tailOf_disj (a e N : ℕ) (T T' : Finset (Fin 4)) (g g' : Fin 4) (E E' : Finset (Fin 8))
    (hd : Disjoint E E') (hg : T.card = 1 → T'.card = 1 → g ≠ g') :
    Disjoint (tailOf a e N T g E) (tailOf a e N T' g' E') := by
  unfold tailOf
  by_cases h1 : T.card = 1 <;> by_cases h2 : T'.card = 1
  · rw [if_pos h1, if_pos h2]
    exact Us_disj a e N E E' g g' hd (hg h1 h2)
  · rw [if_pos h1, if_neg h2]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hy2' := Up_sub a e N E' hy2
    unfold Us at hy1
    rcases Finset.mem_union.mp hy1 with hy1 | hy1
    · exact Finset.disjoint_left.mp (biUnion_disj a N E E' hd) hy1 hy2'
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy2'
      have := block_lt hx
      rw [mem_pad] at hy1
      omega
  · rw [if_neg h1, if_pos h2]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hy1' := Up_sub a e N E hy1
    unfold Us at hy2
    rcases Finset.mem_union.mp hy2 with hy2 | hy2
    · exact Finset.disjoint_left.mp (biUnion_disj a N E E' hd) hy1' hy2
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy1'
      have := block_lt hx
      rw [mem_pad] at hy2
      omega
  · rw [if_neg h1, if_neg h2]
    exact Finset.disjoint_of_subset_left (Up_sub a e N E)
      (Finset.disjoint_of_subset_right (Up_sub a e N E') (biUnion_disj a N E E' hd))

/-- The head vertices. -/
private def headEmb (N : ℕ) : Fin 4 ↪ Fin (N + 4) := Fin.castLEEmb (by omega)

/-- The tail vertices. -/
private def tailEmb (N : ℕ) : Fin N ↪ Fin (N + 4) := Fin.addNatEmb 4

lemma headEmb_val (N : ℕ) (x : Fin 4) : (headEmb N x).val = x.val := rfl

lemma tailEmb_val (N : ℕ) (y : Fin N) : (tailEmb N y).val = y.val + 4 := rfl

/-- The edge of the cell `(T, g, E)` under the tail permutation `σ`. -/
private def cellEdge (a e N : ℕ) (σ : Equiv.Perm (Fin N)) (T : Finset (Fin 4)) (g : Fin 4)
    (E : Finset (Fin 8)) : Finset (Fin (N + 4)) :=
  T.map (headEmb N) ∪ (tailOf a e N T g E).map (σ.toEmbedding.trans (tailEmb N))

lemma mem_cellEdge {a e N : ℕ} {σ : Equiv.Perm (Fin N)} {T : Finset (Fin 4)} {g : Fin 4}
    {E : Finset (Fin 8)} {z : Fin (N + 4)} : z ∈ cellEdge a e N σ T g E ↔
      (∃ x ∈ T, headEmb N x = z) ∨ (∃ y ∈ tailOf a e N T g E, tailEmb N (σ y) = z) := by
  simp [cellEdge]

/-- A shifted family: replacing a vertex by a smaller absent one stays in the family. -/
private def Shifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ F

/-- The rows of the board of `F` under the tail permutation `σ`. -/
private def realRows (a e N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 4)) (g : Fin 4) : Finset (Finset (Fin 8)) :=
  if T.card = 1 ∨ T.card = 2 then
    (Finset.powersetCard 2 Finset.univ).filter (fun E => cellEdge a e N σ T g E ∈ F)
  else ∅

lemma realRows_sub (a e N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 4)) (g : Fin 4) : realRows a e N F σ T g ⊆ Finset.powersetCard 2 Finset.univ := by
  unfold realRows
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

lemma mem_realRows {a e N : ℕ} {F : Finset (Finset (Fin (N + 4)))} {σ : Equiv.Perm (Fin N)}
    {T : Finset (Fin 4)} {g : Fin 4} {E : Finset (Fin 8)} : E ∈ realRows a e N F σ T g ↔
      (T.card = 1 ∨ T.card = 2) ∧ E.card = 2 ∧ cellEdge a e N σ T g E ∈ F := by
  unfold realRows
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  · simp only [Finset.notMem_empty, false_iff]
    tauto

lemma realRows_shift (a e N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F)
    (σ : Equiv.Perm (Fin N)) : ShiftClosed (realRows a e N F σ) := by
  intro T g x y hxy hy hx E hE
  rw [mem_realRows] at hE ⊢
  obtain ⟨hc, hE2, hF⟩ := hE
  have hxe : x ∉ T.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  have hcard : (insert x (T.erase y)).card = T.card := by
    rw [Finset.card_insert_of_notMem hxe, Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have htail : tailOf a e N (insert x (T.erase y)) g E = tailOf a e N T g E := by
    unfold tailOf
    rw [hcard]
  refine ⟨by rw [hcard]; exact hc, hE2, ?_⟩
  have key : cellEdge a e N σ (insert x (T.erase y)) g E =
      insert (headEmb N x) ((cellEdge a e N σ T g E).erase (headEmb N y)) := by
    ext z
    simp only [mem_cellEdge, htail, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rcases hw with rfl | ⟨hwy, hwT⟩
        · left
          rfl
        · right
          exact ⟨fun h => hwy ((headEmb N).injective h), Or.inl ⟨w, hwT, rfl⟩⟩
      · right
        refine ⟨fun h => ?_, Or.inr ⟨w, hw, rfl⟩⟩
        have := congrArg Fin.val h
        rw [tailEmb_val, headEmb_val] at this
        have := y.isLt
        omega
    · rintro (rfl | ⟨hzy, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩)
      · left
        exact ⟨x, Or.inl rfl, rfl⟩
      · left
        exact ⟨w, Or.inr ⟨fun h => hzy (by rw [h]), hw⟩, rfl⟩
      · right
        exact ⟨w, hw, rfl⟩
  rw [key]
  apply hsh _ hF
  · show (headEmb N x).val < (headEmb N y).val
    rw [headEmb_val, headEmb_val]
    exact hxy
  · rw [mem_cellEdge]
    rintro (⟨w, hw, hwx⟩ | ⟨w, _, hwx⟩)
    · exact hx (by rw [(headEmb N).injective hwx] at hw; exact hw)
    · have := congrArg Fin.val hwx
      rw [tailEmb_val, headEmb_val] at this
      have := x.isLt
      omega
  · rw [mem_cellEdge]
    left
    exact ⟨y, hy, rfl⟩

lemma realRows_add (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F) (σ : Equiv.Perm (Fin N)) :
    AddClosed (realRows a e N F σ) := by
  intro T v g g' hv hc1 E hE
  rw [mem_realRows] at hE ⊢
  obtain ⟨_, hE2, hF⟩ := hE
  have hcard : (insert v T).card = 2 := by rw [Finset.card_insert_of_notMem hv, hc1]
  refine ⟨Or.inr hcard, hE2, ?_⟩
  obtain ⟨w, hw, hstep⟩ := Up_step a e N ha he hN E hE2 g
  have ht1 : tailOf a e N T g E = Us a e N E g := by
    unfold tailOf
    rw [if_pos hc1]
  have ht2 : tailOf a e N (insert v T) g' E = (Us a e N E g).erase w := by
    unfold tailOf
    rw [if_neg (by omega), hstep]
  have key : cellEdge a e N σ (insert v T) g' E =
      insert (headEmb N v) ((cellEdge a e N σ T g E).erase (tailEmb N (σ w))) := by
    ext z
    simp only [mem_cellEdge, ht1, ht2, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rcases hu with rfl | hu
        · left
          rfl
        · right
          refine ⟨fun h => ?_, Or.inl ⟨u, hu, rfl⟩⟩
          have := congrArg Fin.val h
          rw [tailEmb_val, headEmb_val] at this
          have := u.isLt
          omega
      · right
        obtain ⟨huw, hu⟩ := hu
        refine ⟨fun h => huw (σ.injective ((tailEmb N).injective h)), Or.inr ⟨u, hu, rfl⟩⟩
    · rintro (rfl | ⟨hzw, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩⟩)
      · left
        exact ⟨v, Or.inl rfl, rfl⟩
      · left
        exact ⟨u, Or.inr hu, rfl⟩
      · right
        exact ⟨u, ⟨fun h => hzw (by rw [h]), hu⟩, rfl⟩
  rw [key]
  apply hsh _ hF
  · show (headEmb N v).val < (tailEmb N (σ w)).val
    rw [headEmb_val, tailEmb_val]
    have := v.isLt
    omega
  · rw [mem_cellEdge]
    rintro (⟨u, hu, huv⟩ | ⟨u, _, huv⟩)
    · exact hv (by rw [(headEmb N).injective huv] at hu; exact hu)
    · have := congrArg Fin.val huv
      rw [tailEmb_val, headEmb_val] at this
      have := v.isLt
      omega
  · rw [mem_cellEdge]
    right
    exact ⟨w, by rw [ht1]; exact hw, rfl⟩

lemma realRows_pairFree (a e N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (σ : Equiv.Perm (Fin N)) :
    PairFree (realRows a e N F σ) := by
  intro T g g' hT
  have ht : ∀ E, tailOf a e N T g E = tailOf a e N T g' E := by
    intro E
    unfold tailOf
    rw [if_neg (by omega), if_neg (by omega)]
  have hc : ∀ E, cellEdge a e N σ T g E = cellEdge a e N σ T g' E := by
    intro E
    unfold cellEdge
    rw [ht E]
  unfold realRows
  simp only [hc]

lemma cellEdge_disjoint (a e N : ℕ) (σ : Equiv.Perm (Fin N)) (T T' : Finset (Fin 4)) (g g' : Fin 4)
    (E E' : Finset (Fin 8)) (hT : Disjoint T T') (hd : Disjoint E E')
    (hg : T.card = 1 → T'.card = 1 → g ≠ g') :
    Disjoint (cellEdge a e N σ T g E) (cellEdge a e N σ T' g' E') := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  rw [mem_cellEdge] at h1 h2
  rcases h1 with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases h2 with ⟨x', hx', hxx⟩ | ⟨y', hy', hyy⟩
  · rw [(headEmb N).injective hxx] at hx'
    exact Finset.disjoint_left.mp hT hx hx'
  · have := congrArg Fin.val hyy
    rw [tailEmb_val, headEmb_val] at this
    have := x.isLt
    omega
  · have := congrArg Fin.val hxx
    rw [tailEmb_val, headEmb_val] at this
    have := x'.isLt
    omega
  · have hyy' : y' = y := σ.injective ((tailEmb N).injective hyy)
    subst hyy'
    exact Finset.disjoint_left.mp (tailOf_disj a e N T T' g g' E E' hd hg) hy hy'

lemma realRows_noConf (a e N : ℕ) (F : Finset (Finset (Fin (N + 4))))
    (hM : ¬ F.HasHypergraphMatching 3) (σ : Equiv.Perm (Fin N)) :
    NoConfR (realRows a e N F σ) := by
  intro T g E hf hne hd
  let A : Fin 3 → Finset (Fin (N + 4)) := fun k => cellEdge a e N σ (T k) (g k) (E k)
  have hA : ∀ k, A k ∈ F := fun k => ((mem_realRows.mp (hf k)).2.2)
  have hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l) := by
    intro k l hkl
    exact cellEdge_disjoint a e N σ _ _ _ _ _ _ (hd k l hkl).1 (hd k l hkl).2.1 (hd k l hkl).2.2
  have hAne : ∀ k, (A k).Nonempty := by
    intro k
    obtain ⟨x, hx⟩ := hne k
    exact ⟨headEmb N x, mem_cellEdge.mpr (Or.inl ⟨x, hx, rfl⟩)⟩
  have hinj : Function.Injective A := by
    intro k l hkl
    by_contra hne'
    have := hdisj k l hne'
    rw [hkl, Finset.disjoint_self_iff_empty] at this
    exact (hAne l).ne_empty this
  apply hM
  refine ⟨Finset.univ.image A, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    exact hA k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.coe_image]
    rintro X ⟨k, _, rfl⟩ Y ⟨l, _, rfl⟩ hXY
    exact hdisj k l (fun h => hXY (by rw [h]))

lemma realRows_ok (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F) (hM : ¬ F.HasHypergraphMatching 3)
    (σ : Equiv.Perm (Fin N)) : RowsOK (realRows a e N F σ) :=
  ⟨realRows_sub a e N F σ, realRows_noConf a e N F hM σ, realRows_shift a e N F hsh σ,
    realRows_add a e N ha he hN F hsh σ, realRows_pairFree a e N F σ⟩

/- ### The prefix shadow bound

Every edge `A` of a shifted family with no three disjoint edges has `i` vertices below `3 i - 1`
for some `i ≤ r`. If `A` misses `{0, …, m0 - 1}`, deleting one of the `i` low vertices of the
largest such `i` gives a shadow set `H` with `i - 1` low vertices, and `H` has at most `2 i - m0`
low extensions at or above `m0`. Double counting gives `r |G| ≤ (2 r - m0) |∂G|`. -/

lemma shadow_gen (n r m0 : ℕ) (hr : 1 ≤ r) (hn : 3 * r ≤ n) (F : Finset (Finset (Fin n)))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) :
    r * (F.filter (fun A => ∀ x ∈ A, m0 ≤ x.val)).card ≤
      (2 * r - m0) * ((F.filter (fun A => ∀ x ∈ A, m0 ≤ x.val)).biUnion
        (fun A => A.image (fun v => A.erase v))).card := by
  classical
  set G := F.filter (fun A => ∀ x ∈ A, m0 ≤ x.val) with hGdef
  set L := G.biUnion (fun A => A.image (fun v => A.erase v)) with hLdef
  have hGF : ∀ A ∈ G, A ∈ F ∧ ∀ x ∈ A, m0 ≤ x.val := fun A hA => Finset.mem_filter.mp hA
  have hcardF : ∀ A ∈ F, A.card = r := fun A hA => (Finset.mem_powersetCard.mp (hF hA)).2
  have hL : ∀ H ∈ L, ∃ A ∈ G, ∃ v ∈ A, A.erase v = H := by
    intro H hH
    obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hH'
    exact ⟨A, hA, v, hv, rfl⟩
  have hLcard : ∀ H ∈ L, H.card = r - 1 := by
    intro H hH
    obtain ⟨A, hA, v, hv, rfl⟩ := hL H hH
    rw [Finset.card_erase_of_mem hv, hcardF A (hGF A hA).1]
  have hLhigh : ∀ H ∈ L, ∀ x ∈ H, m0 ≤ x.val := by
    intro H hH x hx
    obtain ⟨A, hA, v, hv, rfl⟩ := hL H hH
    exact (hGF A hA).2 x (Finset.mem_of_mem_erase hx)
  let pc (S : Finset (Fin n)) (i : ℕ) : ℕ := (S.filter (fun x : Fin n => x.1 < i * (2 + 1) - 1)).card
  have pc_mono : ∀ S i j, i ≤ j → pc S i ≤ pc S j := by
    intro S i j hij
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have : i * (2 + 1) ≤ j * (2 + 1) := Nat.mul_le_mul_right _ hij
    omega
  have pc_le : ∀ S i, pc S i ≤ S.card := fun S i => Finset.card_filter_le _ _
  let crossG (A : Finset (Fin n)) : Finset ℕ := (Finset.Icc 1 r).filter (fun i => i ≤ pc A i)
  let crossL (H : Finset (Fin n)) : Finset ℕ := (Finset.Icc 1 r).filter (fun i => i ≤ pc H i + 1)
  have hcrossG_ne : ∀ A ∈ G, (crossG A).Nonempty := by
    intro A hA
    obtain ⟨i, hi, hci⟩ :=
      OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.BucketChebyshev.exists_prefix_crossing
        (y := n) (ℓ := r) (s := 2) (by omega) (by omega) (by omega) hF hsh hM (hGF A hA).1
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let imax (A : Finset (Fin n)) : ℕ := if h : (crossG A).Nonempty then (crossG A).max' h else 0
  let hmax (H : Finset (Fin n)) : ℕ := if h : (crossL H).Nonempty then (crossL H).max' h else 0
  have himax : ∀ A ∈ G, imax A ∈ Finset.Icc 1 r ∧ pc A (imax A) = imax A ∧
      ∀ j ∈ Finset.Icc 1 r, imax A < j → pc A j < j := by
    intro A hA
    have hne := hcrossG_ne A hA
    have him : imax A = (crossG A).max' hne := dif_pos hne
    have hmem : imax A ∈ crossG A := him ▸ Finset.max'_mem (crossG A) hne
    have hiI : imax A ∈ Finset.Icc 1 r := (Finset.mem_filter.mp hmem).1
    have hge : imax A ≤ pc A (imax A) := (Finset.mem_filter.mp hmem).2
    have hup : ∀ j ∈ Finset.Icc 1 r, imax A < j → pc A j < j := by
      intro j hj hlt
      by_contra hc
      have hjc : j ∈ crossG A := Finset.mem_filter.mpr ⟨hj, by omega⟩
      have := Finset.le_max' (crossG A) j hjc
      omega
    refine ⟨hiI, ?_, hup⟩
    by_contra hneq
    have hge2 : imax A + 1 ≤ pc A (imax A) := by omega
    have hiI' := Finset.mem_Icc.mp hiI
    by_cases htop : imax A = r
    · have := pc_le A (imax A)
      rw [hcardF A (hGF A hA).1] at this
      omega
    · have hm := pc_mono A (imax A) (imax A + 1) (by omega)
      have := hup (imax A + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      omega
  have herase : ∀ A ∈ G, ∀ v ∈ A, v.1 < imax A * (2 + 1) - 1 →
      A.erase v ∈ L ∧ hmax (A.erase v) = imax A := by
    intro A hA v hv hvlt
    refine ⟨Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    obtain ⟨hiI, hexact, hup⟩ := himax A hA
    have hdrop : ∀ j, imax A ≤ j → pc (A.erase v) j + 1 = pc A j := by
      intro j hj
      have hvj : v.1 < j * (2 + 1) - 1 := by
        have : imax A * (2 + 1) ≤ j * (2 + 1) := Nat.mul_le_mul_right _ hj
        omega
      have heq : (A.erase v).filter (fun x : Fin n => x.1 < j * (2 + 1) - 1) =
          (A.filter (fun x : Fin n => x.1 < j * (2 + 1) - 1)).erase v := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      have hvin : v ∈ A.filter (fun x : Fin n => x.1 < j * (2 + 1) - 1) :=
        Finset.mem_filter.mpr ⟨hv, hvj⟩
      show ((A.erase v).filter (fun x : Fin n => x.1 < j * (2 + 1) - 1)).card + 1 =
        (A.filter (fun x : Fin n => x.1 < j * (2 + 1) - 1)).card
      rw [heq, Finset.card_erase_of_mem hvin]
      have := Finset.card_pos.mpr ⟨v, hvin⟩
      omega
    have hin : imax A ∈ crossL (A.erase v) := by
      refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
      have := hdrop (imax A) le_rfl
      omega
    have hne : (crossL (A.erase v)).Nonempty := ⟨_, hin⟩
    show (if h : (crossL (A.erase v)).Nonempty then (crossL (A.erase v)).max' h else 0) = imax A
    rw [dif_pos hne]
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro j hj
      by_contra hgt
      have hlt : imax A < j := by omega
      have hjI := (Finset.mem_filter.mp hj).1
      have hjle := (Finset.mem_filter.mp hj).2
      have hd := hdrop j (le_of_lt hlt)
      have := hup j hjI hlt
      omega
    · exact Finset.le_max' _ _ hin
  have hLexact : ∀ H ∈ L, ∀ i, hmax H = i → (crossL H).Nonempty → i ∈ Finset.Icc 1 r ∧
      pc H i + 1 = i := by
    intro H hH i hi hne
    have hm : hmax H = (crossL H).max' hne := dif_pos hne
    have hmem : i ∈ crossL H := by
      rw [← hi, hm]
      exact Finset.max'_mem _ hne
    have hiI := (Finset.mem_filter.mp hmem).1
    have hge := (Finset.mem_filter.mp hmem).2
    refine ⟨hiI, ?_⟩
    by_contra hneq
    have hiI' := Finset.mem_Icc.mp hiI
    by_cases htop : i = r
    · have := pc_le H i
      rw [hLcard H hH] at this
      omega
    · have hm2 := pc_mono H i (i + 1) (by omega)
      have hi1 : i + 1 ∈ crossL H := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have := Finset.le_max' _ _ hi1
      rw [← hm, hi] at this
      omega
  let Gc (i : ℕ) : Finset (Finset (Fin n)) := G.filter (fun A => imax A = i)
  let Lc (i : ℕ) : Finset (Finset (Fin n)) := L.filter (fun H => hmax H = i)
  have hclass : ∀ i ∈ Finset.Icc 1 r, i * (Gc i).card ≤ (2 * i - m0) * (Lc i).card := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hir := (Finset.mem_Icc.mp hi).2
    let rel (A H : Finset (Fin n)) : Prop := ∃ v ∈ A, v.1 < i * (2 + 1) - 1 ∧ A.erase v = H
    have hLHS : ∑ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card = i * (Gc i).card := by
      have hdeg : ∀ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card = i := by
        intro A hA
        have hAG := (Finset.mem_filter.mp hA).1
        have hAi : imax A = i := (Finset.mem_filter.mp hA).2
        have hpc : pc A i = i := hAi ▸ (himax A hAG).2.1
        have himg : (Lc i).filter (fun H => rel A H) =
            (A.filter (fun v : Fin n => v.1 < i * (2 + 1) - 1)).image (fun v => A.erase v) := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_image, rel]
          constructor
          · rintro ⟨_, v, hvA, hvlt, rfl⟩
            exact ⟨v, ⟨hvA, hvlt⟩, rfl⟩
          · rintro ⟨v, ⟨hvA, hvlt⟩, rfl⟩
            have her := herase A hAG v hvA (hAi.symm ▸ hvlt)
            exact ⟨Finset.mem_filter.mpr ⟨her.1, by rw [her.2, hAi]⟩, v, hvA, hvlt, rfl⟩
        rw [himg, Finset.card_image_of_injOn]
        · exact hpc
        · intro v1 hv1 v2 hv2 heq
          dsimp only at heq
          have hv1A := (Finset.mem_filter.mp (Finset.mem_coe.mp hv1)).1
          have hv2A := (Finset.mem_filter.mp (Finset.mem_coe.mp hv2)).1
          by_contra hne
          have h1 : v1 ∈ A.erase v2 := Finset.mem_erase.mpr ⟨hne, hv1A⟩
          rw [← heq] at h1
          exact (Finset.notMem_erase v1 A) h1
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hRHS : ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card ≤ (2 * i - m0) * (Lc i).card := by
      have hdeg : ∀ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card ≤ 2 * i - m0 := by
        intro H hH
        have hHL := (Finset.mem_filter.mp hH).1
        have hHi : hmax H = i := (Finset.mem_filter.mp hH).2
        have hne : (crossL H).Nonempty := by
          by_contra hne
          have : hmax H = 0 := dif_neg hne
          omega
        have hpcH := (hLexact H hHL i hHi hne).2
        let P : Finset (Fin n) := Finset.univ.filter
          (fun v : Fin n => m0 ≤ v.1 ∧ v.1 < i * (2 + 1) - 1)
        have hsub : (Gc i).filter (fun A => rel A H) ⊆ (P \ H).image (fun v => insert v H) := by
          intro A hA
          obtain ⟨v, hvA, hvlt, her⟩ := (Finset.mem_filter.mp hA).2
          have hAG := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          rw [Finset.mem_image]
          refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (hGF A hAG).2 v hvA, hvlt⟩, ?_⟩, ?_⟩
          · rw [← her]
            exact Finset.notMem_erase v A
          · rw [← her, Finset.insert_erase hvA]
        have hle1 := (Finset.card_le_card hsub).trans Finset.card_image_le
        have hPH : P ∩ H = H.filter (fun x : Fin n => x.1 < i * (2 + 1) - 1) := by
          ext x
          simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, h2⟩, h3⟩
            exact ⟨h3, h2⟩
          · rintro ⟨h3, h2⟩
            exact ⟨⟨hLhigh H hHL x h3, h2⟩, h3⟩
        have hsd := Finset.card_sdiff_add_card_inter P H
        rw [hPH] at hsd
        have hpcH' : (H.filter (fun x : Fin n => x.1 < i * (2 + 1) - 1)).card + 1 = i := hpcH
        rcases Nat.lt_or_ge (i * (2 + 1) - 1) m0 with hsmall | hbig
        · have hP0 : P = ∅ := by
            ext v
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h6
            omega
          rw [hP0, Finset.empty_sdiff, Finset.card_empty] at hle1
          omega
        · have hir4 : i * (2 + 1) ≤ r * (2 + 1) := Nat.mul_le_mul_right _ hir
          have hPn : i * (2 + 1) - 1 ≤ n := by omega
          have hPc : P.card = i * (2 + 1) - 1 - m0 :=
            OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico
              m0 (i * (2 + 1) - 1) hbig hPn
          omega
      calc ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card
          ≤ ∑ _H ∈ Lc i, (2 * i - m0) := Finset.sum_le_sum hdeg
        _ = (2 * i - m0) * (Lc i).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hdouble : ∑ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card =
        ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hscaled : ∀ i ∈ Finset.Icc 1 r, r * (Gc i).card ≤ (2 * r - m0) * (Lc i).card := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hir := (Finset.mem_Icc.mp hi).2
    have hcb := hclass i hi
    have hcross : r * (2 * i - m0) ≤ i * (2 * r - m0) := by
      rcases Nat.lt_or_ge (2 * i) m0 with h2 | h2
      · rw [show 2 * i - m0 = 0 by omega, Nat.mul_zero]
        exact Nat.zero_le _
      · have h3 : m0 ≤ 2 * r := by omega
        zify [h2, h3]
        nlinarith
    have hmul : i * (r * (Gc i).card) ≤ i * ((2 * r - m0) * (Lc i).card) := by
      calc i * (r * (Gc i).card) = r * (i * (Gc i).card) := by ring
        _ ≤ r * ((2 * i - m0) * (Lc i).card) := Nat.mul_le_mul_left r hcb
        _ = (r * (2 * i - m0)) * (Lc i).card := by ring
        _ ≤ (i * (2 * r - m0)) * (Lc i).card := Nat.mul_le_mul_right _ hcross
        _ = i * ((2 * r - m0) * (Lc i).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hsumG : ∑ i ∈ Finset.Icc 1 r, (Gc i).card = G.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := imax) (t := Finset.Icc 1 r)]
    intro A hA
    exact Finset.mem_coe.mpr (himax A hA).1
  have hsumL : ∑ i ∈ Finset.Icc 1 r, (Lc i).card ≤ L.card := by
    have hdisj : (↑(Finset.Icc 1 r) : Set ℕ).PairwiseDisjoint Lc := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro H hHi hHj
      exact hij ((Finset.mem_filter.mp hHi).2.symm.trans (Finset.mem_filter.mp hHj).2)
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro H hH
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hH
    exact (Finset.mem_filter.mp hi).1
  calc r * G.card = r * ∑ i ∈ Finset.Icc 1 r, (Gc i).card := by rw [hsumG]
    _ = ∑ i ∈ Finset.Icc 1 r, r * (Gc i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.Icc 1 r, (2 * r - m0) * (Lc i).card := Finset.sum_le_sum hscaled
    _ = (2 * r - m0) * ∑ i ∈ Finset.Icc 1 r, (Lc i).card := by rw [← Finset.mul_sum]
    _ ≤ (2 * r - m0) * L.card := Nat.mul_le_mul_left _ hsumL

/- ### The leaf inequality, the averaging over tail permutations and the board inequality -/

/-- The three Newton coefficients at rank 2 make the quadratic slack of the leaf inequality
nonnegative at every rank `r ≥ 2`: `2 P (t + 2) = 2 P 2 + 2 t ΔP + t (t - 1) Δ²P`. -/
lemma leaf_ineq (a u z d b r : ℕ) (hr : 2 ≤ r) (h : goodCounts a u z d b = true) :
    12 * r * (3 * r - 2) * a + 11 * r * (3 * r - 2) * u + 11 * (3 * r - 4) * (3 * r - 2) * z +
      48 * r * (r - 1) * d + 16 * (5 * r - 2) * (r - 1) * b ≤
      12 * r * (3 * r - 2) * 224 + 48 * r * (r - 1) * 140 := by
  simp only [goodCounts, lin5, Nat.add_eq, Nat.mul_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  rw [show 3 * (t + 2) - 2 = 3 * t + 4 by omega, show 3 * (t + 2) - 4 = 3 * t + 2 by omega,
    show t + 2 - 1 = t + 1 by omega, show 5 * (t + 2) - 2 = 5 * t + 8 by omega]
  have ht : (0 : ℤ) ≤ t := by positivity
  have htt : (0 : ℤ) ≤ (t : ℤ) * ((t : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp
    · have : (1 : ℤ) ≤ t := by exact_mod_cast h
      nlinarith
  zify at h0 h1 h2 ⊢
  nlinarith [mul_nonneg ht (by linarith : (0 : ℤ) ≤ 61824 - (156 * a + 143 * u + 297 * z + 192 * d + 288 * b)),
    mul_nonneg htt (by linarith : (0 : ℤ) ≤ 14784 - (36 * a + 33 * u + 99 * z + 48 * d + 80 * b))]

/-- The section of `F` at the head trace `T`, as sets of tail vertices. -/
private def traceSec (N r : ℕ) (F : Finset (Finset (Fin (N + 4)))) (T : Finset (Fin 4)) :
    Finset (Finset (Fin N)) :=
  (Finset.powersetCard (r - T.card) Finset.univ).filter
    (fun B => T.map (headEmb N) ∪ B.map (tailEmb N) ∈ F)

lemma cellEdge_eq (a e N : ℕ) (σ : Equiv.Perm (Fin N)) (T : Finset (Fin 4)) (g : Fin 4)
    (E : Finset (Fin 8)) : cellEdge a e N σ T g E =
      T.map (headEmb N) ∪ ((tailOf a e N T g E).map σ.toEmbedding).map (tailEmb N) := by
  unfold cellEdge
  rw [Finset.map_map]

lemma realRows_card (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 4)) (hT : T.card = 1 ∨ T.card = 2) (g : Fin 4) :
    (realRows a e N F σ T g).card = ∑ E ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
      if (tailOf a e N T g E).map σ.toEmbedding ∈ traceSec N r F T then 1 else 0 := by
  unfold realRows
  rw [if_pos hT, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro E hE
  have hE2 : E.card = 2 := (Finset.mem_powersetCard.mp hE).2
  have hc := card_tailOf a e N ha he hN T hT g E hE2
  have hiff : cellEdge a e N σ T g E ∈ F ↔
      (tailOf a e N T g E).map σ.toEmbedding ∈ traceSec N r F T := by
    unfold traceSec
    rw [Finset.mem_filter, Finset.mem_powersetCard, cellEdge_eq, Finset.card_map]
    constructor
    · intro h
      exact ⟨⟨Finset.subset_univ _, by omega⟩, h⟩
    · intro h
      exact h.2
  simp only [hiff]

lemma avg_sec (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4)))) (T : Finset (Fin 4))
    (hT : T.card = 1 ∨ T.card = 2) (g : Fin 4) :
    (∑ σ : Equiv.Perm (Fin N), (realRows a e N F σ T g).card) * N.choose (r - T.card) =
      28 * N.factorial * (traceSec N r F T).card := by
  simp only [realRows_card a e N r ha he hN hr F _ T hT g]
  rw [Finset.sum_comm, Finset.sum_mul]
  have key : ∀ E ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 8)),
      (∑ σ : Equiv.Perm (Fin N), if (tailOf a e N T g E).map σ.toEmbedding ∈ traceSec N r F T
        then 1 else 0) * N.choose (r - T.card) = N.factorial * (traceSec N r F T).card := by
    intro E hE
    have hE2 : E.card = 2 := (Finset.mem_powersetCard.mp hE).2
    have hc := card_tailOf a e N ha he hN T hT g E hE2
    have hB : (tailOf a e N T g E).card = r - T.card := by omega
    rw [Finset.sum_boole, Nat.cast_id]
    have hfam := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_family
      (tailOf a e N T g E) (traceSec N r F T)
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        (tailOf a e N T g E).map π.toEmbedding = tailOf a e N T g E)).card)
      (fun A hA => OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_eq _ A _
        (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2, hB]))
    rw [hfam]
    have hm := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_mul
      (tailOf a e N T g E) (tailOf a e N T g E) (r - T.card) hB hB
    rw [Fintype.card_fin] at hm
    rw [Nat.mul_assoc, hm, Nat.mul_comm]
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have : Nat.choose 8 2 = 28 := by decide
  rw [this, Nat.mul_assoc]

/-- The cell counts of the board of `F` under `σ` obey the leaf inequality. -/
lemma per_sigma (a e N r : ℕ) (ha : 1 ≤ a) (hr : r = 2 * a + e + 1) (he : e ≤ 1)
    (hN : N = 8 * a + 4 * e) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) (σ : Equiv.Perm (Fin N)) :
    12 * r * (3 * r - 2) * (∑ g, (realRows a e N F σ {0} g).card +
        ∑ g, (realRows a e N F σ {1} g).card) +
      11 * r * (3 * r - 2) * ∑ g, (realRows a e N F σ {2} g).card +
      11 * (3 * r - 4) * (3 * r - 2) * ∑ g, (realRows a e N F σ {3} g).card +
      48 * r * (r - 1) * ∑ ρ ∈ Finset.Ico 16 21, (realRows a e N F σ (headSet ρ) (tg ρ)).card +
      16 * (5 * r - 2) * (r - 1) * ∑ ρ ∈ Finset.Ico 21 22, (realRows a e N F σ (headSet ρ) (tg ρ)).card ≤
      12 * r * (3 * r - 2) * 224 + 48 * r * (r - 1) * 140 :=
  leaf_ineq _ _ _ _ _ r (by omega) (good_rows _ (realRows_ok a e N ha he hN F hsh hM σ))

lemma board_algebra (r p q s m S1 S2 S3 S4 S5 K1 K2 P X01 X2 X3 XP X23 : ℕ)
    (hsum : 12 * r * p * S1 + 11 * r * p * S2 + 11 * s * p * S3 + 48 * r * q * S4 + 16 * m * q * S5 ≤
      P * (12 * r * p * 224 + 48 * r * q * 140))
    (h1 : S1 * K1 = 112 * P * X01) (h2 : S2 * K1 = 112 * P * X2) (h3 : S3 * K1 = 112 * P * X3)
    (h4 : S4 * K2 = 28 * P * XP) (h5 : S5 * K2 = 28 * P * X23) (e : K1 * q = K2 * p) (hP : 0 < P)
    (hp : 0 < p) :
    48 * r * X01 + 44 * r * X2 + 44 * s * X3 + 48 * r * XP + 16 * m * X23 ≤
      96 * r * K1 + 240 * r * K2 := by
  have hm := Nat.mul_le_mul_right K1 hsum
  have l1 : (12 * r * p * S1 + 11 * r * p * S2 + 11 * s * p * S3 + 48 * r * q * S4 + 16 * m * q * S5) * K1 =
      28 * P * p * (48 * r * X01 + 44 * r * X2 + 44 * s * X3 + 48 * r * XP + 16 * m * X23) := by
    calc (12 * r * p * S1 + 11 * r * p * S2 + 11 * s * p * S3 + 48 * r * q * S4 + 16 * m * q * S5) * K1
        = 12 * r * p * (S1 * K1) + 11 * r * p * (S2 * K1) + 11 * s * p * (S3 * K1) +
          48 * r * S4 * (K1 * q) + 16 * m * S5 * (K1 * q) := by ring
      _ = 12 * r * p * (112 * P * X01) + 11 * r * p * (112 * P * X2) + 11 * s * p * (112 * P * X3) +
          48 * r * p * (S4 * K2) + 16 * m * p * (S5 * K2) := by rw [h1, h2, h3, e]; ring
      _ = 28 * P * p * (48 * r * X01 + 44 * r * X2 + 44 * s * X3 + 48 * r * XP + 16 * m * X23) := by
          rw [h4, h5]; ring
  have l2 : P * (12 * r * p * 224 + 48 * r * q * 140) * K1 =
      28 * P * p * (96 * r * K1 + 240 * r * K2) := by
    calc P * (12 * r * p * 224 + 48 * r * q * 140) * K1
        = P * (2688 * r * p * K1 + 6720 * r * (K1 * q)) := by ring
      _ = 28 * P * p * (96 * r * K1 + 240 * r * K2) := by rw [e]; ring
  rw [l1, l2] at hm
  exact Nat.le_of_mul_le_mul_left hm (by positivity)

lemma sum_sigma_sing (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4)))) (i : Fin 4) :
    (∑ σ : Equiv.Perm (Fin N), ∑ g, (realRows a e N F σ {i} g).card) * N.choose (r - 1) =
      112 * N.factorial * (traceSec N r F {i}).card := by
  rw [Finset.sum_comm, Finset.sum_mul]
  have key : ∀ g : Fin 4, (∑ σ : Equiv.Perm (Fin N), (realRows a e N F σ {i} g).card) *
      N.choose (r - 1) = 28 * N.factorial * (traceSec N r F {i}).card := by
    intro g
    have := avg_sec a e N r ha he hN hr F {i} (Or.inl (Finset.card_singleton i)) g
    rwa [Finset.card_singleton] at this
  rw [Finset.sum_congr rfl (fun g _ => key g), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

lemma sum_sigma_pair (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4)))) (lo hi : ℕ) (hlo : 16 ≤ lo)
    (hhi : hi ≤ 22) :
    (∑ σ : Equiv.Perm (Fin N), ∑ ρ ∈ Finset.Ico lo hi, (realRows a e N F σ (headSet ρ) (tg ρ)).card) *
      N.choose (r - 2) = 28 * N.factorial * ∑ ρ ∈ Finset.Ico lo hi, (traceSec N r F (headSet ρ)).card := by
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [Finset.mem_Ico] at hρ
  have hc : (headSet ρ).card = 2 := by
    rw [headSet_card ρ (by omega), if_neg (by omega)]
  have := avg_sec a e N r ha he hN hr F (headSet ρ) (Or.inr hc) (tg ρ)
  rwa [hc] at this

/-- The board inequality, with `X_T = |F_T|`, `C₁ = C(N, r - 1)` and `C₂ = C(N, r - 2)`:
`48 r (X₀ + X₁) + 44 r X₂ + 44 (3 r - 4) X₃ + 48 r Σ X_V + 16 (5 r - 2) X₂₃ ≤ 96 r C₁ + 240 r C₂`,
where `V` runs over the five head pairs other than `{2, 3}`. -/
theorem board_ineq (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) :
    48 * r * ((traceSec N r F {0}).card + (traceSec N r F {1}).card) +
      44 * r * (traceSec N r F {2}).card + 44 * (3 * r - 4) * (traceSec N r F {3}).card +
      48 * r * ∑ ρ ∈ Finset.Ico 16 21, (traceSec N r F (headSet ρ)).card +
      16 * (5 * r - 2) * ∑ ρ ∈ Finset.Ico 21 22, (traceSec N r F (headSet ρ)).card ≤
      96 * r * N.choose (r - 1) + 240 * r * N.choose (r - 2) := by
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N)))) =>
    per_sigma a e N r ha hr he hN F hsh hM σ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hK : N.choose (r - 1) * (r - 1) = N.choose (r - 2) * (3 * r - 2) := by
    have := Nat.choose_succ_right_eq N (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show N - (r - 2) = 3 * r - 2 by omega] at this
    exact this
  have h01 : (∑ σ : Equiv.Perm (Fin N), ∑ g, (realRows a e N F σ {0} g).card +
      ∑ σ : Equiv.Perm (Fin N), ∑ g, (realRows a e N F σ {1} g).card) * N.choose (r - 1) =
      112 * N.factorial * ((traceSec N r F {0}).card + (traceSec N r F {1}).card) := by
    rw [Nat.add_mul, sum_sigma_sing a e N r ha he hN hr F 0,
      sum_sigma_sing a e N r ha he hN hr F 1]
    ring
  exact board_algebra r (3 * r - 2) (r - 1) (3 * r - 4) (5 * r - 2) _ _ _ _ _ (N.choose (r - 1))
    (N.choose (r - 2)) N.factorial _ _ _ _ _ hsum h01 (sum_sigma_sing a e N r ha he hN hr F 2)
    (sum_sigma_sing a e N r ha he hN hr F 3)
    (sum_sigma_pair a e N r ha he hN hr F 16 21 le_rfl (by norm_num))
    (sum_sigma_pair a e N r ha he hN hr F 21 22 (by norm_num) le_rfl) hK (Nat.factorial_pos N)
    (by omega)

/- ### Head traces, the two shadow charges, the two-center family and the boundary case -/

lemma split_set (N : ℕ) (A : Finset (Fin (N + 4))) :
    A = (A.preimage (headEmb N) (headEmb N).injective.injOn).map (headEmb N) ∪
      (A.preimage (tailEmb N) (tailEmb N).injective.injOn).map (tailEmb N) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
  constructor
  · intro hz
    rcases Nat.lt_or_ge z.val 4 with h | h
    · left
      have hz' : headEmb N ⟨z.val, h⟩ = z := Fin.ext rfl
      exact ⟨⟨z.val, h⟩, by rw [hz']; exact hz, hz'⟩
    · right
      have hz' : tailEmb N ⟨z.val - 4, by omega⟩ = z := by
        apply Fin.ext
        rw [tailEmb_val]
        simp only
        omega
      exact ⟨⟨z.val - 4, by omega⟩, by rw [hz']; exact hz, hz'⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hx
    · exact hy

lemma pre_head (N : ℕ) (T : Finset (Fin 4)) (B : Finset (Fin N)) :
    (T.map (headEmb N) ∪ B.map (tailEmb N)).preimage (headEmb N)
      (headEmb N).injective.injOn = T := by
  ext x
  simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨y, hy, hyx⟩ | ⟨y, _, hyx⟩)
    · rw [(headEmb N).injective hyx] at hy
      exact hy
    · have := congrArg Fin.val hyx
      rw [tailEmb_val, headEmb_val] at this
      have := x.isLt
      omega
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

lemma pre_tail (N : ℕ) (T : Finset (Fin 4)) (B : Finset (Fin N)) :
    (T.map (headEmb N) ∪ B.map (tailEmb N)).preimage (tailEmb N)
      (tailEmb N).injective.injOn = B := by
  ext y
  simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨x, _, hxy⟩ | ⟨z, hz, hzy⟩)
    · have := congrArg Fin.val hxy
      rw [tailEmb_val, headEmb_val] at this
      have := x.isLt
      omega
    · rw [(tailEmb N).injective hzy] at hz
      exact hz
  · intro hy
    exact Or.inr ⟨y, hy, rfl⟩

lemma card_union_head_tail (N : ℕ) (T : Finset (Fin 4)) (B : Finset (Fin N)) :
    (T.map (headEmb N) ∪ B.map (tailEmb N)).card = T.card + B.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h2
  have := congrArg Fin.val hyx
  rw [tailEmb_val, headEmb_val] at this
  have := x.isLt
  omega

lemma fiber_card (N r : ℕ) (F : Finset (Finset (Fin (N + 4))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (T : Finset (Fin 4)) :
    (F.filter (fun A => A.preimage (headEmb N) (headEmb N).injective.injOn = T)).card =
      (traceSec N r F T).card := by
  apply Finset.card_nbij' (fun A => A.preimage (tailEmb N) (tailEmb N).injective.injOn)
    (fun B => T.map (headEmb N) ∪ B.map (tailEmb N))
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA
    obtain ⟨hAF, hAT⟩ := hA
    have hsplit := split_set N A
    rw [hAT] at hsplit
    have hcard := (Finset.mem_powersetCard.mp (hF hAF)).2
    rw [Finset.mem_coe]
    unfold traceSec
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [← hsplit]; exact hAF⟩
    have := card_union_head_tail N T (A.preimage (tailEmb N) (tailEmb N).injective.injOn)
    rw [← hsplit, hcard] at this
    show (A.preimage (tailEmb N) (tailEmb N).injective.injOn).card = r - T.card
    omega
  · intro B hB
    rw [Finset.mem_coe] at hB ⊢
    unfold traceSec at hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hB.2, pre_head N T B⟩
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA
    have hsplit := split_set N A
    rw [hA.2] at hsplit
    exact hsplit.symm
  · intro B _
    exact pre_tail N T B

lemma trace_decomp (N r : ℕ) (F : Finset (Finset (Fin (N + 4))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) :
    F.card = ∑ T : Finset (Fin 4), (traceSec N r F T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun A => A.preimage (headEmb N)
    (headEmb N).injective.injOn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl (fun T _ => fiber_card N r F hF T)

/-- The two-center family: the `r`-sets that meet `{0, 1}`. -/
private def star2 (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard r Finset.univ).filter (fun A => ∃ x ∈ A, x.val < 2)

lemma card_star2 (n r : ℕ) (hn : 2 ≤ n) : (star2 n r).card = n.choose r - (n - 2).choose r := by
  set Q : Finset (Fin n) := Finset.univ.filter (fun x => 2 ≤ x.val ∧ x.val < n)
  have hQ : Q.card = n - 2 :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico 2 n hn le_rfl
  have hsub : Finset.powersetCard r Q ⊆ Finset.powersetCard r Finset.univ :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  have he : star2 n r = Finset.powersetCard r Finset.univ \ Finset.powersetCard r Q := by
    ext A
    simp only [star2, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hA, x, hx, hx2⟩
      refine ⟨hA, fun h => ?_⟩
      have := h.1 hx
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at this
      omega
    · rintro ⟨hA, hnot⟩
      refine ⟨hA, ?_⟩
      by_contra hcon
      push Not at hcon
      apply hnot
      refine ⟨fun x hx => ?_, hA⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcon x hx, x.isLt⟩
  rw [he, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_powersetCard,
    hQ, Finset.card_univ, Fintype.card_fin]

lemma traceSec_star (N r : ℕ) (T : Finset (Fin 4)) :
    (traceSec N r (star2 (N + 4) r) T).card =
      if (∃ x ∈ T, x.val < 2) ∧ T.card ≤ r then N.choose (r - T.card) else 0 := by
  unfold traceSec
  split_ifs with h
  · rw [Finset.filter_true_of_mem, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    intro B hB
    have hBc := (Finset.mem_powersetCard.mp hB).2
    unfold star2
    rw [Finset.mem_filter, Finset.mem_powersetCard, card_union_head_tail]
    refine ⟨⟨Finset.subset_univ _, by omega⟩, ?_⟩
    obtain ⟨x, hx, hx2⟩ := h.1
    exact ⟨headEmb N x, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hx), hx2⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B hB hS
    have hBc := (Finset.mem_powersetCard.mp hB).2
    unfold star2 at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard, card_union_head_tail] at hS
    apply h
    obtain ⟨⟨_, hc⟩, z, hz, hz2⟩ := hS
    refine ⟨?_, by omega⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨x, hx, hz2⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
      rw [tailEmb_val] at hz2
      omega

lemma traceSec_le (N r : ℕ) (F : Finset (Finset (Fin (N + 4))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (T : Finset (Fin 4)) (hT : ∃ x ∈ T, x.val < 2) :
    (traceSec N r F T).card ≤ (traceSec N r (star2 (N + 4) r) T).card := by
  rw [traceSec_star]
  by_cases hc : T.card ≤ r
  · rw [if_pos ⟨hT, hc⟩]
    calc (traceSec N r F T).card ≤ (Finset.powersetCard (r - T.card)
          (Finset.univ : Finset (Fin N))).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N.choose (r - T.card) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg (fun h => hc h.2), Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    unfold traceSec at hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    have := (Finset.mem_powersetCard.mp (hF hB.2)).2
    rw [card_union_head_tail] at this
    omega

lemma fiber_empty (N : ℕ) (F : Finset (Finset (Fin (N + 4)))) :
    F.filter (fun A => A.preimage (headEmb N) (headEmb N).injective.injOn = ∅) =
      F.filter (fun A => ∀ x ∈ A, 4 ≤ x.val) := by
  apply Finset.filter_congr
  intro A _
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_preimage]
  constructor
  · intro h x hx
    by_contra hlt
    exact h ⟨x.val, by omega⟩ (by have : headEmb N ⟨x.val, by omega⟩ = x := Fin.ext rfl; rw [this]; exact hx)
  · intro h x hx
    have := h _ hx
    rw [headEmb_val] at this
    have := x.isLt
    omega

lemma shadow_into_three (N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F) :
    ((F.filter (fun A => ∀ x ∈ A, 4 ≤ x.val)).biUnion
      (fun A => A.image (fun v => A.erase v))).card ≤
      (F.filter (fun A => A.preimage (headEmb N) (headEmb N).injective.injOn = {3})).card := by
  apply Finset.card_le_card_of_injOn (fun H => insert (headEmb N 3) H)
  · intro H hH
    rw [Finset.mem_coe] at hH ⊢
    obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hH'
    rw [Finset.mem_filter] at hA ⊢
    have hv4 := hA.2 v hv
    have h3 : headEmb N 3 ∉ A := by
      intro h
      have := hA.2 _ h
      rw [headEmb_val] at this
      simp at this
    refine ⟨hsh A hA.1 (headEmb N 3) v ?_ h3 hv, ?_⟩
    · show (headEmb N 3).val < v.val
      rw [headEmb_val]
      have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
      omega
    · ext x
      simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (headEmb N).injective h
        · have := hA.2 _ h
          rw [headEmb_val] at this
          have := x.isLt
          omega
      · intro h
        left
        rw [h]
  · intro H1 hH1 H2 hH2 heq
    have hn1 : headEmb N 3 ∉ H1 := by
      rw [Finset.mem_coe] at hH1
      obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH1
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hH'
      intro h
      have := (Finset.mem_filter.mp hA).2 _ (Finset.mem_of_mem_erase h)
      rw [headEmb_val] at this
      simp at this
    have hn2 : headEmb N 3 ∉ H2 := by
      rw [Finset.mem_coe] at hH2
      obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hH'
      intro h
      have := (Finset.mem_filter.mp hA).2 _ (Finset.mem_of_mem_erase h)
      rw [headEmb_val] at this
      simp at this
    have heq' : insert (headEmb N 3) H1 = insert (headEmb N 3) H2 := heq
    rw [← Finset.erase_insert hn1, heq', Finset.erase_insert hn2]

/-- The first charge: `r |F_∅| ≤ (2 r - 4) |F_{3}|`. -/
lemma charge_empty (N r : ℕ) (hr : 1 ≤ r) (hn : 3 * r ≤ N + 4) (F : Finset (Finset (Fin (N + 4))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) :
    r * (traceSec N r F ∅).card ≤ (2 * r - 4) * (traceSec N r F {3}).card := by
  have h0 := shadow_gen (N + 4) r 4 hr hn F hF hsh hM
  have hfe := fiber_card N r F hF ∅
  rw [fiber_empty] at hfe
  have h3 := fiber_card N r F hF {3}
  have hL := shadow_into_three N F hsh
  rw [h3] at hL
  rw [hfe] at h0
  exact h0.trans (Nat.mul_le_mul_left _ hL)

lemma edge_mem_head (N : ℕ) (T : Finset (Fin 4)) (B : Finset (Fin N)) (x : Fin 4) (hx : x ∈ T) :
    headEmb N x ∈ T.map (headEmb N) ∪ B.map (tailEmb N) :=
  Finset.mem_union_left _ (Finset.mem_map_of_mem _ hx)

lemma notMem_head (N : ℕ) (T : Finset (Fin 4)) (B : Finset (Fin N)) (x : Fin 4) (hx : x ∉ T) :
    headEmb N x ∉ T.map (headEmb N) ∪ B.map (tailEmb N) := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h
    rw [(headEmb N).injective hyx] at hy
    exact hx hy
  · obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h
    have := congrArg Fin.val hyx
    rw [tailEmb_val, headEmb_val] at this
    have := x.isLt
    omega

/-- Lowering the singleton head of an edge. -/
lemma head_lower (N : ℕ) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F) (B : Finset (Fin N))
    (i j : Fin 4) (hji : j ≤ i) (h : ({i} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N) ∈ F) :
    ({j} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N) ∈ F := by
  rcases lt_or_eq_of_le hji with hlt | rfl
  · have hj : j ∉ ({i} : Finset (Fin 4)) := by
      rw [Finset.mem_singleton]
      exact ne_of_lt hlt
    have := hsh _ h (headEmb N j) (headEmb N i)
      (by show (headEmb N j).val < (headEmb N i).val; rw [headEmb_val, headEmb_val]; exact hlt)
      (notMem_head N _ B j hj) (edge_mem_head N _ B i (Finset.mem_singleton_self i))
    have he : insert (headEmb N j) ((({i} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N)).erase
        (headEmb N i)) = ({j} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_map,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hz, ⟨w, rfl, rfl⟩ | ⟨w, hw, rfl⟩⟩)
        · exact Or.inl ⟨j, rfl, rfl⟩
        · exact absurd rfl hz
        · exact Or.inr ⟨w, hw, rfl⟩
      · rintro (⟨w, rfl, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Or.inl rfl
        · right
          refine ⟨fun h' => ?_, Or.inr ⟨w, hw, rfl⟩⟩
          have := congrArg Fin.val h'
          rw [tailEmb_val, headEmb_val] at this
          have := i.isLt
          omega
    rwa [he] at this
  · exact h

lemma sec_shifted (N r : ℕ) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F) (T : Finset (Fin 4)) :
    Shifted (traceSec N r F T) := by
  intro B hB x y hxy hx hy
  unfold traceSec at hB ⊢
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
  obtain ⟨⟨_, hBc⟩, hBF⟩ := hB
  refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  · have := hsh _ hBF (tailEmb N x) (tailEmb N y)
      (by show (tailEmb N x).val < (tailEmb N y).val; rw [tailEmb_val, tailEmb_val]; exact Nat.add_lt_add_right hxy 4)
      (by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h
          have := congrArg Fin.val hw
          rw [tailEmb_val, headEmb_val] at this
          have := w.isLt
          omega
        · obtain ⟨w, hw, hwx⟩ := Finset.mem_map.mp h
          rw [(tailEmb N).injective hwx] at hw
          exact hx hw)
      (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hy))
    have he : insert (tailEmb N x) ((T.map (headEmb N) ∪ B.map (tailEmb N)).erase (tailEmb N y)) =
        T.map (headEmb N) ∪ (insert x (B.erase y)).map (tailEmb N) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨hz, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩⟩)
        · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨w, Or.inr ⟨fun h => hz (by rw [h]), hw⟩, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, rfl | ⟨hwy, hw⟩, rfl⟩)
        · right
          refine ⟨fun h => ?_, Or.inl ⟨w, hw, rfl⟩⟩
          have := congrArg Fin.val h
          rw [tailEmb_val, headEmb_val] at this
          have := w.isLt
          omega
        · exact Or.inl rfl
        · right
          exact ⟨fun h => hwy ((tailEmb N).injective h), Or.inr ⟨w, hw, rfl⟩⟩
    rwa [he] at this

/-- A singleton section at a head vertex `i ≥ 2` has no three disjoint sets: complete three disjoint
sets with the heads `0, 1, 2`. -/
lemma sec_nomatch (N r : ℕ) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) (i : Fin 4) (hi : 2 ≤ i.val) :
    ¬ (traceSec N r F {i}).HasHypergraphMatching 3 := by
  rintro ⟨M, hMG, hMc, hMd⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hMc
  have hmem : ∀ B ∈ ({x, y, z} : Finset (Finset (Fin N))),
      ({i} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N) ∈ F := by
    intro B hB
    have := hMG hB
    unfold traceSec at this
    exact (Finset.mem_filter.mp this).2
  let ed : Fin 3 → Finset (Fin (N + 4)) := fun k =>
    ({⟨k.val, by omega⟩} : Finset (Fin 4)).map (headEmb N) ∪ (![x, y, z] k).map (tailEmb N)
  have hed : ∀ k, ed k ∈ F := by
    intro k
    apply head_lower N F hsh _ i ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    apply hmem
    fin_cases k <;> simp
  have hdisjB : ∀ k l : Fin 3, k ≠ l → Disjoint (![x, y, z] k) (![x, y, z] l) := by
    intro k l hkl
    have hp : (({x, y, z} : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Pairwise Disjoint := hMd
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hkl
      | exact hp (by simp) (by simp) (by assumption)
      | exact hp (by simp) (by simp) (Ne.symm (by assumption))
  have hdisj : ∀ k l, k ≠ l → Disjoint (ed k) (ed l) := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨u', hu', hu'u⟩ := Finset.mem_map.mp h2
      rw [Finset.mem_singleton] at hu hu'
      have := congrArg Fin.val hu'u
      rw [headEmb_val, headEmb_val, hu, hu'] at this
      exact hkl (Fin.ext this.symm)
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨u', _, hu'u⟩ := Finset.mem_map.mp h2
      have := congrArg Fin.val hu'u
      rw [tailEmb_val, headEmb_val] at this
      have := u.isLt
      omega
    · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨u', _, hu'u⟩ := Finset.mem_map.mp h2
      have := congrArg Fin.val hu'u
      rw [tailEmb_val, headEmb_val] at this
      have := u'.isLt
      omega
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨u', hu', hu'u⟩ := Finset.mem_map.mp h2
      rw [(tailEmb N).injective hu'u] at hu'
      exact Finset.disjoint_left.mp (hdisjB k l hkl) hu hu'
  have hne : ∀ k, (ed k).Nonempty := fun k => ⟨_, edge_mem_head N _ _ ⟨k.val, by omega⟩
    (Finset.mem_singleton_self _)⟩
  have hinj : Function.Injective ed := by
    intro k l hkl
    by_contra hne'
    have := hdisj k l hne'
    rw [hkl, Finset.disjoint_self_iff_empty] at this
    exact (hne l).ne_empty this
  apply hM
  refine ⟨Finset.univ.image ed, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    exact hed k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.coe_image]
    rintro X ⟨k, _, rfl⟩ Y ⟨l, _, rfl⟩ hXY
    exact hdisj k l (fun h => hXY (by rw [h]))

/-- The shadow of a singleton section at `i ∈ {2, 3}` lies in the pair section at `{2, 3}`. -/
lemma sec_shadow_sub (N r : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin (N + 4)))) (hsh : Shifted F)
    (i o : Fin 4) (hio : ({i, o} : Finset (Fin 4)) = {2, 3}) (hne : i ≠ o) :
    (traceSec N r F {i}).biUnion (fun B => B.image (fun v => B.erase v)) ⊆ traceSec N r F {2, 3} := by
  intro H hH
  obtain ⟨B, hB, hH'⟩ := Finset.mem_biUnion.mp hH
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hH'
  unfold traceSec at hB ⊢
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
  obtain ⟨⟨_, hBc⟩, hBF⟩ := hB
  rw [← hio]
  have hc2 : ({i, o} : Finset (Fin 4)).card = 2 := Finset.card_pair hne
  refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [Finset.card_erase_of_mem hv, hc2, hBc, Finset.card_singleton]
    omega
  · have ho : o ∉ ({i} : Finset (Fin 4)) := by
      rw [Finset.mem_singleton]
      exact Ne.symm hne
    have := hsh _ hBF (headEmb N o) (tailEmb N v)
      (by show (headEmb N o).val < (tailEmb N v).val; rw [headEmb_val, tailEmb_val]; have := o.isLt; omega)
      (notMem_head N _ B o ho) (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hv))
    have he : insert (headEmb N o) ((({i} : Finset (Fin 4)).map (headEmb N) ∪ B.map (tailEmb N)).erase
        (tailEmb N v)) = ({i, o} : Finset (Fin 4)).map (headEmb N) ∪ (B.erase v).map (tailEmb N) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_map,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hz, ⟨w, rfl, rfl⟩ | ⟨w, hw, rfl⟩⟩)
        · exact Or.inl ⟨o, Or.inr rfl, rfl⟩
        · exact Or.inl ⟨w, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨w, ⟨fun h => hz (by rw [h]), hw⟩, rfl⟩
      · rintro (⟨w, rfl | rfl, rfl⟩ | ⟨w, ⟨hwv, hw⟩, rfl⟩)
        · right
          refine ⟨fun h => ?_, Or.inl ⟨w, rfl, rfl⟩⟩
          have := congrArg Fin.val h
          rw [tailEmb_val, headEmb_val] at this
          have := w.isLt
          omega
        · exact Or.inl rfl
        · right
          exact ⟨fun h => hwv ((tailEmb N).injective h), Or.inr ⟨w, hw, rfl⟩⟩
    rwa [he] at this

/-- The second charge: `|F_{i}| ≤ 2 |F_{2,3}|` for `i = 2, 3`. -/
lemma charge_pair (N r : ℕ) (hr : 2 ≤ r) (hn : 3 * (r - 1) ≤ N) (F : Finset (Finset (Fin (N + 4))))
    (hsh : Shifted F) (hM : ¬ F.HasHypergraphMatching 3) (i o : Fin 4) (hi : 2 ≤ i.val)
    (hio : ({i, o} : Finset (Fin 4)) = {2, 3}) (hne : i ≠ o) :
    (traceSec N r F {i}).card ≤ 2 * (traceSec N r F {2, 3}).card := by
  have hG : traceSec N r F {i} ⊆ Finset.powersetCard (r - 1) Finset.univ := by
    intro B hB
    unfold traceSec at hB
    rw [Finset.card_singleton] at hB
    exact (Finset.mem_filter.mp hB).1
  have h0 := shadow_gen N (r - 1) 0 (by omega) hn _ hG (sec_shifted N r F hsh {i})
    (sec_nomatch N r F hsh hM i hi)
  have hf : (traceSec N r F {i}).filter (fun A => ∀ x ∈ A, 0 ≤ x.val) = traceSec N r F {i} :=
    Finset.filter_true_of_mem (fun A _ x _ => Nat.zero_le _)
  rw [hf, Nat.sub_zero] at h0
  have hL := Finset.card_le_card (sec_shadow_sub N r hr F hsh i o hio hne)
  have h1 : (r - 1) * (traceSec N r F {i}).card ≤ (r - 1) * (2 * (traceSec N r F {2, 3}).card) := by
    calc (r - 1) * (traceSec N r F {i}).card
        ≤ 2 * (r - 1) * ((traceSec N r F {i}).biUnion (fun B => B.image (fun v => B.erase v))).card := h0
      _ ≤ 2 * (r - 1) * (traceSec N r F {2, 3}).card := Nat.mul_le_mul_left _ hL
      _ = (r - 1) * (2 * (traceSec N r F {2, 3}).card) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

theorem univ_four : (Finset.univ : Finset (Finset (Fin 4))) = {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2},
    {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide +kernel

lemma sum_four (f : Finset (Fin 4) → ℕ) : ∑ T, f T = f ∅ + f {0} + f {1} + f {2} + f {3} +
    f {0, 1} + f {0, 2} + f {0, 3} + f {1, 2} + f {1, 3} + f {2, 3} +
    (f {0, 1, 2} + f {0, 1, 3} + f {0, 2, 3} + f {1, 2, 3} + f {0, 1, 2, 3}) := by
  rw [univ_four]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  ring

theorem headSets_pair : headSet 16 = {0, 1} ∧ headSet 17 = {0, 2} ∧ headSet 18 = {0, 3} ∧
    headSet 19 = {1, 2} ∧ headSet 20 = {1, 3} ∧ headSet 21 = {2, 3} := by
  decide

lemma final_arith (r C1 C2 X X0 X1 X2 X3 X01 X02 X03 X12 X13 X23 : ℕ) (hr : 3 ≤ r)
    (hb : 48 * r * (X0 + X1) + 44 * r * X2 + 44 * (3 * r - 4) * X3 +
      48 * r * (X01 + X02 + X03 + X12 + X13) + 16 * (5 * r - 2) * X23 ≤ 96 * r * C1 + 240 * r * C2)
    (c1 : r * X ≤ (2 * r - 4) * X3) (c2 : X2 ≤ 2 * X23) (c3 : X3 ≤ 2 * X23) :
    X + X0 + X1 + X2 + X3 + X01 + X02 + X03 + X12 + X13 + X23 ≤ 2 * C1 + 5 * C2 := by
  have k3 := Nat.mul_le_mul_left (12 * r - 16) c3
  have k2 := Nat.mul_le_mul_left (4 * r) c2
  have hmain : 48 * r * (X + X0 + X1 + X2 + X3 + X01 + X02 + X03 + X12 + X13 + X23) ≤
      48 * r * (2 * C1 + 5 * C2) := by
    zify [show 4 ≤ 2 * r by omega, show 16 ≤ 12 * r by omega, show 4 ≤ 3 * r by omega,
      show 2 ≤ 5 * r by omega] at hb c1 k2 k3 ⊢
    linarith
  exact Nat.le_of_mul_le_mul_left hmain (by omega)

/-- At `n = 4 r`, a shifted family with no three disjoint edges is at most the two-center family. -/
theorem boundary_card (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 8 * a + 4 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 4))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 3) :
    F.card ≤ (N + 4).choose r - (N + 2).choose r := by
  have hstar := card_star2 (N + 4) r (by omega)
  rw [show N + 4 - 2 = N + 2 by omega] at hstar
  have hS : star2 (N + 4) r ⊆ Finset.powersetCard r Finset.univ := Finset.filter_subset _ _
  rw [← hstar, trace_decomp N r F hF, trace_decomp N r (star2 (N + 4) r) hS, sum_four, sum_four]
  -- the large head traces meet `{0, 1}`
  have hle : ∀ T : Finset (Fin 4), (∃ x ∈ T, x.val < 2) →
      (traceSec N r F T).card ≤ (traceSec N r (star2 (N + 4) r) T).card :=
    fun T hT => traceSec_le N r F hF T hT
  have b1 := hle {0, 1, 2} ⟨0, by simp, by decide⟩
  have b2 := hle {0, 1, 3} ⟨0, by simp, by decide⟩
  have b3 := hle {0, 2, 3} ⟨0, by simp, by decide⟩
  have b4 := hle {1, 2, 3} ⟨1, by simp, by decide⟩
  have b5 := hle {0, 1, 2, 3} ⟨0, by simp, by decide⟩
  -- the star sections of size at most two
  have sv : ∀ T : Finset (Fin 4), T.card ≤ 2 →
      (traceSec N r (star2 (N + 4) r) T).card =
        if (∃ x ∈ T, x.val < 2) then N.choose (r - T.card) else 0 := by
    intro T hT
    rw [traceSec_star]
    by_cases h : ∃ x ∈ T, x.val < 2
    · rw [if_pos ⟨h, by omega⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  have s0 : (traceSec N r (star2 (N + 4) r) ∅).card = 0 := by rw [sv ∅ (by simp)]; simp
  have s1 : (traceSec N r (star2 (N + 4) r) {0}).card = N.choose (r - 1) := by
    rw [sv {0} (by simp), if_pos ⟨0, by simp, by decide⟩, Finset.card_singleton]
  have s2 : (traceSec N r (star2 (N + 4) r) {1}).card = N.choose (r - 1) := by
    rw [sv {1} (by simp), if_pos ⟨1, by simp, by decide⟩, Finset.card_singleton]
  have s3 : (traceSec N r (star2 (N + 4) r) {2}).card = 0 := by
    rw [sv {2} (by simp), if_neg (by decide)]
  have s4 : (traceSec N r (star2 (N + 4) r) {3}).card = 0 := by
    rw [sv {3} (by simp), if_neg (by decide)]
  have p2 : ∀ T : Finset (Fin 4), T.card = 2 → (∃ x ∈ T, x.val < 2) →
      (traceSec N r (star2 (N + 4) r) T).card = N.choose (r - 2) := by
    intro T hT hx
    rw [sv T (by omega), if_pos hx, hT]
  have s01 := p2 {0, 1} (by decide) ⟨0, by simp, by decide⟩
  have s02 := p2 {0, 2} (by decide) ⟨0, by simp, by decide⟩
  have s03 := p2 {0, 3} (by decide) ⟨0, by simp, by decide⟩
  have s12 := p2 {1, 2} (by decide) ⟨1, by simp, by decide⟩
  have s13 := p2 {1, 3} (by decide) ⟨1, by simp, by decide⟩
  have s23 : (traceSec N r (star2 (N + 4) r) {2, 3}).card = 0 := by
    rw [sv {2, 3} (by decide), if_neg (by decide)]
  rw [s0, s1, s2, s3, s4, s01, s02, s03, s12, s13, s23]
  -- the board inequality and the two charges
  have hb := board_ineq a e N r ha he hN hr F hsh hM
  obtain ⟨e16, e17, e18, e19, e20, e21⟩ := headSets_pair
  rw [Finset.sum_Ico_eq_sum_range, show 21 - 16 = 5 by norm_num, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, Finset.sum_Ico_eq_sum_range, show 22 - 21 = 1 by norm_num,
    Finset.sum_range_one] at hb
  simp only [Nat.add_zero, Nat.zero_add, show 16 + 1 = 17 by norm_num, show 16 + 2 = 18 by norm_num,
    show 16 + 3 = 19 by norm_num, show 16 + 4 = 20 by norm_num, e16, e17, e18, e19, e20, e21] at hb
  have c1 := charge_empty N r (by omega) (by omega) F hF hsh hM
  have c2 := charge_pair N r (by omega) (by omega) F hsh hM 2 3 (by decide) (by decide) (by decide)
  have c3 := charge_pair N r (by omega) (by omega) F hsh hM 3 2 (by decide) (by decide) (by decide)
  have hm := final_arith r _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hb c1 c2 c3
  omega

/- ### The induction on the ground set (copied from the merged reduction `Erdos1020.erdos_1020.R2`)

The deletion and the link of the last vertex of a shifted family carry the bound from the
boundary upward. These lemmas are the `Shifting` section of `Erdos1020.erdos_1020.R2`. -/

namespace Support2

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

section Induct

variable {n : ℕ}

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

section Gen

variable {n : ℕ}

theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
    (e.preimage (Fin.castLEEmb hmn) (Fin.castLEEmb hmn).injective.injOn).map
      (Fin.castLEEmb hmn) = e := by
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, he x hx⟩, ?_, ?_⟩
    · have : Fin.castLEEmb hmn ⟨x, he x hx⟩ = x := Fin.ext rfl
      rw [this]; exact hx
    · exact Fin.ext rfl

/-- A family on Fin n supported on [m] is counted by f m. -/
theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) (hM : ¬ G.HasHypergraphMatching k) :
    G.card ≤ Erdos1020.f m r k := by
  classical
  set emb := Fin.castLEEmb hmn
  let pre : Finset (Fin n) → Finset (Fin m) := fun e => e.preimage emb emb.injective.injOn
  have hpre : ∀ e ∈ G, (pre e).map emb = e := fun e he => map_preimage_eq m hmn e (hG e he).2
  set G' := G.image pre
  have hinj : Set.InjOn pre (G : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [← hpre a ha, ← hpre b hb]
    simp only [pre] at hab ⊢
    rw [hab]
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hG'r : ∀ e' ∈ G', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [← card_map emb, hpre e he]
    exact (hG e he).1
  have hM' : ¬ G'.HasHypergraphMatching k := by
    rintro ⟨M', hM'G, hM'c, hM'd⟩
    apply hM
    refine ⟨M'.image (fun e' => e'.map emb), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hM'G he')
      rw [hpre e he]; exact he
    · rw [card_image_of_injective _ (map_injective emb), hM'c]
    · rw [coe_image]
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
      rw [disjoint_map]
      exact hM'd ha hb (fun h => hxy (by rw [h]))
  rw [← hcard]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin m)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  refine ⟨?_, hM'⟩
  rw [mem_powerset]
  intro e he
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hG'r e he⟩

/-- the link of the top vertex v = m of a shifted family has no k-matching once 3k ≤ m -/
theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) (hM : ¬ G.HasHypergraphMatching k)
    (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert (⟨m, hmn⟩ : Fin n) e ∈ G) :
    ¬ L.HasHypergraphMatching k := by
  classical
  rintro ⟨M, hML, hMc, hMd⟩
  set v : Fin n := ⟨m, hmn⟩ with hv
  set U := M.biUnion id with hUdef
  have hU : U.card ≤ r * k := by
    calc U.card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, r := sum_congr rfl (fun e he => (hL e (hML he)).1)
      _ = r * k := by rw [sum_const, smul_eq_mul, hMc, mul_comm]
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  have hAv : k ≤ (Rm \ U).card := by
    have h1 := le_card_sdiff U Rm
    rw [card_lt m hmn.le] at h1
    have : (r + 1) * k = r * k + k := by ring
    generalize r * k = P at hU hm this
    omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hAv
  have hcardeq : Fintype.card {x // x ∈ M} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hMc, hCc]
  let g : {x // x ∈ M} ≃ {x // x ∈ C} := Fintype.equivOfCardEq hcardeq
  have hgC : ∀ e : {x // x ∈ M}, (g e).1 ∈ Rm ∧ (g e).1 ∉ U := by
    intro e
    have := hCA (g e).2
    exact mem_sdiff.mp this
  have hgnot : ∀ e e' : {x // x ∈ M}, (g e).1 ∉ e'.1 := by
    intro e e' hc
    exact (hgC e).2 (mem_biUnion.mpr ⟨e'.1, e'.2, hc⟩)
  let φ : {x // x ∈ M} → Finset (Fin n) := fun e => insert (g e).1 e.1
  have hφd : ∀ e1 e2 : {x // x ∈ M}, e1 ≠ e2 → Disjoint (φ e1) (φ e2) := by
    intro e1 e2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [φ, mem_insert] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hne (g.injective (Subtype.ext (h1.symm.trans h2)))
    · exact hgnot e1 e2 (h1 ▸ h2)
    · exact hgnot e2 e1 (h2 ▸ h1)
    · exact disjoint_left.mp (hMd e1.2 e2.2 (fun h => hne (Subtype.ext h))) h1 h2
  have hφinj : Function.Injective φ := by
    intro e1 e2 h
    by_contra hne
    have hd := hφd e1 e2 hne
    rw [h, disjoint_self_iff_empty] at hd
    have : (g e2).1 ∈ φ e2 := mem_insert_self _ _
    rw [hd] at this
    simp at this
  have hφG : ∀ e : {x // x ∈ M}, φ e ∈ G := by
    intro e
    obtain ⟨-, hlt, hins⟩ := hL e.1 (hML e.2)
    set c := (g e).1
    have hcm : (c : ℕ) < m := by
      have := (hgC e).1
      simp only [Rm, mem_filter, mem_univ, true_and] at this
      exact this
    have hcv : c < v := by
      show (c : ℕ) < m
      exact hcm
    have hvnot : v ∉ e.1 := by
      intro hve
      have := hlt v hve
      simp [hv] at this
    have hcnot : c ∉ insert v e.1 := by
      rw [mem_insert, not_or]
      exact ⟨ne_of_lt hcv, hgnot e e⟩
    have := hG (insert v e.1) hins c v hcv hcnot (mem_insert_self _ _)
    convert this using 1
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr h, ?_⟩
        rw [h]; exact ne_of_lt hcv
      · refine ⟨Or.inl (Or.inr h), ?_⟩
        rintro rfl; exact hvnot h
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd h hx
      · exact Or.inr h
      · exact Or.inl h
  apply hM
  refine ⟨M.attach.image φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx
    exact hφG e
  · rw [card_image_of_injective _ hφinj, card_attach, hMc]
  · rw [coe_image]
    rintro x ⟨a, -, rfl⟩ y ⟨b, -, rfl⟩ hxy
    exact hφd a b (fun h => hxy (by rw [h]))

theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1))
    (G : Finset (Finset (Fin n))) (hG3 : ∀ e ∈ G, e.card = r + 1)
    (hGM : ¬ G.HasHypergraphMatching k)
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) :
    ∀ m, m0 ≤ m → m ≤ n →
      (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m)).card +
        (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hmn
    have := transport m0 (r + 1) k hmn (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m0))
      (fun e he => ⟨hG3 e (filter_subset _ _ he), (mem_filter.mp he).2⟩)
      (fun ⟨M, hMG, hMc, hMd⟩ => hGM ⟨M, hMG.trans (filter_subset _ _), hMc, hMd⟩)
    omega
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    have hmlt : m < n := by omega
    set v : Fin n := ⟨m, hmlt⟩ with hv
    set Fm := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m) with hFm
    set Fm1 := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m + 1) with hFm1
    set Top := Fm1.filter (fun A => v ∈ A) with hTop
    have hrest : Fm1.filter (fun A => ¬ v ∈ A) = Fm := by
      ext A
      simp only [hFm, hFm1, mem_filter]
      constructor
      · rintro ⟨⟨hAG, hA⟩, hvA⟩
        refine ⟨hAG, fun x hx => ?_⟩
        have h1 := hA x hx
        have h2 : x ≠ v := fun h => hvA (h ▸ hx)
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rintro ⟨hAG, hA⟩
        refine ⟨⟨hAG, fun x hx => by have := hA x hx; omega⟩, fun hvA => ?_⟩
        have := hA v hvA
        simp [hv] at this
    have hsplit : Top.card + Fm.card = Fm1.card := by
      rw [← hrest]
      exact card_filter_add_card_filter_not _
    set L := Top.image (fun A => A.erase v) with hLdef
    have hLc : L.card = Top.card := by
      apply card_image_of_injOn
      intro A hA B hB h
      have hvA := (mem_filter.mp hA).2
      have hvB := (mem_filter.mp hB).2
      simp only at h
      rw [← insert_erase hvA, ← insert_erase hvB, h]
    have hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert v e ∈ G := by
      intro e he
      obtain ⟨A, hA, rfl⟩ := mem_image.mp he
      have hvA := (mem_filter.mp hA).2
      have hA1 := (mem_filter.mp hA).1
      have hAG := (mem_filter.mp hA1).1
      have hAlt := (mem_filter.mp hA1).2
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hvA, hG3 A hAG, Nat.add_sub_cancel]
      · intro x hx
        have h1 := hAlt x (mem_of_mem_erase hx)
        have h2 : x ≠ v := ne_of_mem_erase hx
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rw [insert_erase hvA]; exact hAG
    have hLnm := link_nomatch m k r (by omega) hmlt G hG hGM L hL
    have hLsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
      intro e he i j hij hie hje
      obtain ⟨he2, hlt, hins⟩ := hL e he
      have hjm : (j : ℕ) < m := hlt j hje
      have hiv : i ≠ v := by
        intro h
        have : (i : ℕ) = m := by rw [h]
        have : (i : ℕ) < j := hij
        omega
      have hjv : j ≠ v := by
        intro h
        have : (j : ℕ) = m := by rw [h]
        omega
      have hvnot : v ∉ e := by
        intro hve
        have := hlt v hve
        simp [hv] at this
      have hA' := hG (insert v e) hins i j hij
        (by rw [mem_insert, not_or]; exact ⟨hiv, hie⟩) (mem_insert_of_mem hje)
      rw [hLdef, mem_image]
      refine ⟨(insert v e ∪ {i}) \ {j}, ?_, ?_⟩
      · rw [hTop, mem_filter, hFm1, mem_filter]
        refine ⟨⟨hA', ?_⟩, ?_⟩
        · intro x hx
          simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hx
          rcases hx.1 with (h | h) | h
          · rw [h]; simp [hv]
          · have := hlt x h; omega
          · rw [h]; have : (i : ℕ) < j := hij; omega
        · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          refine ⟨by simp, ?_⟩
          intro h
          exact hjv h.symm
      · ext x
        simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxv, (h | h) | h, hxj⟩
          · exact absurd h hxv
          · exact ⟨Or.inl h, hxj⟩
          · exact ⟨Or.inr h, hxj⟩
        · rintro ⟨h | h, hxj⟩
          · exact ⟨fun hx => hvnot (hx ▸ h), Or.inl (Or.inr h), hxj⟩
          · exact ⟨fun hx => hiv (h ▸ hx), Or.inr h, hxj⟩
    have hEG := hprev m (by omega) (by omega) L
      (fun e he => ⟨(hL e he).1, (hL e he).2.1⟩) hLsh hLnm
    have p1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ' m r
    have hkr : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have p2 : (m + 1 - (k - 1)).choose (r + 1) =
        (m - (k - 1)).choose r + (m - (k - 1)).choose (r + 1) := by
      rw [show m + 1 - (k - 1) = (m - (k - 1)) + 1 by omega]
      exact Nat.choose_succ_succ' _ r
    omega

/-- support form of the step: the claim for r on [a, n] and the base at m0 give the claim for r+1 -/
theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1)) :
    ∀ m, m0 ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r + 1 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm hmn L hL hLsh hLM
  have := trace_step k r hk a m0 ham hm0 hprev hbase L (fun e he => (hL e he).1) hLM hLsh m hm hmn
  rwa [filter_true_of_mem (fun A hA => (hL A hA).2)] at this

/-- the graph case, unconditionally -/
theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

theorem f_of_support (r k : ℕ) (n : ℕ)
    (hS : ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < n) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (n - (k - 1)).choose r ≤ n.choose r) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Erdos1020.f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    exists_shifted r k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  have key := hS G (fun e he => ⟨hG3 e he, fun x _ => x.isLt⟩)
    (fun A hA i j hij hi hj => shifted_mem G hGs A hA i j hij hi hj) hGM
  rw [hGc, show n - (k - 1) = n - k + 1 by omega] at key
  omega

end Gen

end Support2


lemma shifted_of_compression {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → UV.compression {i} {j} G = G) : Shifted G := by
  intro A hA i j hij hi hj
  have h := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.shifted_mem
    G hG A hA i j hij hi hj
  have he : (A ∪ {i}) \ {j} = insert i (A.erase j) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨h1 | rfl, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inr rfl, ne_of_lt hij⟩
      · exact ⟨Or.inl h2, h1⟩
  rwa [he] at h


/- ### Astra 10 at every rank -/

/-- The boundary case: `f (4 r) r 3 ≤ C(4 r, r) - C(4 r - 2, r)` with `r = 2 a + e + 1`. -/
theorem f_boundary (a e : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) :
    Erdos1020.f (8 * a + 4 * e + 4) (2 * a + e + 1) 3 ≤
      (8 * a + 4 * e + 4).choose (2 * a + e + 1) - (8 * a + 4 * e + 2).choose (2 * a + e + 1) := by
  apply OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.exists_shifted
      (2 * a + e + 1) 3 H (fun A hA => (Finset.mem_powersetCard.mp (hH hA)).2) hM
  rw [← hGc]
  exact boundary_card a e (8 * a + 4 * e) (2 * a + e + 1) ha he rfl rfl G
    (fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hG3 A hA⟩)
    (shifted_of_compression G hGs) hGM

/-- The two-center bound for supported shifted families, from rank 2 upward. -/
theorem astra_support : ∀ r, 2 ≤ r → ∀ (n m : ℕ), 4 * r ≤ m → m ≤ n →
    ∀ L : Finset (Finset (Fin n)), (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching 3 → L.card + (m - (3 - 1)).choose r ≤ m.choose r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro n m hm hmn L hL hsh hM
    exact Support2.support_two (n := n) 3 (by norm_num) m (by omega) hmn L hL hsh hM
  | succ r hr ih =>
    intro n m hm hmn L hL hsh hM
    have hbase := f_boundary (r / 2) (r % 2) (by omega) (by omega)
    have hR : 2 * (r / 2) + r % 2 + 1 = r + 1 := by omega
    have hB : 8 * (r / 2) + 4 * (r % 2) + 4 = 4 * (r + 1) := by omega
    have hB2 : 8 * (r / 2) + 4 * (r % 2) + 2 = 4 * (r + 1) - (3 - 1) := by omega
    rw [hR, hB, hB2] at hbase
    have hbase' : Erdos1020.f (4 * (r + 1)) (r + 1) 3 + (4 * (r + 1) - (3 - 1)).choose (r + 1) ≤
        (4 * (r + 1)).choose (r + 1) := by
      have hle : (4 * (r + 1) - (3 - 1)).choose (r + 1) ≤ (4 * (r + 1)).choose (r + 1) :=
        Nat.choose_le_choose _ (by omega)
      omega
    exact Support2.support_step (n := n) 3 r (by norm_num) (4 * r) (4 * (r + 1)) (by omega)
      (by omega) (fun m' h1 h2 L' hL' hsh' hM' => ih n m' h1 h2 L' hL' hsh' hM') hbase' m hm hmn
      L hL hsh hM

/-- **Astra 10.** For every `r ≥ 3` and `n ≥ 4 r`, an `r`-uniform family on `n` vertices with
no three pairwise disjoint edges has at most `C(n, r) - C(n - 2, r)` edges. -/
theorem astra10 (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : 4 * r ≤ n) :
    Erdos1020.f n r 3 ≤ n.choose r - (n - 2).choose r := by
  have h := Support2.f_of_support r 3 n
    (fun L hL hsh hM => astra_support r (by omega) n n hn le_rfl L hL hsh hM) (by norm_num)
    (by omega)
  rwa [show n - 3 + 1 = n - 2 by omega] at h

/-- **Astra 10, exact form.** For every `r ≥ 3` and `n ≥ 4 r`,
`f n r 3 = C(n, r) - C(n - 2, r)`; the two-center family attains the bound. -/
theorem astra10_eq (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : 4 * r ≤ n) :
    Erdos1020.f n r 3 = n.choose r - (n - 2).choose r := by
  apply le_antisymm (astra10 r hr n hn)
  have hlo := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.part2 n r 3
    (by norm_num) (by omega)
  rwa [show n - 3 + 1 = n - 2 by omega] at hlo

end Astra10

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- The step for `r ≥ 6` below the Astra 11 boundary `⌊(11 r + 4) / 3⌋`. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∀ n : ℕ, 3 * r < n → 3 * n ≤ 11 * r + 1 →
    Erdos1020.f n r 3 ≤ max ((3 * r - 1).choose r) (n.choose r - (n - 2).choose r)

/-- The step for `r ≥ 6` from the Astra 11 boundary `⌊(11 r + 4) / 3⌋` up to `4 r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∀ n : ℕ, 11 * r + 2 ≤ 3 * n → n < 4 * r →
    Erdos1020.f n r 3 ≤ max ((3 * r - 1).choose r) (n.choose r - (n - 2).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hr n hn _hn5
  by_cases h4 : 4 * r ≤ n
  · exact (Astra10.astra10 r (by omega) n h4).trans (le_max_right _ _)
  · by_cases h3 : 3 * n ≤ 11 * r + 1
    · exact h1 r hr n hn h3
    · exact h2 r hr n (by omega) (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
