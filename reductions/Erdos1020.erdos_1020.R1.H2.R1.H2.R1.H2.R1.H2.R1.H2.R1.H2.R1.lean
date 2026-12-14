import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 1020, `k = 4`: the three-star bound from the six-head board (Astra 4 Part I)

The parent step `H2` asks for the Erdős Matching Conjecture bound with `k = 4` (no four
pairwise disjoint edges), `r ≥ 5`, `4 r < n` and `2 n < 13 r - 7`.

Proved here with no hypothesis (`Astra4.astra4`): for every `r ≥ 3` and every `n ≥ T r`,
`f n r 4 ≤ C(n, r) - C(n - 3, r)`, where `T r = (11 r + 1) / 2` for odd `r` and
`T r = 11 r / 2 + 4` for even `r`. The three-star attains this bound. So the step is closed for
`n ≥ T r`. Two hypotheses remain, split by the parity of `r`:

* `H1`: odd `r ≥ 5`, `4 r < n` and `2 n < 11 r + 1`;
* `H2`: even `r ≥ 6`, `4 r < n`, `2 n < 11 r + 8` and `2 n < 13 r - 7`.

Proof of the boundary case `n = T r`. Write `r - 1 = 2 a + e` with `e ≤ 1`. Shift the family. Split
its edges by their trace on the six head vertices `0, …, 5`. Give each of eleven labels a block
of `a` tail vertices, and for `e = 1` give each label pair one padding vertex from a proper
9-colouring of the disjointness graph of the label pairs. For a permutation of the tail, a cell
(head trace of size 1 to 3, label pair) is present when its edge lies in the family. Compress
the label rows. The resulting board is closed and has no four disjoint cells. A finite search
tree, checked by the kernel (`Astra4.cert_ok`), shows that every such board satisfies seven
linear conditions, and these make a cubic slack nonnegative (`Astra4.leaf_ineq`). Averaging over
all tail permutations bounds the sections of head size 1 to 3 (`Astra4.board_ineq`). A
prefix-crossing count bounds the edges that miss the head by `(3 - 6 / r)` times the section at
the head `{5}` (`Astra4.shadow_bound`). The deletion and link induction of the merged
reduction `Erdos1020.erdos_1020.R2` (copied in `Astra4.Support2`) carries the bound from `T r` to
every larger `n`, starting from the Erdős–Gallai bound at rank 2.

The certificate and the proof plan are those of the Astra 4 report (Part I).
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace Astra4

/- ### The six-head board certificate

A cell is a pair `(i, j)` of a head index `i < 41` (a trace of size 1, 2 or 3 on the six head
vertices) and a pair index `j < 55` (two of the eleven labels). In the certificate a cell is
coded as `i + 64 j`. A set of cells is one natural number `A`: cell `(i, j)` is present when
bit `880 i + 16 j` of `A` is set. Then `A % 65535` counts the cells, because each cell sits in
its own base-`2^16` digit. -/

/-- The head traces of size 1, 2 and 3 in `{0, …, 5}`, as increasing lists. -/
private def headTab : List (List ℕ) := [
    [0], [1], [2], [3], [4], [5], [0, 1], [0, 2], [0, 3], [0, 4],
    [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5],
    [4, 5], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4], [0, 3, 5],
    [0, 4, 5], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 4, 5],
    [3, 4, 5]]

/-- The 55 label pairs in `{0, …, 10}`, as increasing lists. -/
private def pairTab : List (List ℕ) := [
    [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8], [0, 9], [0, 10], [1, 2],
    [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 10], [2, 3], [2, 4], [2, 5],
    [2, 6], [2, 7], [2, 8], [2, 9], [2, 10], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9],
    [3, 10], [4, 5], [4, 6], [4, 7], [4, 8], [4, 9], [4, 10], [5, 6], [5, 7], [5, 8], [5, 9],
    [5, 10], [6, 7], [6, 8], [6, 9], [6, 10], [7, 8], [7, 9], [7, 10], [8, 9], [8, 10], [9, 10]]

/-- Coordinatewise `≤` of two increasing lists on their common length. -/
private def leAll : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => true
  | x :: xs, y :: ys => Nat.ble x y && leAll xs ys

/-- The head trace `s` forces the head trace `t`. -/
private def forcesH (s t : List ℕ) : Bool := Nat.ble s.length t.length && leAll t s

/-- The head trace with index `i`. -/
private def hd (i : ℕ) : List ℕ := headTab.getD i []

/-- The label pair with index `j`. -/
private def pr (j : ℕ) : List ℕ := pairTab.getD j []

/-- The cell `c = i + 64 j` forces the cell `d`. -/
private def forcesCell (c d : ℕ) : Bool :=
  forcesH (hd (Nat.mod c 64)) (hd (Nat.mod d 64)) && leAll (pr (Nat.div d 64)) (pr (Nat.div c 64))

/-- Bit `16 j` for each pair index `j < k` whose pair is at least `e`. -/
private def rowU (e : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cond (leAll e (pr k)) (Nat.lor (rowU e k) (Nat.shiftLeft 1 (Nat.mul 16 k))) (rowU e k)

/-- A copy of `row` at offset `880 i` for each head index `i < k` with `p i`. -/
private def blocks (p : ℕ → Bool) (row : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cond (p k) (Nat.lor (blocks p row k) (Nat.shiftLeft row (Nat.mul 880 k))) (blocks p row k)

/-- All 2255 cells. -/
private def fullA : ℕ := blocks (fun _ => true) (rowU [] 55) 41

/-- Remove the cell `d` and every cell that forces it. -/
private def removeCell (A d : ℕ) : ℕ :=
  Nat.land A (Nat.xor fullA
    (blocks (fun i => forcesH (hd i) (hd (Nat.mod d 64))) (rowU (pr (Nat.div d 64)) 55) 41))

/-- The cells whose head has size `j`. -/
private def clsMask (j : ℕ) : ℕ := blocks (fun i => Nat.beq (hd i).length j) (rowU [] 55) 41

/-- The cells whose head is `{5}` (index 5). -/
private def zMask : ℕ := blocks (fun i => Nat.beq i 5) (rowU [] 55) 41

/-- The number of cells of `x`. -/
private def cntA (x : ℕ) : ℕ := Nat.mod x 65535

/-- The seven cubic-coefficient conditions of the leaf inequality (see `leaf_ineq`). -/
private def goodCounts (c1 c2 c3 z : ℕ) : Bool :=
  Nat.ble (330 * c1 + 66 * c2 + 6 * c3 + 330 * z) 104280 &&
  Nat.ble (787 * c1 + 164 * c2 + 22 * c3 + 1227 * z) 261085 &&
  Nat.ble (621 * c1 + 134 * c2 + 24 * c3 + 1377 * z) 215985 &&
  Nat.ble (162 * c1 + 36 * c2 + 8 * c3 + 486 * z) 58850 &&
  Nat.ble (1368 * c1 + 228 * c2 + 24 * c3 + 2052 * z) 401280 &&
  Nat.ble (2016 * c1 + 374 * c2 + 52 * c3 + 4050 * z) 633820 &&
  Nat.ble (990 * c1 + 202 * c2 + 36 * c3 + 2484 * z) 334290

private def goodA (A : ℕ) : Bool :=
  goodCounts (cntA (Nat.land A (clsMask 1))) (cntA (Nat.land A (clsMask 2)))
    (cntA (Nat.land A (clsMask 3))) (cntA (Nat.land A zMask))

private def memB (x : ℕ) (l : List ℕ) : Bool := l.any (Nat.beq x)

private def disjL (a b : List ℕ) : Bool := a.all (fun x => !(memB x b))

private def disjCells (c d : ℕ) : Bool :=
  disjL (hd (Nat.mod c 64)) (hd (Nat.mod d 64)) && disjL (pr (Nat.div c 64)) (pr (Nat.div d 64))

private def validCell (c : ℕ) : Bool := Nat.ble (Nat.mod c 64) 40 && Nat.ble (Nat.div c 64) 54

private def pairwiseDisj : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (disjCells x) && pairwiseDisj xs

/-- The witness cells that no other witness cell forces. -/
private def rootsOf (w : List ℕ) : List ℕ :=
  w.filter (fun x => !(w.any (fun y => !(Nat.beq y x) && forcesCell y x)))

private def witnessOK (w : List ℕ) : Bool :=
  Nat.beq w.length 4 && w.all validCell && pairwiseDisj w &&
    w.all (fun x => (rootsOf w).any (fun y => forcesCell y x))

/-- The stack checker: a node `[]` is a leaf, any other node is a witness of four cells. -/
private def run : List (List ℕ) → List ℕ → Bool
  | [], st => st.isEmpty
  | w :: rest, st =>
    match st with
    | [] => false
    | A :: st' =>
      match w with
      | [] => goodA A && run rest st'
      | a :: l => witnessOK (a :: l) && run rest ((rootsOf (a :: l)).map (removeCell A) ++ st')

/-- The six-head certificate of Astra 4, in preorder. -/
private def cert : List (List ℕ) := [
    [192, 833, 1410, 1923], [1347, 1860, 966, 209], [1216, 2177, 2882, 40], [1409, 2306, 1802, 18],
    [196, 837, 1415, 1932], [322, 835, 1476, 1752], [705, 2563, 394, 1296], [65, 2243, 969, 1809],
    [1408, 1921, 209, 850], [1920, 193, 848, 1427], [705, 67, 2185, 2897], [], [],
    [1280, 1859, 397, 849], [832, 1409, 1936, 211], [705, 258, 1417, 2323], [], [],
    [706, 195, 1417, 2638], [], [], [1283, 1796, 903, 398], [257, 1220, 2888, 785], [],
    [832, 195, 1421, 1937], [], [], [1280, 1794, 909, 403], [832, 197, 1420, 1936], [], [],
    [706, 389, 2185, 1420], [], [1408, 193, 836, 1958], [], [], [], [], [], [], [],
    [832, 197, 1420, 1936], [], [], [833, 389, 1864, 1296], [], [705, 1283, 324, 2651], [], [], [],
    [], [], [], [], [], [706, 195, 1417, 2638], [], [], [1283, 1796, 903, 398],
    [833, 1410, 1928, 212], [1283, 389, 1863, 845], [833, 386, 1220, 2269], [], [],
    [1280, 387, 1869, 849], [], [], [1281, 386, 2568, 724], [], [], [], [], [], [],
    [321, 771, 2633, 1233], [], [], [385, 708, 2248, 1361], [], [], [], [4, 1221, 2887, 2188], [],
    [], [], [], [], [], [897, 1282, 1801, 403], [], [], [321, 1474, 1731, 862], [], [], [], [], [],
    [], [], [], [], [1283, 389, 1863, 845], [832, 197, 1420, 1936], [], [322, 963, 1738, 1357],
    [1408, 194, 846, 1938], [], [], [], [833, 1410, 1930, 210], [2240, 131, 1485, 849],
    [192, 835, 1421, 1937], [], [], [], [], [], [], [], [], [], [2242, 4, 1480, 1806],
    [258, 709, 1417, 2316], [], [1280, 705, 322, 2664], [], [], [], [2560, 707, 1293, 401],
    [1409, 196, 1928, 849], [834, 197, 1929, 1420], [], [], [], [], [], [], [],
    [833, 196, 1930, 1423], [], [], [], [1920, 195, 1421, 849], [], [], [], [], [], [], [],
    [833, 1410, 196, 1949], [2561, 706, 195, 1502], [769, 323, 1482, 1808], [], [], [],
    [833, 386, 1220, 2269], [], [], [835, 196, 1930, 1419], [1920, 197, 1420, 848], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [1216, 3, 2189, 2897], [], [],
    [2624, 898, 131, 1316], [1280, 257, 706, 2920], [], [], [], [706, 195, 1417, 2638], [], [],
    [2242, 4, 1480, 1806], [832, 195, 1421, 1937], [], [], [1280, 321, 706, 2664], [], [], [],
    [2561, 706, 195, 1502], [258, 709, 1417, 2316], [], [834, 195, 1930, 1421], [], [],
    [1408, 834, 196, 1932], [], [], [], [], [], [], [385, 1283, 1802, 912], [],
    [833, 197, 1929, 1423], [], [], [], [], [], [], [], [], [], [], [], [2561, 68, 2312, 721],
    [68, 709, 2311, 2572], [1408, 195, 846, 1936], [], [], [], [643, 132, 2570, 2315], [], [], [],
    [2880, 1, 1218, 2179], [], [], [], [2880, 769, 258, 1256], [385, 708, 2248, 1361], [], [], [],
    [4, 1221, 2887, 2188], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [1216, 3, 2189, 2897], [], [], [1793, 2242, 1481, 19], [1792, 2241, 388, 678],
    [832, 1409, 1922, 232], [1216, 5, 2188, 2896], [], [], [832, 132, 1420, 2321], [], [],
    [832, 195, 1421, 1937], [], [], [896, 195, 2635, 1236], [], [], [833, 1410, 195, 1950],
    [259, 1221, 2311, 909], [], [1920, 260, 1420, 785], [], [], [], [], [], [], [], [],
    [322, 709, 2312, 1357], [], [834, 195, 1930, 1421], [1472, 325, 1805, 783], [], [], [], [], [],
    [], [], [], [], [], [2881, 67, 2186, 720], [2240, 2625, 4, 1231], [1858, 68, 2312, 846],
    [769, 131, 1418, 2640], [], [], [], [833, 1410, 1929, 211], [195, 1221, 2631, 909], [],
    [2176, 707, 1485, 337], [], [832, 1409, 196, 1958], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [705, 2563, 394, 1296], [833, 1410, 195, 1950],
    [321, 1730, 964, 1373], [1345, 706, 195, 2910], [2304, 706, 323, 1380], [387, 1220, 2182, 913],
    [], [963, 261, 2247, 1229], [1920, 193, 834, 1426], [], [], [], [], [], [], [], [], [], [],
    [1218, 771, 325, 2630], [1920, 195, 837, 1440], [], [], [], [], [], [], [], [],
    [1216, 833, 386, 2258], [], [], [], [259, 708, 1290, 2891], [], [], [], [1473, 771, 1799, 340],
    [2304, 324, 1228, 849], [386, 835, 1862, 1300], [], [], [], [388, 773, 1863, 1356], [], [], [],
    [1408, 193, 834, 1960], [], [], [], [], [], [], [], [], [], [1280, 257, 706, 2920], [], [], [],
    [257, 1220, 2888, 785], [], [833, 196, 1927, 1427], [], [], [], [896, 385, 1795, 1296], [], [],
    [769, 323, 1482, 1808], [], [], [], [2560, 707, 1293, 401], [834, 197, 1929, 1420], [], [], [],
    [], [], [], [], [1283, 1796, 903, 398], [896, 385, 1795, 1296], [], [], [1280, 385, 706, 2600],
    [], [], [], [2560, 707, 1293, 401], [1217, 771, 260, 2907], [], [], [], [1281, 386, 836, 1885],
    [], [], [834, 197, 1928, 1421], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [1283, 1796, 903, 398], [896, 385, 1795, 1296], [], [], [897, 386, 1352, 1748], [], [], [],
    [1217, 771, 260, 2907], [], [], [], [1280, 387, 1869, 849], [], [], [1218, 387, 836, 2264], [],
    [], [], [1409, 964, 1735, 275], [], [], [194, 900, 1477, 1814], [], [], [], [], [], [], [], [],
    []]

theorem cert_ok : run cert [fullA] = true := by
  decide +kernel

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

lemma testBit_rowU (e : List ℕ) : ∀ k b, (rowU e k).testBit b = true ↔
    (b % 16 = 0 ∧ b / 16 < k ∧ leAll e (pr (b / 16)) = true)
  | 0, b => by simp [rowU]
  | k + 1, b => by
    have ih := testBit_rowU e k b
    simp only [rowU, Nat.mul_eq]
    cases hk : leAll e (pr k)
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

lemma testBit_blocks (p : ℕ → Bool) (row : ℕ) (hrow : ∀ b, row.testBit b = true → b < 880) :
    ∀ k b, (blocks p row k).testBit b = true ↔
      (b / 880 < k ∧ p (b / 880) = true ∧ row.testBit (b % 880) = true)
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
        have hb : b / 880 = k := by omega
        rw [hb, hk] at h2
        exact absurd h2 (by decide)
    · simp only [cond_true]
      rw [testBit_lor', Bool.or_eq_true, ih, testBit_shiftLeft', Bool.and_eq_true,
        decide_eq_true_iff]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, h2, h3⟩
        · have hlt := hrow _ h2
          have hq : b / 880 = k := by omega
          have hr : b % 880 = b - 880 * k := by omega
          rw [hq, hr]
          exact ⟨by omega, hk, h2⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hq : b / 880 = k
        · right
          refine ⟨by omega, ?_⟩
          rwa [show b - 880 * k = b % 880 by omega]
        · left
          exact ⟨by omega, h2, h3⟩

lemma rowU_lt (e : List ℕ) (b : ℕ) (h : (rowU e 55).testBit b = true) : b < 880 := by
  rw [testBit_rowU] at h
  omega

lemma testBit_blocks_cell (p : ℕ → Bool) (e : List ℕ) (i j : ℕ) (hi : i < 41) (hj : j < 55) :
    (blocks p (rowU e 55) 41).testBit (880 * i + 16 * j) = (p i && leAll e (pr j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_blocks p _ (rowU_lt e) 41, testBit_rowU, Bool.and_eq_true]
  have h1 : (880 * i + 16 * j) / 880 = i := by omega
  have h2 : (880 * i + 16 * j) % 880 = 16 * j := by omega
  rw [h1, h2, show 16 * j % 16 = 0 by omega, show 16 * j / 16 = j by omega]
  constructor
  · rintro ⟨_, hp, _, _, he⟩
    exact ⟨hp, he⟩
  · rintro ⟨hp, he⟩
    exact ⟨hi, hp, rfl, hj, he⟩

/-- Bits only at the positions `16 k` with `k < 2255`. -/
private def Spread (x : ℕ) : Prop := ∀ b, x.testBit b = true → b % 16 = 0 ∧ b / 16 < 2255

lemma spread_blocks (p : ℕ → Bool) (e : List ℕ) : Spread (blocks p (rowU e 55) 41) := by
  intro b hb
  rw [testBit_blocks p _ (rowU_lt e) 41, testBit_rowU] at hb
  omega

lemma spread_land (x y : ℕ) (hx : Spread x) : Spread (Nat.land x y) := by
  intro b hb
  rw [testBit_land', Bool.and_eq_true] at hb
  exact hx b hb.1

lemma fullA_cell (i j : ℕ) (hi : i < 41) (hj : j < 55) : fullA.testBit (880 * i + 16 * j) = true := by
  unfold fullA
  rw [testBit_blocks_cell _ _ i j hi hj, leAll_nil]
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

lemma cntA_eq (x : ℕ) (hx : Spread x) : cntA x = cntBits 2255 x := by
  have h1 := mod65535 2255 x hx
  have h2 : cntBits 2255 x ≤ 2255 := by
    unfold cntBits
    exact List.countP_le_length.trans (by simp)
  show x % 65535 = _
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

lemma countP_range_blocks (P : ℕ → Bool) : ∀ m, (List.range (55 * m)).countP P =
    ((List.range m).map (fun i => (List.range 55).countP (fun j => P (55 * i + j)))).sum
  | 0 => by simp
  | m + 1 => by
    rw [show 55 * (m + 1) = 55 * m + 55 by ring, List.range_add, List.countP_append,
      countP_range_blocks P m, List.range_succ (n := m), List.map_append, List.sum_append, List.countP_map]
    simp [Function.comp_def]

/-- The cells of a board, as a Boolean function of a head index and a pair index. -/
private def Closed (Bd : ℕ → ℕ → Bool) : Prop :=
  ∀ c d, validCell c = true → validCell d = true → Bd (Nat.mod c 64) (Nat.div c 64) = true →
    forcesCell c d = true → Bd (Nat.mod d 64) (Nat.div d 64) = true

private def NoConf (Bd : ℕ → ℕ → Bool) : Prop :=
  ∀ w : List ℕ, w.length = 4 → (∀ c ∈ w, validCell c = true) → pairwiseDisj w = true →
    ∃ c ∈ w, Bd (Nat.mod c 64) (Nat.div c 64) = false

/-- The set `A` contains the board. -/
private def Dom (Bd : ℕ → ℕ → Bool) (A : ℕ) : Prop :=
  ∀ i < 41, ∀ j < 55, Bd i j = true → A.testBit (880 * i + 16 * j) = true

private def bdCnt (Bd : ℕ → ℕ → Bool) (i : ℕ) : ℕ := (List.range 55).countP (Bd i)

private def profQ (q : ℕ → Bool) (Bd : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 41).map (fun i => if q i = true then bdCnt Bd i else 0)).sum

private def goodBd (Bd : ℕ → ℕ → Bool) : Prop :=
  goodCounts (profQ (fun i => Nat.beq (hd i).length 1) Bd) (profQ (fun i => Nat.beq (hd i).length 2) Bd)
    (profQ (fun i => Nat.beq (hd i).length 3) Bd) (profQ (fun i => Nat.beq i 5) Bd) = true

lemma goodCounts_mono {a b c d a' b' c' d' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') (h : goodCounts a' b' c' d' = true) : goodCounts a b c d = true := by
  simp only [goodCounts, Bool.and_eq_true, Nat.ble_eq] at h ⊢
  omega

lemma cnt_class (A : ℕ) (hA : Spread A) (q : ℕ → Bool) :
    cntA (Nat.land A (blocks q (rowU [] 55) 41)) =
      ((List.range 41).map (fun i => if q i = true then
        (List.range 55).countP (fun j => A.testBit (880 * i + 16 * j)) else 0)).sum := by
  rw [cntA_eq _ (spread_land _ _ hA)]
  unfold cntBits
  rw [show (2255 : ℕ) = 55 * 41 by norm_num, countP_range_blocks]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  split_ifs with hq
  · apply List.countP_congr
    intro j hj
    rw [show 16 * (55 * i + j) = 880 * i + 16 * j by ring, testBit_land',
      testBit_blocks_cell q [] i j hi' (List.mem_range.mp hj), hq, leAll_nil]
    simp
  · rw [List.countP_eq_zero]
    intro j hj
    rw [show 16 * (55 * i + j) = 880 * i + 16 * j by ring, testBit_land',
      testBit_blocks_cell q [] i j hi' (List.mem_range.mp hj)]
    simp [hq]

lemma leaf_sound (Bd : ℕ → ℕ → Bool) (A : ℕ) (hA : Spread A) (hD : Dom Bd A)
    (hg : goodA A = true) : goodBd Bd := by
  have key : ∀ q : ℕ → Bool, profQ q Bd ≤ cntA (Nat.land A (blocks q (rowU [] 55) 41)) := by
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
  unfold goodA at hg
  exact goodCounts_mono (key (fun i => Nat.beq (hd i).length 1))
    (key (fun i => Nat.beq (hd i).length 2)) (key (fun i => Nat.beq (hd i).length 3))
    (key (fun i => Nat.beq i 5)) hg

lemma dom_removeCell (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (A : ℕ) (hD : Dom Bd A) (d : ℕ)
    (hdv : validCell d = true) (hdn : Bd (Nat.mod d 64) (Nat.div d 64) = false) :
    Dom Bd (removeCell A d) := by
  intro i hi j hj hB
  unfold removeCell
  rw [testBit_land', hD i hi j hj hB, Bool.true_and, testBit_xor', fullA_cell i j hi hj,
    testBit_blocks_cell _ _ i j hi hj]
  cases hf : (forcesH (hd i) (hd (Nat.mod d 64)) && leAll (pr (Nat.div d 64)) (pr j))
  · rfl
  · exfalso
    have hm : Nat.mod (i + 64 * j) 64 = i := by
      show (i + 64 * j) % 64 = i
      omega
    have hv : Nat.div (i + 64 * j) 64 = j := by
      show (i + 64 * j) / 64 = j
      omega
    have hcv : validCell (i + 64 * j) = true := by
      simp only [validCell, hm, hv, Bool.and_eq_true, Nat.ble_eq]
      omega
    have hfc : forcesCell (i + 64 * j) d = true := by
      unfold forcesCell
      rw [hm, hv]
      exact hf
    have := hC _ d hcv hdv (by rw [hm, hv]; exact hB) hfc
    rw [this] at hdn
    exact absurd hdn (by decide)

lemma witness_root (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) (w : List ℕ)
    (hw : witnessOK w = true) : ∃ d ∈ rootsOf w, Bd (Nat.mod d 64) (Nat.div d 64) = false := by
  by_contra hcon
  push Not at hcon
  simp only [witnessOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true] at hw
  obtain ⟨⟨⟨hlen, hval⟩, hpd⟩, hcov⟩ := hw
  obtain ⟨c, hc, hcB⟩ := hN w hlen hval hpd
  obtain ⟨y, hy, hyc⟩ := hcov c hc
  have hyw : y ∈ w := List.mem_of_mem_filter hy
  have hyB : Bd (Nat.mod y 64) (Nat.div y 64) = true := by
    have := hcon y hy
    simpa using this
  have := hC y c (hval y hyw) (hval c hc) hyB hyc
  rw [this] at hcB
  exact absurd hcB (by decide)

theorem run_sound (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) :
    ∀ (nodes : List (List ℕ)) (st : List ℕ), run nodes st = true →
      (∀ A ∈ st, Spread A) → (∃ A ∈ st, Dom Bd A) → goodBd Bd := by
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
      rcases w with _ | ⟨a, l⟩
      · simp only [run, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact leaf_sound Bd R (hS R (List.mem_cons_self ..)) hRD h.1
        · exact ih st h.2 hSst ⟨R, hR', hRD⟩
      · simp only [run, Bool.and_eq_true] at h
        have hSn : ∀ r ∈ (rootsOf (a :: l)).map (removeCell A) ++ st, Spread r := by
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
            exact spread_land _ _ (hS A (List.mem_cons_self ..))
          · exact hSst r hr
        rcases List.mem_cons.mp hR with rfl | hR'
        · obtain ⟨d, hd, hdn⟩ := witness_root Bd hC hN _ h.1
          have hdv : validCell d = true := by
            have hdw : d ∈ a :: l := List.mem_of_mem_filter hd
            simp only [witnessOK, Bool.and_eq_true, List.all_eq_true] at h
            exact h.1.1.1.2 d hdw
          refine ih _ h.2 hSn ⟨removeCell R d, ?_, ?_⟩
          · exact List.mem_append_left _ (List.mem_map_of_mem hd)
          · exact dom_removeCell Bd hC R hRD d hdv hdn
        · exact ih _ h.2 hSn ⟨R, List.mem_append_right _ hR', hRD⟩

/-- Every closed board with no four disjoint cells satisfies the seven leaf conditions. -/
theorem board_good (Bd : ℕ → ℕ → Bool) (hC : Closed Bd) (hN : NoConf Bd) : goodBd Bd :=
  run_sound Bd hC hN cert [fullA] cert_ok
    (fun A hA => by
      rw [List.mem_singleton] at hA
      subst hA
      exact spread_blocks _ _)
    ⟨fullA, List.mem_singleton_self _, fun i hi j hj _ => fullA_cell i j hi hj⟩

/- ### Rows of label pairs, their closure and their board -/

/-- The head trace with index `i`, as a set of head vertices. -/
private def headSet (i : ℕ) : Finset (Fin 6) := Finset.univ.filter (fun z => memB z.val (hd i))

/-- The label pair with index `j`, as a set of labels. -/
private def pairSet (j : ℕ) : Finset (Fin 11) := Finset.univ.filter (fun z => memB z.val (pr j))

theorem head_facts : (List.range 41).all (fun i => Nat.beq (headSet i).card (hd i).length &&
    Nat.ble 1 (hd i).length && Nat.ble (hd i).length 3) = true := by
  decide +kernel

theorem head_sorted : (List.range 41).all (fun i => decide ((hd i).Pairwise (· < ·)) &&
    (hd i).all (fun z => Nat.blt z 6)) = true := by
  decide +kernel

/-- The bit mask of the members `z < w` of a list. -/
private def maskL (w : ℕ) (L : List ℕ) : ℕ := ((List.range w).map (fun z => cond (memB z L) (Nat.shiftLeft 1 z) 0)).sum

theorem head_masks_nodup : ((List.range 41).map (fun i => maskL 6 (hd i))).Nodup := by
  decide +kernel

theorem pair_masks_nodup : ((List.range 55).map (fun j => maskL 11 (pr j))).Nodup := by
  decide +kernel

/-- Every pair index names an increasing pair of labels. -/
private def pairShape (L : List ℕ) : Bool :=
  match L with
  | [a, b] => Nat.blt a b && Nat.blt b 11
  | _ => false

theorem pair_shapes : (List.range 55).all (fun j => pairShape (pr j)) = true := by
  decide +kernel

theorem head_class_counts :
    ((List.range 41).filter (fun i => Nat.beq (hd i).length 1)).length = 6 ∧
    ((List.range 41).filter (fun i => Nat.beq (hd i).length 2)).length = 15 ∧
    ((List.range 41).filter (fun i => Nat.beq (hd i).length 3)).length = 20 := by
  decide +kernel

theorem headSet_five : headSet 5 = {5} := by
  decide +kernel

lemma nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

lemma memB_iff (x : ℕ) (l : List ℕ) : memB x l = true ↔ x ∈ l := by
  simp [memB, List.any_eq_true, Nat.beq_eq]

lemma mem_headSet (i : ℕ) (z : Fin 6) : z ∈ headSet i ↔ memB z.val (hd i) = true := by
  simp [headSet]

lemma mem_pairSet (j : ℕ) (z : Fin 11) : z ∈ pairSet j ↔ memB z.val (pr j) = true := by
  simp [pairSet]

lemma headSet_card (i : ℕ) (hi : i < 41) : (headSet i).card = (hd i).length ∧
    1 ≤ (hd i).length ∧ (hd i).length ≤ 3 := by
  have h := head_facts
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  exact ⟨h1, h2, h3⟩

/-- The set of head vertices listed in `L`. -/
private def setOf (L : List ℕ) : Finset (Fin 6) := Finset.univ.filter (fun z => z.val ∈ L)

lemma setOf_cons (a : ℕ) (ha : a < 6) (L : List ℕ) : setOf (a :: L) = insert ⟨a, ha⟩ (setOf L) := by
  ext z
  simp [setOf, Fin.ext_iff]

lemma setOf_nil : setOf [] = ∅ := by
  ext z
  simp [setOf]

lemma headSet_eq_setOf (i : ℕ) : headSet i = setOf (hd i) := by
  ext z
  rw [mem_headSet, memB_iff]
  simp [setOf]

lemma gale_aux (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hS : ∀ (T : Finset (Fin 6)) (x y : Fin 6), x < y → y ∈ T → x ∉ T →
      R T ⊆ R (insert x (T.erase y))) :
    ∀ (s t : List ℕ) (P : Finset (Fin 6)), s.length = t.length → s.Pairwise (· < ·) →
      t.Pairwise (· < ·) → (∀ z ∈ s, z < 6) → (∀ z ∈ t, z < 6) → leAll t s = true →
      (∀ p ∈ P, ∀ z ∈ t, p.val < z) → (∀ p ∈ P, ∀ z ∈ s, p.val < z) →
      R (P ∪ setOf s) ⊆ R (P ∪ setOf t)
  | [], [], _, _, _, _, _, _, _, _, _ => Finset.Subset.refl _
  | [], _ :: _, _, hl, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | a :: s', b :: t', P, hl, hs, ht, hs6, ht6, hle, hPt, hPs => by
    rw [List.pairwise_cons] at hs ht
    simp only [leAll, Bool.and_eq_true, Nat.ble_eq] at hle
    have ha6 : a < 6 := hs6 a (by simp)
    have hb6 : b < 6 := ht6 b (by simp)
    have hbP : ∀ p ∈ P, p.val < b := fun p hp => hPt p hp b (by simp)
    have haP : ∀ p ∈ P, p.val < a := fun p hp => hPs p hp a (by simp)
    have step1 : R (P ∪ setOf (a :: s')) ⊆ R (P ∪ setOf (b :: s')) := by
      rcases Nat.lt_or_ge b a with hba | hba
      · have hmem : (⟨a, ha6⟩ : Fin 6) ∈ P ∪ setOf (a :: s') := by simp [setOf]
        have hnot : (⟨b, hb6⟩ : Fin 6) ∉ P ∪ setOf (a :: s') := by
          simp only [Finset.mem_union, setOf, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_cons, not_or]
          refine ⟨fun hp => by have := hbP _ hp; simp at this, by omega, fun h => ?_⟩
          have := hs.1 b h
          omega
        have := hS _ ⟨b, hb6⟩ ⟨a, ha6⟩ (Fin.mk_lt_mk.mpr hba) hmem hnot
        have he : insert (⟨b, hb6⟩ : Fin 6) ((P ∪ setOf (a :: s')).erase ⟨a, ha6⟩) =
            P ∪ setOf (b :: s') := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, setOf,
            Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, Fin.ext_iff, ne_eq]
          constructor
          · rintro (h | ⟨h1, h2 | h2 | h2⟩)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h2
            · exact absurd h2 h1
            · exact Or.inr (Or.inr h2)
          · rintro (h | h | h)
            · right
              refine ⟨fun h' => ?_, Or.inl h⟩
              have := haP z h
              omega
            · exact Or.inl h
            · right
              refine ⟨fun h' => ?_, Or.inr (Or.inr h)⟩
              have := hs.1 z h
              omega
        rwa [he] at this
      · have hab : b = a := by omega
        subst hab
        exact Finset.Subset.refl _
    have hP' : ∀ p ∈ insert (⟨b, hb6⟩ : Fin 6) P, ∀ z ∈ t', p.val < z := by
      intro p hp z hz
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ht.1 z hz
      · exact hPt p hp z (by simp [hz])
    have hP's : ∀ p ∈ insert (⟨b, hb6⟩ : Fin 6) P, ∀ z ∈ s', p.val < z := by
      intro p hp z hz
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have := hs.1 z hz
        show b < z
        omega
      · exact hPs p hp z (by simp [hz])
    have step2 := gale_aux R hS s' t' (insert ⟨b, hb6⟩ P) (by simpa using hl) hs.2 ht.2
      (fun z hz => hs6 z (by simp [hz])) (fun z hz => ht6 z (by simp [hz])) hle.2 hP' hP's
    have e1 : P ∪ setOf (b :: s') = insert ⟨b, hb6⟩ P ∪ setOf s' := by
      rw [setOf_cons b hb6, Finset.union_insert, Finset.insert_union]
    have e2 : P ∪ setOf (b :: t') = insert ⟨b, hb6⟩ P ∪ setOf t' := by
      rw [setOf_cons b hb6, Finset.union_insert, Finset.insert_union]
    rw [e1] at step1
    rw [e2]
    exact step1.trans step2

lemma add_aux (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hA : ∀ (T : Finset (Fin 6)) (v : Fin 6), v ∉ T → T.card ≤ 2 → R T ⊆ R (insert v T)) :
    ∀ (d : List ℕ) (T : Finset (Fin 6)), d.Nodup → (∀ z ∈ d, z < 6) →
      (∀ z ∈ d, ∀ x ∈ T, x.val ≠ z) → T.card + d.length ≤ 3 → R T ⊆ R (T ∪ setOf d)
  | [], T, _, _, _, _ => by rw [setOf_nil, Finset.union_empty]
  | a :: d', T, hnd, h6, hdis, hcard => by
    rw [List.nodup_cons] at hnd
    have ha6 : a < 6 := h6 a (by simp)
    have haT : (⟨a, ha6⟩ : Fin 6) ∉ T := fun h => hdis a (by simp) _ h rfl
    have h1 := hA T ⟨a, ha6⟩ haT (by simp at hcard; omega)
    have h2 := add_aux R hA d' (insert ⟨a, ha6⟩ T) hnd.2 (fun z hz => h6 z (by simp [hz]))
      (by
        intro z hz x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · intro h
          exact hnd.1 (by rw [← h] at hz; exact hz)
        · exact hdis z (by simp [hz]) x hx)
      (by rw [Finset.card_insert_of_notMem haT]; simp at hcard; omega)
    have e : insert (⟨a, ha6⟩ : Fin 6) T ∪ setOf d' = T ∪ setOf (a :: d') := by
      rw [setOf_cons a ha6, Finset.insert_union, Finset.union_insert]
    rw [e] at h2
    exact h1.trans h2

lemma leAll_take (t s : List ℕ) : leAll t s = leAll (t.take s.length) s := by
  induction t generalizing s with
  | nil => simp [leAll]
  | cons b t ih =>
    cases s with
    | nil => rfl
    | cons a s => simp [leAll, ih]

lemma head_closure (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hS : ∀ (T : Finset (Fin 6)) (x y : Fin 6), x < y → y ∈ T → x ∉ T →
      R T ⊆ R (insert x (T.erase y)))
    (hA : ∀ (T : Finset (Fin 6)) (v : Fin 6), v ∉ T → T.card ≤ 2 → R T ⊆ R (insert v T))
    (i u : ℕ) (hi : i < 41) (hu : u < 41) (hf : forcesH (hd i) (hd u) = true) :
    R (headSet i) ⊆ R (headSet u) := by
  have hsorted := head_sorted
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Nat.blt_eq] at hsorted
  obtain ⟨hsi, hi6⟩ := hsorted i hi
  obtain ⟨hsu, hu6⟩ := hsorted u hu
  have hcu := (headSet_card u hu).2.2
  simp only [forcesH, Bool.and_eq_true, Nat.ble_eq] at hf
  obtain ⟨hlen, hle⟩ := hf
  rw [leAll_take] at hle
  set s := hd i
  set t := hd u
  have hlt : (t.take s.length).length = s.length := by
    rw [List.length_take]
    omega
  have g := gale_aux R hS s (t.take s.length) ∅ hlt.symm hsi (hsu.sublist (List.take_sublist _ _))
    hi6 (fun z hz => hu6 z (List.mem_of_mem_take hz)) hle (by simp) (by simp)
  rw [Finset.empty_union, Finset.empty_union] at g
  have hnd : (t.drop s.length).Nodup := (hsu.sublist (List.drop_sublist _ _)).nodup
  have a := add_aux R hA (t.drop s.length) (setOf (t.take s.length)) hnd
    (fun z hz => hu6 z (List.mem_of_mem_drop hz))
    (by
      intro z hz x hx h
      simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [h] at hx
      have hp : (t.take s.length ++ t.drop s.length).Pairwise (· < ·) := by
        rw [List.take_append_drop]
        exact hsu
      rw [List.pairwise_append] at hp
      have := hp.2.2 z hx z hz
      omega)
    (by
      have hc : (setOf (t.take s.length)).card ≤ (t.take s.length).length := by
        unfold setOf
        calc (Finset.univ.filter (fun z : Fin 6 => z.val ∈ t.take s.length)).card
            ≤ ((t.take s.length).toFinset).card := by
              apply Finset.card_le_card_of_injOn (fun z => z.val)
              · intro z hz
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                simpa using hz
              · intro a _ b _ h
                exact Fin.ext h
          _ ≤ (t.take s.length).length := List.toFinset_card_le _
      have : (t.take s.length).length + (t.drop s.length).length = t.length := by
        rw [← List.length_append, List.take_append_drop]
      omega)
  have e : setOf (t.take s.length) ∪ setOf (t.drop s.length) = setOf t := by
    ext z
    simp only [Finset.mem_union, setOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · intro h
      rw [← List.take_append_drop s.length t, List.mem_append] at h
      exact h
  rw [e] at a
  rw [headSet_eq_setOf, headSet_eq_setOf]
  exact g.trans a

lemma pr_shape (j : ℕ) (hj : j < 55) : ∃ a b, pr j = [a, b] ∧ a < b ∧ b < 11 := by
  have h := pair_shapes
  simp only [List.all_eq_true, List.mem_range] at h
  have hj' := h j hj
  generalize pr j = L at hj' ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact absurd hj' (by simp [pairShape])
  · exact absurd hj' (by simp [pairShape])
  · simp only [pairShape, Bool.and_eq_true, Nat.blt_eq] at hj'
    exact ⟨a, b, rfl, hj'.1, hj'.2⟩
  · exact absurd hj' (by simp [pairShape])

lemma pairSet_eq (j a b : ℕ) (h : pr j = [a, b]) (hab : a < b) (hb : b < 11) :
    pairSet j = {⟨a, by omega⟩, ⟨b, hb⟩} := by
  ext z
  rw [mem_pairSet, h, memB_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  simp

lemma shift_pair_mem (G : Finset (Finset (Fin 11)))
    (hG : ∀ (x y : Fin 11), x < y → UV.compression {x} {y} G = G) (x y z : Fin 11) (hxy : x < y)
    (hzx : z ≠ x) (hzy : z ≠ y) (h : ({y, z} : Finset (Fin 11)) ∈ G) :
    ({x, z} : Finset (Fin 11)) ∈ G := by
  have hx : x ∉ ({y, z} : Finset (Fin 11)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hxy, fun h' => hzx h'.symm⟩
  have := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.shifted_mem
    G hG _ h x y hxy hx (by simp)
  have he : ((({y, z} : Finset (Fin 11)) ∪ {x}) \ {y}) = {x, z} := by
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

lemma pair_closure (G : Finset (Finset (Fin 11)))
    (hG : ∀ (x y : Fin 11), x < y → UV.compression {x} {y} G = G) (j f : ℕ) (hj : j < 55)
    (hf : f < 55) (hle : leAll (pr f) (pr j) = true) (hmem : pairSet j ∈ G) : pairSet f ∈ G := by
  obtain ⟨a, b, hjab, hab, hb⟩ := pr_shape j hj
  obtain ⟨a', b', hfab, hab', hb'⟩ := pr_shape f hf
  rw [hjab, hfab] at hle
  simp only [leAll, Bool.and_eq_true, Nat.ble_eq, Bool.and_true] at hle
  obtain ⟨h1, h2⟩ := hle
  rw [pairSet_eq j a b hjab hab hb] at hmem
  rw [pairSet_eq f a' b' hfab hab' hb']
  have step1 : ({⟨a', by omega⟩, ⟨b, hb⟩} : Finset (Fin 11)) ∈ G := by
    rcases Nat.lt_or_ge a' a with h | h
    · exact shift_pair_mem G hG _ _ _ (Fin.mk_lt_mk.mpr h)
        (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega)
        (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega) hmem
    · have : a' = a := by omega
      subst this
      exact hmem
  rcases Nat.lt_or_ge b' b with h | h
  · have e1 : ({⟨a', by omega⟩, ⟨b, hb⟩} : Finset (Fin 11)) = {⟨b, hb⟩, ⟨a', by omega⟩} :=
      Finset.pair_comm _ _
    have e2 : ({⟨a', by omega⟩, ⟨b', hb'⟩} : Finset (Fin 11)) = {⟨b', hb'⟩, ⟨a', by omega⟩} :=
      Finset.pair_comm _ _
    rw [e1] at step1
    rw [e2]
    exact shift_pair_mem G hG _ _ _ (Fin.mk_lt_mk.mpr h)
      (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega)
      (by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega) step1
  · have : b' = b := by omega
    subst this
    exact step1

/-- The board of a row function `R`: cell `(i, j)` is present when the pair `j` lies in the
row of the head `i`. -/
private def bdOf (R : Finset (Fin 6) → Finset (Finset (Fin 11))) (i j : ℕ) : Bool :=
  decide (pairSet j ∈ R (headSet i))

private def ShiftClosed (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : Prop :=
  ∀ (T : Finset (Fin 6)) (x y : Fin 6), x < y → y ∈ T → x ∉ T → R T ⊆ R (insert x (T.erase y))

private def AddClosed (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : Prop :=
  ∀ (T : Finset (Fin 6)) (v : Fin 6), v ∉ T → T.card ≤ 2 → R T ⊆ R (insert v T)

private def LabelShifted (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : Prop :=
  ∀ (T : Finset (Fin 6)) (x y : Fin 11), x < y → UV.compression {x} {y} (R T) = R T

/-- No four cells with pairwise disjoint heads and pairwise disjoint pairs. -/
private def NoConfR (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : Prop :=
  ∀ f : Fin 4 → Finset (Fin 6) × Finset (Fin 11), (∀ k, (f k).2 ∈ R (f k).1) →
    (∀ k, (f k).1.Nonempty) →
    (∀ k l, k ≠ l → Disjoint (f k).1 (f l).1 ∧ Disjoint (f k).2 (f l).2) → False

lemma closed_bdOf (R : Finset (Fin 6) → Finset (Finset (Fin 11))) (hS : ShiftClosed R)
    (hA : AddClosed R) (hL : LabelShifted R) : Closed (bdOf R) := by
  intro c d hc hd hB hf
  simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hc hd
  simp only [forcesCell, Bool.and_eq_true] at hf
  simp only [bdOf, decide_eq_true_eq] at hB ⊢
  have h1 := head_closure R hS hA _ _ (by omega) (by omega) hf.1 hB
  exact pair_closure (R (headSet (Nat.mod d 64))) (hL _) _ _ (by omega) (by omega) hf.2 h1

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

lemma noConf_bdOf (R : Finset (Fin 6) → Finset (Finset (Fin 11))) (hN : NoConfR R) :
    NoConf (bdOf R) := by
  intro w hlen hval hpd
  by_contra hcon
  push Not at hcon
  have hall : ∀ c ∈ w, pairSet (Nat.div c 64) ∈ R (headSet (Nat.mod c 64)) := by
    intro c hc
    have := hcon c hc
    simpa [bdOf] using this
  have hpw := (pairwiseDisj_iff w).mp hpd
  rw [List.pairwise_iff_getElem] at hpw
  let g : Fin 4 → ℕ := fun k => w[k.val]'(by rw [hlen]; exact k.isLt)
  have hgw : ∀ k, g k ∈ w := fun k => List.getElem_mem _
  apply hN (fun k => (headSet (Nat.mod (g k) 64), pairSet (Nat.div (g k) 64)))
  · intro k
    exact hall _ (hgw k)
  · intro k
    have hv := hval _ (hgw k)
    simp only [validCell, Bool.and_eq_true, Nat.ble_eq] at hv
    have hc := headSet_card (Nat.mod (g k) 64) (by omega)
    rw [← Finset.card_pos, hc.1]
    omega
  · intro k l hkl
    have hkl' : k.val ≠ l.val := fun h => hkl (Fin.ext h)
    have key : ∀ a b : Fin 4, a.val < b.val →
        Disjoint (headSet (Nat.mod (g a) 64)) (headSet (Nat.mod (g b) 64)) ∧
          Disjoint (pairSet (Nat.div (g a) 64)) (pairSet (Nat.div (g b) 64)) := by
      intro a b hab
      have h := hpw a.val b.val (by rw [hlen]; exact a.isLt) (by rw [hlen]; exact b.isLt) hab
      simp only [disjCells, Bool.and_eq_true] at h
      exact ⟨disjoint_of_disjL h.1, disjoint_of_disjL h.2⟩
    rcases Nat.lt_or_gt_of_ne hkl' with h | h
    · exact key k l h
    · have := key l k h
      exact ⟨this.1.symm, this.2.symm⟩

/- ### Compression of the rows by label shifts -/

lemma compression_mono {G G' : Finset (Finset (Fin 11))} (x y : Fin 11) (h : G ⊆ G') :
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

lemma noConf_compress (R : Finset (Fin 6) → Finset (Finset (Fin 11))) (hN : NoConfR R)
    (x y : Fin 11) : NoConfR (fun T => UV.compression {x} {y} (R T)) := by
  intro f hf hne hd
  by_cases hall : ∀ k, (f k).2 ∈ R (f k).1
  · exact hN f hall hne hd
  push Not at hall
  obtain ⟨k0, hk0⟩ := hall
  have hC0 := hf k0
  have hx0 : x ∈ (f k0).2 :=
    Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hC0 hk0)
  have hy0 : y ∉ (f k0).2 :=
    Finset.disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hC0 hk0)
  apply hN (fun k => ((f k).1, (f k).2.map (Equiv.swap x y).toEmbedding))
  · intro k
    by_cases hk : k = k0
    · subst hk
      rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.swap_map_of_mem_notMem
        x y _ hx0 hy0]
      have := UV.sup_sdiff_mem_of_mem_compression_of_notMem hC0 hk0
      simpa using this
    · have hdis := (hd k k0 hk).2
      have hxk : x ∉ (f k).2 := fun h => Finset.disjoint_left.mp hdis h hx0
      by_cases hyk : y ∈ (f k).2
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
    exact ⟨(hd k l hkl).1, by rw [Finset.disjoint_map]; exact (hd k l hkl).2⟩

/-- The rows of a board: pairs only, no four disjoint cells, closed under head moves. -/
private def RowsOK (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : Prop :=
  (∀ T, R T ⊆ Finset.powersetCard 2 Finset.univ) ∧ NoConfR R ∧ ShiftClosed R ∧ AddClosed R

lemma rowsOK_compress (R : Finset (Fin 6) → Finset (Finset (Fin 11))) (h : RowsOK R)
    (x y : Fin 11) : RowsOK (fun T => UV.compression {x} {y} (R T)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, noConf_compress R h2 x y, ?_, ?_⟩
  · intro T A hA
    have hsz : ((R T : Finset (Finset (Fin 11))) : Set (Finset (Fin 11))).Sized 2 :=
      fun B hB => (Finset.mem_powersetCard.mp (h1 T hB)).2
    have := hsz.uvCompression (u := {x}) (v := {y}) (by simp)
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, this hA⟩
  · intro T a b hab hb ha
    exact compression_mono x y (h3 T a b hab hb ha)
  · intro T v hv hc
    exact compression_mono x y (h4 T v hv hc)

/-- The total label weight of the rows. -/
private def rowWt (R : Finset (Fin 6) → Finset (Finset (Fin 11))) : ℕ :=
  ∑ T : Finset (Fin 6), ∑ A ∈ R T, ∑ z ∈ A, (z : ℕ)

lemma exists_labelShifted : ∀ m (R : Finset (Fin 6) → Finset (Finset (Fin 11))), rowWt R = m →
    RowsOK R → ∃ R', RowsOK R' ∧ (∀ T, (R' T).card = (R T).card) ∧ LabelShifted R' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro R hm hR
    by_cases hs : LabelShifted R
    · exact ⟨R, hR, fun _ => rfl, hs⟩
    · unfold LabelShifted at hs
      push Not at hs
      obtain ⟨T0, x, y, hxy, hne⟩ := hs
      let R1 : Finset (Fin 6) → Finset (Finset (Fin 11)) := fun T => UV.compression {x} {y} (R T)
      have hlt : rowWt R1 < rowWt R := by
        unfold rowWt
        apply Finset.sum_lt_sum
        · intro T _
          by_cases hT : UV.compression {x} {y} (R T) = R T
          · show ∑ A ∈ UV.compression {x} {y} (R T), ∑ z ∈ A, (z : ℕ) ≤ _
            rw [hT]
          · exact le_of_lt
              (OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.weight_lt
                x y hxy (R T) hT)
        · exact ⟨T0, Finset.mem_univ _,
            OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.weight_lt
              x y hxy (R T0) hne⟩
      obtain ⟨R', hR', hc, hsh⟩ := ih _ (hm ▸ hlt) R1 rfl (rowsOK_compress R hR x y)
      exact ⟨R', hR', fun T => (hc T).trans (UV.card_compression _ _ _), hsh⟩

/- ### Counting the board by rows -/

lemma maskL_congr {w : ℕ} {L L' : List ℕ} (h : ∀ z < w, memB z L = memB z L') :
    maskL w L = maskL w L' := by
  unfold maskL
  congr 1
  apply List.map_congr_left
  intro z hz
  rw [h z (List.mem_range.mp hz)]

lemma headSet_inj (i i' : ℕ) (hi : i < 41) (hi' : i' < 41) (h : headSet i = headSet i') :
    i = i' := by
  have hm : maskL 6 (hd i) = maskL 6 (hd i') := maskL_congr (fun z hz => by
    have h1 := mem_headSet i ⟨z, hz⟩
    have h2 := mem_headSet i' ⟨z, hz⟩
    rw [h] at h1
    cases e1 : memB z (hd i) <;> cases e2 : memB z (hd i') <;> simp_all)
  exact List.inj_on_of_nodup_map head_masks_nodup (List.mem_range.mpr hi) (List.mem_range.mpr hi') hm

lemma pairSet_inj (j j' : ℕ) (hj : j < 55) (hj' : j' < 55) (h : pairSet j = pairSet j') :
    j = j' := by
  have hm : maskL 11 (pr j) = maskL 11 (pr j') := maskL_congr (fun z hz => by
    have h1 := mem_pairSet j ⟨z, hz⟩
    have h2 := mem_pairSet j' ⟨z, hz⟩
    rw [h] at h1
    cases e1 : memB z (pr j) <;> cases e2 : memB z (pr j') <;> simp_all)
  exact List.inj_on_of_nodup_map pair_masks_nodup (List.mem_range.mpr hj) (List.mem_range.mpr hj') hm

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

lemma pairSet_mem_powerset (j : ℕ) (hj : j < 55) :
    pairSet j ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 11)) := by
  obtain ⟨a, b, h, hab, hb⟩ := pr_shape j hj
  rw [pairSet_eq j a b h hab hb, Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_pair]
  intro h'
  rw [Fin.ext_iff] at h'
  simp at h'
  omega

lemma pairs_image : (Finset.range 55).image pairSet = Finset.powersetCard 2 Finset.univ := by
  apply Finset.eq_of_subset_of_card_le
  · intro E hE
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
    exact pairSet_mem_powerset j (Finset.mem_range.mp hj)
  · rw [Finset.card_image_of_injOn (fun j hj j' hj' h => pairSet_inj j j'
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h)]
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_range]
    decide

lemma count_pairs (X : Finset (Finset (Fin 11)))
    (hX : X ⊆ Finset.powersetCard 2 Finset.univ) :
    (List.range 55).countP (fun j => decide (pairSet j ∈ X)) = X.card := by
  have hinj : Set.InjOn pairSet (((Finset.range 55).filter (fun j => pairSet j ∈ X)) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj hj'
    exact pairSet_inj j j' hj.1 hj'.1 h
  have h2 : X = ((Finset.range 55).filter (fun j => pairSet j ∈ X)).image pairSet := by
    ext E
    constructor
    · intro hE
      have hE' : E ∈ (Finset.range 55).image pairSet := by
        rw [pairs_image]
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

lemma heads_class_image (c : ℕ) (hc : c = 1 ∨ c = 2 ∨ c = 3) :
    ((Finset.range 41).filter (fun i => (hd i).length = c)).image headSet =
      Finset.powersetCard c (Finset.univ : Finset (Fin 6)) := by
  have hinj : Set.InjOn headSet (((Finset.range 41).filter (fun i => (hd i).length = c)) : Set ℕ) := by
    intro i hi i' hi' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hi'
    exact headSet_inj i i' hi.1 hi'.1 h
  apply Finset.eq_of_subset_of_card_le
  · intro T hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (headSet_card i hi.1).1.trans hi.2⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    have hcnt := head_class_counts
    have key : ∀ c', ((Finset.range 41).filter (fun i => (hd i).length = c')).card =
        ((List.range 41).filter (fun i => Nat.beq (hd i).length c')).length := by
      intro c'
      rw [← List.countP_eq_length_filter, countP_range_eq_sum, Finset.card_filter]
      simp [Nat.beq_eq]
    rcases hc with rfl | rfl | rfl
    · rw [key, hcnt.1]; rfl
    · rw [key, hcnt.2.1]; rfl
    · rw [key, hcnt.2.2]; rfl

lemma bdCnt_bdOf (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hR : ∀ T, R T ⊆ Finset.powersetCard 2 Finset.univ) (i : ℕ) :
    bdCnt (bdOf R) i = (R (headSet i)).card := by
  unfold bdCnt bdOf
  exact count_pairs _ (hR _)

lemma profQ_class (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hR : ∀ T, R T ⊆ Finset.powersetCard 2 Finset.univ) (c : ℕ) (hc : c = 1 ∨ c = 2 ∨ c = 3) :
    profQ (fun i => Nat.beq (hd i).length c) (bdOf R) =
      ∑ T ∈ Finset.powersetCard c (Finset.univ : Finset (Fin 6)), (R T).card := by
  unfold profQ
  rw [sum_map_range, ← heads_class_image c hc, Finset.sum_image (fun i hi i' hi' h => by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hi'
    exact headSet_inj i i' hi.1 hi'.1 h), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.beq_eq]
  split_ifs
  · exact bdCnt_bdOf R hR i
  · rfl

lemma profQ_five (R : Finset (Fin 6) → Finset (Finset (Fin 11)))
    (hR : ∀ T, R T ⊆ Finset.powersetCard 2 Finset.univ) :
    profQ (fun i => Nat.beq i 5) (bdOf R) = (R {5}).card := by
  unfold profQ
  rw [sum_map_range]
  simp only [Nat.beq_eq]
  rw [Finset.sum_ite_eq' (Finset.range 41) 5 (fun i => bdCnt (bdOf R) i), if_pos (by simp),
    bdCnt_bdOf R hR, headSet_five]

/- ### The board of a shifted family at the boundary

The ground set is `Fin (N + 6)` with `N = 11 a + 9 e`. The head is `{0, …, 5}` and the tail is
`{6, …, N + 5}`, a copy of `Fin N`. Label `x` owns the tail block `x a, …, x a + a - 1`. For
`e = 1` a pair also gets one padding vertex `11 a + c`, with `c` a proper 9-colouring of the
disjointness graph of the label pairs. -/

/-- The tail vertices of label `x`. -/
private def block (a N : ℕ) (x : Fin 11) : Finset (Fin N) :=
  Finset.univ.filter (fun y => x.val * a ≤ y.val ∧ y.val < x.val * a + a)

/-- The colour of a label pair: its smaller label, capped at 8. -/
private def color (E : Finset (Fin 11)) : ℕ := if h : E.Nonempty then min (E.min' h).val 8 else 0

private def minLab (E : Finset (Fin 11)) : ℕ := if h : E.Nonempty then (E.min' h).val else 0

private def maxLab (E : Finset (Fin 11)) : ℕ := if h : E.Nonempty then (E.max' h).val else 0

/-- The tail set of a pair: the blocks of its two labels and, when `e = 1`, its padding vertex. -/
private def U1 (a e N : ℕ) (E : Finset (Fin 11)) : Finset (Fin N) :=
  E.biUnion (block a N) ∪ Finset.univ.filter (fun y => e = 1 ∧ y.val = 11 * a + color E)

/-- The chain `U E 3 ⊆ U E 2 ⊆ U E 1`: drop the first vertex of the smaller label's block, then the
first vertex of the larger label's block. -/
private def Uj (a e N : ℕ) (E : Finset (Fin 11)) (j : ℕ) : Finset (Fin N) :=
  if j ≤ 1 then U1 a e N E
  else if j = 2 then (U1 a e N E).filter (fun y => y.val ≠ minLab E * a)
  else (U1 a e N E).filter (fun y => y.val ≠ minLab E * a ∧ y.val ≠ maxLab E * a)

lemma mem_block {a N : ℕ} {x : Fin 11} {y : Fin N} :
    y ∈ block a N x ↔ x.val * a ≤ y.val ∧ y.val < x.val * a + a := by
  simp [block]

lemma card_block (a N : ℕ) (x : Fin 11) (hN : 11 * a ≤ N) : (block a N x).card = a := by
  unfold block
  have hx := x.isLt
  have h1 : x.val * a + a ≤ N := by nlinarith
  rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico
    (x.val * a) (x.val * a + a) (by omega) h1]
  omega

lemma block_label {a N : ℕ} {x : Fin 11} {y : Fin N} (h : y ∈ block a N x) :
    y.val / a = x.val := by
  rw [mem_block] at h
  apply Nat.div_eq_of_lt_le
  · nlinarith [h.1]
  · nlinarith [h.2]

lemma block_lt {a N : ℕ} {x : Fin 11} {y : Fin N} (h : y ∈ block a N x) : y.val < 11 * a := by
  rw [mem_block] at h
  have hx := x.isLt
  have : x.val * a + a ≤ 11 * a := by nlinarith
  omega

lemma color_le (E : Finset (Fin 11)) : color E ≤ 8 := by
  unfold color
  split_ifs <;> omega

lemma color_ne (E E' : Finset (Fin 11)) (hE : E.card = 2) (hE' : E'.card = 2)
    (hd : Disjoint E E') : color E ≠ color E' := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hne' : E'.Nonempty := Finset.card_pos.mp (by omega)
  unfold color
  rw [dif_pos hne, dif_pos hne']
  intro h
  by_cases hm : (E.min' hne).val < 8 ∨ (E'.min' hne').val < 8
  · have hmm : E.min' hne = E'.min' hne' := by
      ext
      omega
    exact Finset.disjoint_left.mp hd (E.min'_mem hne) (hmm ▸ E'.min'_mem hne')
  · push Not at hm
    have h1 : ∀ x ∈ E, 8 ≤ x.val := fun x hx =>
      le_trans hm.1 (Fin.le_iff_val_le_val.mp (Finset.min'_le E x hx))
    have h2 : ∀ x ∈ E', 8 ≤ x.val := fun x hx =>
      le_trans hm.2 (Fin.le_iff_val_le_val.mp (Finset.min'_le E' x hx))
    have hsub : E ∪ E' ⊆ Finset.univ.filter (fun x : Fin 11 => 8 ≤ x.val) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hE, hE'] at hc
    have h3 : (Finset.univ.filter (fun x : Fin 11 => 8 ≤ x.val)).card = 3 := by decide
    omega

lemma minLab_mem (E : Finset (Fin 11)) (hE : E.Nonempty) :
    ∃ x ∈ E, x.val = minLab E := by
  refine ⟨E.min' hE, E.min'_mem hE, ?_⟩
  unfold minLab
  rw [dif_pos hE]

lemma maxLab_mem (E : Finset (Fin 11)) (hE : E.Nonempty) :
    ∃ x ∈ E, x.val = maxLab E := by
  refine ⟨E.max' hE, E.max'_mem hE, ?_⟩
  unfold maxLab
  rw [dif_pos hE]

lemma minLab_ne_maxLab (E : Finset (Fin 11)) (hE : E.card = 2) : minLab E ≠ maxLab E := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  unfold minLab maxLab
  rw [dif_pos hne, dif_pos hne]
  intro h
  have hlt := Finset.min'_lt_max'_of_card E (by omega)
  rw [Fin.lt_def] at hlt
  omega

lemma mem_U1 {a e N : ℕ} {E : Finset (Fin 11)} {y : Fin N} :
    y ∈ U1 a e N E ↔ (∃ x ∈ E, y ∈ block a N x) ∨ (e = 1 ∧ y.val = 11 * a + color E) := by
  simp [U1]

lemma card_U1 (a e N : ℕ) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (E : Finset (Fin 11)) (hE : E.card = 2) : (U1 a e N E).card = 2 * a + e := by
  unfold U1
  have hdisj : Disjoint (E.biUnion (block a N))
      (Finset.univ.filter (fun y : Fin N => e = 1 ∧ y.val = 11 * a + color E)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h1
    have := block_lt hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hb : (E.biUnion (block a N)).card = 2 * a := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x _ => card_block a N x (by omega)), Finset.sum_const, hE,
        smul_eq_mul]
    · intro x _ x' _ hxx'
      show Disjoint (block a N x) (block a N x')
      rw [Finset.disjoint_left]
      intro y h1 h2
      exact hxx' (Fin.ext ((block_label h1).symm.trans (block_label h2)))
  have hp : (Finset.univ.filter (fun y : Fin N => e = 1 ∧ y.val = 11 * a + color E)).card = e := by
    rcases Nat.lt_or_ge e 1 with h0 | h1
    · have : e = 0 := by omega
      subst this
      simp
    · have he1 : e = 1 := by omega
      subst he1
      have hc := color_le E
      rw [Finset.card_eq_one]
      refine ⟨⟨11 * a + color E, by omega⟩, ?_⟩
      ext y
      simp [Fin.ext_iff]
  omega

lemma minLab_mem_U1 (a e N : ℕ) (ha : 1 ≤ a) (hN : 11 * a ≤ N) (E : Finset (Fin 11))
    (hE : E.Nonempty) : ∃ y ∈ U1 a e N E, y.val = minLab E * a := by
  obtain ⟨x, hx, hxv⟩ := minLab_mem E hE
  have hxl := x.isLt
  have hlt : minLab E * a < N := by nlinarith
  refine ⟨⟨minLab E * a, hlt⟩, ?_, rfl⟩
  rw [mem_U1]
  left
  refine ⟨x, hx, ?_⟩
  rw [mem_block]
  simp only
  rw [hxv]
  omega

lemma maxLab_mem_U1 (a e N : ℕ) (ha : 1 ≤ a) (hN : 11 * a ≤ N) (E : Finset (Fin 11))
    (hE : E.Nonempty) : ∃ y ∈ U1 a e N E, y.val = maxLab E * a := by
  obtain ⟨x, hx, hxv⟩ := maxLab_mem E hE
  have hxl := x.isLt
  have hlt : maxLab E * a < N := by nlinarith
  refine ⟨⟨maxLab E * a, hlt⟩, ?_, rfl⟩
  rw [mem_U1]
  left
  refine ⟨x, hx, ?_⟩
  rw [mem_block]
  simp only
  rw [hxv]
  omega

lemma Uj_sub (a e N : ℕ) (E : Finset (Fin 11)) (j : ℕ) : Uj a e N E j ⊆ U1 a e N E := by
  unfold Uj
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _

/-- One step down the chain: `U E (j + 1)` is `U E j` minus one of its vertices. -/
lemma Uj_step (a e N : ℕ) (ha : 1 ≤ a) (hN : 11 * a ≤ N) (E : Finset (Fin 11)) (hE : E.card = 2)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    ∃ w ∈ Uj a e N E j, Uj a e N E (j + 1) = (Uj a e N E j).erase w := by
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hmm := minLab_ne_maxLab E hE
  rcases Nat.lt_or_ge j 2 with h | h
  · have hj : j = 1 := by omega
    subst hj
    obtain ⟨w, hw, hwv⟩ := minLab_mem_U1 a e N ha hN E hne
    refine ⟨w, by unfold Uj; rw [if_pos le_rfl]; exact hw, ?_⟩
    unfold Uj
    rw [if_pos le_rfl, if_neg (by omega), if_pos rfl]
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, hwv]
    tauto
  · have hj : j = 2 := by omega
    subst hj
    obtain ⟨w, hw, hwv⟩ := maxLab_mem_U1 a e N ha hN E hne
    have hwne : w.val ≠ minLab E * a := by
      rw [hwv]
      intro h'
      apply hmm
      exact (Nat.eq_of_mul_eq_mul_right (by omega) h').symm
    refine ⟨w, ?_, ?_⟩
    · unfold Uj
      rw [if_neg (by omega), if_pos rfl, Finset.mem_filter]
      exact ⟨hw, hwne⟩
    · unfold Uj
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Fin.ext_iff, hwv]
      tauto

lemma card_Uj (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (E : Finset (Fin 11)) (hE : E.card = 2) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (Uj a e N E j).card + j = 2 * a + e + 1 := by
  have h1 := card_U1 a e N he hN E hE
  rcases Nat.lt_or_ge j 2 with h | h
  · have hj : j = 1 := by omega
    subst hj
    unfold Uj
    rw [if_pos le_rfl]
    omega
  · obtain ⟨w, hw, hstep⟩ := Uj_step a e N ha (by omega) E hE 1 le_rfl (by omega)
    have hU1 : Uj a e N E 1 = U1 a e N E := by unfold Uj; rw [if_pos le_rfl]
    have h2 : (Uj a e N E 2).card = 2 * a + e - 1 := by
      rw [hstep, Finset.card_erase_of_mem hw, hU1, h1]
    rcases Nat.lt_or_ge j 3 with h' | h'
    · have hj : j = 2 := by omega
      subst hj
      omega
    · have hj : j = 3 := by omega
      subst hj
      obtain ⟨w', hw', hstep'⟩ := Uj_step a e N ha (by omega) E hE 2 (by omega) le_rfl
      rw [hstep', Finset.card_erase_of_mem hw', h2]
      have : 1 ≤ 2 * a + e - 1 := by omega
      omega

lemma U1_disjoint (a e N : ℕ) (E E' : Finset (Fin 11)) (hE : E.card = 2)
    (hE' : E'.card = 2) (hd : Disjoint E E') : Disjoint (U1 a e N E) (U1 a e N E') := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  rw [mem_U1] at h1 h2
  rcases h1 with ⟨x, hx, hy⟩ | ⟨_, hy1⟩ <;> rcases h2 with ⟨x', hx', hy'⟩ | ⟨_, hy2⟩
  · have hxx : x = x' := Fin.ext ((block_label hy).symm.trans (block_label hy'))
    subst hxx
    exact Finset.disjoint_left.mp hd hx hx'
  · have := block_lt hy
    omega
  · have := block_lt hy'
    omega
  · exact color_ne E E' hE hE' hd (by omega)

/-- The head vertices. -/
private def headEmb (N : ℕ) : Fin 6 ↪ Fin (N + 6) := Fin.castLEEmb (by omega)

/-- The tail vertices. -/
private def tailEmb (N : ℕ) : Fin N ↪ Fin (N + 6) := Fin.addNatEmb 6

lemma headEmb_val (N : ℕ) (x : Fin 6) : (headEmb N x).val = x.val := rfl

lemma tailEmb_val (N : ℕ) (y : Fin N) : (tailEmb N y).val = y.val + 6 := rfl

/-- The edge of the cell `(T, E)` under the tail permutation `σ`. -/
private def cellEdge (a e N : ℕ) (σ : Equiv.Perm (Fin N)) (T : Finset (Fin 6)) (E : Finset (Fin 11)) :
    Finset (Fin (N + 6)) :=
  T.map (headEmb N) ∪ (Uj a e N E T.card).map (σ.toEmbedding.trans (tailEmb N))

lemma mem_cellEdge {a e N : ℕ} {σ : Equiv.Perm (Fin N)} {T : Finset (Fin 6)}
    {E : Finset (Fin 11)} {z : Fin (N + 6)} : z ∈ cellEdge a e N σ T E ↔
      (∃ x ∈ T, headEmb N x = z) ∨ (∃ y ∈ Uj a e N E T.card, tailEmb N (σ y) = z) := by
  simp [cellEdge]

/-- A shifted family: replacing a vertex by a smaller absent one stays in the family. -/
private def Shifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ F

/-- The rows of the board of `F` under the tail permutation `σ`. -/
private def realRows (a e N : ℕ) (F : Finset (Finset (Fin (N + 6)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 6)) : Finset (Finset (Fin 11)) :=
  if 1 ≤ T.card ∧ T.card ≤ 3 then
    (Finset.powersetCard 2 Finset.univ).filter (fun E => cellEdge a e N σ T E ∈ F)
  else ∅

lemma realRows_sub (a e N : ℕ) (F : Finset (Finset (Fin (N + 6)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 6)) : realRows a e N F σ T ⊆ Finset.powersetCard 2 Finset.univ := by
  unfold realRows
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

lemma mem_realRows {a e N : ℕ} {F : Finset (Finset (Fin (N + 6)))} {σ : Equiv.Perm (Fin N)}
    {T : Finset (Fin 6)} {E : Finset (Fin 11)} : E ∈ realRows a e N F σ T ↔
      (1 ≤ T.card ∧ T.card ≤ 3) ∧ E.card = 2 ∧ cellEdge a e N σ T E ∈ F := by
  unfold realRows
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  · simp only [Finset.notMem_empty, false_iff]
    tauto

lemma realRows_shift (a e N : ℕ) (F : Finset (Finset (Fin (N + 6)))) (hsh : Shifted F)
    (σ : Equiv.Perm (Fin N)) : ShiftClosed (realRows a e N F σ) := by
  intro T x y hxy hy hx E hE
  rw [mem_realRows] at hE ⊢
  obtain ⟨hc, hE2, hF⟩ := hE
  have hxe : x ∉ T.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  have hcard : (insert x (T.erase y)).card = T.card := by
    rw [Finset.card_insert_of_notMem hxe, Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  refine ⟨by rw [hcard]; exact hc, hE2, ?_⟩
  have key : cellEdge a e N σ (insert x (T.erase y)) E =
      insert (headEmb N x) ((cellEdge a e N σ T E).erase (headEmb N y)) := by
    ext z
    simp only [mem_cellEdge, hcard, Finset.mem_insert, Finset.mem_erase]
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

lemma realRows_add (a e N : ℕ) (ha : 1 ≤ a) (hN : 11 * a ≤ N) (F : Finset (Finset (Fin (N + 6))))
    (hsh : Shifted F) (σ : Equiv.Perm (Fin N)) : AddClosed (realRows a e N F σ) := by
  intro T v hv hc2 E hE
  rw [mem_realRows] at hE ⊢
  obtain ⟨hc, hE2, hF⟩ := hE
  have hcard : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hv
  refine ⟨by rw [hcard]; omega, hE2, ?_⟩
  obtain ⟨w, hw, hstep⟩ := Uj_step a e N ha hN E hE2 T.card hc.1 hc2
  have key : cellEdge a e N σ (insert v T) E =
      insert (headEmb N v) ((cellEdge a e N σ T E).erase (tailEmb N (σ w))) := by
    ext z
    simp only [mem_cellEdge, hcard, hstep, Finset.mem_insert, Finset.mem_erase]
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
    exact ⟨w, hw, rfl⟩

lemma cellEdge_disjoint (a e N : ℕ) (σ : Equiv.Perm (Fin N))
    (T T' : Finset (Fin 6)) (E E' : Finset (Fin 11)) (hE : E.card = 2) (hE' : E'.card = 2)
    (hT : Disjoint T T') (hd : Disjoint E E') :
    Disjoint (cellEdge a e N σ T E) (cellEdge a e N σ T' E') := by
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
    exact Finset.disjoint_left.mp (U1_disjoint a e N E E' hE hE' hd)
      (Uj_sub a e N E _ hy) (Uj_sub a e N E' _ hy')

lemma realRows_noConf (a e N : ℕ) (F : Finset (Finset (Fin (N + 6))))
    (hM : ¬ F.HasHypergraphMatching 4) (σ : Equiv.Perm (Fin N)) :
    NoConfR (realRows a e N F σ) := by
  intro f hf hne hd
  let A : Fin 4 → Finset (Fin (N + 6)) := fun k => cellEdge a e N σ (f k).1 (f k).2
  have hA : ∀ k, A k ∈ F := fun k => ((mem_realRows.mp (hf k)).2.2)
  have hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l) := by
    intro k l hkl
    exact cellEdge_disjoint a e N σ _ _ _ _ (mem_realRows.mp (hf k)).2.1
      (mem_realRows.mp (hf l)).2.1 (hd k l hkl).1 (hd k l hkl).2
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

lemma realRows_ok (a e N : ℕ) (ha : 1 ≤ a) (hN : 11 * a ≤ N) (F : Finset (Finset (Fin (N + 6))))
    (hsh : Shifted F) (hM : ¬ F.HasHypergraphMatching 4) (σ : Equiv.Perm (Fin N)) :
    RowsOK (realRows a e N F σ) :=
  ⟨realRows_sub a e N F σ, realRows_noConf a e N F hM σ, realRows_shift a e N F hsh σ,
    realRows_add a e N ha hN F hsh σ⟩

/- ### The shadow bound for the edges that miss the six head vertices

Every edge `A` of a shifted family with no four disjoint edges has `i` vertices below
`4 i - 1` for some `i ≤ r`. If `A` misses `{0, …, 5}`, deleting one of the `i` low vertices of
the largest such `i` gives a shadow set `H` with `i - 1` low vertices, and `H` has at most
`3 i - 6` low extensions above `5`. Double counting gives `r |G| ≤ (3 r - 6) |∂G|`. -/

lemma shadow_bound (n r : ℕ) (hr : 3 ≤ r) (hn : 4 * r ≤ n) (F : Finset (Finset (Fin n)))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 4) :
    r * (F.filter (fun A => ∀ x ∈ A, 6 ≤ x.val)).card ≤
      (3 * r - 6) * ((F.filter (fun A => ∀ x ∈ A, 6 ≤ x.val)).biUnion
        (fun A => A.image (fun v => A.erase v))).card := by
  classical
  set G := F.filter (fun A => ∀ x ∈ A, 6 ≤ x.val) with hGdef
  set L := G.biUnion (fun A => A.image (fun v => A.erase v)) with hLdef
  have hGF : ∀ A ∈ G, A ∈ F ∧ ∀ x ∈ A, 6 ≤ x.val := fun A hA => Finset.mem_filter.mp hA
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
  have hLhigh : ∀ H ∈ L, ∀ x ∈ H, 6 ≤ x.val := by
    intro H hH x hx
    obtain ⟨A, hA, v, hv, rfl⟩ := hL H hH
    exact (hGF A hA).2 x (Finset.mem_of_mem_erase hx)
  let pc (S : Finset (Fin n)) (i : ℕ) : ℕ := (S.filter (fun x : Fin n => x.1 < i * (3 + 1) - 1)).card
  have pc_mono : ∀ S i j, i ≤ j → pc S i ≤ pc S j := by
    intro S i j hij
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have : i * (3 + 1) ≤ j * (3 + 1) := Nat.mul_le_mul_right _ hij
    omega
  have pc_le : ∀ S i, pc S i ≤ S.card := fun S i => Finset.card_filter_le _ _
  let crossG (A : Finset (Fin n)) : Finset ℕ := (Finset.Icc 1 r).filter (fun i => i ≤ pc A i)
  let crossL (H : Finset (Fin n)) : Finset ℕ := (Finset.Icc 1 r).filter (fun i => i ≤ pc H i + 1)
  have hcrossG_ne : ∀ A ∈ G, (crossG A).Nonempty := by
    intro A hA
    obtain ⟨i, hi, hci⟩ :=
      OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.BucketChebyshev.exists_prefix_crossing
        (y := n) (ℓ := r) (s := 3) (by omega) (by omega) (by omega) hF hsh hM (hGF A hA).1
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
  have herase : ∀ A ∈ G, ∀ v ∈ A, v.1 < imax A * (3 + 1) - 1 →
      A.erase v ∈ L ∧ hmax (A.erase v) = imax A := by
    intro A hA v hv hvlt
    refine ⟨Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    obtain ⟨hiI, hexact, hup⟩ := himax A hA
    have hdrop : ∀ j, imax A ≤ j → pc (A.erase v) j + 1 = pc A j := by
      intro j hj
      have hvj : v.1 < j * (3 + 1) - 1 := by
        have : imax A * (3 + 1) ≤ j * (3 + 1) := Nat.mul_le_mul_right _ hj
        omega
      have heq : (A.erase v).filter (fun x : Fin n => x.1 < j * (3 + 1) - 1) =
          (A.filter (fun x : Fin n => x.1 < j * (3 + 1) - 1)).erase v := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      have hvin : v ∈ A.filter (fun x : Fin n => x.1 < j * (3 + 1) - 1) :=
        Finset.mem_filter.mpr ⟨hv, hvj⟩
      show ((A.erase v).filter (fun x : Fin n => x.1 < j * (3 + 1) - 1)).card + 1 =
        (A.filter (fun x : Fin n => x.1 < j * (3 + 1) - 1)).card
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
  have hclass : ∀ i ∈ Finset.Icc 1 r, i * (Gc i).card ≤ (3 * i - 6) * (Lc i).card := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hir := (Finset.mem_Icc.mp hi).2
    let rel (A H : Finset (Fin n)) : Prop := ∃ v ∈ A, v.1 < i * (3 + 1) - 1 ∧ A.erase v = H
    have hLHS : ∑ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card = i * (Gc i).card := by
      have hdeg : ∀ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card = i := by
        intro A hA
        have hAG := (Finset.mem_filter.mp hA).1
        have hAi : imax A = i := (Finset.mem_filter.mp hA).2
        have hpc : pc A i = i := hAi ▸ (himax A hAG).2.1
        have himg : (Lc i).filter (fun H => rel A H) =
            (A.filter (fun v : Fin n => v.1 < i * (3 + 1) - 1)).image (fun v => A.erase v) := by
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
    have hRHS : ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card ≤ (3 * i - 6) * (Lc i).card := by
      have hdeg : ∀ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card ≤ 3 * i - 6 := by
        intro H hH
        have hHL := (Finset.mem_filter.mp hH).1
        have hHi : hmax H = i := (Finset.mem_filter.mp hH).2
        have hne : (crossL H).Nonempty := by
          by_contra hne
          have : hmax H = 0 := dif_neg hne
          omega
        have hpcH := (hLexact H hHL i hHi hne).2
        let P : Finset (Fin n) := Finset.univ.filter
          (fun v : Fin n => 6 ≤ v.1 ∧ v.1 < i * (3 + 1) - 1)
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
        have hPH : P ∩ H = H.filter (fun x : Fin n => x.1 < i * (3 + 1) - 1) := by
          ext x
          simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, h2⟩, h3⟩
            exact ⟨h3, h2⟩
          · rintro ⟨h3, h2⟩
            exact ⟨⟨hLhigh H hHL x h3, h2⟩, h3⟩
        have hsd := Finset.card_sdiff_add_card_inter P H
        rw [hPH] at hsd
        have hpcH' : (H.filter (fun x : Fin n => x.1 < i * (3 + 1) - 1)).card + 1 = i := hpcH
        rcases Nat.lt_or_ge (i * (3 + 1) - 1) 6 with hsmall | hbig
        · have hP0 : P = ∅ := by
            ext v
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h6
            omega
          rw [hP0, Finset.empty_sdiff, Finset.card_empty] at hle1
          omega
        · have hir4 : i * (3 + 1) ≤ r * (3 + 1) := Nat.mul_le_mul_right _ hir
          have hPn : i * (3 + 1) - 1 ≤ n := by omega
          have hPc : P.card = i * (3 + 1) - 1 - 6 :=
            OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico
              6 (i * (3 + 1) - 1) hbig hPn
          omega
      calc ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card
          ≤ ∑ _H ∈ Lc i, (3 * i - 6) := Finset.sum_le_sum hdeg
        _ = (3 * i - 6) * (Lc i).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hdouble : ∑ A ∈ Gc i, ((Lc i).filter (fun H => rel A H)).card =
        ∑ H ∈ Lc i, ((Gc i).filter (fun A => rel A H)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hscaled : ∀ i ∈ Finset.Icc 1 r, r * (Gc i).card ≤ (3 * r - 6) * (Lc i).card := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hir := (Finset.mem_Icc.mp hi).2
    have hcb := hclass i hi
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have : i = 1 := by omega
      subst this
      have : (Gc 1).card = 0 := by
        simp only [show 3 * 1 - 6 = 0 by norm_num, Nat.zero_mul, Nat.one_mul] at hcb
        omega
      rw [this, Nat.mul_zero]
      exact Nat.zero_le _
    · have hcross : r * (3 * i - 6) ≤ i * (3 * r - 6) := by
        zify [show 6 ≤ 3 * i by omega, show 6 ≤ 3 * r by omega]
        nlinarith
      have hmul : i * (r * (Gc i).card) ≤ i * ((3 * r - 6) * (Lc i).card) := by
        calc i * (r * (Gc i).card) = r * (i * (Gc i).card) := by ring
          _ ≤ r * ((3 * i - 6) * (Lc i).card) := Nat.mul_le_mul_left r hcb
          _ = (r * (3 * i - 6)) * (Lc i).card := by ring
          _ ≤ (i * (3 * r - 6)) * (Lc i).card := Nat.mul_le_mul_right _ hcross
          _ = i * ((3 * r - 6) * (Lc i).card) := by ring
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
    _ ≤ ∑ i ∈ Finset.Icc 1 r, (3 * r - 6) * (Lc i).card := Finset.sum_le_sum hscaled
    _ = (3 * r - 6) * ∑ i ∈ Finset.Icc 1 r, (Lc i).card := by rw [← Finset.mul_sum]
    _ ≤ (3 * r - 6) * L.card := Nat.mul_le_mul_left _ hsumL

/- ### The leaf inequality, the averaging over tail permutations and the board inequality -/

/-- The weights of the leaf inequality at `r = 2 t + 3 + e`, `ℓ = r - 1`, `u = 9 t + 10 + 8 e`. -/
private def w1 (t e : ℕ) : ℕ := (2 * t + 3 + e) * (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e)

private def wz (t e : ℕ) : ℕ := (6 * t + 3 + 3 * e) * (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e)

private def w2 (t e : ℕ) : ℕ := (2 * t + 3 + e) * (2 * t + 2 + e) * (9 * t + 11 + 8 * e)

private def w3 (t e : ℕ) : ℕ := (2 * t + 3 + e) * (2 * t + 2 + e) * (2 * t + 1 + e)

/-- The seven conditions make the cubic slack of the leaf inequality nonnegative coefficientwise. -/
lemma leaf_ineq (c1 c2 c3 z t e : ℕ) (he : e ≤ 1) (h : goodCounts c1 c2 c3 z = true) :
    w1 t e * c1 + wz t e * z + w2 t e * c2 + w3 t e * c3 ≤
      165 * w1 t e + 660 * w2 t e + 1045 * w3 t e := by
  simp only [goodCounts, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold w1 wz w2 w3
  have ht : (0 : ℤ) ≤ t := by positivity
  rcases Nat.lt_or_ge e 1 with he0 | he1
  · have : e = 0 := by omega
    subst this
    zify at h0 h1 h2 h3 ⊢
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 261085 - (787 * c1 + 164 * c2 + 22 * c3 + 1227 * z)) ht,
      mul_nonneg (by linarith : (0 : ℤ) ≤ 215985 - (621 * c1 + 134 * c2 + 24 * c3 + 1377 * z))
        (mul_nonneg ht ht),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 58850 - (162 * c1 + 36 * c2 + 8 * c3 + 486 * z))
        (mul_nonneg (mul_nonneg ht ht) ht)]
  · have : e = 1 := by omega
    subst this
    zify at h3 h4 h5 h6 ⊢
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 633820 - (2016 * c1 + 374 * c2 + 52 * c3 + 4050 * z)) ht,
      mul_nonneg (by linarith : (0 : ℤ) ≤ 334290 - (990 * c1 + 202 * c2 + 36 * c3 + 2484 * z))
        (mul_nonneg ht ht),
      mul_nonneg (by linarith : (0 : ℤ) ≤ 58850 - (162 * c1 + 36 * c2 + 8 * c3 + 486 * z))
        (mul_nonneg (mul_nonneg ht ht) ht)]

/-- The section of `F` at the head trace `T`, as sets of tail vertices. -/
private def traceSec (N r : ℕ) (F : Finset (Finset (Fin (N + 6)))) (T : Finset (Fin 6)) :
    Finset (Finset (Fin N)) :=
  (Finset.powersetCard (r - T.card) Finset.univ).filter
    (fun B => T.map (headEmb N) ∪ B.map (tailEmb N) ∈ F)

lemma cellEdge_eq (a e N : ℕ) (σ : Equiv.Perm (Fin N)) (T : Finset (Fin 6)) (E : Finset (Fin 11)) :
    cellEdge a e N σ T E =
      T.map (headEmb N) ∪ ((Uj a e N E T.card).map σ.toEmbedding).map (tailEmb N) := by
  unfold cellEdge
  rw [Finset.map_map]

lemma realRows_card (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 6)))) (σ : Equiv.Perm (Fin N))
    (T : Finset (Fin 6)) (hT : 1 ≤ T.card ∧ T.card ≤ 3) :
    (realRows a e N F σ T).card = ∑ E ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 11)),
      if (Uj a e N E T.card).map σ.toEmbedding ∈ traceSec N r F T then 1 else 0 := by
  unfold realRows
  rw [if_pos hT, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro E hE
  have hE2 : E.card = 2 := (Finset.mem_powersetCard.mp hE).2
  have hc := card_Uj a e N ha he hN E hE2 T.card hT.1 hT.2
  have hiff : cellEdge a e N σ T E ∈ F ↔ (Uj a e N E T.card).map σ.toEmbedding ∈ traceSec N r F T := by
    unfold traceSec
    rw [Finset.mem_filter, Finset.mem_powersetCard, cellEdge_eq, Finset.card_map]
    constructor
    · intro h
      exact ⟨⟨Finset.subset_univ _, by omega⟩, h⟩
    · intro h
      exact h.2
  simp only [hiff]

lemma avg_sec (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 6)))) (T : Finset (Fin 6))
    (hT : 1 ≤ T.card ∧ T.card ≤ 3) :
    (∑ σ : Equiv.Perm (Fin N), (realRows a e N F σ T).card) * N.choose (r - T.card) =
      55 * N.factorial * (traceSec N r F T).card := by
  simp only [realRows_card a e N r ha he hN hr F _ T hT]
  rw [Finset.sum_comm, Finset.sum_mul]
  have key : ∀ E ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 11)),
      (∑ σ : Equiv.Perm (Fin N), if (Uj a e N E T.card).map σ.toEmbedding ∈ traceSec N r F T
        then 1 else 0) * N.choose (r - T.card) = N.factorial * (traceSec N r F T).card := by
    intro E hE
    have hE2 : E.card = 2 := (Finset.mem_powersetCard.mp hE).2
    have hc := card_Uj a e N ha he hN E hE2 T.card hT.1 hT.2
    have hB : (Uj a e N E T.card).card = r - T.card := by omega
    rw [Finset.sum_boole, Nat.cast_id]
    have hfam := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_family
      (Uj a e N E T.card) (traceSec N r F T)
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        (Uj a e N E T.card).map π.toEmbedding = Uj a e N E T.card)).card)
      (fun A hA => OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_eq _ A _
        (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2, hB]))
    rw [hfam]
    have hm := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_mul
      (Uj a e N E T.card) (Uj a e N E T.card) (r - T.card) hB hB
    rw [Fintype.card_fin] at hm
    rw [Nat.mul_assoc, hm, Nat.mul_comm]
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have : Nat.choose 11 2 = 55 := by decide
  rw [this, Nat.mul_assoc]

/-- The cell counts of the board of `F` under `σ` obey the leaf inequality. -/
lemma per_sigma (a e N : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (F : Finset (Finset (Fin (N + 6)))) (hsh : Shifted F) (hM : ¬ F.HasHypergraphMatching 4)
    (σ : Equiv.Perm (Fin N)) :
    w1 (a - 1) e * (∑ T ∈ Finset.powersetCard 1 Finset.univ, (realRows a e N F σ T).card) +
      wz (a - 1) e * (realRows a e N F σ {5}).card +
      w2 (a - 1) e * (∑ T ∈ Finset.powersetCard 2 Finset.univ, (realRows a e N F σ T).card) +
      w3 (a - 1) e * (∑ T ∈ Finset.powersetCard 3 Finset.univ, (realRows a e N F σ T).card) ≤
      165 * w1 (a - 1) e + 660 * w2 (a - 1) e + 1045 * w3 (a - 1) e := by
  obtain ⟨R', hR', hc, hsh'⟩ := exists_labelShifted _ (realRows a e N F σ) rfl
    (realRows_ok a e N ha (by omega) F hsh hM σ)
  have hg := board_good (bdOf R') (closed_bdOf R' hR'.2.2.1 hR'.2.2.2 hsh')
    (noConf_bdOf R' hR'.2.1)
  unfold goodBd at hg
  rw [profQ_class R' hR'.1 1 (by omega), profQ_class R' hR'.1 2 (by omega),
    profQ_class R' hR'.1 3 (by omega), profQ_five R' hR'.1] at hg
  simp only [hc] at hg
  exact leaf_ineq _ _ _ _ (a - 1) e he hg

lemma board_algebra (w1 wz w2 w3 S1 S2 S3 Sz K1 K2 K3 P X1 X2 X3 Z : ℕ)
    (hsum : w1 * S1 + wz * Sz + w2 * S2 + w3 * S3 ≤ P * (165 * w1 + 660 * w2 + 1045 * w3))
    (h1 : S1 * K1 = 55 * P * X1) (h2 : S2 * K2 = 55 * P * X2) (h3 : S3 * K3 = 55 * P * X3)
    (hz : Sz * K1 = 55 * P * Z) (e2 : w2 * K1 = w1 * K2) (e3 : w3 * K1 = w1 * K3) (hP : 0 < P) :
    w1 * (X1 + X2 + X3) + wz * Z ≤ w1 * (3 * K1 + 12 * K2 + 19 * K3) := by
  have hm := Nat.mul_le_mul_right K1 hsum
  have l1 : (w1 * S1 + wz * Sz + w2 * S2 + w3 * S3) * K1 =
      55 * P * (w1 * (X1 + X2 + X3) + wz * Z) := by
    calc (w1 * S1 + wz * Sz + w2 * S2 + w3 * S3) * K1
        = w1 * (S1 * K1) + wz * (Sz * K1) + (w2 * K1) * S2 + (w3 * K1) * S3 := by ring
      _ = w1 * (S1 * K1) + wz * (Sz * K1) + w1 * (S2 * K2) + w1 * (S3 * K3) := by
          rw [e2, e3]; ring
      _ = 55 * P * (w1 * (X1 + X2 + X3) + wz * Z) := by rw [h1, hz, h2, h3]; ring
  have l2 : P * (165 * w1 + 660 * w2 + 1045 * w3) * K1 =
      55 * P * (w1 * (3 * K1 + 12 * K2 + 19 * K3)) := by
    calc P * (165 * w1 + 660 * w2 + 1045 * w3) * K1
        = P * (165 * (w1 * K1) + 660 * (w2 * K1) + 1045 * (w3 * K1)) := by ring
      _ = 55 * P * (w1 * (3 * K1 + 12 * K2 + 19 * K3)) := by rw [e2, e3]; ring
  rw [l1, l2] at hm
  exact Nat.le_of_mul_le_mul_left hm (by positivity)

lemma sum_sigma_class (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 6)))) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (∑ σ : Equiv.Perm (Fin N), ∑ T ∈ Finset.powersetCard j Finset.univ,
      (realRows a e N F σ T).card) * N.choose (r - j) =
      55 * N.factorial * ∑ T ∈ Finset.powersetCard j Finset.univ, (traceSec N r F T).card := by
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hTc := (Finset.mem_powersetCard.mp hT).2
  have := avg_sec a e N r ha he hN hr F T (by omega)
  rw [hTc] at this
  exact this

/-- The board inequality: `r (X₁ + X₂ + X₃) + (3 r - 6) |F_{5}| ≤ r (3 K₁ + 12 K₂ + 19 K₃)`. -/
theorem board_ineq (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 6)))) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 4) :
    r * (∑ T ∈ Finset.powersetCard 1 Finset.univ, (traceSec N r F T).card +
        ∑ T ∈ Finset.powersetCard 2 Finset.univ, (traceSec N r F T).card +
        ∑ T ∈ Finset.powersetCard 3 Finset.univ, (traceSec N r F T).card) +
      (3 * r - 6) * (traceSec N r F {5}).card ≤
      r * (3 * N.choose (r - 1) + 12 * N.choose (r - 2) + 19 * N.choose (r - 3)) := by
  set t := a - 1 with ht
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N)))) =>
    per_sigma a e N ha he hN F hsh hM σ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hz := avg_sec a e N r ha he hN hr F {5} (by simp)
  rw [Finset.card_singleton] at hz
  have hK2 : N.choose (r - 1) * (r - 1) = N.choose (r - 2) * (9 * t + 10 + 8 * e) := by
    have := Nat.choose_succ_right_eq N (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show N - (r - 2) = 9 * t + 10 + 8 * e by omega] at this
    exact this
  have hK3 : N.choose (r - 2) * (r - 2) = N.choose (r - 3) * (9 * t + 11 + 8 * e) := by
    have := Nat.choose_succ_right_eq N (r - 3)
    rw [show r - 3 + 1 = r - 2 by omega, show N - (r - 3) = 9 * t + 11 + 8 * e by omega] at this
    exact this
  have e2 : w2 t e * N.choose (r - 1) = w1 t e * N.choose (r - 2) := by
    unfold w1 w2
    have hl : 2 * t + 2 + e = r - 1 := by omega
    rw [hl]
    calc (2 * t + 3 + e) * (r - 1) * (9 * t + 11 + 8 * e) * N.choose (r - 1)
        = (2 * t + 3 + e) * (9 * t + 11 + 8 * e) * (N.choose (r - 1) * (r - 1)) := by ring
      _ = (2 * t + 3 + e) * (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * N.choose (r - 2) := by
          rw [hK2]; ring
  have e3 : w3 t e * N.choose (r - 1) = w1 t e * N.choose (r - 3) := by
    unfold w1 w3
    have hl : 2 * t + 2 + e = r - 1 := by omega
    have hl2 : 2 * t + 1 + e = r - 2 := by omega
    rw [hl, hl2]
    calc (2 * t + 3 + e) * (r - 1) * (r - 2) * N.choose (r - 1)
        = (2 * t + 3 + e) * (r - 2) * (N.choose (r - 1) * (r - 1)) := by ring
      _ = (2 * t + 3 + e) * (9 * t + 10 + 8 * e) * (N.choose (r - 2) * (r - 2)) := by
          rw [hK2]; ring
      _ = (2 * t + 3 + e) * (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * N.choose (r - 3) := by
          rw [hK3]; ring
  have key := board_algebra (w1 t e) (wz t e) (w2 t e) (w3 t e) _ _ _ _ (N.choose (r - 1))
    (N.choose (r - 2)) (N.choose (r - 3)) N.factorial _ _ _ _ hsum
    (sum_sigma_class a e N r ha he hN hr F 1 le_rfl (by omega))
    (sum_sigma_class a e N r ha he hN hr F 2 (by omega) (by omega))
    (sum_sigma_class a e N r ha he hN hr F 3 (by omega) (by omega)) hz e2 e3
    (Nat.factorial_pos N)
  have hw1 : w1 t e = (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * r := by
    unfold w1
    rw [show 2 * t + 3 + e = r by omega]
    ring
  have hwz : wz t e = (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * (3 * r - 6) := by
    unfold wz
    rw [show 6 * t + 3 + 3 * e = 3 * r - 6 by omega]
    ring
  rw [hw1, hwz] at key
  have key' : (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) *
      (r * (∑ T ∈ Finset.powersetCard 1 Finset.univ, (traceSec N r F T).card +
        ∑ T ∈ Finset.powersetCard 2 Finset.univ, (traceSec N r F T).card +
        ∑ T ∈ Finset.powersetCard 3 Finset.univ, (traceSec N r F T).card) +
      (3 * r - 6) * (traceSec N r F {5}).card) ≤
      (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) *
        (r * (3 * N.choose (r - 1) + 12 * N.choose (r - 2) + 19 * N.choose (r - 3))) := by
    calc _ = (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * r *
          (∑ T ∈ Finset.powersetCard 1 Finset.univ, (traceSec N r F T).card +
            ∑ T ∈ Finset.powersetCard 2 Finset.univ, (traceSec N r F T).card +
            ∑ T ∈ Finset.powersetCard 3 Finset.univ, (traceSec N r F T).card) +
          (9 * t + 10 + 8 * e) * (9 * t + 11 + 8 * e) * (3 * r - 6) *
            (traceSec N r F {5}).card := by ring
      _ ≤ _ := key
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left key' (by positivity)

/- ### Head traces, the three-star and the boundary case -/

lemma split_set (N : ℕ) (A : Finset (Fin (N + 6))) :
    A = (A.preimage (headEmb N) (headEmb N).injective.injOn).map (headEmb N) ∪
      (A.preimage (tailEmb N) (tailEmb N).injective.injOn).map (tailEmb N) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
  constructor
  · intro hz
    rcases Nat.lt_or_ge z.val 6 with h | h
    · left
      have hz' : headEmb N ⟨z.val, h⟩ = z := Fin.ext rfl
      exact ⟨⟨z.val, h⟩, by rw [hz']; exact hz, hz'⟩
    · right
      have hz' : tailEmb N ⟨z.val - 6, by omega⟩ = z := by
        apply Fin.ext
        rw [tailEmb_val]
        simp only
        omega
      exact ⟨⟨z.val - 6, by omega⟩, by rw [hz']; exact hz, hz'⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hx
    · exact hy

lemma pre_head (N : ℕ) (T : Finset (Fin 6)) (B : Finset (Fin N)) :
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

lemma pre_tail (N : ℕ) (T : Finset (Fin 6)) (B : Finset (Fin N)) :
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

lemma card_union_head_tail (N : ℕ) (T : Finset (Fin 6)) (B : Finset (Fin N)) :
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

lemma fiber_card (N r : ℕ) (F : Finset (Finset (Fin (N + 6))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (T : Finset (Fin 6)) :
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

lemma trace_decomp (N r : ℕ) (F : Finset (Finset (Fin (N + 6))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) :
    F.card = ∑ T : Finset (Fin 6), (traceSec N r F T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun A => A.preimage (headEmb N)
    (headEmb N).injective.injOn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl (fun T _ => fiber_card N r F hF T)

/-- The three-star: the `r`-sets that meet `{0, 1, 2}`. -/
private def star3 (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard r Finset.univ).filter (fun A => ∃ x ∈ A, x.val < 3)

lemma card_star3 (n r : ℕ) (hn : 3 ≤ n) : (star3 n r).card = n.choose r - (n - 3).choose r := by
  set Q : Finset (Fin n) := Finset.univ.filter (fun x => 3 ≤ x.val ∧ x.val < n)
  have hQ : Q.card = n - 3 :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico 3 n hn le_rfl
  have hsub : Finset.powersetCard r Q ⊆ Finset.powersetCard r Finset.univ :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  have he : star3 n r = Finset.powersetCard r Finset.univ \ Finset.powersetCard r Q := by
    ext A
    simp only [star3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hA, x, hx, hx3⟩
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

lemma traceSec_star (N r : ℕ) (T : Finset (Fin 6)) :
    (traceSec N r (star3 (N + 6) r) T).card =
      if (∃ x ∈ T, x.val < 3) ∧ T.card ≤ r then N.choose (r - T.card) else 0 := by
  unfold traceSec
  split_ifs with h
  · rw [Finset.filter_true_of_mem, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    intro B hB
    have hBc := (Finset.mem_powersetCard.mp hB).2
    unfold star3
    rw [Finset.mem_filter, Finset.mem_powersetCard, card_union_head_tail]
    refine ⟨⟨Finset.subset_univ _, by omega⟩, ?_⟩
    obtain ⟨x, hx, hx3⟩ := h.1
    exact ⟨headEmb N x, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hx), hx3⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B hB hS
    have hBc := (Finset.mem_powersetCard.mp hB).2
    unfold star3 at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard, card_union_head_tail] at hS
    apply h
    obtain ⟨⟨_, hc⟩, z, hz, hz3⟩ := hS
    refine ⟨?_, by omega⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨x, hx, hz3⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz
      rw [tailEmb_val] at hz3
      omega

lemma traceSec_le (N r : ℕ) (F : Finset (Finset (Fin (N + 6))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (T : Finset (Fin 6)) (hT : ∃ x ∈ T, x.val < 3) :
    (traceSec N r F T).card ≤ (traceSec N r (star3 (N + 6) r) T).card := by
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

theorem star_meet_counts :
    ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 6))).filter
      (fun T => ∃ x ∈ T, x.val < 3)).card = 3 ∧
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))).filter
      (fun T => ∃ x ∈ T, x.val < 3)).card = 12 ∧
    ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).filter
      (fun T => ∃ x ∈ T, x.val < 3)).card = 19 := by
  decide

lemma star_class (N r : ℕ) (hr : 3 ≤ r) (j : ℕ) (hj : j ≤ 3) :
    ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin 6)),
      (traceSec N r (star3 (N + 6) r) T).card =
      ((Finset.powersetCard j (Finset.univ : Finset (Fin 6))).filter
        (fun T => ∃ x ∈ T, x.val < 3)).card * N.choose (r - j) := by
  rw [Finset.card_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T hT
  have hTc := (Finset.mem_powersetCard.mp hT).2
  rw [traceSec_star, hTc]
  by_cases h : ∃ x ∈ T, x.val < 3
  · rw [if_pos ⟨h, by omega⟩, if_pos h, Nat.one_mul]
  · rw [if_neg (fun h' => h h'.1), if_neg h, Nat.zero_mul]

lemma fiber_empty (N : ℕ) (F : Finset (Finset (Fin (N + 6)))) :
    F.filter (fun A => A.preimage (headEmb N) (headEmb N).injective.injOn = ∅) =
      F.filter (fun A => ∀ x ∈ A, 6 ≤ x.val) := by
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

lemma shadow_into_five (N : ℕ) (F : Finset (Finset (Fin (N + 6)))) (hsh : Shifted F) :
    ((F.filter (fun A => ∀ x ∈ A, 6 ≤ x.val)).biUnion
      (fun A => A.image (fun v => A.erase v))).card ≤
      (F.filter (fun A => A.preimage (headEmb N) (headEmb N).injective.injOn = {5})).card := by
  apply Finset.card_le_card_of_injOn (fun H => insert (headEmb N 5) H)
  · intro H hH
    rw [Finset.mem_coe] at hH ⊢
    obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hH'
    rw [Finset.mem_filter] at hA ⊢
    have hv6 := hA.2 v hv
    have h5 : headEmb N 5 ∉ A := by
      intro h
      have := hA.2 _ h
      rw [headEmb_val] at this
      simp at this
    refine ⟨hsh A hA.1 (headEmb N 5) v ?_ h5 hv, ?_⟩
    · show (headEmb N 5).val < v.val
      rw [headEmb_val]
      have h5v : ((5 : Fin 6) : ℕ) = 5 := rfl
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
    have hn1 : headEmb N 5 ∉ H1 := by
      rw [Finset.mem_coe] at hH1
      obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH1
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hH'
      intro h
      have := (Finset.mem_filter.mp hA).2 _ (Finset.mem_of_mem_erase h)
      rw [headEmb_val] at this
      simp at this
    have hn2 : headEmb N 5 ∉ H2 := by
      rw [Finset.mem_coe] at hH2
      obtain ⟨A, hA, hH'⟩ := Finset.mem_biUnion.mp hH2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hH'
      intro h
      have := (Finset.mem_filter.mp hA).2 _ (Finset.mem_of_mem_erase h)
      rw [headEmb_val] at this
      simp at this
    have heq' : insert (headEmb N 5) H1 = insert (headEmb N 5) H2 := heq
    rw [← Finset.erase_insert hn1, heq', Finset.erase_insert hn2]

/-- At the boundary, a shifted family with no four disjoint edges is at most the three-star. -/
theorem boundary_card (a e N r : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) (hN : N = 11 * a + 9 * e)
    (hr : r = 2 * a + e + 1) (F : Finset (Finset (Fin (N + 6))))
    (hF : F ⊆ Finset.powersetCard r Finset.univ) (hsh : Shifted F)
    (hM : ¬ F.HasHypergraphMatching 4) :
    F.card ≤ (N + 6).choose r - (N + 3).choose r := by
  have hstar := card_star3 (N + 6) r (by omega)
  rw [show N + 6 - 3 = N + 3 by omega] at hstar
  have hS : star3 (N + 6) r ⊆ Finset.powersetCard r Finset.univ := Finset.filter_subset _ _
  rw [← hstar, trace_decomp N r F hF, trace_decomp N r (star3 (N + 6) r) hS]
  -- split the head traces into `∅`, sizes 1 to 3, and sizes at least 4
  have h1 : (Finset.univ : Finset (Finset (Fin 6))).filter (fun T => T.card ≤ 3) =
      (Finset.range 4).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h
      exact ⟨T.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hdisj : (↑(Finset.range 4) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin 6))) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega
  have hsplit : ∀ g : Finset (Fin 6) → ℕ, ∑ T : Finset (Fin 6), g T =
      g ∅ + (∑ T ∈ Finset.powersetCard 1 Finset.univ, g T +
        ∑ T ∈ Finset.powersetCard 2 Finset.univ, g T + ∑ T ∈ Finset.powersetCard 3 Finset.univ, g T) +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 6) => ¬ T.card ≤ 3), g T := by
    intro g
    have h2 : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 6))).filter (fun T => T.card ≤ 3), g T =
        g ∅ + (∑ T ∈ Finset.powersetCard 1 Finset.univ, g T +
          ∑ T ∈ Finset.powersetCard 2 Finset.univ, g T +
          ∑ T ∈ Finset.powersetCard 3 Finset.univ, g T) := by
      rw [h1, Finset.sum_biUnion hdisj]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.powersetCard_zero,
        Finset.sum_singleton, Nat.zero_add]
      ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin 6) => T.card ≤ 3), h2]
  rw [hsplit, hsplit]
  -- the star side
  have hs0 : (traceSec N r (star3 (N + 6) r) ∅).card = 0 := by
    rw [traceSec_star, if_neg (by simp)]
  obtain ⟨c1, c2, c3⟩ := star_meet_counts
  rw [hs0, star_class N r (by omega) 1 (by omega), star_class N r (by omega) 2 (by omega),
    star_class N r (by omega) 3 (by omega), c1, c2, c3]
  -- the board and the shadow
  have hb := board_ineq a e N r ha he hN hr F hsh hM
  have hsh0 := shadow_bound (N + 6) r (by omega) (by omega) F hF hsh hM
  have hfe := fiber_card N r F hF ∅
  rw [fiber_empty] at hfe
  have hf5 := fiber_card N r F hF {5}
  have hL := shadow_into_five N F hsh
  rw [hf5] at hL
  rw [hfe] at hsh0
  have hsh1 : r * (traceSec N r F ∅).card ≤ (3 * r - 6) * (traceSec N r F {5}).card :=
    hsh0.trans (Nat.mul_le_mul_left _ hL)
  have hbig : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 6) => ¬ T.card ≤ 3),
      (traceSec N r F T).card ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 6) => ¬ T.card ≤ 3),
      (traceSec N r (star3 (N + 6) r) T).card := by
    apply Finset.sum_le_sum
    intro T hT
    have h4 := (Finset.mem_filter.mp hT).2
    apply traceSec_le N r F hF T
    by_contra hno
    push Not at hno
    have hsub : T ⊆ Finset.univ.filter (fun x : Fin 6 => 3 ≤ x.val) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hno x hx
    have := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter (fun x : Fin 6 => 3 ≤ x.val)).card = 3 := by decide
    omega
  have hmain : (traceSec N r F ∅).card + (∑ T ∈ Finset.powersetCard 1 Finset.univ, (traceSec N r F T).card +
      ∑ T ∈ Finset.powersetCard 2 Finset.univ, (traceSec N r F T).card +
      ∑ T ∈ Finset.powersetCard 3 Finset.univ, (traceSec N r F T).card) ≤
      0 + (3 * N.choose (r - 1) + 12 * N.choose (r - 2) + 19 * N.choose (r - 3)) := by
    have hr0 : 0 < r := by omega
    apply Nat.le_of_mul_le_mul_left _ hr0
    rw [Nat.zero_add, Nat.mul_add]
    omega
  omega

/- ### The induction on the ground set (copied from the merged reduction `Erdos1020.erdos_1020.R2`)

The deletion and the link of the last vertex of a shifted family carry the star bound from the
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

/- ### Astra 4 Part I -/

/-- The boundary `T r`: `(11 r + 1) / 2` for odd `r` and `11 r / 2 + 4` for even `r`. -/
private def bnd (r : ℕ) : ℕ := 11 * ((r - 1) / 2) + 9 * ((r - 1) % 2) + 6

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

/-- The boundary case: `f (T r) r 4 ≤ C(T r, r) - C(T r - 3, r)` with `r = 2 a + e + 1`. -/
theorem f_boundary (a e : ℕ) (ha : 1 ≤ a) (he : e ≤ 1) :
    Erdos1020.f (11 * a + 9 * e + 6) (2 * a + e + 1) 4 ≤
      (11 * a + 9 * e + 6).choose (2 * a + e + 1) - (11 * a + 9 * e + 3).choose (2 * a + e + 1) := by
  apply OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.exists_shifted
      (2 * a + e + 1) 4 H (fun A hA => (Finset.mem_powersetCard.mp (hH hA)).2) hM
  rw [← hGc]
  exact boundary_card a e (11 * a + 9 * e) (2 * a + e + 1) ha he rfl rfl G
    (fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hG3 A hA⟩)
    (shifted_of_compression G hGs) hGM

/-- The star bound for supported shifted families, from rank 2 upward. -/
theorem astra_support : ∀ r, 2 ≤ r → ∀ (n m : ℕ), (if r = 2 then 11 else bnd r) ≤ m → m ≤ n →
    ∀ L : Finset (Finset (Fin n)), (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching 4 → L.card + (m - (4 - 1)).choose r ≤ m.choose r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro n m hm hmn L hL hsh hM
    have hm' : 2 * 4 + (4 - 1) * (2 - 1) ≤ m := by
      rw [if_pos rfl] at hm
      omega
    exact Support2.support_two (n := n) 4 (by norm_num) m hm' hmn L hL hsh hM
  | succ r hr ih =>
    intro n m hm hmn L hL hsh hM
    have hbase := f_boundary (r / 2) (r % 2) (by omega) (by omega)
    have hR : 2 * (r / 2) + r % 2 + 1 = r + 1 := by omega
    have hB : bnd (r + 1) = 11 * (r / 2) + 9 * (r % 2) + 6 := by
      unfold bnd
      rw [show r + 1 - 1 = r by omega]
    rw [hR] at hbase
    have hbase' : Erdos1020.f (bnd (r + 1)) (r + 1) 4 + (bnd (r + 1) - (4 - 1)).choose (r + 1) ≤
        (bnd (r + 1)).choose (r + 1) := by
      rw [hB, show 11 * (r / 2) + 9 * (r % 2) + 6 - (4 - 1) = 11 * (r / 2) + 9 * (r % 2) + 3 by omega]
      have hle : (11 * (r / 2) + 9 * (r % 2) + 3).choose (r + 1) ≤
          (11 * (r / 2) + 9 * (r % 2) + 6).choose (r + 1) := Nat.choose_le_choose _ (by omega)
      omega
    have hm' : bnd (r + 1) ≤ m := by
      rw [if_neg (by omega)] at hm
      exact hm
    have ham : (if r = 2 then 11 else bnd r) ≤ bnd (r + 1) := by
      split_ifs with h2
      · subst h2
        decide
      · unfold bnd
        omega
    exact Support2.support_step (n := n) 4 r (by norm_num) (if r = 2 then 11 else bnd r)
      (bnd (r + 1)) ham (by unfold bnd; omega) (fun m' h1 h2 L' hL' hsh' hM' => ih n m' h1 h2 L' hL' hsh' hM')
      hbase' m hm' hmn L hL hsh hM

/-- **Astra 4 Part I.** For every `r ≥ 3` and `n ≥ T r`, an `r`-uniform family on `n` vertices
with no four pairwise disjoint edges has at most `C(n, r) - C(n - 3, r)` edges. -/
theorem astra4 (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : bnd r ≤ n) :
    Erdos1020.f n r 4 ≤ n.choose r - (n - 3).choose r := by
  have hb : (if r = 2 then 11 else bnd r) ≤ n := by
    rw [if_neg (by omega)]
    exact hn
  have h4 : 4 ≤ n := by
    have hn' := hn
    unfold bnd at hn'
    omega
  have h := Support2.f_of_support r 4 n
    (fun L hL hsh hM => astra_support r (by omega) n n hb le_rfl L hL hsh hM) (by norm_num) h4
  rwa [show n - 4 + 1 = n - 3 by omega] at h

end Astra4

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The step for odd `r ≥ 5` below the boundary `(11 r + 1) / 2`. -/
def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r → r % 2 = 1 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 1 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

/-- The step for even `r ≥ 6` below the boundary `11 r / 2 + 4`. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r → r % 2 = 0 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 8 → 2 * n < 13 * r - 7 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hr n hn h13
  by_cases hb : Astra4.bnd r ≤ n
  · exact (Astra4.astra4 r (by omega) n hb).trans (le_max_right _ _)
  · unfold Astra4.bnd at hb
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · exact h2 r (by omega) he n hn (by omega) h13
    · exact h1 r hr ho n hn (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
