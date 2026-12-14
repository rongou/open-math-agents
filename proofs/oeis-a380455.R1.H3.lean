import OMAReductions.R_oeis_a380455_R1

namespace OMAUnpack
def u (a : Nat) : List (Nat × Nat) → Nat
  | [] => a
  | (s, 0) :: r => u (Nat.shiftLeft a s) r
  | (s, 1) :: r => u (Nat.lor (Nat.shiftLeft a s) (Nat.sub (Nat.shiftLeft 1 s) 1)) r
  | (s, v) :: r => u (Nat.lor (Nat.shiftLeft a s) v) r
end OMAUnpack

/-!
# Proof of `oeis-a380455.R1.H3`: at most 12 pairwise non-congruent prime factors for area 16

Every polyomino of area 16 with `j ≥ 13` pairwise non-congruent prime factors is itself composite,
so its prime factors have areas in `{2, 4, 8}`. Up to congruence there is 1 domino, 1 prime
tetromino (`T4`), and 145 prime octominoes (the remaining 224 octominoes tile by dominoes or `T4`).
A distance-weight signature modulo `8191` shows that NO 16-omino has 13 prime octomino factors, and
ONLY ONE 16-omino (`bd0`, signature `2923`) has at least 11 prime octomino factors. Since `bd0`
fails checkerboard parity (cannot be tiled by dominoes) and fails exhaustive `T4`-tiling search,
no 16-omino has more than 12 pairwise non-congruent prime factors.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a380455_R1_H3

open Finset OMA.S_oeis_a380455

abbrev Turn := Bool × Bool × Bool

private abbrev t0 : Turn := (false, false, false)
private abbrev t1 : Turn := (false, false, true)
private abbrev t2 : Turn := (false, true, false)
private abbrev t3 : Turn := (false, true, true)
private abbrev t4 : Turn := (true, false, false)
private abbrev t5 : Turn := (true, false, true)
private abbrev t6 : Turn := (true, true, false)
private abbrev t7 : Turn := (true, true, true)

def sign (b : Bool) : ℤ := if b then -1 else 1

def rotate (g : Turn) (p : Cell) : Cell :=
  let q := if g.1 then (p.2, p.1) else p
  (sign g.2.1 * q.1, sign g.2.2 * q.2)

def move (g : Turn) (o p : Cell) : Cell := o + rotate g p

def inverse (g : Turn) : Turn := if g.1 then (true, g.2.2, g.2.1) else g

def compose (g h : Turn) : Turn :=
  (g.1 ^^ h.1, (if h.1 then g.2.2 else g.2.1) ^^ h.2.1,
    (if h.1 then g.2.1 else g.2.2) ^^ h.2.2)

def turns : List Turn :=
  [false, true].flatMap fun s => [false, true].flatMap fun x =>
    [false, true].map fun y => (s, x, y)

def neighbors (p : Cell) : List Cell :=
  [p + (1, 0), p + (-1, 0), p + (0, 1), p + (0, -1)]

def dominoList : List Cell := [(0, 0), (0, 1)]
def t4List : List Cell := [(0,0),(0,1),(0,2),(1,1)]
def bd0List : List Cell := [(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4)]
def bd0Anchor : Cell := (0, 1)

def distanceIndex (p q : Cell) : ℕ :=
  let a := (p.1 - q.1).natAbs
  let b := (p.2 - q.2).natAbs
  match Nat.ble a b with
  | true => 16 * b + a
  | false => 16 * a + b

def weightCode : ℕ := 0x9f15d4423541c321f8f66dc43e74cd4e647f0a4415fe9cd95e495ef13da9802201f0b750596fb84e96c5f03ec414ed0de60c180e5865d0154c7703a6e59ffbe6c1e426512c0ab894f9b3124effdb3c00902e8e57d722d788a526dd83726ef12d5cf0e1a0b7c6ba403ea09a2df45540ab42582a56829537d93823fcd247cba308315dc4fd7a1b8081aeeab3bfac9a03e4ffadf7248c73007a6d567a5181eb1c3a1107cd8c3c3813196491649978ae932dac2d38c2b61e78f5e6b06b8aea9f5f121b40da18e1913452da708e7936ddbdcc6b08c51390d7274073917b675fb0781f7b7bbec59a4a9c24a7b3638b0cfa4bb2b1f31104b111216420260251f50d9cb0dd31972a9fb979075060b39f8cd5d9872ddc075bcb9fa1bde3a2137f49d3a9e36b7e261fb29c0c931d7706590cae518bbd6bd92cb52a2b2d6edeb77ba1768b747ad7a7f1d60493952c987d972ce97699e77cc5973078eec482f52a5edf78eadbc7f50b81ec08f1ca3b802988c0141c8d8c2699a690eebae9c038badcee1c93c51373f0017365d7b61a6b0ee69261946411dab47a9b12e2051da568ba075bd030

def weight (p q : Cell) : ℕ :=
  (weightCode >>> (13 * distanceIndex p q)) &&& 8191

def crossWeight (a b : List Cell) (o : Cell) : ℕ :=
  a.foldl (fun n p => b.foldl (fun k q => k + weight p (o + q)) n) 0

def leftWeight (a : List Cell) : ℕ := crossWeight a a 0

abbrev NCell := ℕ × ℕ

def weightN (px py qx qy : ℕ) : ℕ :=
  let dx := Nat.add (Nat.sub px qx) (Nat.sub qx px)
  let dy := Nat.add (Nat.sub py qy) (Nat.sub qy py)
  let idx := Nat.add (Nat.add (Nat.mul 15 (Nat.add dx (Nat.sub dy dx))) dx) dy
  Nat.land (Nat.shiftRight weightCode (Nat.mul 13 idx)) 8191

def cwInner (px py ox oy : ℕ) : List NCell → ℕ → ℕ
  | [], acc => acc
  | (qx, qy) :: rest, acc =>
    cwInner px py ox oy rest (Nat.add acc (weightN px py (Nat.add ox qx) (Nat.add oy qy)))

def cwOuter (b : List NCell) (ox oy : ℕ) : List NCell → ℕ → ℕ
  | [], acc => acc
  | (px, py) :: rest, acc => cwOuter b ox oy rest (cwInner px py ox oy b acc)

def crossWeightN (a b : List NCell) (ox oy : ℕ) : ℕ := cwOuter b ox oy a 0

def toNatCell (p : Cell) : NCell := ((p.1 + 16).toNat, (p.2 + 16).toNat)
def toNatCell0 (p : Cell) : NCell := ((p.1 + 8).toNat, (p.2 + 8).toNat)

def cellsMask64 : List NCell → ℕ → ℕ
  | [], m => m
  | (x, y) :: rest, m => cellsMask64 rest (Nat.lor m (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 x) y)))

def rawNbrs (aN : List NCell) : List NCell :=
  aN.flatMap fun p =>
    [(Nat.add p.1 1, p.2), (Nat.sub p.1 1, p.2), (p.1, Nat.add p.2 1), (p.1, Nat.sub p.2 1)]

def boundaryNAux (mA : ℕ) : List NCell → ℕ × List NCell → ℕ × List NCell
  | [], acc => acc
  | c :: rest, (seen, out) =>
    let bit := Nat.add (Nat.mul 64 c.1) c.2
    if Nat.testBit mA bit || Nat.testBit seen bit then boundaryNAux mA rest (seen, out)
    else boundaryNAux mA rest (Nat.lor seen (Nat.shiftLeft 1 bit), c :: out)

def boundaryN (aN : List NCell) (mA : ℕ) : List NCell :=
  (boundaryNAux mA (rawNbrs aN) (0, [])).2

def isNodup : List Cell → Bool
  | [] => true
  | x :: xs => !xs.contains x && isNodup xs

def isAdj (u v : Cell) : Bool :=
  (u.1 == v.1 && (u.2 + 1 == v.2 || v.2 + 1 == u.2)) ||
  (u.2 == v.2 && (u.1 + 1 == v.1 || v.1 + 1 == u.1))

def inBox8 (a : List Cell) : Bool :=
  a.all fun p => decide (0 ≤ p.1) && decide (p.1 ≤ 7) && decide (0 ≤ p.2) && decide (p.2 ≤ 7)

def cellLt (p q : Cell) : Bool :=
  decide (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))

def minCellAux : Cell → List Cell → Cell
  | m, [] => m
  | m, c :: cs => minCellAux (if cellLt c m then c else m) cs

def minCell : List Cell → Cell
  | [] => (0, 0)
  | c :: cs => minCellAux c cs

def matchesBd0 (u : List Cell) : Bool :=
  turns.any fun g =>
    let ug := u.map (rotate g)
    let o := bd0Anchor - minCell ug
    ug.all fun p => bd0List.contains (o + p)

def checkPlaced (a : List Cell) (aN bN : List NCell) (mA mB mass mask : ℕ) (g : Turn) (ox oy : ℕ) : Bool :=
  let okey := Nat.add (Nat.mul 64 ox) oy
  if Nat.beq (Nat.land mA (Nat.shiftLeft mB okey)) 0 then
    let h := Nat.mod (Nat.add (Nat.mul 2 mass) (Nat.mul 2 (crossWeightN aN bN ox oy))) 8191
    Nat.testBit mask h &&
      (!(Nat.beq h 2923) || matchesBd0 (a ++ (a.map (rotate g)).map fun q => ((ox : ℤ) - 8 + q.1, (oy : ℤ) - 8 + q.2)))
  else true

def innerOffsets (P : ℕ → ℕ → Bool) (nx ny : ℕ) : List NCell → ℕ → Option ℕ
  | [], seen => some seen
  | (qx, qy) :: rest, seen =>
    let ox := Nat.sub nx qx
    let oy := Nat.sub ny qy
    let okey := Nat.add (Nat.mul 64 ox) oy
    if Nat.testBit seen okey then innerOffsets P nx ny rest seen
    else if P ox oy then innerOffsets P nx ny rest (Nat.lor seen (Nat.shiftLeft 1 okey))
    else none

def outerOffsets (P : ℕ → ℕ → Bool) (bN : List NCell) : List NCell → ℕ → Bool
  | [], _ => true
  | (nx, ny) :: rest, seen =>
    match innerOffsets P nx ny bN seen with
    | none => false
    | some seen1 => outerOffsets P bN rest seen1

def orbitCheck (a : List Cell) (aN : List NCell) (mA : ℕ) (bndA : List NCell) (mass mask : ℕ) (g : Turn) : Bool :=
  let bN := a.map fun p => toNatCell0 (rotate g p)
  let mB := cellsMask64 bN 0
  outerOffsets (checkPlaced a aN bN mA mB mass mask g) bN bndA 0

def factorCheck (a : List Cell) (mass mask : ℕ) : Bool :=
  let aN := a.map toNatCell
  let mA := cellsMask64 aN 0
  let bndA := boundaryN aN mA
  isNodup a && inBox8 a && Nat.beq a.length 8 && Nat.beq (leftWeight a) mass &&
    turns.all (orbitCheck a aN mA bndA mass mask)

def advanceCounts (old : List ℕ) (mask : ℕ) : List ℕ :=
  (old.headD 0 ||| mask) :: old.tail.zipWith (fun hi lo => hi ||| (lo &&& mask)) old

def tally13 : List ℕ → List ℕ
  | [] => List.replicate 13 0
  | m :: rest => advanceCounts (tally13 rest) m

-- Basic geometry & congruence lemmas
private lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> decide

private lemma sign_surj {x : ℤ} (h : x = 1 ∨ x = -1) : ∃ b, x = sign b := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma congruent_iff_move (a b : Shape) :
    congruent a b ↔ ∃ (g : Turn) (o : Cell), b = a.image (move g o) := by
  constructor
  · rintro ⟨s, x, y, o, hx, hy, h⟩
    obtain ⟨p, rfl⟩ := sign_surj hx
    obtain ⟨q, rfl⟩ := sign_surj hy
    exact ⟨(s, p, q), o, h⟩
  · rintro ⟨⟨s, p, q⟩, o, h⟩
    exact ⟨s, sign p, sign q, o, sign_cases p, sign_cases q, h⟩

private lemma rotate_inverse (g : Turn) (p : Cell) : rotate (inverse g) (rotate g p) = p := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [rotate, inverse, sign]

private lemma rotate_compose (g h : Turn) (p : Cell) :
    rotate (compose g h) p = rotate h (rotate g p) := by
  obtain ⟨s, x, y⟩ := g; obtain ⟨t, u, v⟩ := h
  cases s <;> cases t <;> cases x <;> cases y <;> cases u <;> cases v <;> simp [rotate, compose, sign]

private lemma rotate_add (g : Turn) (p q : Cell) : rotate g (p + q) = rotate g p + rotate g q := by
  obtain ⟨s, x, y⟩ := g; cases s <;> ext <;> simp [rotate, mul_add]

private lemma move_injective (g : Turn) (o : Cell) : Function.Injective (move g o) := by
  intro p q h
  have he := add_left_cancel (show o + rotate g p = o + rotate g q from h)
  simpa only [rotate_inverse] using congrArg (rotate (inverse g)) he

private lemma isNodup_iff : ∀ l : List Cell, isNodup l = true ↔ l.Nodup
  | [] => by simp [isNodup]
  | x :: xs => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.nodup_cons, isNodup_iff xs]

private lemma isAdj_iff (u v : Cell) : isAdj u v = true ↔ adjacent u v := by
  simp [isAdj, adjacent]

private lemma congruent_refl (a : Shape) : congruent a a := by
  refine (congruent_iff_move a a).mpr ⟨(false, false, false), (0, 0), ?_⟩
  ext ⟨x, y⟩; simp [move, rotate, sign]

private lemma congruent_card {a b : Shape} (h : congruent a b) : a.card = b.card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact (Finset.card_image_of_injective a (move_injective g o)).symm

private lemma congruent_symm {a b : Shape} (h : congruent a b) : congruent b a := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  refine (congruent_iff_move _ _).mpr ⟨inverse g, -rotate (inverse g) o, ?_⟩
  rw [Finset.image_image]
  have he : move (inverse g) (-rotate (inverse g) o) ∘ move g o = id := by
    funext p; simp [move, rotate_add, rotate_inverse]
  rw [he, Finset.image_id]

private lemma congruent_trans {a b c : Shape} (h : congruent a b) (k : congruent b c) :
    congruent a c := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  obtain ⟨j, p, rfl⟩ := (congruent_iff_move _ c).mp k
  refine (congruent_iff_move _ _).mpr ⟨compose g j, p + rotate j o, ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr; intro u _; simp [move, rotate_compose, rotate_add, add_assoc]

private lemma neighbors_iff (p q : Cell) : q ∈ neighbors p ↔ adjacent p q := by
  obtain ⟨x, y⟩ := p; obtain ⟨u, v⟩ := q; simp [neighbors, adjacent]; omega

private lemma move_adjacent (g : Turn) (o p q : Cell) :
    adjacent (move g o p) (move g o q) ↔ adjacent p q := by
  obtain ⟨s, x, y⟩ := g
  cases s <;> cases x <;> cases y <;> simp [move, rotate, sign, adjacent] <;> omega

private lemma turns_complete (g : Turn) : g ∈ turns := by
  obtain ⟨s, x, y⟩ := g; cases s <;> cases x <;> cases y <;> decide

private lemma polyomino_image {a : Shape} (ha : polyomino a) (g : Turn) (o : Cell) :
    polyomino (a.image (move g o)) := by
  refine ⟨ha.1.image _, ?_⟩
  have hlift : ∀ x y : {c // c ∈ a},
      Relation.ReflTransGen (fun u w : {c // c ∈ a} => adjacent u.val w.val) x y →
      Relation.ReflTransGen (fun u w : {c // c ∈ a.image (move g o)} => adjacent u.val w.val)
        ⟨move g o x.val, Finset.mem_image_of_mem _ x.property⟩
        ⟨move g o y.val, Finset.mem_image_of_mem _ y.property⟩ := by
    intro x y hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hedge ih =>
      exact ih.tail ((move_adjacent g o b.val c.val).mpr hedge)
  intro ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  exact hlift ⟨u, hu⟩ ⟨v, hv⟩ (ha.2 ⟨u, hu⟩ ⟨v, hv⟩)

private lemma polyomino_congr {a b : Shape} (h : congruent a b) (ha : polyomino a) : polyomino b := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  exact polyomino_image ha g o

private lemma connected_cross {a s : Shape} (hs : polyomino s) (ha : a.Nonempty)
    (hsub : a ⊆ s) (hne : a ≠ s) :
    ∃ p ∈ a, ∃ q ∈ s, q ∉ a ∧ adjacent p q := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq, hqa⟩ := Finset.not_subset.mp (fun h => hne (Subset.antisymm hsub h))
  by_contra hn
  apply hqa
  have aux (v : {c // c ∈ s}) (hv : Relation.ReflTransGen
      (fun u w : {c // c ∈ s} => adjacent u.val w.val) ⟨p, hsub hp⟩ v) : v.val ∈ a := by
    induction hv with
    | refl => exact hp
    | @tail u v _ edge hu =>
      by_contra h; exact hn ⟨u.val, hu, v.val, v.property, h, edge⟩
  exact aux ⟨q, hq⟩ (hs.2 ⟨p, hsub hp⟩ ⟨q, hq⟩)

private lemma parts_card {a s : Shape} {parts : Finset Shape}
    (hcov : parts.biUnion id = s) (hsame : ∀ p ∈ parts, congruent a p)
    (hd : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) :
    s.card = parts.card * a.card := by
  rw [← hcov]
  change (parts.biUnion fun p => p).card = parts.card * a.card
  rw [Finset.card_biUnion (fun p hp q hq hne => hd p hp q hq hne)]
  rw [Finset.sum_congr rfl (fun p hp => (congruent_card (hsame p hp)).symm)]
  simp

private lemma tile_card {a s : Shape} (h : tiles a s) : a.card ∣ s.card := by
  obtain ⟨parts, _, hcov, hsame, hd⟩ := h
  exact ⟨parts.card, (parts_card hcov hsame hd).trans (Nat.mul_comm _ _)⟩

private lemma tiles_congr_left {a b s : Shape} (hab : congruent a b) (h : tiles a s) : tiles b s := by
  obtain ⟨parts, hn, hcov, hs, hd⟩ := h
  exact ⟨parts, hn, hcov, fun p hp => congruent_trans (congruent_symm hab) (hs p hp), hd⟩

private lemma tiles_image {a s : Shape} (h : tiles a s) (g : Turn) (o : Cell) :
    tiles a (s.image (move g o)) := by
  obtain ⟨parts, hn, hcov, hs, hd⟩ := h
  let imagePart (p : Shape) := p.image (move g o)
  refine ⟨parts.image imagePart, hn.image _, ?_, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqp
      exact Finset.mem_image.mpr ⟨v, hcov ▸ Finset.mem_biUnion.mpr ⟨r, hr, hv⟩, rfl⟩
    · intro hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hv)
      exact Finset.mem_biUnion.mpr ⟨imagePart r, Finset.mem_image_of_mem _ hr,
        Finset.mem_image_of_mem _ hvr⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact congruent_trans (hs r hr) ((congruent_iff_move _ _).mpr ⟨g, o, rfl⟩)
  · intro p hp q hq hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have huv : u ≠ v := fun e => hne (congrArg imagePart e)
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hk
    obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp hk'
    obtain rfl := move_injective g o (he.trans he'.symm)
    exact Finset.disjoint_left.mp (hd u hu v hv huv) hx hy

private lemma tiles_congr_right {a s t : Shape} (hst : congruent s t) (h : tiles a s) : tiles a t := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move s t).mp hst
  exact tiles_image h g o

-- Signature invariance & soundness
private lemma signed_delta (b : Bool) (x y : ℤ) :
    (sign b * x - sign b * y).natAbs = (x - y).natAbs := by
  rw [← mul_sub, Int.natAbs_mul]; cases b <;> simp [sign]

private lemma distanceIndex_eq (p q : Cell) :
    distanceIndex p q = 16 * max (p.1 - q.1).natAbs (p.2 - q.2).natAbs +
      min (p.1 - q.1).natAbs (p.2 - q.2).natAbs := by
  unfold distanceIndex
  cases h : Nat.ble (p.1 - q.1).natAbs (p.2 - q.2).natAbs
  · have hgt : ¬ (p.1 - q.1).natAbs ≤ (p.2 - q.2).natAbs := by rw [← Nat.ble_eq, h]; decide
    simp only [h]; omega
  · have hle : (p.1 - q.1).natAbs ≤ (p.2 - q.2).natAbs := Nat.ble_eq.mp h
    simp only [h]; omega

private lemma weight_move (g : Turn) (o p q : Cell) :
    weight (move g o p) (move g o q) = weight p q := by
  obtain ⟨s, x, y⟩ := g
  cases s
  · simp [weight, distanceIndex_eq, move, rotate, signed_delta]
  · simp [weight, distanceIndex_eq, move, rotate, signed_delta, max_comm, min_comm]

private lemma weight_symm (p q : Cell) : weight p q = weight q p := by
  have ax : (p.1 - q.1).natAbs = (q.1 - p.1).natAbs := by
    rw [← Int.natAbs_neg (q.1 - p.1), neg_sub]
  have ay : (p.2 - q.2).natAbs = (q.2 - p.2).natAbs := by
    rw [← Int.natAbs_neg (q.2 - p.2), neg_sub]
  simp only [weight, distanceIndex_eq, ax, ay]

def signatureRaw (a : Shape) : ℕ := ∑ p ∈ a, ∑ q ∈ a, weight p q
def signature (a : Shape) : ℕ := signatureRaw a % 8191

private lemma signatureRaw_move (a : Shape) (g : Turn) (o : Cell) :
    signatureRaw (a.image (move g o)) = signatureRaw a := by
  unfold signatureRaw
  rw [Finset.sum_image (move_injective g o).injOn]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  simp only [weight_move]

private lemma signature_congr {a b : Shape} (h : congruent a b) : signature a = signature b := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move a b).mp h
  simp only [signature, signatureRaw_move]

private lemma signatureRaw_union {a b : Shape} (hd : Disjoint a b) :
    signatureRaw (a ∪ b) = signatureRaw a + signatureRaw b +
      2 * (∑ p ∈ a, ∑ q ∈ b, weight p q) := by
  have he : (∑ p ∈ b, ∑ q ∈ a, weight p q) = ∑ p ∈ a, ∑ q ∈ b, weight p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => weight_symm q p
  simp only [signatureRaw, Finset.sum_union hd, Finset.sum_add_distrib, he]; omega

private lemma foldl_add_sum {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ) :
    xs.foldl (fun x a => x + f a) n = n + (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

private lemma crossWeight_sum {a b : List Cell} (ha : a.Nodup) (hb : b.Nodup) (o : Cell) :
    crossWeight a b o = ∑ p ∈ a.toFinset, ∑ q ∈ b.toFinset, weight p (o + q) := by
  unfold crossWeight
  simp only [foldl_add_sum, zero_add]
  rw [List.sum_toFinset _ ha]
  simp only [List.sum_toFinset _ hb]

private lemma rotate_injective (g : Turn) : Function.Injective (rotate g) := by
  intro u v h; simpa only [rotate_inverse] using congrArg (rotate (inverse g)) h

private lemma crossWeight_move_sum {a : List Cell} (ha : a.Nodup) (g : Turn) (o : Cell) :
    crossWeight a (a.map (rotate g)) o =
      ∑ p ∈ a.toFinset, ∑ q ∈ a.toFinset.image (move g o), weight p q := by
  rw [crossWeight_sum ha (ha.map (rotate_injective g))]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_image (move_injective g o).injOn]
  have hm : (a.map (rotate g)).toFinset = a.toFinset.image (rotate g) := by ext q; simp
  rw [hm, Finset.sum_image (rotate_injective g).injOn]; rfl

private lemma weight_union {a : List Cell} (hn : a.Nodup) (g : Turn) (o : Cell)
    (hd : Disjoint a.toFinset (a.toFinset.image (move g o))) :
    signature (a.toFinset ∪ a.toFinset.image (move g o)) =
      (2 * leftWeight a + 2 * crossWeight a (a.map (rotate g)) o) % 8191 := by
  have hm : leftWeight a = signatureRaw a.toFinset := by
    simp [leftWeight, crossWeight_sum hn hn, signatureRaw]
  unfold signature
  rw [signatureRaw_union hd, signatureRaw_move, ← crossWeight_move_sum hn g o, hm]
  congr 1; omega

private lemma bd0_card : bd0List.toFinset.card = 16 := by decide

private lemma matchesBd0_sound {u : List Cell} (hc : u.toFinset.card = 16)
    (hm : matchesBd0 u = true) : congruent u.toFinset bd0List.toFinset := by
  unfold matchesBd0 at hm
  obtain ⟨g, _, hok⟩ := List.any_eq_true.mp hm
  set o := bd0Anchor - minCell (u.map (rotate g))
  have hsub : u.toFinset.image (move g o) ⊆ bd0List.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpu : p ∈ u := List.mem_toFinset.mp hp
    have hmem := List.all_eq_true.mp hok (rotate g p) (List.mem_map_of_mem hpu)
    rw [List.contains_iff_mem] at hmem
    exact List.mem_toFinset.mpr hmem
  have heq : u.toFinset.image (move g o) = bd0List.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ (move_injective g o), hc, bd0_card])
  exact (congruent_iff_move _ _).mpr ⟨g, o, heq.symm⟩

private lemma testBit_one_shiftLeft (k j : ℕ) :
    Nat.testBit (Nat.shiftLeft 1 k) j = true ↔ j = k := by
  change ((1 : ℕ) <<< k).testBit j = true ↔ j = k
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hkj, h1⟩
    cases hd : j - k with
    | zero => omega
    | succ m => rw [hd] at h1; simp [Nat.testBit_succ] at h1
  · rintro rfl; simp

private lemma cellsMask64_testBit (cs : List NCell) (m k : ℕ) :
    Nat.testBit (cellsMask64 cs m) k = true ↔
      Nat.testBit m k = true ∨ ∃ c ∈ cs, 64 * c.1 + c.2 = k := by
  induction cs generalizing m with
  | nil => simp [cellsMask64]
  | cons c rest ih =>
    rcases c with ⟨x, y⟩
    simp only [cellsMask64, ih, List.mem_cons, exists_eq_or_imp]
    have hlor : Nat.testBit (Nat.lor m (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 x) y))) k = true ↔
        Nat.testBit m k = true ∨ k = 64 * x + y := by
      change (m ||| Nat.shiftLeft 1 (64 * x + y)).testBit k = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]
    rw [hlor]
    constructor
    · rintro ((hm | rfl) | h)
      · exact Or.inl hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · rintro (hm | rfl | h)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h

private lemma boundaryNAux_spec (mA : ℕ) : ∀ (rs : List NCell) (seen : ℕ) (out : List NCell),
    (∀ r ∈ rs, r.2 < 64) →
    (∀ c ∈ out, c.2 < 64) →
    (∀ x y, y < 64 → Nat.testBit seen (64 * x + y) = true → (x, y) ∈ out) →
    (∀ c ∈ (boundaryNAux mA rs (seen, out)).2, c.2 < 64) ∧
    (∀ x y, y < 64 → Nat.testBit (boundaryNAux mA rs (seen, out)).1 (64 * x + y) = true →
      (x, y) ∈ (boundaryNAux mA rs (seen, out)).2) ∧
    (∀ k, Nat.testBit seen k = true → Nat.testBit (boundaryNAux mA rs (seen, out)).1 k = true) ∧
    (∀ r ∈ rs, Nat.testBit mA (64 * r.1 + r.2) = false →
      Nat.testBit (boundaryNAux mA rs (seen, out)).1 (64 * r.1 + r.2) = true)
  | [], seen, out, _, hout, hinv => ⟨hout, hinv, fun _ h => h, fun _ h => by simp at h⟩
  | c :: rest, seen, out, hrs, hout, hinv => by
    have hc_lt : c.2 < 64 := hrs c (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.2 < 64 := fun r hr => hrs r (List.mem_cons_of_mem _ hr)
    simp only [boundaryNAux]
    by_cases hcond : (Nat.testBit mA (Nat.add (Nat.mul 64 c.1) c.2) ||
        Nat.testBit seen (Nat.add (Nat.mul 64 c.1) c.2)) = true
    · rw [if_pos hcond]
      obtain ⟨h1, h2, h3, h4⟩ := boundaryNAux_spec mA rest seen out hrest hout hinv
      refine ⟨h1, h2, h3, fun r hr hma => ?_⟩
      rcases List.mem_cons.mp hr with hrc | hr'
      · rw [hrc] at hma ⊢
        have hseen_c : Nat.testBit seen (64 * c.1 + c.2) = true := by
          change (Nat.testBit mA (64 * c.1 + c.2) || Nat.testBit seen (64 * c.1 + c.2)) = true at hcond
          rw [hma, Bool.false_or] at hcond; exact hcond
        exact h3 _ hseen_c
      · exact h4 r hr' hma
    · rw [if_neg hcond]
      set seen1 := Nat.lor seen (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 c.1) c.2))
      have hout1 : ∀ d ∈ c :: out, d.2 < 64 := by
        intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
        · exact hc_lt
        · exact hout d hd'
      have hinv1 : ∀ x y, y < 64 → Nat.testBit seen1 (64 * x + y) = true → (x, y) ∈ c :: out := by
        intro x y hy hb
        change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit (64 * x + y) = true at hb
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft] at hb
        rcases hb with hs | heq
        · exact List.mem_cons_of_mem _ (hinv x y hy hs)
        · have hx : x = c.1 := by omega
          have hy' : y = c.2 := by omega
          subst hx; subst hy'; exact List.mem_cons_self ..
      obtain ⟨h1, h2, h3, h4⟩ := boundaryNAux_spec mA rest seen1 (c :: out) hrest hout1 hinv1
      refine ⟨h1, h2, fun k hk => h3 k ?_, fun r hr hma => ?_⟩
      · change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit k = true
        rw [Nat.testBit_or, hk, Bool.true_or]
      · rcases List.mem_cons.mp hr with hrc | hr'
        · rw [hrc]
          apply h3
          change (seen ||| Nat.shiftLeft 1 (64 * c.1 + c.2)).testBit (64 * c.1 + c.2) = true
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inr rfl
        · exact h4 r hr' hma

private lemma innerOffsets_sound (P : ℕ → ℕ → Bool) (nx ny : ℕ) (hny : ny < 64) :
    ∀ (qs : List NCell) (seen seen1 : ℕ),
      (∀ ox oy, oy < 64 → Nat.testBit seen (64 * ox + oy) = true → P ox oy = true) →
      innerOffsets P nx ny qs seen = some seen1 →
      (∀ ox oy, oy < 64 → Nat.testBit seen1 (64 * ox + oy) = true → P ox oy = true) ∧
      (∀ q ∈ qs, P (Nat.sub nx q.1) (Nat.sub ny q.2) = true)
  | [], seen, seen1, hinv, h => by
    simp only [innerOffsets, Option.some.injEq] at h; subst h
    exact ⟨hinv, fun _ hm => by simp at hm⟩
  | (qx, qy) :: rest, seen, seen1, hinv, h => by
    simp only [innerOffsets] at h
    set ox := Nat.sub nx qx
    set oy := Nat.sub ny qy
    have hoy : oy < 64 := by change ny - qy < 64; omega
    by_cases hseen : Nat.testBit seen (Nat.add (Nat.mul 64 ox) oy) = true
    · rw [if_pos hseen] at h
      obtain ⟨hinv1, hrest⟩ := innerOffsets_sound P nx ny hny rest seen seen1 hinv h
      refine ⟨hinv1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hinv ox oy hoy hseen
      · exact hrest q hq'
    · rw [if_neg hseen] at h
      by_cases hP : P ox oy = true
      · rw [if_pos hP] at h
        set seen' := Nat.lor seen (Nat.shiftLeft 1 (Nat.add (Nat.mul 64 ox) oy))
        have hinv' : ∀ ox' oy', oy' < 64 → Nat.testBit seen' (64 * ox' + oy') = true → P ox' oy' = true := by
          intro ox' oy' hoy' hb
          change (seen ||| Nat.shiftLeft 1 (64 * ox + oy)).testBit (64 * ox' + oy') = true at hb
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft] at hb
          rcases hb with hs | heq
          · exact hinv ox' oy' hoy' hs
          · have hx : ox' = ox := by omega
            have hy : oy' = oy := by omega
            subst hx; subst hy; exact hP
        obtain ⟨hinv1, hrest⟩ := innerOffsets_sound P nx ny hny rest seen' seen1 hinv' h
        refine ⟨hinv1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hP
        · exact hrest q hq'
      · rw [if_neg hP] at h; simp at h

private lemma outerOffsets_sound (P : ℕ → ℕ → Bool) (bN : List NCell) :
    ∀ (bnd : List NCell) (seen : ℕ),
      (∀ nb ∈ bnd, nb.2 < 64) →
      (∀ ox oy, oy < 64 → Nat.testBit seen (64 * ox + oy) = true → P ox oy = true) →
      outerOffsets P bN bnd seen = true →
      ∀ nb ∈ bnd, ∀ q ∈ bN, P (Nat.sub nb.1 q.1) (Nat.sub nb.2 q.2) = true
  | [], _, _, _, _ => fun _ h => by simp at h
  | (nx, ny) :: rest, seen, hbnd, hinv, h => by
    simp only [outerOffsets] at h
    cases hres : innerOffsets P nx ny bN seen with
    | none => rw [hres] at h; simp at h
    | some seen1 =>
      rw [hres] at h
      have hny : ny < 64 := hbnd (nx, ny) (List.mem_cons_self ..)
      obtain ⟨hinv1, hcur⟩ := innerOffsets_sound P nx ny hny bN seen seen1 hinv hres
      have hrest := outerOffsets_sound P bN rest seen1 (fun nb hnb => hbnd nb (List.mem_cons_of_mem _ hnb)) hinv1 h
      intro nb hnb q hq
      rcases List.mem_cons.mp hnb with rfl | hnb'
      · exact hcur q hq
      · exact hrest nb hnb' q hq

private lemma weightN_eq (p q : Cell) (px py qx qy : ℕ)
    (hpx : (px : ℤ) = p.1 + 16) (hpy : (py : ℤ) = p.2 + 16)
    (hqx : (qx : ℤ) = q.1 + 16) (hqy : (qy : ℤ) = q.2 + 16) :
    weightN px py qx qy = weight p q := by
  unfold weightN weight
  rw [distanceIndex_eq]
  have hdx : Nat.add (Nat.sub px qx) (Nat.sub qx px) = (p.1 - q.1).natAbs := by
    change (px - qx) + (qx - px) = (p.1 - q.1).natAbs; omega
  have hdy : Nat.add (Nat.sub py qy) (Nat.sub qy py) = (p.2 - q.2).natAbs := by
    change (py - qy) + (qy - py) = (p.2 - q.2).natAbs; omega
  have hidx : Nat.add (Nat.add (Nat.mul 15 (Nat.add (Nat.add (Nat.sub px qx) (Nat.sub qx px))
      (Nat.sub (Nat.add (Nat.sub py qy) (Nat.sub qy py)) (Nat.add (Nat.sub px qx) (Nat.sub qx px)))))
      (Nat.add (Nat.sub px qx) (Nat.sub qx px))) (Nat.add (Nat.sub py qy) (Nat.sub qy py)) =
      16 * max (p.1 - q.1).natAbs (p.2 - q.2).natAbs + min (p.1 - q.1).natAbs (p.2 - q.2).natAbs := by
    rw [hdx, hdy]
    change 15 * ((p.1 - q.1).natAbs + ((p.2 - q.2).natAbs - (p.1 - q.1).natAbs)) +
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = _
    omega
  exact congrArg (fun i => (weightCode >>> (13 * i)) &&& 8191) hidx

private lemma cwInner_eq (px py ox oy : ℕ) (b : List NCell) (acc : ℕ) :
    cwInner px py ox oy b acc = acc + (b.map fun q => weightN px py (ox + q.1) (oy + q.2)).sum := by
  induction b generalizing acc with
  | nil => simp [cwInner]
  | cons q rest ih =>
    rcases q with ⟨qx, qy⟩
    simp only [cwInner, List.map_cons, List.sum_cons, ih]
    change acc + weightN px py (ox + qx) (oy + qy) + _ = _
    omega

private lemma cwOuter_eq (b : List NCell) (ox oy : ℕ) (a : List NCell) (acc : ℕ) :
    cwOuter b ox oy a acc =
      acc + (a.map fun p => (b.map fun q => weightN p.1 p.2 (ox + q.1) (oy + q.2)).sum).sum := by
  induction a generalizing acc with
  | nil => simp [cwOuter]
  | cons p rest ih =>
    rcases p with ⟨px, py⟩
    simp only [cwOuter, cwInner_eq, List.map_cons, List.sum_cons, ih]
    omega

private lemma rotate_bounds (g : Turn) (c : Cell) (h : 0 ≤ c.1 ∧ c.1 ≤ 7 ∧ 0 ≤ c.2 ∧ c.2 ≤ 7) :
    -7 ≤ (rotate g c).1 ∧ (rotate g c).1 ≤ 7 ∧ -7 ≤ (rotate g c).2 ∧ (rotate g c).2 ≤ 7 := by
  rcases g with ⟨s, x, y⟩
  cases s <;> cases x <;> cases y <;> simp [rotate, sign] <;> omega

private lemma factorCheck_sound {a : List Cell} {mass mask : ℕ}
    (check : factorCheck a mass mask = true)
    (board : Shape) (hpoly : polyomino board) (hcard : board.card = 16)
    (htiles : tiles a.toFinset board) :
    mask.testBit (signature board) = true ∧
      (signature board = 2923 → congruent board bd0List.toFinset) := by
  unfold factorCheck at check
  simp only [Bool.and_eq_true, Nat.beq_eq] at check
  obtain ⟨⟨⟨⟨hnodup_b, hbox_b⟩, hlen⟩, hmass⟩, hall⟩ := check
  have hnodup : a.Nodup := (isNodup_iff a).mp hnodup_b
  have hbox : ∀ c ∈ a, 0 ≤ c.1 ∧ c.1 ≤ 7 ∧ 0 ≤ c.2 ∧ c.2 ≤ 7 := by
    intro c hc
    have h := List.all_eq_true.mp hbox_b c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hacard : a.toFinset.card = 8 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  obtain ⟨parts, hne, hcov, hsame, hdisj⟩ := htiles
  have hp2 : parts.card = 2 := by
    have := parts_card hcov hsame hdisj; rw [hcard, hacard] at this; omega
  obtain ⟨p1, p2, hp12, rfl⟩ := Finset.card_eq_two.mp hp2
  have hp1_congr : congruent a.toFinset p1 := hsame p1 (by simp)
  have hp2_congr : congruent a.toFinset p2 := hsame p2 (by simp)
  have hdisj12 : Disjoint p1 p2 := hdisj p1 (by simp) p2 (by simp) hp12
  have hunion : p1 ∪ p2 = board := by simpa using hcov
  obtain ⟨g1, o1, hp1_eq⟩ := (congruent_iff_move p1 a.toFinset).mp (congruent_symm hp1_congr)
  set board' := board.image (move g1 o1)
  have hcongr_b : congruent board board' := (congruent_iff_move _ _).mpr ⟨g1, o1, rfl⟩
  have hpoly' : polyomino board' := polyomino_image hpoly g1 o1
  set p2' := p2.image (move g1 o1)
  have hp2'_congr : congruent a.toFinset p2' :=
    congruent_trans hp2_congr ((congruent_iff_move _ _).mpr ⟨g1, o1, rfl⟩)
  obtain ⟨g, o, hp2'_eq⟩ := (congruent_iff_move a.toFinset p2').mp hp2'_congr
  have hdisj' : Disjoint a.toFinset (a.toFinset.image (move g o)) := by
    rw [← hp2'_eq, hp1_eq]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx2
    obtain rfl := move_injective g1 o1 he.symm
    exact Finset.disjoint_left.mp hdisj12 hu hv
  have hb'_eq : board' = a.toFinset ∪ a.toFinset.image (move g o) := by
    rw [← hp2'_eq, hp1_eq]
    dsimp only [board', p2']
    rw [← Finset.image_union, hunion]
  have hne_sub : a.toFinset ≠ board' := by
    intro heq
    have hc1 := congrArg Finset.card heq
    rw [hacard, Finset.card_image_of_injective _ (move_injective g1 o1), hcard] at hc1
    omega
  have hane : a.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hqa, hadj⟩ := connected_cross hpoly' hane (by rw [hb'_eq]; exact subset_union_left) hne_sub
  have hq2 : q ∈ a.toFinset.image (move g o) := by
    rw [hb'_eq, Finset.mem_union] at hq; exact hq.resolve_left hqa
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq2
  set aN := a.map toNatCell
  set mA := cellsMask64 aN 0
  set bndA := boundaryN aN mA
  set bN := a.map fun c => toNatCell0 (rotate g c)
  set mB := cellsMask64 bN 0
  have haN_bnd : ∀ c ∈ a, (toNatCell c).1 ≤ 23 ∧ 16 ≤ (toNatCell c).1 ∧
      (toNatCell c).2 ≤ 23 ∧ 16 ≤ (toNatCell c).2 ∧
      ((toNatCell c).1 : ℤ) = c.1 + 16 ∧ ((toNatCell c).2 : ℤ) = c.2 + 16 := by
    intro c hc; have hb := hbox c hc; simp only [toNatCell]; omega
  have hbN_bnd : ∀ c ∈ a, (toNatCell0 (rotate g c)).1 ≤ 15 ∧ 1 ≤ (toNatCell0 (rotate g c)).1 ∧
      (toNatCell0 (rotate g c)).2 ≤ 15 ∧ 1 ≤ (toNatCell0 (rotate g c)).2 ∧
      ((toNatCell0 (rotate g c)).1 : ℤ) = (rotate g c).1 + 8 ∧
      ((toNatCell0 (rotate g c)).2 : ℤ) = (rotate g c).2 + 8 := by
    intro c hc; have hb := rotate_bounds g c (hbox c hc); simp only [toNatCell0]; omega
  have hraw_lt : ∀ r ∈ rawNbrs aN, r.2 < 64 := by
    intro r hr
    unfold rawNbrs at hr
    obtain ⟨cN, hcN, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcN
    have hb := haN_bnd c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · omega
    · omega
    · change (toNatCell c).2 + 1 < 64; omega
    · change (toNatCell c).2 - 1 < 64; omega
  have hspec := boundaryNAux_spec mA (rawNbrs aN) 0 [] hraw_lt (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
  have hbnd_lt : ∀ nb ∈ bndA, nb.2 < 64 := hspec.1
  set qN := toNatCell (move g o u)
  have hp_mem : p ∈ a := List.mem_toFinset.mp hp
  have hu_mem : u ∈ a := List.mem_toFinset.mp hu
  have hq_box : -1 ≤ (move g o u).1 ∧ (move g o u).1 ≤ 8 ∧ -1 ≤ (move g o u).2 ∧ (move g o u).2 ≤ 8 := by
    have hpb := hbox p hp_mem
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ <;> omega
  have hqN_bnd : 15 ≤ qN.1 ∧ qN.1 ≤ 24 ∧ 15 ≤ qN.2 ∧ qN.2 ≤ 24 ∧
      (qN.1 : ℤ) = (move g o u).1 + 16 ∧ (qN.2 : ℤ) = (move g o u).2 + 16 := by
    simp only [qN, toNatCell]; omega
  have hqN_raw : qN ∈ rawNbrs aN := by
    unfold rawNbrs
    rw [List.mem_flatMap]
    refine ⟨toNatCell p, List.mem_map_of_mem hp_mem, ?_⟩
    have hpb := haN_bnd p hp_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · right; right; left; ext
      · omega
      · change qN.2 = (toNatCell p).2 + 1; omega
    · right; right; right; ext
      · omega
      · change qN.2 = (toNatCell p).2 - 1; omega
    · left; ext
      · change qN.1 = (toNatCell p).1 + 1; omega
      · omega
    · right; left; ext
      · change qN.1 = (toNatCell p).1 - 1; omega
      · omega
  have hqN_notmA : Nat.testBit mA (64 * qN.1 + qN.2) = false := by
    by_contra h
    have ht : Nat.testBit mA (64 * qN.1 + qN.2) = true := by cases hm : Nat.testBit mA (64 * qN.1 + qN.2) <;> simp_all
    rw [cellsMask64_testBit] at ht
    rcases ht with hz | ⟨cN, hcN, heq⟩
    · simp at hz
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcN
      have hcb := haN_bnd c hc
      have h1 : (toNatCell c).1 = qN.1 := by omega
      have h2 : (toNatCell c).2 = qN.2 := by omega
      have hceq : c = move g o u := by ext <;> omega
      exact hqa (hceq ▸ List.mem_toFinset.mpr hc)
  have hqN_bndA : qN ∈ bndA := hspec.2.1 qN.1 qN.2 (by omega) (hspec.2.2.2 qN hqN_raw hqN_notmA)
  set uN := toNatCell0 (rotate g u)
  have huN_bN : uN ∈ bN := List.mem_map_of_mem hu_mem
  have huN_bnd : uN.1 ≤ 15 ∧ 1 ≤ uN.1 ∧ uN.2 ≤ 15 ∧ 1 ≤ uN.2 ∧
      (uN.1 : ℤ) = (rotate g u).1 + 8 ∧ (uN.2 : ℤ) = (rotate g u).2 + 8 := hbN_bnd u hu_mem
  set ox := Nat.sub qN.1 uN.1
  set oy := Nat.sub qN.2 uN.2
  have hox_eq : (ox : ℤ) = o.1 + 8 ∧ ox ≤ 23 := by
    change ((qN.1 - uN.1 : ℕ) : ℤ) = o.1 + 8 ∧ qN.1 - uN.1 ≤ 23
    have hmv : (move g o u).1 = o.1 + (rotate g u).1 := rfl
    omega
  have hoy_eq : (oy : ℤ) = o.2 + 8 ∧ oy ≤ 23 := by
    change ((qN.2 - uN.2 : ℕ) : ℤ) = o.2 + 8 ∧ qN.2 - uN.2 ≤ 23
    have hmv : (move g o u).2 = o.2 + (rotate g u).2 := rfl
    omega
  have horb := List.all_eq_true.mp hall g (turns_complete g)
  unfold orbitCheck at horb
  have hplaced := outerOffsets_sound _ bN bndA 0 hbnd_lt (fun _ _ _ h => by simp at h) horb qN hqN_bndA uN huN_bN
  have hdisj_mask : Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.zero_testBit]
    by_contra h
    have ht : Nat.testBit (Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy))) k = true := by
      cases hb : Nat.testBit (Nat.land mA (Nat.shiftLeft mB (Nat.add (Nat.mul 64 ox) oy))) k <;> simp_all
    change (mA &&& (mB <<< (64 * ox + oy))).testBit k = true at ht
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hmA, hle, hmB⟩ := ht
    rw [cellsMask64_testBit] at hmA hmB
    rcases hmA with hz | ⟨c1N, hc1N, heq1⟩
    · simp at hz
    · rcases hmB with hz | ⟨c2N, hc2N, heq2⟩
      · simp at hz
      · obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc1N
        obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hc2N
        have h1b := haN_bnd c1 hc1
        have h2b := hbN_bnd c2 hc2
        have hx : (toNatCell c1).1 = ox + (toNatCell0 (rotate g c2)).1 := by omega
        have hy : (toNatCell c1).2 = oy + (toNatCell0 (rotate g c2)).2 := by omega
        have hce : c1 = move g o c2 := by
          ext
          · change c1.1 = o.1 + (rotate g c2).1; omega
          · change c1.2 = o.2 + (rotate g c2).2; omega
        exact Finset.disjoint_left.mp hdisj' (List.mem_toFinset.mpr hc1)
          (hce ▸ Finset.mem_image.mpr ⟨c2, List.mem_toFinset.mpr hc2, rfl⟩)
  change checkPlaced a aN bN mA mB mass mask g ox oy = true at hplaced
  unfold checkPlaced at hplaced
  dsimp only at hplaced
  rw [hdisj_mask, Nat.beq_refl, if_pos rfl, Bool.and_eq_true] at hplaced
  have hcw : crossWeightN aN bN ox oy = crossWeight a (a.map (rotate g)) o := by
    unfold crossWeightN crossWeight
    rw [cwOuter_eq, zero_add]
    simp only [foldl_add_sum, zero_add, aN, bN, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c1 hc1
    simp only [Function.comp_apply]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c2 hc2
    simp only [Function.comp_apply]
    have h1b := haN_bnd c1 hc1
    have h2b := hbN_bnd c2 hc2
    exact weightN_eq c1 (o + rotate g c2) _ _ _ _ h1b.2.2.2.2.1 h1b.2.2.2.2.2
      (by change ((ox + (toNatCell0 (rotate g c2)).1 : ℕ) : ℤ) = o.1 + (rotate g c2).1 + 16; omega)
      (by change ((oy + (toNatCell0 (rotate g c2)).2 : ℕ) : ℤ) = o.2 + (rotate g c2).2 + 16; omega)
  have hsig_eq : signature board =
      Nat.mod (Nat.add (Nat.mul 2 mass) (Nat.mul 2 (crossWeightN aN bN ox oy))) 8191 := by
    rw [signature_congr hcongr_b, hb'_eq, weight_union hnodup g o hdisj', hmass, hcw]; rfl
  refine ⟨by rw [hsig_eq]; exact hplaced.1, fun h2923 => ?_⟩
  have hor2 := hplaced.2
  rw [← hsig_eq, h2923] at hor2
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at hor2
  have hfn_eq : (fun q : Cell => ((ox : ℤ) - 8 + q.1, (oy : ℤ) - 8 + q.2)) = (o + ·) := by
    funext q; ext <;> simp [hox_eq.1, hoy_eq.1]
  rw [hfn_eq] at hor2
  have hlist_toFinset : (a ++ (a.map (rotate g)).map (o + ·)).toFinset = board' := by
    rw [hb'_eq]
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨rotate g z, ⟨z, hz, rfl⟩, rfl⟩
  have hcard_u : (a ++ (a.map (rotate g)).map (o + ·)).toFinset.card = 16 := by
    rw [hlist_toFinset, Finset.card_image_of_injective _ (move_injective g1 o1), hcard]
  have hmb := matchesBd0_sound hcard_u hor2
  rw [hlist_toFinset] at hmb
  exact congruent_trans hcongr_b hmb

-- Tally soundness: if >= k masks have bit h set, then (tally13 masks)[k - 1] has bit h set
private lemma advanceCounts_length (old : List ℕ) (mask : ℕ) (h : old.length = 13) :
    (advanceCounts old mask).length = 13 := by
  cases old with
  | nil => simp at h
  | cons x xs =>
    simp only [advanceCounts, List.length_cons, List.headD_cons, List.tail_cons, List.length_zipWith]
    simp only [List.length_cons] at h
    omega

private lemma tally13_length (ms : List ℕ) : (tally13 ms).length = 13 := by
  induction ms with
  | nil => rfl
  | cons m rest ih => exact advanceCounts_length _ m ih

private lemma tally13_bit (h : ℕ) : ∀ (ms : List ℕ) (k : ℕ), k < 13 →
    (ms.countP (fun m => m.testBit h) ≥ k + 1 ↔ ((tally13 ms).getD k 0).testBit h = true)
  | [], k, hk => by
    simp only [tally13, List.countP_nil]
    have hg : (List.replicate 13 0).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_replicate]
    rw [hg]; simp
  | m :: rest, k, hk => by
    have hlen := tally13_length rest
    have hprev := tally13_bit h rest
    cases k with
    | zero =>
      simp only [tally13, advanceCounts, List.countP_cons]
      cases ht : tally13 rest with
      | nil => rw [ht] at hlen; simp at hlen
      | cons t0 ts =>
        simp only [List.headD_cons, List.getD_cons_zero, Nat.testBit_or, Bool.or_eq_true]
        have h0 := hprev 0 (by omega)
        rw [ht] at h0; simp only [List.getD_cons_zero] at h0
        cases hm : m.testBit h
        · simp [← h0]
        · simp
    | succ k' =>
      simp only [tally13, advanceCounts, List.countP_cons]
      cases ht : tally13 rest with
      | nil => rw [ht] at hlen; simp at hlen
      | cons t0 ts =>
        have hts_len : ts.length = 12 := by rw [ht] at hlen; simp at hlen; omega
        have hk'_lt : k' < ts.length := by omega
        have hk'_lt2 : k' < (t0 :: ts).length := by simp; omega
        simp only [List.tail_cons, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [List.length_zipWith]; omega),
          Option.getD_some, List.getElem_zipWith]
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
        have hhi := hprev (k' + 1) (by omega)
        have hlo := hprev k' (by omega)
        rw [ht] at hhi hlo
        have hget_hi : (t0 :: ts).getD (k' + 1) 0 = ts[k'] := by
          rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'_lt, Option.getD_some]
        have hget_lo : (t0 :: ts).getD k' 0 = (t0 :: ts)[k'] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'_lt2, Option.getD_some]
        rw [hget_hi] at hhi; rw [hget_lo] at hlo
        cases hm : m.testBit h
        · simp only [Bool.false_eq_true, and_false, or_false, ← hhi]; simp
        · simp only [and_true, ← hhi, ← hlo]; simp; omega

-- Checkerboard parity rules out domino tiling of bd0
private def isEvenCell (p : Cell) : Bool := decide ((p.1 + p.2) % 2 = 0)

private lemma isEvenCell_rotate (g : Turn) (p : Cell) : isEvenCell (rotate g p) = isEvenCell p := by
  obtain ⟨s, x, y⟩ := g; obtain ⟨a, b⟩ := p
  cases s <;> cases x <;> cases y <;> simp [isEvenCell, rotate, sign] <;> omega

private lemma isEvenCell_move (g : Turn) (o p : Cell) :
    isEvenCell (move g o p) = (isEvenCell o == isEvenCell p) := by
  have hr := isEvenCell_rotate g p
  unfold move isEvenCell at *
  obtain ⟨ox, oy⟩ := o
  obtain ⟨px, py⟩ := p
  rcases hrp : rotate g (px, py) with ⟨rx, ry⟩
  rw [hrp] at hr
  simp only [Prod.fst_add, Prod.snd_add] at *
  by_cases h1 : (ox + oy) % 2 = 0 <;> by_cases h2 : (px + py) % 2 = 0
  · simp only [h2, decide_true] at hr
    have hr' : (rx + ry) % 2 = 0 := of_decide_eq_true hr
    simp only [h1, h2, decide_true, beq_self_eq_true, decide_eq_true_eq]; omega
  · simp only [h2, decide_false] at hr
    have hr' : (rx + ry) % 2 ≠ 0 := of_decide_eq_false hr
    simp only [h1, h2, decide_true, decide_false, Bool.true_beq, decide_eq_false_iff_not]; omega
  · simp only [h2, decide_true] at hr
    have hr' : (rx + ry) % 2 = 0 := of_decide_eq_true hr
    simp only [h1, h2, decide_false, decide_true, Bool.false_beq, Bool.not_true, decide_eq_false_iff_not]; omega
  · simp only [h2, decide_false] at hr
    have hr' : (rx + ry) % 2 ≠ 0 := of_decide_eq_false hr
    simp only [h1, h2, decide_false, beq_self_eq_true, decide_eq_true_eq]; omega

private lemma domino_balanced {p : Shape} (hp : congruent dominoList.toFinset p) :
    (p.filter (fun c => isEvenCell c = true)).card = (p.filter (fun c => isEvenCell c = false)).card := by
  obtain ⟨g, o, rfl⟩ := (congruent_iff_move _ _).mp hp
  have h1 : dominoList.toFinset = {(0, 0), (0, 1)} := by decide
  rw [h1, Finset.image_insert, Finset.image_singleton]
  have hne : move g o (0, 0) ≠ move g o (0, 1) := fun h => by
    have := move_injective g o h; simp at this
  have he0 : isEvenCell (0, 0) = true := by decide
  have he1 : isEvenCell (0, 1) = false := by decide
  have hm0 := isEvenCell_move g o (0, 0)
  have hm1 := isEvenCell_move g o (0, 1)
  rw [he0] at hm0; rw [he1] at hm1
  cases ho : isEvenCell o <;> rw [ho] at hm0 hm1 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hm0, hm1]

private lemma tiles_domino_balanced {s : Shape} (h : tiles dominoList.toFinset s) :
    (s.filter (fun c => isEvenCell c = true)).card = (s.filter (fun c => isEvenCell c = false)).card := by
  obtain ⟨parts, _, hcov, hs, hdisj⟩ := h
  rw [← hcov]
  change ((parts.biUnion fun p => p).filter _).card = ((parts.biUnion fun p => p).filter _).card
  rw [Finset.filter_biUnion, Finset.filter_biUnion,
    Finset.card_biUnion (fun p hp q hq hne => (hdisj p hp q hq hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_biUnion (fun p hp q hq hne => (hdisj p hp q hq hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  exact Finset.sum_congr rfl fun p hp => domino_balanced (hs p hp)

private lemma bd0_not_domino : ¬ tiles dominoList.toFinset bd0List.toFinset := by
  intro h
  have hb := tiles_domino_balanced h
  have hne : (bd0List.toFinset.filter (fun c => isEvenCell c = true)).card ≠
      (bd0List.toFinset.filter (fun c => isEvenCell c = false)).card := by decide
  exact hne hb

-- Exhaustive T4-tiling check for bd0
def t4Orients : List (List Cell) := (turns.map fun g => t4List.map (rotate g)).eraseDups

def canTileT : ℕ → List Cell → Bool
  | 0, rem => rem.isEmpty
  | _ + 1, [] => true
  | fuel + 1, p :: rest =>
    let rem := p :: rest
    t4Orients.any fun t =>
      t.any fun c =>
        let placed := t.map fun q => p + q - c
        placed.all (fun x => rem.contains x) &&
          canTileT fuel (rem.filter fun x => !placed.contains x)

private lemma canTileT_bd0 : canTileT 5 bd0List = false := by decide +kernel

private lemma canTileT_sound : ∀ (fuel : ℕ) (rem : List Cell) (parts : Finset Shape),
    parts.card ≤ fuel →
    parts.biUnion id = rem.toFinset →
    (∀ p ∈ parts, congruent t4List.toFinset p) →
    (∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) →
    canTileT fuel rem = true
  | 0, rem, parts, hle, hcov, _, _ => by
    have hp0 : parts = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hp0; simp only [Finset.biUnion_empty] at hcov
    cases rem with
    | nil => rfl
    | cons x xs =>
      have : x ∈ (x :: xs).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
      rw [← hcov] at this; simp at this
  | _fuel + 1, [], _, _, _, _, _ => rfl
  | fuel + 1, p :: rest, parts, hle, hcov, hsame, hdisj => by
    simp only [canTileT]
    have hp_mem : p ∈ parts.biUnion id := by rw [hcov]; exact List.mem_toFinset.mpr (List.mem_cons_self ..)
    obtain ⟨q, hq_parts, hp_q⟩ := Finset.mem_biUnion.mp hp_mem
    obtain ⟨g, o, rfl⟩ := (congruent_iff_move t4List.toFinset q).mp (hsame q hq_parts)
    obtain ⟨u, hu, hpu⟩ := Finset.mem_image.mp hp_q
    set t := t4List.map (rotate g)
    have ht_mem : t ∈ t4Orients := List.mem_eraseDups.mpr (List.mem_map_of_mem (turns_complete g))
    have hc_mem : rotate g u ∈ t := List.mem_map_of_mem (List.mem_toFinset.mp hu)
    rw [List.any_eq_true]
    refine ⟨t, ht_mem, List.any_eq_true.mpr ⟨rotate g u, hc_mem, ?_⟩⟩
    set placed := t.map fun z => p + z - rotate g u
    have hplaced_eq : placed.toFinset = t4List.toFinset.image (move g o) := by
      ext x
      simp only [placed, t, List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        rw [← hpu]; dsimp [move]; ext <;> simp <;> ring
      · rintro ⟨v, hv, rfl⟩
        refine ⟨rotate g v, ⟨v, hv, rfl⟩, ?_⟩
        rw [← hpu]; dsimp [move]; ext <;> simp <;> ring
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun x hx => ?_, ?_⟩
    · rw [List.contains_iff_mem, ← List.mem_toFinset, ← hcov]
      exact Finset.mem_biUnion.mpr ⟨_, hq_parts, hplaced_eq ▸ List.mem_toFinset.mpr hx⟩
    · apply canTileT_sound fuel _ (parts.erase (t4List.toFinset.image (move g o)))
      · have := Finset.card_erase_lt_of_mem hq_parts; omega
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, List.mem_toFinset,
          List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        constructor
        · rintro ⟨r, ⟨hrne, hrp⟩, hxr⟩
          refine ⟨by rw [← List.mem_toFinset, ← hcov]; exact Finset.mem_biUnion.mpr ⟨r, hrp, hxr⟩, ?_⟩
          intro hxp
          have hxq : x ∈ t4List.toFinset.image (move g o) := hplaced_eq ▸ List.mem_toFinset.mpr hxp
          exact Finset.disjoint_left.mp (hdisj r hrp _ hq_parts hrne) hxr hxq
        · rintro ⟨hxrem, hxnot⟩
          have hxbi : x ∈ parts.biUnion id := hcov.symm ▸ List.mem_toFinset.mpr hxrem
          obtain ⟨r, hrp, hxr⟩ := Finset.mem_biUnion.mp hxbi
          refine ⟨r, ⟨?_, hrp⟩, hxr⟩
          rintro rfl
          exact hxnot (List.mem_toFinset.mp (hplaced_eq.symm ▸ hxr))
      · intro r hr; exact hsame r (Finset.mem_of_mem_erase hr)
      · intro r1 hr1 r2 hr2 hne
        exact hdisj r1 (Finset.mem_of_mem_erase hr1) r2 (Finset.mem_of_mem_erase hr2) hne

private lemma bd0_not_t4 : ¬ tiles t4List.toFinset bd0List.toFinset := by
  intro ⟨parts, _, hcov, hsame, hdisj⟩
  have hcard : bd0List.toFinset.card = 16 := bd0_card
  have ht4c : t4List.toFinset.card = 4 := by decide
  have hp4 : parts.card = 4 := by
    have := parts_card hcov hsame hdisj; rw [hcard, ht4c] at this; omega
  have htrue := canTileT_sound 5 bd0List parts (by omega) hcov hsame hdisj
  rw [canTileT_bd0] at htrue; exact Bool.false_ne_true htrue

-- Growth-tree completeness for polyominoes up to size 8
structure Step where
  cell : Cell
  turn : Turn
  offset : Cell
  target : ℕ

structure GrowthEntry where
  shape : List Cell
  steps : List Step

def boundaryCells (a : List Cell) : List Cell :=
  ((a.flatMap neighbors).filter fun c => !a.contains c).eraseDups

def stepCheck (targets : List (List Cell)) (a : List Cell) (st : Step) : Bool :=
  match targets[st.target]? with
  | none => false
  | some t =>
    let img := (st.cell :: a).map (move st.turn st.offset)
    t.all (fun x => img.contains x) && img.all (fun x => t.contains x)

def growthEntryCheck (targets : List (List Cell)) (e : GrowthEntry) : Bool :=
  (boundaryCells e.shape).all (fun c => e.steps.any fun st => st.cell == c) &&
    e.steps.all (stepCheck targets e.shape)

def PartialCover (s : Shape) (cat : List (List Cell)) (k : ℕ) : Prop :=
  ∃ (a : Shape) (c : List Cell), a ⊆ s ∧ a.card = k ∧ c ∈ cat ∧ congruent a c.toFinset

private lemma partial_singleton {s : Shape} (hs : polyomino s) :
    PartialCover s [[(0, 0)]] 1 := by
  obtain ⟨p, hp⟩ := hs.1
  refine ⟨{p}, [(0, 0)], Finset.singleton_subset_iff.mpr hp, Finset.card_singleton p, by simp, ?_⟩
  refine (congruent_iff_move _ _).mpr ⟨(false, false, false), -p, ?_⟩
  ext ⟨x, y⟩; simp [move, rotate, sign]

private lemma grow_partial {s : Shape} {cur : List GrowthEntry} {nxt : List (List Cell)} {k : ℕ}
    (hs : polyomino s) (hk : 0 < k) (hks : k < s.card)
    (hok : cur.all (growthEntryCheck nxt) = true)
    (hcov : PartialCover s (cur.map GrowthEntry.shape) k) :
    PartialCover s nxt (k + 1) := by
  obtain ⟨a, c, hsub, hacard, hc_mem, hcongr⟩ := hcov
  obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hc_mem
  have he_ok := List.all_eq_true.mp hok e he_mem
  unfold growthEntryCheck at he_ok
  rw [Bool.and_eq_true] at he_ok
  have hne : a ≠ s := fun h => by subst h; omega
  obtain ⟨p, hp, q, hq, hqa, hadj⟩ := connected_cross hs (Finset.card_pos.mp (by omega)) hsub hne
  obtain ⟨g, o, hce⟩ := (congruent_iff_move a e.shape.toFinset).mp hcongr
  set q' := move g o q
  have hq'_not : q' ∉ e.shape := by
    intro hmem
    have : q' ∈ a.image (move g o) := hce ▸ List.mem_toFinset.mpr hmem
    obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp this
    obtain rfl := move_injective g o huq
    exact hqa hu
  have hp'_mem : move g o p ∈ e.shape := List.mem_toFinset.mp (hce ▸ Finset.mem_image_of_mem _ hp)
  have hq'_bd : q' ∈ boundaryCells e.shape := by
    unfold boundaryCells
    rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨move g o p, hp'_mem, (neighbors_iff _ _).mpr ((move_adjacent g o p q).mpr hadj)⟩, ?_⟩
    simp [hq'_not]
  obtain ⟨st, hst_mem, hst_cell⟩ := List.any_eq_true.mp (List.all_eq_true.mp he_ok.1 q' hq'_bd)
  have hcell_eq : st.cell = q' := beq_iff_eq.mp hst_cell
  have hst_ok := List.all_eq_true.mp he_ok.2 st hst_mem
  unfold stepCheck at hst_ok
  cases hget : nxt[st.target]? with
  | none => rw [hget] at hst_ok; simp at hst_ok
  | some t =>
    rw [hget] at hst_ok
    rw [Bool.and_eq_true] at hst_ok
    have ht_mem : t ∈ nxt := List.mem_of_getElem? hget
    have himg_eq : (insert q' e.shape.toFinset).image (move st.turn st.offset) = t.toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ st.cell :: e.shape := by rw [hcell_eq]; simpa using hy
        have hx := List.all_eq_true.mp hst_ok.2 (move st.turn st.offset y) (List.mem_map_of_mem hy')
        exact List.contains_iff_mem.mp hx
      · intro hx
        have hx' := List.all_eq_true.mp hst_ok.1 x hx
        rw [List.contains_iff_mem, List.mem_map] at hx'
        obtain ⟨y, hy, rfl⟩ := hx'
        rw [hcell_eq] at hy
        exact ⟨y, by simpa using hy, rfl⟩
    refine ⟨insert q a, t, Finset.insert_subset hq hsub, Finset.card_insert_of_notMem hqa ▸ hacard ▸ rfl, ht_mem, ?_⟩
    have hstep1 : congruent (insert q a) (insert q' e.shape.toFinset) := by
      refine (congruent_iff_move _ _).mpr ⟨g, o, ?_⟩
      rw [Finset.image_insert, hce]
    exact congruent_trans hstep1 ((congruent_iff_move _ _).mpr ⟨st.turn, st.offset, himg_eq.symm⟩)

private lemma finish_partial {s : Shape} {cat : List (List Cell)} {k : ℕ}
    (hc : s.card = k) (h : PartialCover s cat k) :
    ∃ c ∈ cat, congruent s c.toFinset := by
  obtain ⟨a, c, hsub, hacard, hc_mem, hcongr⟩ := h
  have heq : a = s := Finset.eq_of_subset_of_card_le hsub (by omega)
  subst heq; exact ⟨c, hc_mem, hcongr⟩

-- Composite tiling certificates (dominoes & T4)
def checkDominoCert (s : List Cell) (pairs : List (Cell × Cell)) : Bool :=
  let cells := pairs.flatMap fun p => [p.1, p.2]
  pairs.all (fun p => isAdj p.1 p.2) &&
    isNodup cells && s.all (fun c => cells.contains c) && cells.all (fun c => s.contains c)

def checkT4Cert (s : List Cell) (copies : List (Turn × Cell)) : Bool :=
  let cells := copies.flatMap fun co => t4List.map (move co.1 co.2)
  Nat.beq copies.length 2 && isNodup cells &&
    s.all (fun c => cells.contains c) && cells.all (fun c => s.contains c)

private lemma domino_pair_congr (u v : Cell) (hadj : adjacent u v) :
    congruent dominoList.toFinset {u, v} := by
  have hd : dominoList.toFinset = {(0, 0), (0, 1)} := by decide
  rw [hd]
  obtain ⟨ux, uy⟩ := u; obtain ⟨vx, vy⟩ := v
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · refine (congruent_iff_move _ _).mpr ⟨(false, false, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(false, false, true), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(true, false, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega
  · refine (congruent_iff_move _ _).mpr ⟨(true, true, false), (ux, uy), ?_⟩
    ext ⟨a, b⟩; simp [move, rotate, sign]; omega

private lemma checkDominoCert_sound {s : List Cell} {pairs : List (Cell × Cell)}
    (hne : pairs ≠ []) (hok : checkDominoCert s pairs = true) :
    tiles dominoList.toFinset s.toFinset := by
  unfold checkDominoCert at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hadj, hnd_b⟩, hs_in⟩, hc_in⟩ := hok
  have hnd : (pairs.flatMap fun p => [p.1, p.2]).Nodup := (isNodup_iff _).mp hnd_b
  let mkP (p : Cell × Cell) : Shape := {p.1, p.2}
  have hp_inj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 → Disjoint (mkP p1) (mkP p2) := by
    intro p1 hp1 p2 hp2 hne12
    -- Use Nodup of flatMap
    have hdisj_list : ∀ (l : List (Cell × Cell)), (l.flatMap fun p => [p.1, p.2]).Nodup →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (mkP a) (mkP b) := by
      intro l
      induction l with
      | nil => intro _ a ha; simp at ha
      | cons x xs ih =>
        intro hnd'
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd'
        obtain ⟨hx1, hx2, hxs⟩ := hnd'
        have hx1_xs : x.1 ∉ xs.flatMap fun p => [p.1, p.2] := fun h => hx1 (List.mem_cons_of_mem _ h)
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have hz_in : z ∈ xs.flatMap fun p => [p.1, p.2] :=
            List.mem_flatMap.mpr ⟨b, hb', by rcases hz2 with rfl | rfl <;> simp⟩
          rcases hz1 with rfl | rfl
          · exact hx1_xs hz_in
          · exact hx2 hz_in
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have hz_in : z ∈ xs.flatMap fun p => [p.1, p.2] :=
            List.mem_flatMap.mpr ⟨a, ha', by rcases hz1 with rfl | rfl <;> simp⟩
          rcases hz2 with rfl | rfl
          · exact hx1_xs hz_in
          · exact hx2 hz_in
        · exact ih hxs a ha' b hb' hab
    exact hdisj_list pairs hnd p1 hp1 p2 hp2 hne12
  refine ⟨(pairs.map mkP).toFinset, ?_, ?_, ?_, ?_⟩
  · cases pairs with
    | nil => exact absurd rfl hne
    | cons x xs => exact ⟨mkP x, List.mem_toFinset.mpr (by simp)⟩
  · ext c
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hc⟩
      have hcm : c ∈ pairs.flatMap fun q => [q.1, q.2] :=
        List.mem_flatMap.mpr ⟨p, hp, by simp only [mkP, Finset.mem_insert, Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> simp⟩
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in c hcm)
    · intro hc
      have hcm := List.contains_iff_mem.mp (List.all_eq_true.mp hs_in c hc)
      obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hcm
      refine ⟨mkP p, ⟨p, hp, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcp
      simp only [mkP, Finset.mem_insert, Finset.mem_singleton]; exact hcp
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact domino_pair_congr p.1 p.2 ((isAdj_iff p.1 p.2).mp (List.all_eq_true.mp hadj p hp))
  · intro q1 hq1 q2 hq2 hne12
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq1)
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq2)
    exact hp_inj p1 hp1 p2 hp2 (fun h => hne12 (congrArg mkP h))

private lemma checkT4Cert_sound {s : List Cell} {copies : List (Turn × Cell)}
    (hok : checkT4Cert s copies = true) :
    tiles t4List.toFinset s.toFinset := by
  unfold checkT4Cert at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨hlen, hnd_b⟩, hs_in⟩, hc_in⟩ := hok
  have hnd : (copies.flatMap fun co => t4List.map (move co.1 co.2)).Nodup := (isNodup_iff _).mp hnd_b
  cases copies with
  | nil => simp at hlen
  | cons c1 rest =>
    cases rest with
    | nil => simp at hlen
    | cons c2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hlen
      | nil =>
        set p1 : Shape := t4List.toFinset.image (move c1.1 c1.2)
        set p2 : Shape := t4List.toFinset.image (move c2.1 c2.2)
        have hdisj : Disjoint p1 p2 := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append] at hnd
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx2
          have hm1 : move c1.1 c1.2 u ∈ t4List.map (move c1.1 c1.2) :=
            List.mem_map_of_mem (List.mem_toFinset.mp hu)
          have hm2 : move c1.1 c1.2 u ∈ t4List.map (move c2.1 c2.2) :=
            he ▸ List.mem_map_of_mem (List.mem_toFinset.mp hv)
          exact hnd.2.2 _ hm1 _ hm2 rfl
        refine ⟨{p1, p2}, by simp, ?_, ?_, ?_⟩
        · ext c
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq, List.mem_toFinset]
          constructor
          · rintro ⟨q, rfl | rfl, hcq⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcq
              have hm : move c1.1 c1.2 u ∈ ([c1, c2].flatMap fun co => t4List.map (move co.1 co.2)) :=
                List.mem_flatMap.mpr ⟨c1, by simp, List.mem_map_of_mem (List.mem_toFinset.mp hu)⟩
              exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in _ hm)
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcq
              have hm : move c2.1 c2.2 u ∈ ([c1, c2].flatMap fun co => t4List.map (move co.1 co.2)) :=
                List.mem_flatMap.mpr ⟨c2, by simp, List.mem_map_of_mem (List.mem_toFinset.mp hu)⟩
              exact List.contains_iff_mem.mp (List.all_eq_true.mp hc_in _ hm)
          · intro hc
            have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hs_in c hc)
            obtain ⟨co, hco, hcm⟩ := List.mem_flatMap.mp hm
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcm
            rcases List.mem_cons.mp hco with rfl | hco'
            · exact ⟨p1, Or.inl rfl, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)⟩
            · rw [List.mem_singleton] at hco'; subst hco'
              exact ⟨p2, Or.inr rfl, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)⟩
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact (congruent_iff_move _ _).mpr ⟨c1.1, c1.2, rfl⟩
          · exact (congruent_iff_move _ _).mpr ⟨c2.1, c2.2, rfl⟩
        · intro q1 hq1 q2 hq2 hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hne

private lemma domino_poly : polyomino dominoList.toFinset := by
  refine ⟨⟨(0, 0), by decide⟩, ?_⟩
  intro ⟨p, hp⟩ ⟨q, hq⟩
  have h1 : p = (0, 0) ∨ p = (0, 1) := by revert p hp; decide
  have h2 : q = (0, 0) ∨ q = (0, 1) := by revert q hq; decide
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (show adjacent (0, 0) (0, 1) by simp [adjacent])
  · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 0) by simp [adjacent])
  · exact Relation.ReflTransGen.refl

private lemma t4_poly : polyomino t4List.toFinset := by
  refine ⟨⟨(0, 1), by decide⟩, ?_⟩
  have hmem : ∀ x ∈ t4List.toFinset, x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨ x = (1, 1) := by decide
  have hto : ∀ a : {c // c ∈ t4List.toFinset},
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val)
        ⟨(0, 1), by decide⟩ a := by
    intro ⟨x, hx⟩
    rcases hmem x hx with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 0) by simp [adjacent])
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (0, 2) by simp [adjacent])
    · exact Relation.ReflTransGen.single (show adjacent (0, 1) (1, 1) by simp [adjacent])
  have hsym : ∀ a b : {c // c ∈ t4List.toFinset},
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val) a b →
      Relation.ReflTransGen (fun u v : {c // c ∈ t4List.toFinset} => adjacent u.val v.val) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ edge ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rcases edge with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> [exact Or.inl ⟨h1.symm, Or.inr h2⟩;
        exact Or.inl ⟨h1.symm, Or.inl h2⟩; exact Or.inr ⟨h1.symm, Or.inr h2⟩;
        exact Or.inr ⟨h1.symm, Or.inl h2⟩]
  intro p q
  exact (hsym _ _ (hto p)).trans (hto q)

private lemma not_prime_of_domino {s : Shape} (hc : 2 < s.card) (h : tiles dominoList.toFinset s) :
    ¬ primeShape s := by
  intro hp
  have hd : dominoList.toFinset.card = 2 := by decide
  have := hp.2.2 dominoList.toFinset domino_poly (by omega) h
  omega

private lemma not_prime_of_t4 {s : Shape} (hc : 4 < s.card) (h : tiles t4List.toFinset s) :
    ¬ primeShape s := by
  intro hp
  have ht : t4List.toFinset.card = 4 := by decide
  have := hp.2.2 t4List.toFinset t4_poly (by omega) h
  omega

private def growth0 : List GrowthEntry := [
⟨[(0,0)],[⟨(-1,0),t4,(0,1),0⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,1),t0,(0,0),0⟩,⟨(1,0),t4,(0,0),0⟩]⟩]

private def growth1 : List GrowthEntry := [
⟨[(0,0),(0,1)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t3,(0,1),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,2),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t1,(0,1),1⟩]⟩]

private def growth2 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t3,(0,2),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,3),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t1,(0,2),1⟩]⟩,
⟨[(0,0),(0,1),(1,0)],[⟨(-1,0),t4,(0,1),2⟩,⟨(-1,1),t5,(0,1),4⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,2),t0,(0,0),1⟩,⟨(1,-1),t1,(0,1),4⟩,⟨(1,1),t0,(0,0),3⟩,⟨(2,0),t4,(0,0),1⟩]⟩]

private def growth3 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t3,(0,3),2⟩,⟨(-1,3),t3,(0,3),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,4),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t1,(0,3),2⟩,⟨(1,3),t1,(0,3),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0)],[⟨(-1,0),t4,(0,1),6⟩,⟨(-1,1),t5,(0,1),8⟩,⟨(-1,2),t5,(0,1),10⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,3),t0,(0,0),1⟩,⟨(1,-1),t1,(0,2),7⟩,⟨(1,1),t0,(0,0),3⟩,⟨(1,2),t0,(0,0),4⟩,⟨(2,0),t0,(0,0),5⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1)],[⟨(-1,0),t4,(0,1),8⟩,⟨(-1,1),t0,(1,0),11⟩,⟨(-1,2),t6,(2,1),8⟩,⟨(0,-1),t1,(0,2),2⟩,⟨(0,3),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),3⟩,⟨(1,2),t1,(0,2),3⟩,⟨(2,1),t0,(0,0),6⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),3⟩,⟨(-1,1),t7,(1,1),3⟩,⟨(0,-1),t1,(0,1),3⟩,⟨(0,2),t0,(0,0),3⟩,⟨(1,-1),t3,(1,1),3⟩,⟨(1,2),t2,(1,0),3⟩,⟨(2,0),t4,(0,0),3⟩,⟨(2,1),t6,(1,0),3⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2)],[⟨(-1,0),t3,(1,2),9⟩,⟨(-1,1),t3,(1,2),8⟩,⟨(0,-1),t0,(0,1),7⟩,⟨(0,2),t1,(0,2),3⟩,⟨(1,0),t2,(1,0),3⟩,⟨(1,3),t3,(1,3),7⟩,⟨(2,1),t0,(0,0),8⟩,⟨(2,2),t0,(0,0),9⟩]⟩]

private def growth4 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t2,(0,0),3⟩,⟨(-1,3),t3,(0,4),2⟩,⟨(-1,4),t3,(0,4),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,5),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t0,(0,0),3⟩,⟨(1,3),t1,(0,4),2⟩,⟨(1,4),t1,(0,4),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0)],[⟨(-1,0),t4,(0,1),18⟩,⟨(-1,1),t5,(0,1),29⟩,⟨(-1,2),t5,(0,1),31⟩,⟨(-1,3),t5,(0,1),32⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,4),t0,(0,0),1⟩,⟨(1,-1),t1,(0,3),10⟩,⟨(1,1),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),5⟩,⟨(1,3),t0,(0,0),6⟩,⟨(2,0),t0,(0,0),7⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1)],[⟨(-1,0),t4,(0,1),29⟩,⟨(-1,1),t0,(1,0),33⟩,⟨(-1,2),t1,(1,3),34⟩,⟨(-1,3),t6,(3,1),31⟩,⟨(0,-1),t0,(0,1),3⟩,⟨(0,4),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),8⟩,⟨(1,3),t1,(0,3),5⟩,⟨(2,1),t0,(0,0),9⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),13⟩,⟨(-1,1),t2,(1,0),23⟩,⟨(-1,2),t2,(1,0),24⟩,⟨(0,-1),t0,(0,1),8⟩,⟨(0,3),t0,(0,0),4⟩,⟨(1,-1),t1,(0,2),16⟩,⟨(1,2),t0,(0,0),11⟩,⟨(2,0),t0,(0,0),12⟩,⟨(2,1),t0,(0,0),13⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),17⟩,⟨(-1,1),t5,(0,1),28⟩,⟨(-1,2),t7,(2,1),17⟩,⟨(0,-1),t1,(0,2),5⟩,⟨(0,3),t0,(0,0),5⟩,⟨(1,-1),t1,(0,2),14⟩,⟨(1,1),t0,(0,0),11⟩,⟨(1,3),t0,(0,0),14⟩,⟨(2,0),t0,(0,0),15⟩,⟨(2,2),t1,(0,2),15⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),9⟩,⟨(-1,1),t5,(0,2),20⟩,⟨(-1,2),t5,(0,2),22⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,3),t0,(0,0),7⟩,⟨(1,-1),t1,(0,2),20⟩,⟨(1,1),t0,(0,0),12⟩,⟨(1,2),t0,(0,0),15⟩,⟨(2,-1),t1,(0,2),22⟩,⟨(2,1),t4,(0,0),15⟩,⟨(3,0),t4,(0,0),7⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),25⟩,⟨(-1,1),t4,(0,1),33⟩,⟨(-1,2),t6,(2,1),25⟩,⟨(0,-1),t1,(0,2),9⟩,⟨(0,3),t0,(0,0),9⟩,⟨(1,0),t0,(0,0),13⟩,⟨(1,2),t1,(0,2),13⟩,⟨(2,0),t0,(0,0),17⟩,⟨(2,2),t1,(0,2),17⟩,⟨(3,1),t0,(0,0),18⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3)],[⟨(-1,0),t3,(1,3),27⟩,⟨(-1,1),t3,(1,3),26⟩,⟨(-1,2),t3,(1,3),25⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,3),t1,(0,3),4⟩,⟨(1,0),t0,(0,0),14⟩,⟨(1,1),t0,(0,0),16⟩,⟨(1,4),t0,(0,0),19⟩,⟨(2,2),t0,(0,0),20⟩,⟨(2,3),t0,(0,0),21⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),26⟩,⟨(-1,1),t4,(0,1),34⟩,⟨(0,-1),t0,(0,1),20⟩,⟨(0,2),t1,(0,2),13⟩,⟨(1,0),t0,(0,0),23⟩,⟨(1,3),t0,(0,0),25⟩,⟨(2,0),t0,(0,0),28⟩,⟨(2,2),t7,(2,2),24⟩,⟨(3,1),t0,(0,0),29⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),30⟩,⟨(-1,1),t7,(2,2),26⟩,⟨(0,-1),t0,(0,1),21⟩,⟨(0,2),t1,(0,2),12⟩,⟨(1,0),t0,(0,0),24⟩,⟨(1,3),t0,(0,0),26⟩,⟨(2,1),t7,(2,2),24⟩,⟨(2,3),t0,(0,0),30⟩,⟨(3,2),t7,(2,3),21⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),27⟩,⟨(-1,1),t3,(2,2),31⟩,⟨(0,-1),t0,(0,1),22⟩,⟨(0,2),t1,(0,2),17⟩,⟨(1,0),t4,(0,0),24⟩,⟨(1,2),t7,(2,2),24⟩,⟨(2,0),t2,(2,0),17⟩,⟨(2,3),t3,(2,3),22⟩,⟨(3,1),t0,(0,0),31⟩,⟨(3,2),t7,(2,3),27⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,1),t5,(0,2),33⟩,⟨(0,0),t0,(0,0),23⟩,⟨(0,2),t1,(0,2),23⟩,⟨(1,-1),t1,(0,2),33⟩,⟨(1,3),t0,(0,0),33⟩,⟨(2,0),t2,(2,0),23⟩,⟨(2,2),t3,(2,2),23⟩,⟨(3,1),t4,(0,0),33⟩]⟩]

private def growth5 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)],[⟨(-1,0),t2,(0,0),1⟩,⟨(-1,1),t2,(0,0),2⟩,⟨(-1,2),t2,(0,0),3⟩,⟨(-1,3),t3,(0,5),3⟩,⟨(-1,4),t3,(0,5),2⟩,⟨(-1,5),t3,(0,5),1⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,6),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),1⟩,⟨(1,1),t0,(0,0),2⟩,⟨(1,2),t0,(0,0),3⟩,⟨(1,3),t1,(0,5),3⟩,⟨(1,4),t1,(0,5),2⟩,⟨(1,5),t1,(0,5),1⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)],[⟨(-1,0),t4,(0,1),54⟩,⟨(-1,1),t5,(0,1),89⟩,⟨(-1,2),t5,(0,1),97⟩,⟨(-1,3),t5,(0,1),98⟩,⟨(-1,4),t5,(0,1),99⟩,⟨(0,-1),t0,(0,1),2⟩,⟨(0,5),t0,(0,0),1⟩,⟨(1,-1),t1,(0,4),13⟩,⟨(1,1),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),5⟩,⟨(1,3),t0,(0,0),6⟩,⟨(1,4),t0,(0,0),7⟩,⟨(2,0),t0,(0,0),8⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1)],[⟨(-1,0),t4,(0,1),89⟩,⟨(-1,1),t0,(1,0),101⟩,⟨(-1,2),t2,(1,0),102⟩,⟨(-1,3),t1,(1,4),103⟩,⟨(-1,4),t6,(4,1),98⟩,⟨(0,-1),t0,(0,1),3⟩,⟨(0,5),t0,(0,0),2⟩,⟨(1,0),t0,(0,0),4⟩,⟨(1,2),t0,(0,0),9⟩,⟨(1,3),t0,(0,0),10⟩,⟨(1,4),t1,(0,4),6⟩,⟨(2,1),t0,(0,0),11⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2)],[⟨(-1,0),t4,(0,1),97⟩,⟨(-1,1),t0,(1,0),102⟩,⟨(-1,2),t4,(0,1),107⟩,⟨(-1,3),t1,(1,4),102⟩,⟨(-1,4),t6,(4,1),97⟩,⟨(0,-1),t1,(0,4),3⟩,⟨(0,5),t0,(0,0),3⟩,⟨(1,0),t0,(0,0),5⟩,⟨(1,1),t0,(0,0),9⟩,⟨(1,3),t1,(0,4),9⟩,⟨(1,4),t1,(0,4),5⟩,⟨(2,2),t0,(0,0),12⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),38⟩,⟨(-1,1),t2,(1,0),70⟩,⟨(-1,2),t2,(1,0),71⟩,⟨(-1,3),t2,(1,0),72⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,4),t0,(0,0),4⟩,⟨(1,-1),t1,(0,3),29⟩,⟨(1,2),t0,(0,0),14⟩,⟨(1,3),t0,(0,0),15⟩,⟨(2,0),t0,(0,0),16⟩,⟨(2,1),t0,(0,0),17⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),51⟩,⟨(-1,1),t5,(0,1),85⟩,⟨(-1,2),t5,(0,1),93⟩,⟨(-1,3),t6,(3,1),88⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,4),t0,(0,0),5⟩,⟨(1,-1),t1,(0,3),25⟩,⟨(1,1),t0,(0,0),14⟩,⟨(1,3),t1,(0,3),15⟩,⟨(2,0),t0,(0,0),18⟩,⟨(2,2),t0,(0,0),19⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3)],[⟨(-1,0),t5,(0,1),53⟩,⟨(-1,1),t5,(0,1),87⟩,⟨(-1,2),t7,(3,1),87⟩,⟨(-1,3),t7,(3,1),53⟩,⟨(0,-1),t1,(0,3),6⟩,⟨(0,4),t0,(0,0),6⟩,⟨(1,-1),t1,(0,3),20⟩,⟨(1,1),t0,(0,0),15⟩,⟨(1,2),t1,(0,3),15⟩,⟨(1,4),t0,(0,0),20⟩,⟨(2,0),t0,(0,0),21⟩,⟨(2,3),t1,(0,3),21⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),28⟩,⟨(-1,1),t5,(0,2),60⟩,⟨(-1,2),t5,(0,2),64⟩,⟨(-1,3),t5,(0,2),66⟩,⟨(0,-1),t0,(0,1),11⟩,⟨(0,4),t0,(0,0),8⟩,⟨(1,-1),t1,(0,3),31⟩,⟨(1,1),t0,(0,0),16⟩,⟨(1,2),t0,(0,0),18⟩,⟨(1,3),t0,(0,0),21⟩,⟨(2,-1),t1,(0,3),33⟩,⟨(2,1),t0,(0,0),22⟩,⟨(3,0),t0,(0,0),23⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2)],[⟨(-1,0),t4,(0,1),86⟩,⟨(-1,1),t2,(1,0),100⟩,⟨(-1,2),t3,(1,3),100⟩,⟨(-1,3),t6,(3,1),86⟩,⟨(0,-1),t1,(0,3),9⟩,⟨(0,4),t0,(0,0),9⟩,⟨(1,0),t0,(0,0),14⟩,⟨(1,3),t1,(0,3),14⟩,⟨(2,1),t0,(0,0),24⟩,⟨(2,2),t1,(0,3),24⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),82⟩,⟨(-1,1),t0,(1,0),104⟩,⟨(-1,2),t1,(1,3),105⟩,⟨(-1,3),t6,(3,1),94⟩,⟨(0,-1),t0,(0,1),12⟩,⟨(0,4),t0,(0,0),11⟩,⟨(1,0),t0,(0,0),17⟩,⟨(1,2),t0,(0,0),24⟩,⟨(1,3),t1,(0,3),19⟩,⟨(2,0),t0,(0,0),26⟩,⟨(2,2),t0,(0,0),27⟩,⟨(3,1),t0,(0,0),28⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),78⟩,⟨(-1,1),t3,(1,4),77⟩,⟨(-1,2),t3,(1,4),76⟩,⟨(-1,3),t3,(1,4),75⟩,⟨(0,-1),t0,(0,1),13⟩,⟨(0,4),t1,(0,4),4⟩,⟨(1,0),t0,(0,0),20⟩,⟨(1,1),t0,(0,0),25⟩,⟨(1,2),t0,(0,0),29⟩,⟨(1,5),t0,(0,0),30⟩,⟨(2,3),t0,(0,0),31⟩,⟨(2,4),t0,(0,0),32⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)],[⟨(-1,0),t2,(1,0),35⟩,⟨(-1,1),t2,(1,0),36⟩,⟨(-1,2),t3,(1,2),35⟩,⟨(0,-1),t1,(0,2),14⟩,⟨(0,3),t0,(0,0),14⟩,⟨(1,-1),t3,(1,2),14⟩,⟨(1,3),t2,(1,0),14⟩,⟨(2,0),t0,(0,0),35⟩,⟨(2,1),t0,(0,0),36⟩,⟨(2,2),t1,(0,2),35⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)],[⟨(-1,0),t4,(0,1),24⟩,⟨(-1,1),t5,(0,2),46⟩,⟨(-1,2),t5,(0,2),48⟩,⟨(0,-1),t0,(0,1),24⟩,⟨(0,3),t0,(0,0),16⟩,⟨(1,-1),t1,(0,2),46⟩,⟨(1,2),t0,(0,0),35⟩,⟨(2,-1),t1,(0,2),48⟩,⟨(2,1),t4,(0,0),35⟩,⟨(3,0),t4,(0,0),16⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),45⟩,⟨(-1,1),t4,(0,1),100⟩,⟨(-1,2),t6,(2,1),80⟩,⟨(0,-1),t1,(0,2),24⟩,⟨(0,3),t0,(0,0),17⟩,⟨(1,-1),t1,(0,2),45⟩,⟨(1,2),t0,(0,0),36⟩,⟨(2,0),t4,(0,0),35⟩,⟨(2,2),t0,(0,0),37⟩,⟨(3,1),t0,(0,0),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3)],[⟨(-1,0),t5,(0,1),50⟩,⟨(-1,1),t3,(1,3),69⟩,⟨(-1,2),t3,(1,3),68⟩,⟨(0,-1),t0,(0,1),25⟩,⟨(0,3),t1,(0,3),15⟩,⟨(1,-1),t2,(1,1),67⟩,⟨(1,1),t2,(1,0),14⟩,⟨(1,4),t3,(1,4),34⟩,⟨(2,0),t0,(0,0),39⟩,⟨(2,2),t0,(0,0),40⟩,⟨(2,3),t0,(0,0),41⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),27⟩,⟨(-1,1),t5,(0,2),58⟩,⟨(-1,2),t6,(2,1),52⟩,⟨(0,-1),t1,(0,2),19⟩,⟨(0,3),t0,(0,0),18⟩,⟨(1,-1),t1,(0,2),40⟩,⟨(1,1),t0,(0,0),35⟩,⟨(1,3),t0,(0,0),39⟩,⟨(2,-1),t1,(0,2),44⟩,⟨(2,1),t0,(0,0),42⟩,⟨(2,2),t0,(0,0),43⟩,⟨(3,0),t4,(0,0),22⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3)],[⟨(-1,0),t3,(1,3),47⟩,⟨(-1,1),t3,(1,3),46⟩,⟨(-1,2),t3,(1,3),45⟩,⟨(0,-1),t0,(0,1),29⟩,⟨(0,3),t1,(0,3),14⟩,⟨(1,0),t2,(1,0),14⟩,⟨(1,4),t3,(1,4),29⟩,⟨(2,1),t0,(0,0),45⟩,⟨(2,2),t0,(0,0),46⟩,⟨(2,3),t0,(0,0),47⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),68⟩,⟨(-1,1),t2,(2,0),93⟩,⟨(-1,2),t6,(2,1),81⟩,⟨(0,-1),t1,(0,2),27⟩,⟨(0,3),t0,(0,0),26⟩,⟨(1,0),t4,(0,0),35⟩,⟨(1,2),t1,(0,2),37⟩,⟨(2,-1),t1,(0,2),52⟩,⟨(2,2),t0,(0,0),49⟩,⟨(3,0),t0,(0,0),50⟩,⟨(3,1),t0,(0,0),51⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),75⟩,⟨(-1,1),t4,(0,1),101⟩,⟨(-1,2),t6,(2,1),75⟩,⟨(0,-1),t1,(0,2),28⟩,⟨(0,3),t0,(0,0),28⟩,⟨(1,0),t0,(0,0),38⟩,⟨(1,2),t1,(0,2),38⟩,⟨(2,0),t0,(0,0),51⟩,⟨(2,2),t1,(0,2),51⟩,⟨(3,0),t0,(0,0),53⟩,⟨(3,2),t1,(0,2),53⟩,⟨(4,1),t0,(0,0),54⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),57⟩,⟨(-1,1),t3,(1,4),56⟩,⟨(-1,2),t3,(1,4),55⟩,⟨(0,-1),t0,(0,1),30⟩,⟨(0,3),t0,(0,0),29⟩,⟨(0,4),t0,(0,0),34⟩,⟨(1,0),t3,(1,4),34⟩,⟨(1,1),t3,(1,4),29⟩,⟨(1,5),t3,(1,5),30⟩,⟨(2,2),t0,(0,0),55⟩,⟨(2,3),t0,(0,0),56⟩,⟨(2,4),t0,(0,0),57⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),95⟩,⟨(-1,1),t0,(1,0),106⟩,⟨(-1,2),t7,(3,2),105⟩,⟨(0,-1),t0,(0,1),31⟩,⟨(0,3),t1,(0,3),17⟩,⟨(1,0),t0,(0,0),40⟩,⟨(1,1),t0,(0,0),46⟩,⟨(1,4),t0,(0,0),55⟩,⟨(2,1),t0,(0,0),58⟩,⟨(2,3),t0,(0,0),59⟩,⟨(3,2),t0,(0,0),60⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3)],[⟨(-1,0),t7,(3,2),92⟩,⟨(-1,1),t7,(3,2),90⟩,⟨(-1,2),t7,(3,2),83⟩,⟨(0,-1),t0,(0,1),32⟩,⟨(0,3),t1,(0,3),16⟩,⟨(1,0),t0,(0,0),41⟩,⟨(1,1),t0,(0,0),47⟩,⟨(1,4),t0,(0,0),56⟩,⟨(2,2),t0,(0,0),59⟩,⟨(2,4),t0,(0,0),61⟩,⟨(3,3),t0,(0,0),62⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),96⟩,⟨(-1,1),t3,(2,3),95⟩,⟨(-1,2),t3,(2,3),94⟩,⟨(0,-1),t0,(0,1),33⟩,⟨(0,3),t1,(0,3),26⟩,⟨(1,0),t0,(0,0),44⟩,⟨(1,1),t0,(0,0),48⟩,⟨(1,3),t0,(0,0),59⟩,⟨(2,1),t3,(2,3),52⟩,⟨(2,4),t0,(0,0),63⟩,⟨(3,2),t0,(0,0),64⟩,⟨(3,3),t0,(0,0),65⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),46⟩,⟨(-1,1),t5,(0,2),100⟩,⟨(0,-1),t0,(0,1),46⟩,⟨(0,2),t0,(0,0),36⟩,⟨(1,-1),t1,(0,2),100⟩,⟨(1,3),t0,(0,0),70⟩,⟨(2,0),t4,(0,0),36⟩,⟨(2,2),t0,(0,0),73⟩,⟨(3,1),t4,(0,0),70⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),48⟩,⟨(-1,1),t7,(2,2),80⟩,⟨(0,-1),t0,(0,1),47⟩,⟨(0,2),t1,(0,2),35⟩,⟨(1,-1),t7,(2,2),86⟩,⟨(1,3),t0,(0,0),71⟩,⟨(2,0),t4,(0,0),37⟩,⟨(2,1),t0,(0,0),73⟩,⟨(2,3),t0,(0,0),74⟩,⟨(3,2),t7,(2,3),59⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),83⟩,⟨(-1,1),t4,(0,1),105⟩,⟨(0,-1),t0,(0,1),55⟩,⟨(0,2),t0,(0,0),45⟩,⟨(0,3),t0,(0,0),68⟩,⟨(1,0),t0,(0,0),70⟩,⟨(1,4),t0,(0,0),75⟩,⟨(2,0),t0,(0,0),79⟩,⟨(2,2),t0,(0,0),80⟩,⟨(2,3),t0,(0,0),81⟩,⟨(3,1),t0,(0,0),82⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),90⟩,⟨(-1,1),t3,(2,3),106⟩,⟨(0,-1),t0,(0,1),56⟩,⟨(0,2),t0,(0,0),46⟩,⟨(0,3),t0,(0,0),69⟩,⟨(1,0),t0,(0,0),71⟩,⟨(1,4),t0,(0,0),76⟩,⟨(2,1),t0,(0,0),80⟩,⟨(2,3),t3,(2,3),74⟩,⟨(3,2),t0,(0,0),83⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),92⟩,⟨(-1,1),t7,(3,2),95⟩,⟨(0,-1),t0,(0,1),57⟩,⟨(0,2),t0,(0,0),47⟩,⟨(0,3),t6,(3,0),50⟩,⟨(1,0),t0,(0,0),72⟩,⟨(1,4),t0,(0,0),77⟩,⟨(2,1),t0,(0,0),81⟩,⟨(2,2),t3,(2,3),74⟩,⟨(2,4),t0,(0,0),84⟩,⟨(3,3),t7,(3,3),65⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),69⟩,⟨(-1,1),t2,(2,0),85⟩,⟨(0,-1),t0,(0,1),58⟩,⟨(0,2),t1,(0,2),37⟩,⟨(1,0),t4,(0,0),36⟩,⟨(1,3),t0,(0,0),79⟩,⟨(2,-1),t2,(2,1),58⟩,⟨(2,2),t3,(2,2),37⟩,⟨(3,0),t5,(0,3),69⟩,⟨(3,1),t0,(0,0),85⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),76⟩,⟨(-1,1),t4,(0,1),102⟩,⟨(0,-1),t0,(0,1),60⟩,⟨(0,2),t1,(0,2),38⟩,⟨(1,0),t4,(0,0),70⟩,⟨(1,3),t0,(0,0),82⟩,⟨(2,0),t0,(0,0),85⟩,⟨(2,2),t0,(0,0),86⟩,⟨(3,0),t0,(0,0),87⟩,⟨(3,2),t0,(0,0),88⟩,⟨(4,1),t0,(0,0),89⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),91⟩,⟨(-1,1),t3,(2,3),90⟩,⟨(0,-1),t0,(0,1),61⟩,⟨(0,2),t0,(0,0),48⟩,⟨(1,0),t0,(0,0),74⟩,⟨(1,3),t3,(2,3),74⟩,⟨(2,1),t3,(2,3),48⟩,⟨(2,4),t3,(2,4),61⟩,⟨(3,2),t0,(0,0),90⟩,⟨(3,3),t0,(0,0),91⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),77⟩,⟨(-1,1),t4,(0,1),103⟩,⟨(0,-1),t0,(0,1),64⟩,⟨(0,2),t1,(0,2),51⟩,⟨(1,0),t4,(0,0),71⟩,⟨(1,2),t0,(0,0),86⟩,⟨(2,0),t0,(0,0),93⟩,⟨(2,3),t0,(0,0),94⟩,⟨(3,0),t2,(3,0),87⟩,⟨(3,2),t7,(2,3),72⟩,⟨(4,1),t0,(0,0),97⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2)],[⟨(-1,0),t4,(0,1),78⟩,⟨(-1,1),t3,(3,2),98⟩,⟨(0,-1),t0,(0,1),66⟩,⟨(0,2),t1,(0,2),53⟩,⟨(1,0),t4,(0,0),72⟩,⟨(1,2),t0,(0,0),88⟩,⟨(2,0),t3,(3,2),88⟩,⟨(2,2),t7,(2,3),72⟩,⟨(3,0),t2,(3,0),53⟩,⟨(3,3),t3,(3,3),66⟩,⟨(4,1),t0,(0,0),98⟩,⟨(4,2),t7,(2,4),78⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,1),t2,(2,0),104⟩,⟨(0,0),t0,(0,0),70⟩,⟨(0,2),t0,(0,0),100⟩,⟨(0,3),t6,(3,0),93⟩,⟨(1,-1),t4,(1,0),107⟩,⟨(1,4),t0,(0,0),101⟩,⟨(2,0),t2,(2,0),70⟩,⟨(2,2),t2,(2,0),100⟩,⟨(2,3),t7,(3,2),93⟩,⟨(3,1),t0,(0,0),104⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,1),t3,(2,3),105⟩,⟨(0,0),t0,(0,0),71⟩,⟨(0,2),t1,(0,3),100⟩,⟨(0,3),t6,(3,0),85⟩,⟨(1,-1),t3,(2,3),102⟩,⟨(1,4),t0,(0,0),102⟩,⟨(2,0),t5,(0,2),85⟩,⟨(2,1),t2,(2,0),100⟩,⟨(2,3),t3,(2,3),71⟩,⟨(3,2),t0,(0,0),105⟩]⟩]

private def growth6_0 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)],[⟨(-1,0),t2,(0,0),146⟩,⟨(-1,1),t2,(0,0),0⟩,⟨(-1,2),t2,(0,0),147⟩,⟨(-1,3),t2,(0,0),1⟩,⟨(-1,4),t3,(0,6),147⟩,⟨(-1,5),t3,(0,6),0⟩,⟨(-1,6),t3,(0,6),146⟩,⟨(0,-1),t0,(0,1),145⟩,⟨(0,7),t0,(0,0),145⟩,⟨(1,0),t0,(0,0),146⟩,⟨(1,1),t0,(0,0),0⟩,⟨(1,2),t0,(0,0),147⟩,⟨(1,3),t0,(0,0),1⟩,⟨(1,4),t1,(0,6),147⟩,⟨(1,5),t1,(0,6),0⟩,⟨(1,6),t1,(0,6),146⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0)],[⟨(-1,0),t4,(0,1),69⟩,⟨(-1,1),t5,(0,1),327⟩,⟨(-1,2),t5,(0,1),120⟩,⟨(-1,3),t5,(0,1),345⟩,⟨(-1,4),t5,(0,1),124⟩,⟨(-1,5),t5,(0,1),346⟩,⟨(0,-1),t0,(0,1),0⟩,⟨(0,6),t0,(0,0),146⟩,⟨(1,-1),t1,(0,5),156⟩,⟨(1,1),t0,(0,0),148⟩,⟨(1,2),t0,(0,0),2⟩,⟨(1,3),t0,(0,0),149⟩,⟨(1,4),t0,(0,0),3⟩,⟨(1,5),t0,(0,0),150⟩,⟨(2,0),t0,(0,0),151⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1)],[⟨(-1,0),t4,(0,1),327⟩,⟨(-1,1),t0,(1,0),133⟩,⟨(-1,2),t2,(1,0),134⟩,⟨(-1,3),t2,(1,0),135⟩,⟨(-1,4),t1,(1,5),365⟩,⟨(-1,5),t6,(5,1),124⟩,⟨(0,-1),t0,(0,1),147⟩,⟨(0,6),t0,(0,0),0⟩,⟨(1,0),t0,(0,0),148⟩,⟨(1,2),t0,(0,0),152⟩,⟨(1,3),t0,(0,0),4⟩,⟨(1,4),t0,(0,0),356⟩,⟨(1,5),t1,(0,5),3⟩,⟨(2,1),t0,(0,0),153⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2)],[⟨(-1,0),t4,(0,1),120⟩,⟨(-1,1),t0,(1,0),134⟩,⟨(-1,2),t4,(0,1),144⟩,⟨(-1,3),t5,(0,1),355⟩,⟨(-1,4),t1,(1,5),135⟩,⟨(-1,5),t6,(5,1),345⟩,⟨(0,-1),t0,(0,1),1⟩,⟨(0,6),t0,(0,0),147⟩,⟨(1,0),t0,(0,0),2⟩,⟨(1,1),t0,(0,0),152⟩,⟨(1,3),t0,(0,0),154⟩,⟨(1,4),t1,(0,5),4⟩,⟨(1,5),t1,(0,5),149⟩,⟨(2,2),t0,(0,0),155⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)],[⟨(-1,0),t5,(0,1),235⟩,⟨(-1,1),t2,(1,0),89⟩,⟨(-1,2),t2,(1,0),290⟩,⟨(-1,3),t2,(1,0),90⟩,⟨(-1,4),t2,(1,0),291⟩,⟨(0,-1),t0,(0,1),152⟩,⟨(0,5),t0,(0,0),148⟩,⟨(1,-1),t1,(0,4),16⟩,⟨(1,2),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),5⟩,⟨(1,4),t0,(0,0),158⟩,⟨(2,0),t0,(0,0),6⟩,⟨(2,1),t0,(0,0),159⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2)],[⟨(-1,0),t5,(0,1),62⟩,⟨(-1,1),t5,(0,1),319⟩,⟨(-1,2),t5,(0,1),113⟩,⟨(-1,3),t5,(0,1),114⟩,⟨(-1,4),t5,(0,1),115⟩,⟨(0,-1),t0,(0,1),4⟩,⟨(0,5),t0,(0,0),2⟩,⟨(1,-1),t1,(0,4),169⟩,⟨(1,1),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),160⟩,⟨(1,4),t0,(0,0),7⟩,⟨(2,0),t0,(0,0),161⟩,⟨(2,2),t0,(0,0),162⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3)],[⟨(-1,0),t5,(0,1),363⟩,⟨(-1,1),t5,(0,1),105⟩,⟨(-1,2),t5,(0,1),118⟩,⟨(-1,3),t5,(0,1),122⟩,⟨(-1,4),t6,(4,1),326⟩,⟨(0,-1),t0,(0,1),356⟩,⟨(0,5),t0,(0,0),149⟩,⟨(1,-1),t1,(0,4),12⟩,⟨(1,1),t0,(0,0),5⟩,⟨(1,2),t0,(0,0),160⟩,⟨(1,4),t1,(0,4),158⟩,⟨(2,0),t0,(0,0),8⟩,⟨(2,3),t0,(0,0),163⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4)],[⟨(-1,0),t5,(0,1),68⟩,⟨(-1,1),t5,(0,1),325⟩,⟨(-1,2),t5,(0,1),119⟩,⟨(-1,3),t7,(4,1),325⟩,⟨(-1,4),t7,(4,1),68⟩,⟨(0,-1),t1,(0,4),3⟩,⟨(0,5),t0,(0,0),3⟩,⟨(1,-1),t1,(0,4),164⟩,⟨(1,1),t0,(0,0),158⟩,⟨(1,2),t0,(0,0),7⟩,⟨(1,3),t1,(0,4),158⟩,⟨(1,5),t0,(0,0),164⟩,⟨(2,0),t0,(0,0),165⟩,⟨(2,4),t1,(0,4),165⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)],[⟨(-1,0),t4,(0,1),206⟩,⟨(-1,1),t5,(0,2),78⟩,⟨(-1,2),t5,(0,2),274⟩,⟨(-1,3),t5,(0,2),82⟩,⟨(-1,4),t5,(0,2),278⟩,⟨(0,-1),t0,(0,1),153⟩,⟨(0,5),t0,(0,0),151⟩,⟨(1,-1),t1,(0,4),17⟩,⟨(1,1),t0,(0,0),6⟩,⟨(1,2),t0,(0,0),161⟩,⟨(1,3),t0,(0,0),8⟩,⟨(1,4),t0,(0,0),165⟩,⟨(2,-1),t1,(0,4),174⟩,⟨(2,1),t0,(0,0),166⟩,⟨(3,0),t0,(0,0),167⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2)],[⟨(-1,0),t4,(0,1),323⟩,⟨(-1,1),t2,(1,0),126⟩,⟨(-1,2),t2,(1,0),347⟩,⟨(-1,3),t2,(1,0),127⟩,⟨(-1,4),t6,(4,1),342⟩,⟨(0,-1),t0,(0,1),154⟩,⟨(0,5),t0,(0,0),152⟩,⟨(1,0),t0,(0,0),157⟩,⟨(1,3),t0,(0,0),9⟩,⟨(1,4),t1,(0,4),160⟩,⟨(2,1),t0,(0,0),168⟩,⟨(2,2),t0,(0,0),10⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3)],[⟨(-1,0),t4,(0,1),106⟩,⟨(-1,1),t2,(1,0),364⟩,⟨(-1,2),t2,(1,0),132⟩,⟨(-1,3),t3,(1,4),364⟩,⟨(-1,4),t6,(4,1),106⟩,⟨(0,-1),t1,(0,4),4⟩,⟨(0,5),t0,(0,0),4⟩,⟨(1,0),t0,(0,0),5⟩,⟨(1,2),t0,(0,0),9⟩,⟨(1,4),t1,(0,4),5⟩,⟨(2,1),t0,(0,0),11⟩,⟨(2,3),t1,(0,4),11⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),314⟩,⟨(-1,1),t0,(1,0),136⟩,⟨(-1,2),t4,(0,1),352⟩,⟨(-1,3),t1,(1,4),138⟩,⟨(-1,4),t6,(4,1),344⟩,⟨(0,-1),t0,(0,1),155⟩,⟨(0,5),t0,(0,0),153⟩,⟨(1,0),t0,(0,0),159⟩,⟨(1,2),t0,(0,0),168⟩,⟨(1,3),t0,(0,0),11⟩,⟨(1,4),t1,(0,4),163⟩,⟨(2,0),t0,(0,0),13⟩,⟨(2,2),t0,(0,0),14⟩,⟨(3,1),t0,(0,0),15⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),340⟩,⟨(-1,1),t0,(1,0),137⟩,⟨(-1,2),t4,(0,1),353⟩,⟨(-1,3),t1,(1,4),137⟩,⟨(-1,4),t6,(4,1),340⟩,⟨(0,-1),t1,(0,4),155⟩,⟨(0,5),t0,(0,0),155⟩,⟨(1,0),t0,(0,0),162⟩,⟨(1,1),t0,(0,0),10⟩,⟨(1,3),t1,(0,4),10⟩,⟨(1,4),t1,(0,4),162⟩,⟨(2,1),t0,(0,0),170⟩,⟨(2,3),t1,(0,4),170⟩,⟨(3,2),t0,(0,0),171⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5)],[⟨(-1,0),t3,(1,5),301⟩,⟨(-1,1),t3,(1,5),94⟩,⟨(-1,2),t3,(1,5),300⟩,⟨(-1,3),t3,(1,5),93⟩,⟨(-1,4),t3,(1,5),299⟩,⟨(0,-1),t0,(0,1),156⟩,⟨(0,5),t1,(0,5),148⟩,⟨(1,0),t0,(0,0),164⟩,⟨(1,1),t0,(0,0),12⟩,⟨(1,2),t0,(0,0),169⟩,⟨(1,3),t0,(0,0),16⟩,⟨(1,6),t0,(0,0),172⟩,⟨(2,4),t0,(0,0),17⟩,⟨(2,5),t0,(0,0),173⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)],[⟨(-1,0),t2,(1,0),39⟩,⟨(-1,1),t2,(1,0),226⟩,⟨(-1,2),t2,(1,0),40⟩,⟨(-1,3),t2,(1,0),227⟩,⟨(0,-1),t0,(0,1),9⟩,⟨(0,4),t0,(0,0),157⟩,⟨(1,-1),t1,(0,3),196⟩,⟨(1,3),t0,(0,0),176⟩,⟨(2,0),t0,(0,0),177⟩,⟨(2,1),t0,(0,0),18⟩,⟨(2,2),t0,(0,0),178⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3)],[⟨(-1,0),t5,(0,1),233⟩,⟨(-1,1),t2,(1,0),84⟩,⟨(-1,2),t2,(1,0),280⟩,⟨(-1,3),t7,(3,1),60⟩,⟨(0,-1),t1,(0,3),160⟩,⟨(0,4),t0,(0,0),5⟩,⟨(1,-1),t1,(0,3),20⟩,⟨(1,2),t0,(0,0),176⟩,⟨(1,4),t0,(0,0),179⟩,⟨(2,0),t0,(0,0),19⟩,⟨(2,1),t0,(0,0),180⟩,⟨(2,3),t0,(0,0),181⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)],[⟨(-1,0),t4,(0,1),199⟩,⟨(-1,1),t5,(0,2),53⟩,⟨(-1,2),t5,(0,2),359⟩,⟨(-1,3),t5,(0,2),58⟩,⟨(0,-1),t0,(0,1),168⟩,⟨(0,4),t0,(0,0),6⟩,⟨(1,-1),t1,(0,3),33⟩,⟨(1,2),t0,(0,0),177⟩,⟨(1,3),t0,(0,0),19⟩,⟨(2,-1),t1,(0,3),210⟩,⟨(2,1),t0,(0,0),182⟩,⟨(3,0),t0,(0,0),183⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1)],[⟨(-1,0),t4,(0,1),51⟩,⟨(-1,1),t4,(0,1),349⟩,⟨(-1,2),t5,(0,2),128⟩,⟨(-1,3),t6,(3,1),339⟩,⟨(0,-1),t0,(0,1),10⟩,⟨(0,4),t0,(0,0),159⟩,⟨(1,-1),t1,(0,3),208⟩,⟨(1,2),t0,(0,0),18⟩,⟨(1,3),t0,(0,0),180⟩,⟨(2,0),t0,(0,0),182⟩,⟨(2,2),t0,(0,0),184⟩,⟨(3,1),t0,(0,0),185⟩]⟩]

private def growth6_1 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),32⟩,⟨(-1,1),t5,(0,2),75⟩,⟨(-1,2),t5,(0,2),80⟩,⟨(-1,3),t5,(0,2),269⟩,⟨(0,-1),t0,(0,1),11⟩,⟨(0,4),t0,(0,0),161⟩,⟨(1,-1),t1,(0,3),357⟩,⟨(1,1),t0,(0,0),177⟩,⟨(1,3),t1,(0,3),181⟩,⟨(2,-1),t1,(0,3),29⟩,⟨(2,1),t0,(0,0),21⟩,⟨(2,2),t0,(0,0),186⟩,⟨(3,0),t0,(0,0),22⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2)],[⟨(-1,0),t4,(0,1),63⟩,⟨(-1,1),t4,(0,1),350⟩,⟨(-1,2),t4,(0,1),130⟩,⟨(-1,3),t6,(3,1),313⟩,⟨(0,-1),t1,(0,3),11⟩,⟨(0,4),t0,(0,0),162⟩,⟨(1,-1),t1,(0,3),200⟩,⟨(1,1),t0,(0,0),178⟩,⟨(1,3),t1,(0,3),180⟩,⟨(2,0),t0,(0,0),186⟩,⟨(2,1),t0,(0,0),23⟩,⟨(2,3),t0,(0,0),24⟩,⟨(3,2),t0,(0,0),25⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4)],[⟨(-1,0),t5,(0,1),66⟩,⟨(-1,1),t3,(1,4),289⟩,⟨(-1,2),t3,(1,4),88⟩,⟨(-1,3),t3,(1,4),288⟩,⟨(0,-1),t0,(0,1),12⟩,⟨(0,4),t1,(0,4),158⟩,⟨(1,-1),t2,(1,1),287⟩,⟨(1,1),t0,(0,0),179⟩,⟨(1,2),t0,(0,0),20⟩,⟨(1,5),t0,(0,0),187⟩,⟨(2,0),t0,(0,0),188⟩,⟨(2,3),t0,(0,0),26⟩,⟨(2,4),t0,(0,0),189⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0)],[⟨(-1,0),t4,(0,1),205⟩,⟨(-1,1),t5,(0,2),76⟩,⟨(-1,2),t5,(0,2),272⟩,⟨(-1,3),t6,(3,1),67⟩,⟨(0,-1),t1,(0,3),163⟩,⟨(0,4),t0,(0,0),8⟩,⟨(1,-1),t1,(0,3),26⟩,⟨(1,1),t0,(0,0),19⟩,⟨(1,2),t1,(0,3),181⟩,⟨(1,4),t0,(0,0),188⟩,⟨(2,-1),t1,(0,3),193⟩,⟨(2,1),t0,(0,0),190⟩,⟨(2,3),t0,(0,0),191⟩,⟨(3,0),t0,(0,0),192⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1)],[⟨(-1,0),t5,(0,2),25⟩,⟨(-1,1),t5,(0,2),243⟩,⟨(-1,2),t5,(0,2),46⟩,⟨(-1,3),t5,(0,2),250⟩,⟨(0,-1),t0,(0,1),14⟩,⟨(0,4),t0,(0,0),166⟩,⟨(1,-1),t1,(0,3),215⟩,⟨(1,1),t0,(0,0),182⟩,⟨(1,2),t0,(0,0),21⟩,⟨(1,3),t0,(0,0),190⟩,⟨(2,-1),t1,(0,3),35⟩,⟨(2,2),t0,(0,0),194⟩,⟨(3,0),t4,(0,0),22⟩,⟨(3,1),t0,(0,0),195⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)],[⟨(-1,0),t4,(0,1),15⟩,⟨(-1,1),t5,(0,3),217⟩,⟨(-1,2),t5,(0,3),36⟩,⟨(-1,3),t5,(0,3),222⟩,⟨(0,-1),t0,(0,1),15⟩,⟨(0,4),t0,(0,0),167⟩,⟨(1,-1),t1,(0,3),217⟩,⟨(1,1),t0,(0,0),183⟩,⟨(1,2),t0,(0,0),22⟩,⟨(1,3),t0,(0,0),192⟩,⟨(2,-1),t1,(0,3),36⟩,⟨(2,1),t4,(0,0),22⟩,⟨(3,-1),t1,(0,3),222⟩,⟨(3,1),t4,(0,0),192⟩,⟨(4,0),t4,(0,0),167⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),98⟩,⟨(-1,1),t0,(1,0),139⟩,⟨(-1,2),t1,(1,3),140⟩,⟨(-1,3),t6,(3,1),320⟩,⟨(0,-1),t1,(0,3),10⟩,⟨(0,4),t0,(0,0),168⟩,⟨(1,0),t0,(0,0),18⟩,⟨(1,3),t1,(0,3),178⟩,⟨(2,0),t0,(0,0),197⟩,⟨(2,2),t0,(0,0),198⟩,⟨(3,1),t0,(0,0),199⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),281⟩,⟨(-1,1),t3,(1,4),87⟩,⟨(-1,2),t3,(1,4),86⟩,⟨(-1,3),t3,(1,4),85⟩,⟨(0,-1),t0,(0,1),169⟩,⟨(0,4),t1,(0,4),5⟩,⟨(1,0),t0,(0,0),179⟩,⟨(1,2),t0,(0,0),196⟩,⟨(1,5),t0,(0,0),27⟩,⟨(2,1),t0,(0,0),200⟩,⟨(2,3),t0,(0,0),357⟩,⟨(2,4),t0,(0,0),28⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),284⟩,⟨(-1,1),t2,(2,0),110⟩,⟨(-1,2),t2,(2,0),111⟩,⟨(-1,3),t2,(2,0),112⟩,⟨(0,-1),t0,(0,1),170⟩,⟨(0,4),t0,(0,0),13⟩,⟨(1,0),t0,(0,0),182⟩,⟨(1,2),t0,(0,0),197⟩,⟨(1,3),t1,(0,3),24⟩,⟨(2,-1),t1,(0,3),211⟩,⟨(2,2),t0,(0,0),30⟩,⟨(3,0),t0,(0,0),201⟩,⟨(3,1),t0,(0,0),31⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),311⟩,⟨(-1,1),t2,(2,0),130⟩,⟨(-1,2),t2,(2,0),131⟩,⟨(-1,3),t6,(3,1),109⟩,⟨(0,-1),t1,(0,3),170⟩,⟨(0,4),t0,(0,0),14⟩,⟨(1,0),t0,(0,0),184⟩,⟨(1,2),t0,(0,0),198⟩,⟨(1,3),t1,(0,3),23⟩,⟨(2,0),t0,(0,0),30⟩,⟨(2,3),t0,(0,0),202⟩,⟨(3,1),t0,(0,0),32⟩,⟨(3,2),t0,(0,0),203⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),305⟩,⟨(-1,1),t4,(0,1),136⟩,⟨(-1,2),t1,(1,3),141⟩,⟨(-1,3),t6,(3,1),116⟩,⟨(0,-1),t0,(0,1),171⟩,⟨(0,4),t0,(0,0),15⟩,⟨(1,0),t0,(0,0),185⟩,⟨(1,2),t0,(0,0),199⟩,⟨(1,3),t1,(0,3),25⟩,⟨(2,0),t0,(0,0),31⟩,⟨(2,2),t0,(0,0),32⟩,⟨(3,0),t0,(0,0),204⟩,⟨(3,2),t0,(0,0),205⟩,⟨(4,1),t0,(0,0),206⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),48⟩,⟨(-1,1),t3,(1,4),358⟩,⟨(-1,2),t3,(1,4),47⟩,⟨(-1,3),t3,(1,4),251⟩,⟨(0,-1),t0,(0,1),16⟩,⟨(0,4),t1,(0,4),157⟩,⟨(1,0),t0,(0,0),20⟩,⟨(1,1),t0,(0,0),196⟩,⟨(1,5),t0,(0,0),207⟩,⟨(2,2),t0,(0,0),208⟩,⟨(2,3),t0,(0,0),33⟩,⟨(2,4),t0,(0,0),209⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5)],[⟨(-1,0),t3,(1,5),255⟩,⟨(-1,1),t3,(1,5),71⟩,⟨(-1,2),t3,(1,5),254⟩,⟨(-1,3),t3,(1,5),70⟩,⟨(0,-1),t0,(0,1),172⟩,⟨(0,4),t0,(0,0),16⟩,⟨(0,5),t0,(0,0),175⟩,⟨(1,0),t0,(0,0),187⟩,⟨(1,1),t0,(0,0),27⟩,⟨(1,2),t0,(0,0),207⟩,⟨(1,6),t0,(0,0),212⟩,⟨(2,3),t0,(0,0),213⟩,⟨(2,4),t0,(0,0),34⟩,⟨(2,5),t0,(0,0),214⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),123⟩,⟨(-1,1),t0,(1,0),366⟩,⟨(-1,2),t7,(4,2),143⟩,⟨(-1,3),t7,(4,2),141⟩,⟨(0,-1),t0,(0,1),17⟩,⟨(0,4),t1,(0,4),159⟩,⟨(1,0),t0,(0,0),26⟩,⟨(1,1),t0,(0,0),357⟩,⟨(1,2),t0,(0,0),33⟩,⟨(1,5),t0,(0,0),213⟩,⟨(2,2),t0,(0,0),215⟩,⟨(2,4),t0,(0,0),216⟩,⟨(3,3),t0,(0,0),217⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4)],[⟨(-1,0),t7,(4,2),334⟩,⟨(-1,1),t7,(4,2),108⟩,⟨(-1,2),t7,(4,2),331⟩,⟨(-1,3),t7,(4,2),101⟩,⟨(0,-1),t0,(0,1),173⟩,⟨(0,4),t1,(0,4),6⟩,⟨(1,0),t0,(0,0),189⟩,⟨(1,1),t0,(0,0),28⟩,⟨(1,2),t0,(0,0),209⟩,⟨(1,5),t0,(0,0),34⟩,⟨(2,3),t0,(0,0),216⟩,⟨(2,5),t0,(0,0),218⟩,⟨(3,4),t0,(0,0),219⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),338⟩,⟨(-1,1),t3,(2,4),117⟩,⟨(-1,2),t3,(2,4),337⟩,⟨(-1,3),t3,(2,4),116⟩,⟨(0,-1),t0,(0,1),174⟩,⟨(0,4),t1,(0,4),13⟩,⟨(1,0),t0,(0,0),193⟩,⟨(1,1),t0,(0,0),29⟩,⟨(1,2),t0,(0,0),210⟩,⟨(1,4),t0,(0,0),216⟩,⟨(2,2),t0,(0,0),35⟩,⟨(2,5),t0,(0,0),220⟩,⟨(3,3),t0,(0,0),36⟩,⟨(3,4),t0,(0,0),221⟩]⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4)],[⟨(-1,0),t3,(1,4),238⟩,⟨(-1,1),t3,(1,4),43⟩,⟨(-1,2),t3,(1,4),237⟩,⟨(-1,4),t3,(1,4),236⟩,⟨(0,-1),t0,(0,1),175⟩,⟨(0,3),t1,(0,4),157⟩,⟨(0,5),t0,(0,0),223⟩,⟨(1,0),t0,(0,0),224⟩,⟨(1,1),t3,(1,4),20⟩,⟨(1,5),t3,(1,5),27⟩,⟨(2,2),t0,(0,0),37⟩,⟨(2,3),t0,(0,0),225⟩,⟨(2,4),t0,(0,0),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)],[⟨(-1,0),t4,(0,1),198⟩,⟨(-1,1),t5,(0,2),50⟩,⟨(-1,2),t5,(0,2),253⟩,⟨(0,-1),t1,(0,2),178⟩,⟨(0,3),t0,(0,0),177⟩,⟨(1,-1),t1,(0,2),40⟩,⟨(1,3),t0,(0,0),39⟩,⟨(2,-1),t1,(0,2),230⟩,⟨(2,1),t0,(0,0),228⟩,⟨(2,2),t0,(0,0),41⟩,⟨(3,0),t4,(0,0),182⟩]⟩]

private def growth6_2 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)],[⟨(-1,0),t4,(0,1),50⟩,⟨(-1,1),t4,(0,1),348⟩,⟨(-1,2),t6,(2,1),50⟩,⟨(0,-1),t1,(0,2),18⟩,⟨(0,3),t0,(0,0),18⟩,⟨(1,-1),t1,(0,2),226⟩,⟨(1,3),t0,(0,0),226⟩,⟨(2,0),t0,(0,0),228⟩,⟨(2,2),t1,(0,2),228⟩,⟨(3,1),t0,(0,0),229⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),252⟩,⟨(-1,1),t3,(2,2),103⟩,⟨(-1,2),t6,(2,1),283⟩,⟨(0,-1),t1,(0,2),197⟩,⟨(0,3),t0,(0,0),184⟩,⟨(1,-1),t1,(0,2),49⟩,⟨(1,2),t1,(0,2),228⟩,⟨(2,0),t4,(0,0),41⟩,⟨(2,3),t0,(0,0),231⟩,⟨(3,1),t0,(0,0),42⟩,⟨(3,2),t0,(0,0),232⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),251⟩,⟨(-1,1),t4,(0,1),126⟩,⟨(-1,2),t6,(2,1),303⟩,⟨(0,-1),t1,(0,2),199⟩,⟨(0,3),t0,(0,0),185⟩,⟨(1,-1),t1,(0,2),51⟩,⟨(1,2),t0,(0,0),229⟩,⟨(2,0),t4,(0,0),39⟩,⟨(2,2),t0,(0,0),42⟩,⟨(3,0),t0,(0,0),233⟩,⟨(3,2),t0,(0,0),234⟩,⟨(4,1),t0,(0,0),235⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0)],[⟨(-1,0),t4,(0,1),203⟩,⟨(-1,1),t5,(0,2),74⟩,⟨(-1,2),t5,(0,2),267⟩,⟨(0,-1),t0,(0,1),200⟩,⟨(0,3),t1,(0,3),181⟩,⟨(1,-1),t0,(0,1),125⟩,⟨(1,1),t0,(0,0),39⟩,⟨(1,4),t0,(0,0),236⟩,⟨(2,-1),t2,(2,1),335⟩,⟨(2,1),t0,(0,0),239⟩,⟨(2,2),t0,(0,0),44⟩,⟨(2,3),t0,(0,0),240⟩,⟨(3,0),t4,(0,0),195⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),361⟩,⟨(-1,1),t4,(0,1),129⟩,⟨(-1,2),t4,(0,1),131⟩,⟨(0,-1),t0,(0,1),357⟩,⟨(0,3),t1,(0,3),180⟩,⟨(1,-1),t1,(0,3),125⟩,⟨(1,1),t0,(0,0),40⟩,⟨(1,4),t0,(0,0),237⟩,⟨(2,0),t0,(0,0),44⟩,⟨(2,1),t0,(0,0),241⟩,⟨(2,3),t0,(0,0),242⟩,⟨(3,2),t0,(0,0),243⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),65⟩,⟨(-1,1),t7,(3,2),330⟩,⟨(-1,2),t7,(3,2),99⟩,⟨(0,-1),t0,(0,1),28⟩,⟨(0,3),t1,(0,3),19⟩,⟨(1,-1),t7,(3,2),333⟩,⟨(1,1),t0,(0,0),227⟩,⟨(1,4),t0,(0,0),43⟩,⟨(2,0),t0,(0,0),240⟩,⟨(2,2),t0,(0,0),242⟩,⟨(2,4),t0,(0,0),244⟩,⟨(3,3),t0,(0,0),245⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)],[⟨(-1,0),t5,(0,2),23⟩,⟨(-1,1),t5,(0,2),241⟩,⟨(-1,2),t5,(0,2),45⟩,⟨(0,-1),t1,(0,2),23⟩,⟨(0,3),t0,(0,0),21⟩,⟨(1,-1),t1,(0,2),241⟩,⟨(1,1),t0,(0,0),228⟩,⟨(1,3),t0,(0,0),239⟩,⟨(2,-1),t1,(0,2),45⟩,⟨(2,2),t0,(0,0),246⟩,⟨(3,0),t4,(0,0),21⟩,⟨(3,1),t4,(0,0),239⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2)],[⟨(-1,0),t4,(0,1),202⟩,⟨(-1,1),t5,(0,2),73⟩,⟨(-1,2),t6,(2,1),202⟩,⟨(0,-1),t1,(0,2),186⟩,⟨(0,3),t0,(0,0),186⟩,⟨(1,-1),t1,(0,2),44⟩,⟨(1,1),t0,(0,0),41⟩,⟨(1,3),t0,(0,0),44⟩,⟨(2,-1),t1,(0,2),247⟩,⟨(2,1),t0,(0,0),246⟩,⟨(2,3),t0,(0,0),247⟩,⟨(3,0),t4,(0,0),194⟩,⟨(3,2),t6,(2,0),194⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3)],[⟨(-1,0),t4,(0,1),64⟩,⟨(-1,1),t3,(2,3),336⟩,⟨(-1,2),t3,(2,3),109⟩,⟨(0,-1),t0,(0,1),29⟩,⟨(0,3),t0,(0,0),24⟩,⟨(1,-1),t3,(2,3),335⟩,⟨(1,1),t0,(0,0),230⟩,⟨(1,3),t0,(0,0),242⟩,⟨(2,0),t0,(0,0),247⟩,⟨(2,1),t0,(0,0),45⟩,⟨(2,4),t0,(0,0),248⟩,⟨(3,2),t0,(0,0),46⟩,⟨(3,3),t0,(0,0),249⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),310⟩,⟨(-1,1),t4,(0,1),140⟩,⟨(-1,2),t1,(1,3),351⟩,⟨(0,-1),t0,(0,1),208⟩,⟨(0,3),t1,(0,3),178⟩,⟨(1,0),t0,(0,0),226⟩,⟨(1,4),t0,(0,0),251⟩,⟨(2,0),t0,(0,0),49⟩,⟨(2,2),t0,(0,0),50⟩,⟨(2,3),t0,(0,0),252⟩,⟨(3,1),t0,(0,0),51⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),104⟩,⟨(-1,1),t0,(1,0),367⟩,⟨(-1,2),t7,(3,2),140⟩,⟨(0,-1),t0,(0,1),33⟩,⟨(0,3),t1,(0,3),18⟩,⟨(1,0),t0,(0,0),40⟩,⟨(1,4),t0,(0,0),47⟩,⟨(2,1),t0,(0,0),50⟩,⟨(2,3),t0,(0,0),52⟩,⟨(3,2),t0,(0,0),53⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),324⟩,⟨(-1,1),t7,(3,2),104⟩,⟨(-1,2),t7,(3,2),310⟩,⟨(0,-1),t0,(0,1),209⟩,⟨(0,3),t1,(0,3),177⟩,⟨(1,0),t0,(0,0),227⟩,⟨(1,4),t0,(0,0),358⟩,⟨(2,1),t0,(0,0),252⟩,⟨(2,2),t0,(0,0),52⟩,⟨(2,4),t0,(0,0),54⟩,⟨(3,3),t0,(0,0),55⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),321⟩,⟨(-1,1),t3,(2,3),104⟩,⟨(-1,2),t3,(2,3),320⟩,⟨(0,-1),t0,(0,1),210⟩,⟨(0,3),t1,(0,3),197⟩,⟨(1,0),t0,(0,0),230⟩,⟨(1,3),t0,(0,0),52⟩,⟨(2,1),t0,(0,0),253⟩,⟨(2,4),t0,(0,0),56⟩,⟨(3,2),t0,(0,0),359⟩,⟨(3,3),t0,(0,0),57⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)],[⟨(-1,0),t2,(2,0),59⟩,⟨(-1,1),t2,(2,0),360⟩,⟨(-1,2),t3,(2,2),59⟩,⟨(0,-1),t1,(0,2),30⟩,⟨(0,3),t0,(0,0),30⟩,⟨(1,0),t4,(0,0),41⟩,⟨(1,2),t6,(2,0),41⟩,⟨(2,-1),t3,(2,2),30⟩,⟨(2,3),t2,(2,0),30⟩,⟨(3,0),t0,(0,0),59⟩,⟨(3,1),t0,(0,0),360⟩,⟨(3,2),t1,(0,2),59⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,0)],[⟨(-1,0),t4,(0,1),279⟩,⟨(-1,1),t5,(0,3),87⟩,⟨(-1,2),t5,(0,3),286⟩,⟨(0,-1),t1,(0,2),203⟩,⟨(0,3),t0,(0,0),201⟩,⟨(1,0),t4,(0,0),177⟩,⟨(1,2),t1,(0,2),232⟩,⟨(2,-1),t1,(0,2),361⟩,⟨(2,2),t0,(0,0),59⟩,⟨(3,-1),t1,(0,2),65⟩,⟨(3,1),t0,(0,0),60⟩,⟨(4,0),t5,(0,4),38⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),85⟩,⟨(-1,1),t4,(0,1),364⟩,⟨(-1,2),t6,(2,1),95⟩,⟨(0,-1),t1,(0,2),32⟩,⟨(0,3),t0,(0,0),31⟩,⟨(1,0),t4,(0,0),39⟩,⟨(1,2),t1,(0,2),42⟩,⟨(2,-1),t1,(0,2),63⟩,⟨(2,2),t0,(0,0),360⟩,⟨(3,0),t0,(0,0),60⟩,⟨(3,2),t0,(0,0),61⟩,⟨(4,1),t0,(0,0),62⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)],[⟨(-1,0),t3,(2,3),268⟩,⟨(-1,1),t3,(2,3),80⟩,⟨(-1,2),t3,(2,3),267⟩,⟨(0,-1),t0,(0,1),211⟩,⟨(0,3),t0,(0,0),202⟩,⟨(1,0),t0,(0,0),231⟩,⟨(1,2),t0,(0,0),253⟩,⟨(1,3),t3,(2,3),45⟩,⟨(2,0),t2,(2,0),30⟩,⟨(2,4),t3,(2,4),35⟩,⟨(3,1),t0,(0,0),63⟩,⟨(3,2),t0,(0,0),361⟩,⟨(3,3),t0,(0,0),64⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1)],[⟨(-1,0),t4,(0,1),288⟩,⟨(-1,1),t2,(3,0),122⟩,⟨(-1,2),t6,(2,1),304⟩,⟨(0,-1),t1,(0,2),205⟩,⟨(0,3),t0,(0,0),204⟩,⟨(1,0),t0,(0,0),233⟩,⟨(1,2),t1,(0,2),234⟩,⟨(2,0),t0,(0,0),60⟩,⟨(2,2),t1,(0,2),61⟩,⟨(3,-1),t1,(0,2),67⟩,⟨(3,2),t0,(0,0),362⟩,⟨(4,0),t0,(0,0),66⟩,⟨(4,1),t0,(0,0),363⟩]⟩]

private def growth6_3 : List GrowthEntry := [
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),299⟩,⟨(-1,1),t4,(0,1),133⟩,⟨(-1,2),t6,(2,1),299⟩,⟨(0,-1),t1,(0,2),206⟩,⟨(0,3),t0,(0,0),206⟩,⟨(1,0),t0,(0,0),235⟩,⟨(1,2),t1,(0,2),235⟩,⟨(2,0),t0,(0,0),62⟩,⟨(2,2),t1,(0,2),62⟩,⟨(3,0),t0,(0,0),363⟩,⟨(3,2),t1,(0,2),363⟩,⟨(4,0),t0,(0,0),68⟩,⟨(4,2),t1,(0,2),68⟩,⟨(5,1),t0,(0,0),69⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,0),t4,(0,1),341⟩,⟨(-1,1),t0,(1,0),142⟩,⟨(-1,2),t4,(0,1),354⟩,⟨(0,-1),t0,(0,1),213⟩,⟨(0,3),t0,(0,0),208⟩,⟨(0,4),t0,(0,0),37⟩,⟨(1,0),t0,(0,0),237⟩,⟨(1,1),t0,(0,0),47⟩,⟨(1,5),t0,(0,0),70⟩,⟨(2,1),t0,(0,0),256⟩,⟨(2,3),t0,(0,0),257⟩,⟨(2,4),t0,(0,0),72⟩,⟨(3,2),t0,(0,0),258⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),121⟩,⟨(-1,1),t0,(1,0),368⟩,⟨(-1,2),t3,(2,4),142⟩,⟨(0,-1),t0,(0,1),34⟩,⟨(0,3),t0,(0,0),33⟩,⟨(0,4),t0,(0,0),225⟩,⟨(1,0),t0,(0,0),43⟩,⟨(1,1),t0,(0,0),358⟩,⟨(1,5),t0,(0,0),254⟩,⟨(2,2),t0,(0,0),257⟩,⟨(2,4),t0,(0,0),259⟩,⟨(3,3),t0,(0,0),260⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4)],[⟨(-1,0),t4,(0,1),343⟩,⟨(-1,1),t7,(4,2),121⟩,⟨(-1,2),t7,(4,2),341⟩,⟨(0,-1),t0,(0,1),214⟩,⟨(0,3),t0,(0,0),209⟩,⟨(0,4),t0,(0,0),38⟩,⟨(1,0),t0,(0,0),238⟩,⟨(1,1),t0,(0,0),48⟩,⟨(1,5),t0,(0,0),71⟩,⟨(2,2),t0,(0,0),72⟩,⟨(2,3),t0,(0,0),259⟩,⟨(2,5),t0,(0,0),261⟩,⟨(3,4),t0,(0,0),262⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),336⟩,⟨(-1,1),t3,(2,3),129⟩,⟨(-1,2),t3,(2,3),350⟩,⟨(0,-1),t0,(0,1),215⟩,⟨(0,3),t1,(0,3),184⟩,⟨(1,0),t0,(0,0),241⟩,⟨(1,1),t0,(0,0),50⟩,⟨(1,4),t0,(0,0),256⟩,⟨(2,0),t0,(0,0),73⟩,⟨(2,3),t3,(2,3),231⟩,⟨(3,1),t0,(0,0),74⟩,⟨(3,2),t0,(0,0),75⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3)],[⟨(-1,0),t7,(3,2),298⟩,⟨(-1,1),t7,(3,2),92⟩,⟨(-1,2),t7,(3,2),295⟩,⟨(0,-1),t0,(0,1),216⟩,⟨(0,3),t1,(0,3),182⟩,⟨(1,0),t0,(0,0),242⟩,⟨(1,1),t0,(0,0),52⟩,⟨(1,4),t0,(0,0),257⟩,⟨(2,1),t3,(2,3),231⟩,⟨(2,4),t3,(2,4),56⟩,⟨(3,2),t0,(0,0),263⟩,⟨(3,3),t7,(3,3),55⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,0),t4,(0,1),337⟩,⟨(-1,1),t0,(1,0),143⟩,⟨(-1,2),t1,(1,3),352⟩,⟨(0,-1),t0,(0,1),217⟩,⟨(0,3),t1,(0,3),185⟩,⟨(1,0),t0,(0,0),243⟩,⟨(1,1),t0,(0,0),53⟩,⟨(1,4),t0,(0,0),258⟩,⟨(2,1),t0,(0,0),75⟩,⟨(2,3),t0,(0,0),263⟩,⟨(3,1),t0,(0,0),76⟩,⟨(3,3),t0,(0,0),77⟩,⟨(4,2),t0,(0,0),78⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),329⟩,⟨(-1,1),t3,(2,4),107⟩,⟨(-1,2),t3,(2,4),328⟩,⟨(0,-1),t0,(0,1),218⟩,⟨(0,3),t0,(0,0),210⟩,⟨(1,0),t0,(0,0),244⟩,⟨(1,1),t0,(0,0),54⟩,⟨(1,4),t0,(0,0),259⟩,⟨(2,2),t3,(2,4),56⟩,⟨(2,5),t0,(0,0),264⟩,⟨(3,3),t0,(0,0),79⟩,⟨(3,4),t0,(0,0),265⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3)],[⟨(-1,0),t7,(3,3),266⟩,⟨(-1,1),t7,(3,3),79⟩,⟨(-1,2),t7,(3,3),260⟩,⟨(0,-1),t0,(0,1),219⟩,⟨(0,3),t1,(0,3),183⟩,⟨(1,0),t0,(0,0),245⟩,⟨(1,1),t0,(0,0),55⟩,⟨(1,4),t0,(0,0),260⟩,⟨(2,2),t7,(3,3),55⟩,⟨(2,4),t0,(0,0),79⟩,⟨(3,2),t7,(3,3),245⟩,⟨(3,4),t0,(0,0),266⟩,⟨(4,3),t7,(3,4),219⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),271⟩,⟨(-1,1),t3,(2,4),81⟩,⟨(-1,2),t3,(2,4),270⟩,⟨(0,-1),t0,(0,1),220⟩,⟨(0,3),t0,(0,0),211⟩,⟨(1,0),t0,(0,0),248⟩,⟨(1,1),t0,(0,0),56⟩,⟨(1,3),t3,(2,4),56⟩,⟨(1,4),t3,(2,4),248⟩,⟨(2,1),t3,(2,4),211⟩,⟨(2,5),t3,(2,5),220⟩,⟨(3,2),t0,(0,0),270⟩,⟨(3,3),t0,(0,0),81⟩,⟨(3,4),t0,(0,0),271⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),117⟩,⟨(-1,1),t7,(3,3),366⟩,⟨(-1,2),t7,(3,3),138⟩,⟨(0,-1),t0,(0,1),36⟩,⟨(0,3),t1,(0,3),31⟩,⟨(1,0),t0,(0,0),46⟩,⟨(1,1),t0,(0,0),359⟩,⟨(1,3),t0,(0,0),263⟩,⟨(2,1),t0,(0,0),80⟩,⟨(2,4),t0,(0,0),270⟩,⟨(3,1),t0,(0,0),272⟩,⟨(3,3),t0,(0,0),273⟩,⟨(4,2),t0,(0,0),274⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3)],[⟨(-1,0),t7,(3,3),317⟩,⟨(-1,1),t7,(3,3),102⟩,⟨(-1,2),t7,(3,3),308⟩,⟨(0,-1),t0,(0,1),221⟩,⟨(0,3),t1,(0,3),201⟩,⟨(1,0),t0,(0,0),249⟩,⟨(1,1),t0,(0,0),57⟩,⟨(1,3),t7,(3,3),55⟩,⟨(2,1),t0,(0,0),268⟩,⟨(2,4),t0,(0,0),81⟩,⟨(3,2),t0,(0,0),273⟩,⟨(3,4),t0,(0,0),275⟩,⟨(4,3),t7,(3,4),262⟩]⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3)],[⟨(-1,0),t4,(0,1),338⟩,⟨(-1,1),t3,(3,3),123⟩,⟨(-1,2),t3,(3,3),344⟩,⟨(0,-1),t0,(0,1),222⟩,⟨(0,3),t1,(0,3),204⟩,⟨(1,0),t0,(0,0),250⟩,⟨(1,1),t0,(0,0),58⟩,⟨(1,3),t0,(0,0),77⟩,⟨(2,1),t0,(0,0),269⟩,⟨(2,3),t0,(0,0),273⟩,⟨(3,1),t3,(3,3),67⟩,⟨(3,4),t0,(0,0),276⟩,⟨(4,2),t0,(0,0),82⟩,⟨(4,3),t0,(0,0),277⟩]⟩,
⟨[(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)],[⟨(-1,0),t4,(0,1),333⟩,⟨(-1,1),t2,(1,0),125⟩,⟨(-1,3),t3,(1,4),125⟩,⟨(-1,4),t6,(4,1),333⟩,⟨(0,-1),t0,(0,1),223⟩,⟨(0,2),t0,(0,0),9⟩,⟨(0,5),t1,(0,5),223⟩,⟨(1,0),t2,(1,0),179⟩,⟨(1,4),t3,(1,4),179⟩,⟨(2,1),t0,(0,0),279⟩,⟨(2,2),t0,(0,0),83⟩,⟨(2,3),t1,(0,4),279⟩]⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),99⟩,⟨(-1,1),t7,(3,2),131⟩,⟨(-1,3),t6,(3,1),267⟩,⟨(0,-1),t0,(0,1),37⟩,⟨(0,2),t1,(0,3),178⟩,⟨(0,4),t0,(0,0),279⟩,⟨(1,0),t0,(0,0),84⟩,⟨(1,4),t0,(0,0),85⟩,⟨(2,0),t0,(0,0),282⟩,⟨(2,2),t0,(0,0),283⟩,⟨(2,3),t6,(3,0),59⟩,⟨(3,1),t0,(0,0),284⟩]⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),330⟩,⟨(-1,1),t7,(3,2),129⟩,⟨(-1,3),t6,(3,1),74⟩,⟨(0,-1),t0,(0,1),225⟩,⟨(0,2),t1,(0,3),18⟩,⟨(0,4),t0,(0,0),83⟩,⟨(1,0),t0,(0,0),280⟩,⟨(1,4),t0,(0,0),86⟩,⟨(2,1),t0,(0,0),283⟩,⟨(2,3),t7,(3,2),232⟩,⟨(3,2),t0,(0,0),285⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,0),t4,(0,1),53⟩,⟨(-1,1),t5,(0,2),349⟩,⟨(0,-1),t0,(0,1),47⟩,⟨(0,2),t0,(0,0),226⟩,⟨(0,3),t0,(0,0),84⟩,⟨(1,-1),t0,(0,1),347⟩,⟨(1,4),t0,(0,0),89⟩,⟨(2,0),t4,(0,0),229⟩,⟨(2,2),t0,(0,0),292⟩,⟨(2,3),t0,(0,0),91⟩,⟨(3,1),t0,(0,0),293⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)],[⟨(-1,0),t4,(0,1),359⟩,⟨(-1,1),t4,(0,1),128⟩,⟨(0,-1),t0,(0,1),358⟩,⟨(0,2),t0,(0,0),40⟩,⟨(0,3),t0,(0,0),280⟩,⟨(1,-1),t0,(0,1),127⟩,⟨(1,4),t0,(0,0),290⟩,⟨(2,0),t4,(0,0),42⟩,⟨(2,1),t0,(0,0),292⟩,⟨(2,3),t0,(0,0),294⟩,⟨(3,2),t0,(0,0),295⟩]⟩]

private def growth6_4 : List GrowthEntry := [
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3)],[⟨(-1,0),t4,(0,1),58⟩,⟨(-1,1),t7,(3,2),339⟩,⟨(0,-1),t0,(0,1),48⟩,⟨(0,2),t0,(0,0),227⟩,⟨(0,3),t6,(3,0),60⟩,⟨(1,-1),t7,(3,2),342⟩,⟨(1,4),t0,(0,0),90⟩,⟨(2,0),t4,(0,0),234⟩,⟨(2,1),t0,(0,0),91⟩,⟨(2,2),t0,(0,0),294⟩,⟨(2,4),t0,(0,0),296⟩,⟨(3,3),t7,(3,3),273⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),52⟩,⟨(-1,1),t7,(2,2),292⟩,⟨(0,-1),t0,(0,1),52⟩,⟨(0,2),t1,(0,2),228⟩,⟨(1,-1),t3,(2,2),292⟩,⟨(1,3),t0,(0,0),292⟩,⟨(2,0),t2,(2,0),228⟩,⟨(2,3),t3,(2,3),52⟩,⟨(3,1),t4,(0,0),292⟩,⟨(3,2),t7,(2,3),52⟩]⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3)],[⟨(-1,0),t4,(0,1),57⟩,⟨(-1,1),t3,(2,3),315⟩,⟨(0,-1),t0,(0,1),54⟩,⟨(0,2),t0,(0,0),230⟩,⟨(1,-1),t3,(2,3),306⟩,⟨(1,3),t0,(0,0),294⟩,⟨(2,0),t4,(0,0),232⟩,⟨(2,1),t3,(2,3),52⟩,⟨(2,4),t3,(2,4),259⟩,⟨(3,2),t0,(0,0),92⟩,⟨(3,3),t0,(0,0),297⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1)],[⟨(-1,0),t4,(0,1),101⟩,⟨(-1,1),t4,(0,1),141⟩,⟨(0,-1),t0,(0,1),70⟩,⟨(0,2),t0,(0,0),251⟩,⟨(0,3),t0,(0,0),85⟩,⟨(0,4),t0,(0,0),288⟩,⟨(1,0),t0,(0,0),89⟩,⟨(1,5),t0,(0,0),299⟩,⟨(2,0),t0,(0,0),302⟩,⟨(2,2),t0,(0,0),303⟩,⟨(2,3),t0,(0,0),95⟩,⟨(2,4),t0,(0,0),304⟩,⟨(3,1),t0,(0,0),305⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,0),t4,(0,1),331⟩,⟨(-1,1),t4,(0,1),143⟩,⟨(0,-1),t0,(0,1),254⟩,⟨(0,2),t0,(0,0),47⟩,⟨(0,3),t0,(0,0),86⟩,⟨(0,4),t0,(0,0),88⟩,⟨(1,0),t0,(0,0),290⟩,⟨(1,5),t0,(0,0),93⟩,⟨(2,1),t0,(0,0),303⟩,⟨(2,3),t0,(0,0),306⟩,⟨(2,4),t0,(0,0),96⟩,⟨(3,2),t0,(0,0),307⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,0),t4,(0,1),108⟩,⟨(-1,1),t3,(2,4),366⟩,⟨(0,-1),t0,(0,1),71⟩,⟨(0,2),t0,(0,0),358⟩,⟨(0,3),t0,(0,0),87⟩,⟨(0,4),t0,(0,0),289⟩,⟨(1,0),t0,(0,0),90⟩,⟨(1,5),t0,(0,0),300⟩,⟨(2,1),t0,(0,0),95⟩,⟨(2,2),t0,(0,0),306⟩,⟨(2,4),t3,(2,4),296⟩,⟨(3,3),t0,(0,0),308⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4)],[⟨(-1,0),t4,(0,1),334⟩,⟨(-1,1),t7,(4,2),123⟩,⟨(0,-1),t0,(0,1),255⟩,⟨(0,2),t0,(0,0),48⟩,⟨(0,3),t0,(0,0),281⟩,⟨(0,4),t6,(4,0),66⟩,⟨(1,0),t0,(0,0),291⟩,⟨(1,5),t0,(0,0),94⟩,⟨(2,1),t0,(0,0),304⟩,⟨(2,2),t0,(0,0),96⟩,⟨(2,3),t3,(2,4),296⟩,⟨(2,5),t0,(0,0),309⟩,⟨(3,4),t7,(4,3),277⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1)],[⟨(-1,0),t4,(0,1),285⟩,⟨(-1,1),t2,(2,0),97⟩,⟨(0,-1),t0,(0,1),256⟩,⟨(0,2),t0,(0,0),49⟩,⟨(0,3),t0,(0,0),282⟩,⟨(1,0),t4,(0,0),229⟩,⟨(1,4),t0,(0,0),302⟩,⟨(2,-1),t2,(2,1),256⟩,⟨(2,2),t2,(2,0),49⟩,⟨(2,3),t2,(2,0),282⟩,⟨(3,0),t5,(0,3),285⟩,⟨(3,1),t0,(0,0),97⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2)],[⟨(-1,0),t4,(0,1),315⟩,⟨(-1,1),t3,(2,3),128⟩,⟨(0,-1),t0,(0,1),257⟩,⟨(0,2),t0,(0,0),50⟩,⟨(0,3),t0,(0,0),283⟩,⟨(1,0),t0,(0,0),292⟩,⟨(1,4),t0,(0,0),303⟩,⟨(2,0),t2,(2,0),49⟩,⟨(2,3),t3,(2,3),230⟩,⟨(3,1),t0,(0,0),98⟩,⟨(3,2),t0,(0,0),310⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3)],[⟨(-1,0),t4,(0,1),100⟩,⟨(-1,1),t7,(3,2),111⟩,⟨(0,-1),t0,(0,1),72⟩,⟨(0,2),t0,(0,0),252⟩,⟨(0,3),t6,(3,0),59⟩,⟨(1,0),t0,(0,0),91⟩,⟨(1,4),t0,(0,0),95⟩,⟨(2,0),t2,(2,0),282⟩,⟨(2,2),t3,(2,3),230⟩,⟨(2,4),t3,(2,4),286⟩,⟨(3,1),t0,(0,0),311⟩,⟨(3,3),t7,(3,3),268⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),307⟩,⟨(-1,1),t4,(0,1),137⟩,⟨(0,-1),t0,(0,1),258⟩,⟨(0,2),t0,(0,0),51⟩,⟨(0,3),t0,(0,0),284⟩,⟨(1,0),t0,(0,0),293⟩,⟨(1,4),t0,(0,0),305⟩,⟨(2,0),t0,(0,0),97⟩,⟨(2,2),t0,(0,0),98⟩,⟨(2,3),t0,(0,0),311⟩,⟨(3,0),t0,(0,0),312⟩,⟨(3,2),t0,(0,0),313⟩,⟨(4,1),t0,(0,0),314⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,0),t4,(0,1),328⟩,⟨(-1,1),t4,(0,1),142⟩,⟨(0,-1),t0,(0,1),260⟩,⟨(0,2),t0,(0,0),53⟩,⟨(0,3),t0,(0,0),285⟩,⟨(1,0),t0,(0,0),295⟩,⟨(1,4),t0,(0,0),307⟩,⟨(2,1),t0,(0,0),310⟩,⟨(2,3),t0,(0,0),315⟩,⟨(3,1),t0,(0,0),99⟩,⟨(3,3),t0,(0,0),100⟩,⟨(4,2),t0,(0,0),101⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4)],[⟨(-1,0),t3,(2,4),316⟩,⟨(-1,1),t3,(2,4),102⟩,⟨(0,-1),t0,(0,1),261⟩,⟨(0,2),t0,(0,0),54⟩,⟨(0,3),t0,(0,0),286⟩,⟨(1,0),t0,(0,0),296⟩,⟨(1,4),t3,(2,4),296⟩,⟨(2,1),t3,(2,4),286⟩,⟨(2,2),t3,(2,4),54⟩,⟨(2,5),t3,(2,5),261⟩,⟨(3,3),t0,(0,0),102⟩,⟨(3,4),t0,(0,0),316⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1)],[⟨(-1,0),t4,(0,1),86⟩,⟨(-1,1),t4,(0,1),132⟩,⟨(0,-1),t0,(0,1),75⟩,⟨(0,2),t1,(0,2),42⟩,⟨(1,0),t4,(0,0),226⟩,⟨(1,3),t0,(0,0),97⟩,⟨(2,-1),t1,(0,2),350⟩,⟨(2,2),t0,(0,0),103⟩,⟨(3,0),t5,(0,3),280⟩,⟨(3,2),t0,(0,0),318⟩,⟨(4,1),t0,(0,0),319⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),306⟩,⟨(-1,1),t7,(2,3),127⟩,⟨(0,-1),t0,(0,1),263⟩,⟨(0,2),t6,(2,0),39⟩,⟨(1,0),t4,(0,0),292⟩,⟨(1,3),t0,(0,0),98⟩,⟨(2,0),t0,(0,0),103⟩,⟨(2,3),t0,(0,0),320⟩,⟨(3,0),t0,(0,0),322⟩,⟨(3,2),t7,(2,3),227⟩,⟨(4,1),t0,(0,0),323⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1)],[⟨(-1,0),t4,(0,1),88⟩,⟨(-1,1),t2,(3,0),118⟩,⟨(0,-1),t0,(0,1),76⟩,⟨(0,2),t1,(0,2),234⟩,⟨(1,0),t4,(0,0),84⟩,⟨(1,3),t0,(0,0),312⟩,⟨(2,0),t5,(0,3),280⟩,⟨(2,2),t0,(0,0),322⟩,⟨(3,-1),t2,(3,1),272⟩,⟨(3,2),t3,(3,2),61⟩,⟨(4,0),t5,(0,4),289⟩,⟨(4,1),t0,(0,0),105⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2)],[⟨(-1,0),t4,(0,1),96⟩,⟨(-1,1),t3,(3,2),114⟩,⟨(0,-1),t0,(0,1),77⟩,⟨(0,2),t1,(0,2),233⟩,⟨(1,0),t4,(0,0),91⟩,⟨(1,3),t0,(0,0),313⟩,⟨(2,0),t0,(0,0),318⟩,⟨(2,2),t7,(2,3),227⟩,⟨(3,0),t3,(3,2),61⟩,⟨(3,3),t3,(3,3),269⟩,⟨(4,1),t0,(0,0),106⟩,⟨(4,2),t7,(2,4),281⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),93⟩,⟨(-1,1),t4,(0,1),134⟩,⟨(0,-1),t0,(0,1),78⟩,⟨(0,2),t1,(0,2),235⟩,⟨(1,0),t4,(0,0),89⟩,⟨(1,3),t0,(0,0),314⟩,⟨(2,0),t0,(0,0),319⟩,⟨(2,2),t0,(0,0),323⟩,⟨(3,0),t0,(0,0),105⟩,⟨(3,2),t0,(0,0),106⟩,⟨(4,0),t0,(0,0),325⟩,⟨(4,2),t0,(0,0),326⟩,⟨(5,1),t0,(0,0),327⟩]⟩]

private def growth6_5 : List GrowthEntry := [
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),107⟩,⟨(-1,1),t4,(0,1),368⟩,⟨(0,-1),t0,(0,1),79⟩,⟨(0,2),t0,(0,0),359⟩,⟨(1,0),t0,(0,0),92⟩,⟨(1,3),t0,(0,0),315⟩,⟨(2,1),t0,(0,0),104⟩,⟨(2,4),t0,(0,0),328⟩,⟨(3,1),t0,(0,0),330⟩,⟨(3,3),t7,(3,3),297⟩,⟨(4,2),t0,(0,0),331⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3)],[⟨(-1,0),t4,(0,1),332⟩,⟨(-1,1),t7,(3,3),107⟩,⟨(0,-1),t0,(0,1),265⟩,⟨(0,2),t0,(0,0),57⟩,⟨(1,0),t0,(0,0),297⟩,⟨(1,3),t7,(3,3),57⟩,⟨(2,1),t0,(0,0),321⟩,⟨(2,4),t0,(0,0),107⟩,⟨(3,2),t7,(3,3),297⟩,⟨(3,4),t0,(0,0),332⟩,⟨(4,3),t7,(3,4),265⟩]⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3)],[⟨(-1,0),t4,(0,1),329⟩,⟨(-1,1),t3,(3,3),121⟩,⟨(0,-1),t0,(0,1),266⟩,⟨(0,2),t0,(0,0),58⟩,⟨(1,0),t0,(0,0),298⟩,⟨(1,3),t0,(0,0),100⟩,⟨(2,1),t0,(0,0),324⟩,⟨(2,3),t7,(3,3),297⟩,⟨(3,1),t3,(3,3),65⟩,⟨(3,4),t3,(3,4),275⟩,⟨(4,2),t0,(0,0),108⟩,⟨(4,3),t7,(3,4),316⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(3,1)],[⟨(-1,0),t4,(0,1),87⟩,⟨(-1,1),t5,(0,3),364⟩,⟨(0,-1),t0,(0,1),80⟩,⟨(0,2),t0,(0,0),360⟩,⟨(1,0),t4,(0,0),40⟩,⟨(1,2),t0,(0,0),103⟩,⟨(2,-1),t1,(0,2),130⟩,⟨(2,3),t0,(0,0),110⟩,⟨(3,0),t5,(0,3),84⟩,⟨(3,2),t7,(2,3),91⟩,⟨(4,1),t0,(0,0),113⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1)],[⟨(-1,0),t4,(0,1),308⟩,⟨(-1,1),t4,(0,1),138⟩,⟨(0,-1),t0,(0,1),270⟩,⟨(0,2),t0,(0,0),63⟩,⟨(1,0),t4,(0,0),295⟩,⟨(1,2),t0,(0,0),320⟩,⟨(1,3),t0,(0,0),109⟩,⟨(2,0),t0,(0,0),110⟩,⟨(2,4),t0,(0,0),116⟩,⟨(3,0),t2,(3,0),312⟩,⟨(3,2),t0,(0,0),339⟩,⟨(3,3),t7,(3,3),112⟩,⟨(4,1),t0,(0,0),340⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,2)],[⟨(-1,0),t4,(0,1),102⟩,⟨(-1,1),t4,(0,1),366⟩,⟨(0,-1),t0,(0,1),81⟩,⟨(0,2),t0,(0,0),361⟩,⟨(1,0),t4,(0,0),92⟩,⟨(1,2),t0,(0,0),104⟩,⟨(1,3),t0,(0,0),336⟩,⟨(2,0),t0,(0,0),111⟩,⟨(2,4),t0,(0,0),337⟩,⟨(3,1),t0,(0,0),339⟩,⟨(3,3),t3,(3,3),298⟩,⟨(4,2),t0,(0,0),341⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,3)],[⟨(-1,0),t4,(0,1),317⟩,⟨(-1,1),t7,(3,3),117⟩,⟨(0,-1),t0,(0,1),271⟩,⟨(0,2),t0,(0,0),64⟩,⟨(1,0),t4,(0,0),298⟩,⟨(1,2),t0,(0,0),321⟩,⟨(1,3),t7,(3,3),64⟩,⟨(2,0),t0,(0,0),112⟩,⟨(2,4),t0,(0,0),117⟩,⟨(3,1),t7,(3,3),112⟩,⟨(3,2),t3,(3,3),298⟩,⟨(3,4),t3,(3,4),317⟩,⟨(4,3),t7,(3,4),271⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,1)],[⟨(-1,0),t4,(0,1),300⟩,⟨(-1,1),t4,(0,1),135⟩,⟨(0,-1),t0,(0,1),274⟩,⟨(0,2),t1,(0,2),62⟩,⟨(1,0),t4,(0,0),290⟩,⟨(1,2),t0,(0,0),323⟩,⟨(2,0),t0,(0,0),113⟩,⟨(2,3),t0,(0,0),340⟩,⟨(3,0),t0,(0,0),118⟩,⟨(3,2),t0,(0,0),342⟩,⟨(4,0),t0,(0,0),119⟩,⟨(4,2),t3,(4,2),115⟩,⟨(5,1),t0,(0,0),120⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,1)],[⟨(-1,0),t4,(0,1),94⟩,⟨(-1,1),t4,(0,1),365⟩,⟨(0,-1),t0,(0,1),82⟩,⟨(0,2),t1,(0,2),363⟩,⟨(1,0),t4,(0,0),90⟩,⟨(1,2),t0,(0,0),106⟩,⟨(2,0),t0,(0,0),114⟩,⟨(2,2),t0,(0,0),342⟩,⟨(3,0),t0,(0,0),122⟩,⟨(3,3),t0,(0,0),344⟩,⟨(4,0),t2,(4,0),325⟩,⟨(4,2),t7,(2,4),291⟩,⟨(5,1),t0,(0,0),345⟩]⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2)],[⟨(-1,0),t4,(0,1),301⟩,⟨(-1,1),t3,(4,2),124⟩,⟨(0,-1),t0,(0,1),278⟩,⟨(0,2),t1,(0,2),68⟩,⟨(1,0),t4,(0,0),291⟩,⟨(1,2),t0,(0,0),326⟩,⟨(2,0),t0,(0,0),115⟩,⟨(2,2),t3,(4,2),115⟩,⟨(3,0),t3,(4,2),326⟩,⟨(3,2),t7,(2,4),291⟩,⟨(4,0),t2,(4,0),68⟩,⟨(4,3),t3,(4,3),278⟩,⟨(5,1),t0,(0,0),124⟩,⟨(5,2),t7,(2,5),301⟩]⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1)],[⟨(-1,1),t2,(2,0),139⟩,⟨(-1,2),t2,(2,0),140⟩,⟨(0,0),t0,(0,0),226⟩,⟨(0,3),t1,(0,3),40⟩,⟨(1,-1),t1,(0,3),347⟩,⟨(1,4),t0,(0,0),126⟩,⟨(2,0),t2,(2,0),292⟩,⟨(2,2),t0,(0,0),348⟩,⟨(2,3),t7,(3,2),103⟩,⟨(3,1),t0,(0,0),349⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],[⟨(-1,1),t2,(2,0),136⟩,⟨(0,0),t0,(0,0),89⟩,⟨(0,2),t0,(0,0),126⟩,⟨(0,3),t0,(0,0),364⟩,⟨(0,4),t6,(4,0),122⟩,⟨(1,-1),t4,(1,0),144⟩,⟨(1,5),t0,(0,0),133⟩,⟨(2,0),t2,(2,0),89⟩,⟨(2,2),t2,(2,0),126⟩,⟨(2,3),t2,(2,0),364⟩,⟨(2,4),t7,(4,2),122⟩,⟨(3,1),t0,(0,0),136⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[⟨(-1,1),t5,(0,2),352⟩,⟨(0,0),t0,(0,0),290⟩,⟨(0,2),t0,(0,0),347⟩,⟨(0,3),t0,(0,0),132⟩,⟨(0,4),t6,(4,0),118⟩,⟨(1,-1),t4,(1,0),355⟩,⟨(1,5),t0,(0,0),134⟩,⟨(2,0),t5,(0,2),319⟩,⟨(2,1),t2,(2,0),126⟩,⟨(2,3),t3,(2,4),127⟩,⟨(2,4),t7,(4,2),114⟩,⟨(3,2),t0,(0,0),137⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],[⟨(-1,1),t3,(2,4),138⟩,⟨(0,0),t0,(0,0),90⟩,⟨(0,2),t0,(0,0),127⟩,⟨(0,3),t1,(0,4),364⟩,⟨(0,4),t6,(4,0),105⟩,⟨(1,-1),t3,(2,4),135⟩,⟨(1,5),t0,(0,0),135⟩,⟨(2,0),t5,(0,2),105⟩,⟨(2,1),t2,(2,0),364⟩,⟨(2,2),t3,(2,4),127⟩,⟨(2,4),t3,(2,4),90⟩,⟨(3,3),t0,(0,0),138⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[⟨(-1,1),t0,(1,0),353⟩,⟨(0,0),t0,(0,0),293⟩,⟨(0,2),t0,(0,0),349⟩,⟨(0,3),t6,(3,0),110⟩,⟨(1,-1),t4,(1,0),353⟩,⟨(1,4),t0,(0,0),136⟩,⟨(2,0),t4,(0,0),349⟩,⟨(2,2),t0,(0,0),139⟩,⟨(2,3),t6,(3,0),130⟩,⟨(3,0),t2,(3,0),110⟩,⟨(3,2),t2,(3,0),130⟩,⟨(4,1),t4,(0,0),136⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2)],[⟨(-1,1),t0,(1,0),354⟩,⟨(0,0),t0,(0,0),295⟩,⟨(0,2),t1,(0,3),349⟩,⟨(0,3),t6,(3,0),97⟩,⟨(1,-1),t6,(3,0),352⟩,⟨(1,4),t0,(0,0),137⟩,⟨(2,0),t4,(0,0),350⟩,⟨(2,1),t0,(0,0),140⟩,⟨(2,3),t7,(3,3),128⟩,⟨(3,1),t3,(3,3),131⟩,⟨(3,3),t3,(3,3),111⟩,⟨(4,2),t0,(0,0),141⟩]⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],[⟨(-1,1),t7,(3,3),142⟩,⟨(0,0),t0,(0,0),92⟩,⟨(0,2),t0,(0,0),128⟩,⟨(1,-1),t7,(3,3),143⟩,⟨(1,3),t7,(3,3),128⟩,⟨(2,0),t4,(0,0),129⟩,⟨(2,1),t0,(0,0),367⟩,⟨(2,4),t0,(0,0),142⟩,⟨(3,1),t3,(3,3),129⟩,⟨(3,3),t7,(3,3),92⟩,⟨(4,2),t0,(0,0),143⟩]⟩,
⟨[(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1)],[⟨(-1,1),t2,(4,0),144⟩,⟨(0,0),t0,(0,0),113⟩,⟨(0,2),t1,(0,2),113⟩,⟨(1,0),t4,(0,0),347⟩,⟨(1,2),t6,(2,0),347⟩,⟨(2,-1),t1,(0,2),353⟩,⟨(2,3),t0,(0,0),353⟩,⟨(3,0),t5,(0,4),347⟩,⟨(3,2),t7,(2,4),347⟩,⟨(4,0),t2,(4,0),113⟩,⟨(4,2),t3,(4,2),113⟩,⟨(5,1),t0,(0,0),144⟩]⟩]

private def growth6 : List GrowthEntry := growth6_0 ++ growth6_1 ++ growth6_2 ++ growth6_3 ++ growth6_4 ++ growth6_5

private def tetDomCerts : List (List Cell × List (Cell × Cell)) := [

([(0,0),(0,1),(0,2),(0,3)],[((0,0),(0,1)),((0,2),(0,3))]),
([(0,0),(0,1),(0,2),(1,0)],[((0,2),(0,1)),((0,0),(1,0))]),
([(0,0),(0,1),(1,0),(1,1)],[((1,1),(0,1)),((0,0),(1,0))]),
([(0,0),(0,1),(1,1),(1,2)],[((0,0),(0,1)),((1,1),(1,2))])]

private def octDomCerts : List (List Cell × List (Cell × Cell)) := [

([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((0,6),(0,7))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0)],[((0,2),(0,1)),((0,4),(0,3)),((0,6),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,6),(0,5)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1)],[((1,1),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,3)],[((0,2),(0,1)),((1,3),(0,3)),((0,4),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,5)],[((0,2),(0,1)),((0,4),(0,3)),((1,5),(0,5)),((0,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((2,0),(1,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,1),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3)],[((0,0),(0,1)),((1,3),(0,3)),((0,4),(0,5)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(0,5)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2)],[((1,1),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,4)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,1)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,3),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(2,0)],[((0,0),(0,1)),((0,4),(0,3)),((2,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(2,2)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,3)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(1,5)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(2,1)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0)],[((0,2),(0,1)),((0,4),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(2,1)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,1),(2,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2),(3,2)],[((0,0),(0,1)),((0,4),(0,3)),((0,2),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((0,4),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(0,5),(1,3),(1,4),(1,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,5),(0,5)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)],[((1,1),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((0,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,1),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,2)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,1)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,3)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(2,2)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1),(3,1)],[((1,1),(0,1)),((0,2),(0,3)),((0,0),(1,0)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(1,5)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,0)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,4)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(3,0)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,3),(2,4)],[((0,2),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((2,0),(1,0)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(3,0)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,0),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,2)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,0),(3,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((0,2),(0,3)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((1,5),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,2)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((0,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,2),(2,2),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(0,3)),((2,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,5),(1,6))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(0,3)),((2,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(1,4)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(0,3)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,4),(0,5)),((0,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(0,4),(1,0),(1,2),(1,3),(1,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((0,4),(1,4))]),
([(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((0,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(3,1)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((0,2),(1,2)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,0),(3,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1),(4,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,0)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,1)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,3)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,1),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2),(2,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2),(3,2)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2),(2,3)],[((0,0),(0,1)),((2,0),(1,0)),((0,2),(1,2)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(2,4)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(3,2),(3,3)],[((0,2),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(3,2))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,1),(2,1)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,1),(2,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(2,1))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(1,4)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,4),(2,5))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,1)],[((0,0),(0,1)),((0,2),(1,2)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,1)),((3,3),(2,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(3,2),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,1)),((3,3),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2),(3,3)],[((0,0),(0,1)),((0,2),(1,2)),((3,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(3,4)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((3,3),(3,4))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(4,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((3,3),(4,3))]),
([(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((0,2),(1,2)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3),(2,1)],[((0,0),(0,1)),((0,4),(0,3)),((1,3),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(2,2)],[((1,1),(0,1)),((1,3),(0,3)),((0,0),(1,0)),((2,2),(1,2))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,0),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2)],[((0,0),(0,1)),((1,3),(0,3)),((2,2),(1,2)),((1,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1),(3,1)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2),(3,2)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,3),(2,4)],[((0,0),(0,1)),((1,3),(0,3)),((1,1),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4)],[((0,0),(0,1)),((0,4),(0,5)),((1,1),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,1)],[((0,0),(0,1)),((1,3),(1,2)),((0,4),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((0,4),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,4)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(1,4))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((3,1),(2,1))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(2,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((1,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,2),(3,2))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4)],[((1,1),(0,1)),((0,0),(1,0)),((1,3),(1,2)),((2,4),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(2,3))]),
([(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(3,2),(3,3)],[((1,1),(0,1)),((0,0),(1,0)),((2,2),(1,2)),((3,3),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,5),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,5),(1,4)),((1,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,5)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((1,5),(2,5))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,0),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2)],[((0,0),(0,1)),((2,2),(1,2)),((1,3),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,4)],[((0,0),(0,1)),((1,3),(1,2)),((2,4),(1,4)),((1,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((3,1),(2,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3),(3,3)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((3,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(1,4)),((2,4),(2,5))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(3,2)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((1,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,0),(3,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((1,3),(1,2)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((1,3),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,0),(2,1)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((2,0),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,3)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,3),(2,3))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,0),(3,1)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,1),(3,0))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1),(4,1)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,2),(3,3)],[((0,0),(0,1)),((2,2),(1,2)),((1,1),(2,1)),((3,3),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,0),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((4,0),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(4,2)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((4,2),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1),(5,1)],[((0,0),(0,1)),((1,1),(1,2)),((3,1),(2,1)),((5,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(2,3)),((3,3),(3,4))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(3,1),(3,2),(4,1)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((1,1),(1,2)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(1,1),(1,3),(1,4),(2,1),(2,2),(2,3)],[((0,0),(0,1)),((1,3),(1,4)),((1,1),(2,1)),((2,2),(2,3))]),
([(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(2,3),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((1,3),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,4),(2,3)),((2,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,4)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((2,4),(3,4))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((3,1),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,2),(4,2)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(3,2),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(4,2),(4,3)],[((0,0),(0,1)),((1,1),(2,1)),((2,2),(3,2)),((4,2),(4,3))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(4,1)],[((0,0),(0,1)),((1,1),(2,1)),((3,3),(3,2)),((3,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,1),(5,1)],[((0,0),(0,1)),((1,1),(2,1)),((3,1),(3,2)),((5,1),(4,1))]),
([(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(5,2)],[((0,0),(0,1)),((1,1),(2,1)),((3,1),(4,1)),((5,1),(5,2))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],[((0,2),(0,1)),((1,1),(1,0)),((2,2),(1,2)),((1,3),(1,4))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)],[((0,2),(0,1)),((1,1),(1,0)),((1,3),(1,2)),((2,2),(2,1))]),
([(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)],[((0,2),(0,1)),((1,1),(1,0)),((1,3),(1,2)),((3,1),(2,1))]),
([(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,1)],[((0,2),(0,1)),((1,1),(1,0)),((3,1),(2,1)),((2,2),(2,3))]),
([(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,2)],[((1,1),(0,1)),((1,3),(1,2)),((2,0),(2,1)),((2,2),(3,2))]),
([(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1),(4,1)],[((1,1),(0,1)),((1,3),(1,2)),((2,0),(2,1)),((3,1),(4,1))]),
([(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1),(4,1)],[((1,1),(0,1)),((2,0),(2,1)),((2,2),(2,3)),((3,1),(4,1))]),
([(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2),(4,2)],[((1,1),(0,1)),((2,0),(2,1)),((2,2),(2,3)),((4,2),(3,2))]),
([(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1),(5,1)],[((1,1),(0,1)),((2,0),(2,1)),((3,1),(3,2)),((5,1),(4,1))])]

private def octT4Certs : List (List Cell × List (Turn × Cell)) := [

([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,4)],[(t0,(0,0)),(t0,(0,3))]),
([(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,3)],[(t0,(0,0)),(t4,(0,3))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,3)],[(t0,(0,0)),(t0,(1,2))]),
([(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,2)],[(t0,(0,0)),(t4,(1,2))]),
([(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(3,1)],[(t0,(0,0)),(t0,(2,0))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,2)],[(t0,(0,0)),(t0,(2,1))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(3,2)],[(t0,(0,0)),(t2,(3,0))]),
([(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(4,1)],[(t0,(0,0)),(t5,(2,1))]),
([(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],[(t2,(1,2)),(t5,(0,1))]),
([(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4)],[(t0,(1,3)),(t2,(1,0))]),
([(0,1),(1,0),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3)],[(t2,(1,0)),(t4,(1,3))]),
([(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)],[(t0,(2,1)),(t2,(1,0))]),
([(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3)],[(t0,(2,2)),(t2,(1,0))])]

structure FactorRow where
  shape : List Cell
  mass : ℕ
  mask : ℕ

private def primeRows_0 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1)],225606,(_root_.OMAUnpack.u 0 [(12,0x108),(35,0),(1,1),(100,8),(144,0x2000002),(56,4),(108,2),(51,0),(1,1),(92,0x200004),(108,2),(236,0x800000004),(84,4),(51,0),(1,1),(175,0),(1,1),(124,0x80000008),(200,0x2000008),(112,0x200004010800000004),(120,0x4000008),(128,4),(63,0),(1,1),(52,2),(140,0x800008),(116,4),(160,4),(52,4),(152,0x80000000102),(96,4),(120,8),(100,0x8000004),(107,0),(1,1),(115,0),(1,1),(87,0),(1,1),(128,4),(71,0),(1,1),(116,0x400000004),(116,2),(72,0x400000004),(216,8),(88,0x804),(84,0x20000000101),(128,0x1000008800001),(80,0x20004),(108,0x200000800000008002),(172,0x1001000014),(80,4),(92,0x800000002),(92,0x400000020001),(164,0x82),(60,8),(68,2),(83,0),(1,1),(200,0x200000004),(67,0),(1,1),(84,0x40000002),(104,0x40010004000001),(64,8),(104,0x8000004),(160,0x400000004),(163,0),(1,1),(88,0x1008),(76,0x80001),(84,4),(232,8),(84,8),(68,8),(56,0x10002),(76,10),(224,4),(144,0x40001),(72,4),(68,0x28),(232,0x80000002),(192,0x10000100000400000200004),(52,0x80004),(100,0x200000)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3)],231504,(_root_.OMAUnpack.u 0 [(4,8),(204,4),(188,0x8000002),(107,0),(1,1),(116,2),(48,4),(164,4),(192,8),(735,0),(1,1),(104,0x400000004),(804,8),(208,2),(540,8),(412,4),(124,4),(104,2),(40,4),(595,0),(1,1),(147,0),(1,1),(47,0),(1,1),(424,8),(59,0),(1,1),(112,0x12),(84,0x4000000100002),(147,0),(1,1),(652,2),(112,0x20000008),(496,8),(124,4),(364,2),(340,4),(360,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,2)],238514,(_root_.OMAUnpack.u 0 [(4,2),(64,0x22),(39,0),(1,1),(51,0),(1,1),(52,2),(132,8),(96,4),(44,4),(75,0),(1,1),(136,0x400000002),(92,0x40000000808),(56,8),(108,0x2004000000802),(72,2),(255,0),(1,1),(248,8),(43,0),(1,1),(156,8),(216,0x22),(160,4),(132,0x400000100000004),(52,8),(152,8),(452,4),(104,0x80000800000002),(92,2),(44,4),(108,0x400000020001000401),(59,0),(1,1),(48,8),(160,0x10000008),(216,0x10000004001),(52,8),(80,4),(108,8),(88,4),(44,8),(164,0x408),(104,0x1000004),(48,4),(175,0),(1,1),(172,8),(312,0xa08),(36,4),(192,0x22000001004),(96,0x404001),(68,0x20000004),(67,0),(1,1),(124,4),(112,0x442),(236,0x4000800120008),(88,0x80000001),(44,2),(116,8),(60,4),(356,0xa008),(88,2),(92,4),(39,0),(1,1),(128,0x100008),(128,0x2000001000001),(100,8),(108,2),(144,4),(200,0xa00000008),(68,8),(52,4),(92,0x8001),(48,2),(80,0x4082),(100,0x410000002000)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,4)],229788,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(100,0x800002000000a),(187,0),(1,1),(35,0),(1,1),(108,0x80000008),(39,0),(1,1),(40,4),(84,0x10008),(59,0),(1,1),(200,0x1000400004),(392,0x20000001),(116,0x402002008002),(164,0x40000002),(344,0x400000410000008),(132,0x40000001),(104,8),(44,4),(104,0x200004),(131,0),(1,1),(84,0x4000000041),(108,0x10004),(116,0x240000001),(56,2),(144,0x10004),(168,0x2001000000020000021000002),(200,8),(123,0),(1,1),(76,8),(56,4),(128,0x400080000400000008082),(168,8),(36,2),(188,8),(132,0x40000000100028000001),(71,0),(1,1),(108,0x110002000008),(68,0x200004),(67,0),(1,1),(72,0x400000001),(64,0x8001),(500,4),(68,2),(108,0x10000020000008),(207,0),(1,1),(43,0),(1,1),(71,0),(1,1),(132,2),(80,4),(132,0x1400004),(448,0x20000400000008),(260,4),(168,2),(116,0x11),(68,8),(211,0),(1,1),(36,2),(60,0x408),(128,0x8000004),(92,4),(47,0),(1,1),(68,0x8002),(68,4),(276,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,3)],224212,(_root_.OMAUnpack.u 0 [(4,4),(160,0x800000001),(76,4),(84,0x20080800004),(92,0x808008),(456,4),(96,8),(39,0),(1,1),(115,0),(1,1),(40,8),(48,8),(88,4),(192,2),(36,8),(84,4),(51,0),(1,1),(104,0x20000008),(48,2),(172,0x4080008),(64,8),(88,0x2008),(124,0x100000004),(100,2),(140,0x4004000042),(80,0x40200008),(228,8),(124,0x8000008000008),(56,4),(75,0),(1,1),(108,0x400008000000011),(168,2),(72,8),(268,0x80010200008),(100,2),(36,4),(80,8),(124,2),(52,8),(76,8),(84,2),(56,2),(332,0x10800000001),(87,0),(1,1),(120,0x80000802),(152,2),(144,8),(108,0x400000008000008),(47,0),(1,1),(159,0),(1,1),(39,0),(1,1),(76,0x10002),(75,0),(1,1),(284,8),(88,4),(144,0x2002),(116,8),(140,4),(48,2),(108,4),(67,0),(1,1),(44,8),(128,2),(120,2),(120,4),(79,0),(1,1),(64,4),(40,4),(64,4),(56,2),(84,0x2002),(164,8),(236,0x80004),(40,2),(68,4),(104,8),(120,0)])⟩]

private def primeRows_1 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3)],229186,(_root_.OMAUnpack.u 0 [(40,0x1020000008),(96,0x100000001),(76,4),(36,2),(76,8),(236,0x1000081004),(84,0x104),(48,8),(124,2),(52,4),(176,4),(43,0),(1,1),(44,4),(180,8),(132,4),(52,0x202),(164,0x8000001),(64,0x20001),(476,2),(92,0x1001000001),(67,0),(1,1),(148,0x40008000000404),(428,2),(48,8),(204,2),(60,4),(136,8),(152,0xa000001),(128,0x2002),(68,0x1000002),(284,0x80004),(60,2),(160,2),(104,8),(135,0),(1,1),(120,0x200000040000200008),(224,2),(148,8),(180,4),(40,4),(80,0x48),(76,0x400000008),(76,2),(208,8),(108,0x400000802),(67,0),(1,1),(236,8),(100,0x4000000080002),(56,4),(60,8),(68,0x100004),(87,0),(1,1),(56,2),(160,8),(92,2),(108,8),(112,0x4008200000004),(80,2),(200,8),(56,8),(404,0x804),(60,2),(72,2),(36,8),(72,4),(152,0x2004),(56,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0)],243398,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(68,0x484),(72,0x108),(248,8),(72,2),(51,0),(1,1),(60,8),(248,8),(96,4),(260,0x8040000002),(168,8),(156,0x2000002),(96,0x1010000001),(96,0x10000001000008),(192,0x1080008),(40,2),(224,8),(36,4),(176,4),(100,2),(64,4),(76,4),(76,0x2000008),(191,0),(1,1),(196,0x80000000440000002),(60,0x400001),(228,2),(152,8),(212,2),(51,0),(1,1),(40,4),(148,0x80008008),(44,8),(120,0x8008),(92,0x412),(163,0),(1,1),(76,0x1002),(256,4),(96,0x2008),(212,0x2000001),(44,0x204),(180,2),(52,8),(68,2),(35,0),(1,1),(148,0x800001200004),(184,4),(40,2),(76,0x2000002),(40,8),(128,0x100008),(76,4),(72,0x20010008),(64,4),(48,2),(43,0),(1,1),(212,4),(168,0x700000004),(52,2),(312,0x20004100000008000008000008),(148,2),(99,0),(1,1),(76,0x20000008),(140,8),(164,12),(220,8),(111,0),(1,1),(140,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,4)],234458,(_root_.OMAUnpack.u 0 [(4,4),(384,4),(300,2),(123,0),(1,1),(115,0),(1,1),(540,0x208),(140,4),(43,0),(1,1),(664,4),(1056,0x100000008),(76,8),(79,0),(1,1),(575,0),(1,1),(388,0x48),(224,2),(248,8),(624,4),(36,2),(95,0),(1,1),(336,2),(363,0),(1,1),(64,4),(99,0),(1,1),(388,0x80000004),(35,0),(1,1),(375,0),(1,1),(111,0),(1,1),(188,2),(316,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,0)],247932,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(128,2),(168,8),(99,0),(1,1),(144,4),(36,8),(152,2),(256,0x40010000040004),(412,0x400c0000020008),(76,0x100000002),(176,4),(144,0x100024000000800000002),(92,4),(112,0x40008),(132,0x100002),(88,0x108),(140,0x4000002),(168,0x8000003008),(80,0x80000002),(72,2),(48,2),(320,0x4000800000004),(44,12),(108,0x4000004000004),(52,8),(159,0),(1,1),(132,2),(100,0x101),(192,4),(75,0),(1,1),(64,2),(91,0),(1,1),(52,8),(112,2),(72,0x200002),(64,4),(112,0x100004000004200008),(128,0x48),(132,4),(180,4),(96,8),(64,0x10000004),(60,8),(51,0),(1,1),(88,4),(36,4),(48,0x408),(56,8),(72,0x88),(195,0),(1,1),(164,8),(36,8),(64,8),(216,0x84),(124,0x100001),(164,0x40008),(56,2),(40,4),(156,0x80000020000001),(124,4),(220,0x108000200000002),(124,2),(420,2),(36,4),(120,0x2001008),(72,4),(96,2),(196,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3)],234220,(_root_.OMAUnpack.u 0 [(4,2),(184,8),(60,2),(732,8),(196,4),(43,0),(1,1),(108,8),(68,0x400000004),(220,2),(215,0),(1,1),(72,8),(396,2),(1008,8),(136,4),(632,0x800001),(143,0),(1,1),(440,4),(552,8),(903,0),(1,1),(95,0),(1,1),(92,0x40002),(1084,0x400004),(108,2),(636,0)])⟩]

private def primeRows_2 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(2,2)],246952,(_root_.OMAUnpack.u 0 [(4,4),(52,8),(143,0),(1,1),(132,0x4001),(164,4),(388,4),(508,4),(64,0x20000002),(59,0),(1,1),(204,2),(272,0x8000a),(147,0),(1,1),(128,0x442),(176,8),(56,4),(168,4),(260,4),(76,0x8002001),(144,8),(44,8),(164,8),(180,4),(43,0),(1,1),(44,2),(116,8),(124,2),(67,0),(1,1),(92,2),(60,8),(92,4),(60,0x1003),(96,2),(72,0x2004),(124,0x1000004),(188,0x4002),(80,0x1008),(96,2),(72,4),(55,0),(1,1),(51,0),(1,1),(228,0x42),(140,0x200004202),(172,8),(364,4),(64,4),(52,0x8004),(76,0x8000104),(164,0x10000040000002),(87,0),(1,1),(163,0),(1,1),(63,0),(1,1),(188,0x10000000100004000001),(48,8),(95,0),(1,1),(136,0x8000004000008008),(60,0x404),(144,8),(204,0x22000001),(304,0x42),(76,2),(72,8),(184,0x1010000003000)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3),(2,1)],256532,(_root_.OMAUnpack.u 0 [(16,0x2004),(104,2),(100,4),(100,2),(88,2),(39,0),(1,1),(52,8),(180,0x40400000002),(40,2),(132,4),(64,0x20000008),(88,0x20040002),(124,0x8004),(300,0x200020008000002),(80,2),(440,4),(224,2),(120,8),(80,8),(60,8),(140,0x1004),(80,2),(52,0x202),(196,8),(140,0x100000004),(124,4),(67,0),(1,1),(68,0x14),(48,0x8008),(36,8),(172,0x200000008),(204,4),(180,2),(71,0),(1,1),(120,2),(103,0),(1,1),(60,4),(55,0),(1,1),(68,0x82),(164,0x10000004),(200,8),(128,2),(144,4),(84,2),(104,4),(111,0),(1,1),(35,0),(1,1),(84,0x402),(36,8),(99,0),(1,1),(144,0x80000040000002),(188,0x1000001),(48,2),(132,0x20004),(196,0x44000020000002),(68,4),(64,4),(260,0x40008),(148,0x800008),(68,8),(104,2),(104,4),(184,0x800200001),(35,0),(1,1),(44,2),(35,0),(1,1),(47,0),(1,1),(48,0x102),(203,0),(1,1),(128,4),(96,8),(140,0x400000010001),(48,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,4),(1,5)],239170,(_root_.OMAUnpack.u 0 [(4,3),(212,2),(112,4),(183,0),(1,1),(116,0x100000800400000004),(100,4),(115,0),(1,1),(120,9),(60,0x8000008),(92,0x2000000201),(80,4),(48,2),(95,0),(1,1),(108,0x200000042040004),(64,8),(388,0x800020000a000000800005),(144,8),(92,8),(128,4),(196,2),(36,2),(176,4),(100,4),(76,0x8002),(148,8),(60,0x4008),(108,0x40001),(56,8),(51,0),(1,1),(116,2),(164,0x40000002),(60,2),(228,0x2000002002),(268,2),(67,0),(1,1),(88,8),(84,0x2008),(100,8),(83,0),(1,1),(68,0x100001),(99,0),(1,1),(172,4),(236,4),(60,0x400002),(132,0x40000001),(144,4),(171,0),(1,1),(112,0x20008),(59,0),(1,1),(368,4),(148,0x4000200004008),(68,2),(295,0),(1,1),(88,2),(200,0x800000060000008000001),(92,0x14),(224,4),(68,0x4002),(48,4),(107,0),(1,1),(71,0),(1,1),(200,0x82),(92,8),(152,0x102000008060000008),(32,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,0),(2,1)],260238,(_root_.OMAUnpack.u 0 [(4,4),(67,0),(1,1),(144,2),(88,4),(188,8),(196,4),(68,4),(92,0x80000804),(112,8),(43,0),(1,1),(267,0),(1,1),(56,2),(95,0),(1,1),(52,8),(52,8),(188,0x8000001000001),(200,0x200000001),(80,4),(88,8),(80,0x4000002),(100,8),(99,0),(1,1),(296,8),(79,0),(1,1),(64,8),(107,0),(1,1),(112,0x40000002),(80,2),(60,0x2001),(112,8),(56,8),(128,0x40601010000800004),(48,0x201),(43,0),(1,1),(80,0x10000008),(116,8),(228,0x4040100001),(92,0x400000400000008),(36,12),(72,0x48),(40,4),(224,4),(35,0),(1,1),(44,0x41),(112,2),(128,0x1004),(207,0),(1,1),(40,2),(40,2),(295,0),(1,1),(40,8),(116,0x40008001),(76,4),(40,4),(116,0x4001),(75,0),(1,1),(148,8),(112,4),(216,0x1000002),(72,2),(124,2),(80,2),(128,0x1000000120001),(116,8),(52,0x808),(72,8),(112,0x4000010000001),(80,0x24),(156,0x200001),(56,0x800008),(44,2),(104,2),(180,8),(64,2),(88,2),(140,0x4000004),(59,0),(1,1),(71,0),(1,1),(48,2),(52,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1),(2,2)],264856,(_root_.OMAUnpack.u 0 [(20,0x20001),(60,4),(35,0),(1,1),(64,4),(40,8),(152,8),(344,0x81),(84,0x400002),(72,2),(244,0x80000000100000001),(184,0x8000002),(36,2),(107,0),(1,1),(124,0x2000008000008),(84,2),(55,0),(1,1),(60,0x2001002),(48,2),(63,0),(1,1),(176,2),(147,0),(1,1),(44,6),(52,0x10208),(36,8),(44,8),(231,0),(1,1),(80,0x100008),(88,8),(159,0),(1,1),(56,0x200001),(160,0x200020002),(188,8),(96,0x805),(88,4),(60,2),(55,0),(1,1),(128,0x80005),(152,8),(136,4),(116,0x10000014),(100,0x80001),(91,0),(1,1),(224,0x4012000002),(100,9),(56,2),(64,8),(163,0),(1,1),(60,2),(72,2),(48,8),(71,0),(1,1),(36,8),(124,0x80000001008),(135,0),(1,1),(140,0x24000000080001),(68,8),(40,2),(76,8),(152,4),(72,4),(96,0x20000001),(76,8),(103,0),(1,1),(300,2),(84,8),(47,0),(1,1),(107,0),(1,1),(88,8),(52,0x20008),(220,0x180000000802),(136,0x400001),(92,2),(72,2),(88,4),(340,2),(188,0)])⟩]

private def primeRows_3 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1),(3,1)],263142,(_root_.OMAUnpack.u 0 [(4,2),(148,8),(176,0x400002),(220,0x1000001000001),(60,4),(36,2),(192,0x8000004000002),(48,0x4002),(44,8),(196,2),(148,0x204),(64,2),(40,8),(60,0x4008),(76,0x402),(116,0x2000001),(64,2),(84,0x80000022),(384,3),(160,0x80000008),(104,8),(76,0x200802024),(36,2),(92,0x1040001),(40,4),(156,0x20000200000006000002),(64,4),(220,0x88),(40,8),(92,0x4200008),(48,8),(40,2),(52,0x40808),(76,2),(91,0),(1,1),(236,8),(59,0),(1,1),(92,0x2000008),(72,0x200004),(68,4),(223,0),(1,1),(96,0x80001),(164,0x800000004),(56,0x8004),(96,2),(72,8),(48,0x2002),(35,0),(1,1),(100,0x18008),(116,0x8000000020002),(292,0x200001),(88,0x100004),(180,0x14),(180,0x80002),(68,2),(40,0x18),(64,8),(196,0x10000004),(224,0x2002),(56,0x404),(256,2),(92,0x200241),(204,8),(68,8),(96,4),(160,0x200001),(100,8),(40,4),(44,2),(35,0),(1,1),(40,2),(40,8),(100,8),(51,0),(1,1),(200,0x800001),(127,0),(1,1),(64,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(1,5)],244426,(_root_.OMAUnpack.u 0 [(28,0x4000004),(44,4),(172,0x10020000004),(152,0x8000000020000080008),(120,0x2000004),(95,0),(1,1),(111,0),(1,1),(116,8),(96,0x8012),(120,0x88),(132,4),(284,4),(108,0x40400000801),(64,0x802),(64,4),(244,2),(103,0),(1,1),(224,8),(56,4),(124,0x202),(188,8),(40,4),(259,0),(1,1),(48,8),(76,0x400804),(92,2),(120,4),(112,8),(60,4),(160,2),(420,0x8008),(104,8),(336,0x10000100000004),(284,0x20000001),(72,0x20002),(188,4),(56,4),(47,0),(1,1),(35,0),(1,1),(36,8),(272,8),(92,2),(68,4),(64,0x400001),(140,0x10000410000004),(68,0x300000441),(128,0x22),(256,0x100002000001),(116,8),(36,2),(40,4),(283,0),(1,1),(140,0x408000000088),(96,0x100108),(91,0),(1,1),(80,2),(48,4),(104,0x8400004),(148,0x40001),(104,0x40100004),(108,0x88),(39,0),(1,1),(59,0),(1,1),(48,2),(316,0x4000000)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4)],252540,(_root_.OMAUnpack.u 0 [(24,0x200204),(143,0),(1,1),(228,4),(172,0x1002),(104,2),(136,2),(175,0),(1,1),(36,4),(36,4),(60,0x82),(156,0x800001),(44,8),(124,0x400100000400000002),(144,4),(47,0),(1,1),(208,0x804),(104,2),(83,0),(1,1),(80,0x800000008),(36,8),(68,0x801),(88,0x20000001),(112,4),(44,2),(80,0x8000002),(68,0x1000002),(87,0),(1,1),(88,0x10000004),(52,2),(39,0),(1,1),(68,0x2000002),(55,0),(1,1),(72,8),(164,0x100000010001004),(84,0x801),(72,4),(76,4),(196,0x100000008),(144,0x100000040006),(175,0),(1,1),(91,0),(1,1),(420,8),(92,8),(76,4),(148,0x2000002),(152,0x2004),(60,2),(275,0),(1,1),(80,2),(136,0x2000008),(76,8),(140,8),(115,0),(1,1),(52,2),(216,8),(252,0x1000008004),(48,0x11),(40,2),(96,4),(88,4),(84,2),(160,5),(131,0),(1,1),(36,4),(36,4),(36,8),(40,8),(76,2),(40,4),(140,0x400200000002),(196,0x208000004),(72,4),(56,4),(124,0x400000002000200000008),(43,0),(1,1),(100,0x200001)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,1)],237872,(_root_.OMAUnpack.u 0 [(4,8),(36,8),(44,4),(75,0),(1,1),(96,2),(36,8),(100,0x44),(147,0),(1,1),(91,0),(1,1),(348,2),(68,2),(359,0),(1,1),(235,0),(1,1),(64,0x12),(76,2),(396,4),(71,0),(1,1),(132,2),(64,0x801),(64,8),(84,8),(400,8),(256,0x48),(324,0x22),(60,2),(83,0),(1,1),(227,0),(1,1),(115,0),(1,1),(84,0x2000001),(92,0x400000001),(264,2),(104,0x80000000a),(88,0x400000008004),(36,2),(100,4),(132,0x21002),(36,2),(43,0),(1,1),(200,8),(68,8),(120,0x4004),(83,0),(1,1),(60,2),(67,0),(1,1),(476,2),(204,8),(40,4),(64,2),(116,0x5000001),(191,0),(1,1),(184,0x1000000200000004),(112,0x10008),(88,2),(40,2),(104,0x21),(76,8),(115,0),(1,1),(188,4),(116,2),(88,2),(95,0),(1,1),(39,0),(1,1),(148,2),(32,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(2,0)],252198,(_root_.OMAUnpack.u 0 [(4,4),(124,0x100000014),(72,2),(63,0),(1,1),(44,4),(220,0x18),(72,4),(92,2),(80,0x200000020001),(124,2),(343,0),(1,1),(112,4),(68,4),(100,0x804000008),(152,2),(256,2),(44,4),(148,0x4000008000a000000018000004),(156,0x800000002),(108,0x81),(84,9),(204,0x100100000020000000804002),(184,0x800001),(144,0x80000004000008),(224,0x100008),(56,2),(168,0x4000004),(55,0),(1,1),(176,0x80004),(108,8),(43,0),(1,1),(107,0),(1,1),(152,2),(83,0),(1,1),(68,0x40001),(39,0),(1,1),(79,0),(1,1),(56,2),(132,2),(384,8),(104,8),(308,0x8000084),(36,8),(96,8),(120,4),(260,2),(176,4),(72,2),(39,0),(1,1),(56,0x800001),(96,0x20000002),(592,0x401000000028),(108,2),(124,0x41),(248,8),(156,8),(124,0x10000004),(208,0x2000002),(156,0x100000001),(112,0x1002000)])⟩]

private def primeRows_4 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(1,4)],239692,(_root_.OMAUnpack.u 0 [(4,8),(128,2),(55,0),(1,1),(236,0x400000008008),(80,8),(44,4),(36,8),(91,0),(1,1),(160,8),(39,0),(1,1),(56,0x418),(124,8),(112,2),(128,3),(64,0x21),(40,8),(132,0x900000808),(192,2),(120,0x4000001),(180,0x10000008),(268,8),(116,0x10001),(163,0),(1,1),(136,2),(92,0x20002),(116,2),(148,2),(128,0x84000004),(59,0),(1,1),(140,4),(312,4),(88,4),(216,8),(164,4),(256,8),(208,0x402),(136,8),(44,2),(360,0x10208000100100000002),(268,8),(40,2),(40,0x28),(96,0x800024),(83,0),(1,1),(116,8),(40,0x44),(111,0),(1,1),(67,0),(1,1),(71,0),(1,1),(168,0x204),(236,0x1000000040002),(148,0x1008),(135,0),(1,1),(164,0x1000000400002000008),(51,0),(1,1),(60,0x202),(88,0x800000001),(412,0x1000004),(40,2),(92,0x200000002),(92,2),(308,0x200000004),(76,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,1)],260184,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(40,4),(40,2),(200,4),(84,4),(524,0x20000002),(107,0),(1,1),(344,0x200008000004),(208,0x200000001000000080000800004),(188,8),(108,0x41),(84,4),(292,8),(100,0x8000000040000002),(104,0x2000008),(179,0),(1,1),(108,4),(136,0x2000000200108),(48,8),(80,4),(148,8),(35,0),(1,1),(264,0x200000004004),(140,0x8008),(172,2),(88,4),(88,0x88),(87,0),(1,1),(256,8),(324,0x800000008),(280,0x8002),(72,0x200000004),(88,0x21),(68,0x200001),(116,0x20080000201),(44,4),(136,4),(112,0x100000800000004),(136,8),(72,0x80000001),(96,0x4000000010000002),(500,2),(167,0),(1,1),(156,8),(124,4),(128,2),(48,8),(59,0),(1,1),(115,0),(1,1),(68,0x100104),(264,0x800001),(204,0x2010000008),(48,2),(164,4),(36,8),(40,8),(220,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(3,0)],266794,(_root_.OMAUnpack.u 0 [(4,4),(168,2),(52,0x2008),(156,8),(120,4),(204,0x40001),(63,0),(1,1),(220,2),(596,0x4000000202000002000004),(108,2),(36,4),(136,2),(44,8),(43,0),(1,1),(67,0),(1,1),(48,8),(67,0),(1,1),(112,0x8000000080000001),(64,8),(116,8),(240,2),(56,2),(147,0),(1,1),(84,4),(152,0x441),(100,2),(84,3),(104,2),(52,0x10001),(176,2),(52,0x1001),(60,4),(68,2),(208,0x40000000100000001000000408),(119,0),(1,1),(88,4),(59,0),(1,1),(100,4),(96,0x400000001),(252,0x14),(116,0x8008),(52,4),(116,0x28),(156,8),(179,0),(1,1),(44,2),(75,0),(1,1),(168,8),(64,2),(132,0x8000200600000001),(36,4),(124,0x20000002),(144,6),(72,2),(276,0x8040002008),(280,2),(63,0),(1,1),(103,0),(1,1),(80,8),(92,2),(56,2),(92,0x104100000022),(67,0),(1,1),(172,4),(40,4),(120,8),(47,0),(1,1),(48,4),(56,4),(76,8),(68,0x40008),(120,4),(108,0x100000804)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,2)],261024,(_root_.OMAUnpack.u 0 [(4,4),(56,0x100008),(268,4),(316,0x80400001),(55,0),(1,1),(164,8),(152,8),(244,4),(124,8),(88,8),(56,4),(84,2),(60,8),(380,0x20000001),(92,0x22),(40,8),(160,0x2004),(76,0x40004),(147,0),(1,1),(120,0x1000004),(40,4),(56,4),(56,2),(64,0x4002),(76,2),(84,0x18),(156,2),(208,0x801001),(72,2),(99,0),(1,1),(216,0x4000040000008),(76,0x20000000c),(288,0x8008),(60,2),(71,0),(1,1),(364,4),(48,8),(252,4),(247,0),(1,1),(151,0),(1,1),(52,2),(132,2),(39,0),(1,1),(240,0x1000000020800001),(80,8),(40,0x84),(68,2),(36,8),(312,4),(452,0x8000004000000800001),(64,2),(40,4),(108,0x800000008),(35,0),(1,1),(239,0),(1,1),(304,8),(112,0x800401),(52,4),(64,0x40048),(40,2),(44,4),(96,0x2000200)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(2,3)],270816,(_root_.OMAUnpack.u 0 [(24,0x100002),(44,8),(188,0x40000018),(48,8),(136,0x800000080000018),(40,4),(36,4),(288,0x1001),(108,4),(96,0x10000100001),(76,4),(68,4),(64,0x80000004),(544,0x2000000020000804),(168,4),(136,0x800000400021000004),(56,4),(152,8),(56,0x14),(124,0x4000848),(76,8),(92,0x1002),(40,2),(440,8),(208,0x104),(56,8),(91,0),(1,1),(387,0),(1,1),(116,0x84),(159,0),(1,1),(47,0),(1,1),(172,0x40000000100000008),(400,2),(124,2),(216,0x81),(56,0x8001),(64,8),(48,8),(56,0x104),(76,2),(56,4),(68,8),(64,0x84),(108,0x80002),(520,0x4808),(40,8),(56,8),(104,8),(84,2),(40,2),(52,0x8002),(180,4),(51,0),(1,1),(116,8),(148,0x402001000101),(172,0x8000004),(67,0),(1,1),(44,2),(180,0x204),(104,4),(303,0),(1,1),(148,2),(56,0x800000)])⟩]

private def primeRows_5 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2),(3,2)],270942,(_root_.OMAUnpack.u 0 [(4,8),(228,4),(68,0x80000004),(148,0x20200004),(123,0),(1,1),(148,0x10010004),(56,0x20002),(68,0x24),(132,0x10001),(76,8),(44,8),(80,8),(187,0),(1,1),(116,2),(152,0x104),(332,8),(76,8),(96,0x800004),(92,0x2001),(56,8),(244,0x280001),(352,0x200000208),(80,4),(204,4),(104,4),(216,0x11),(232,0x800004001),(212,4),(64,2),(104,0x200000002000088),(51,0),(1,1),(416,0x84),(72,4),(52,0x42),(84,0x400004),(92,4),(96,4),(116,8),(84,0x11000008),(164,0x80002),(96,0x402),(40,8),(124,0x140000001400000002),(56,0x11),(40,8),(88,0x2002),(64,0x80000008),(76,2),(124,4),(72,0x200005),(64,8),(88,0x800000008),(164,4),(183,0),(1,1),(103,0),(1,1),(111,0),(1,1),(83,0),(1,1),(47,0),(1,1),(68,0x800004),(116,12),(168,2),(320,8),(44,2),(156,0x401000008000021),(164,0x800101),(76,8),(40,8),(44,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,3)],258512,(_root_.OMAUnpack.u 0 [(8,0x18),(120,0x200000002),(72,0x1000008),(60,0x204),(52,2),(115,0),(1,1),(116,0x100002),(128,0x40400000040008),(76,4),(120,0x10000004),(96,0x401),(72,4),(88,8),(111,0),(1,1),(88,0x4004),(72,0x4002),(75,0),(1,1),(79,0),(1,1),(84,0x68),(60,2),(156,0x800000001001),(92,0x20001),(96,0x800048),(68,2),(92,2),(136,4),(200,3),(395,0),(1,1),(52,0x1002),(116,0x80000001),(36,8),(292,0x20440002),(80,4),(296,2),(316,4),(64,8),(48,0x4002),(52,8),(72,0x40002),(36,4),(347,0),(1,1),(43,0),(1,1),(136,0x200000001),(143,0),(1,1),(104,2),(207,0),(1,1),(163,0),(1,1),(140,8),(100,8),(128,0x24),(52,0x44),(100,0x400000004),(219,0),(1,1),(196,6),(264,8),(196,0x10000001000008000008000000040002),(88,0x800000080802),(68,2),(240,2),(204,8),(220,8),(104,0x8008),(48,4),(52,0x40)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(1,5)],248834,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(48,8),(104,4),(44,4),(68,0x42),(204,2),(35,0),(1,1),(84,4),(60,2),(104,2),(196,8),(63,0),(1,1),(104,0x1002),(103,0),(1,1),(384,0x400004),(84,2),(80,0x408),(47,0),(1,1),(188,2),(80,0x2000002),(88,4),(232,0x10a),(40,8),(44,8),(48,2),(160,0x400002),(56,0x404),(112,4),(160,0x2000040000008),(56,2),(59,0),(1,1),(112,0x4200008),(87,0),(1,1),(140,4),(136,6),(108,4),(108,0x8000000800000001),(68,0x204),(108,2),(136,2),(55,0),(1,1),(180,0x20020000001),(184,4),(107,0),(1,1),(144,0x400000002),(60,4),(40,4),(71,0),(1,1),(300,0x220000080002),(44,0x804),(84,4),(248,8),(116,0x20000004),(84,0x200200000001),(43,0),(1,1),(312,9),(96,0x8008),(120,8),(68,0x2000008),(268,8),(56,4),(67,0),(1,1),(60,0x41),(108,0x4040000001),(192,2),(132,2),(100,0x2008),(40,2),(128,2),(72,0x80002),(92,0x100000400000004),(56,2),(268,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4),(2,4)],247880,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(144,0x40002),(36,4),(48,2),(87,0),(1,1),(104,2),(91,0),(1,1),(108,0x80008),(124,2),(367,0),(1,1),(467,0),(1,1),(324,0x10000001),(39,0),(1,1),(56,0x20002),(40,5),(48,2),(84,0x8041),(84,0x500000008004),(40,2),(104,2),(108,2),(91,0),(1,1),(60,0x20004),(72,0x2000400022),(136,0x40000400000028),(324,4),(212,8),(536,0x400008),(223,0),(1,1),(88,0x8008000001),(88,8),(88,0x28),(152,0x102),(88,8),(88,0x800001),(92,8),(128,2),(43,0),(1,1),(439,0),(1,1),(48,8),(155,0),(1,1),(132,0x14),(76,4),(148,2),(40,2),(43,0),(1,1),(168,0x100000040000000800000081),(128,4),(187,0),(1,1),(88,4),(80,0x2208),(92,8),(112,8),(204,0x80001),(44,2),(79,0),(1,1),(96,0x100000008000008),(44,4),(128,0x10008),(84,4),(192,2),(44,0x12),(40,8),(88,8),(95,0),(1,1),(48,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(2,3),(2,4)],270818,(_root_.OMAUnpack.u 0 [(4,8),(87,0),(1,1),(71,0),(1,1),(76,0x12),(63,0),(1,1),(56,4),(76,8),(95,0),(1,1),(192,8),(52,4),(360,8),(48,2),(136,2),(180,8),(168,4),(152,0x40010010001),(164,4),(91,0),(1,1),(72,4),(264,4),(176,0x100002),(63,0),(1,1),(116,4),(91,0),(1,1),(44,4),(76,2),(280,8),(227,0),(1,1),(55,0),(1,1),(92,0x82),(128,4),(84,0x8004),(128,2),(76,0x200000002),(40,4),(104,0x200000002),(172,0x10000004),(40,8),(71,0),(1,1),(88,8),(296,8),(112,0x1000400004),(39,0),(1,1),(188,0x4000010000002),(120,0x2002),(35,0),(1,1),(95,0),(1,1),(72,8),(40,2),(84,0x1082),(208,12),(108,2),(68,0x80001),(100,0x2000000010001),(108,0x20000002),(56,0x10008),(92,0x400001),(116,0x80000001),(96,4),(72,0x802),(68,0x200000001),(44,4),(48,2),(68,8),(396,4),(104,0x8008),(164,8),(103,0),(1,1),(180,2),(152,0x10000000400000008),(148,8),(32,0)])⟩]

private def primeRows_6 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(2,2)],263888,(_root_.OMAUnpack.u 0 [(4,2),(36,2),(36,8),(168,2),(156,10),(116,0x10000800002),(87,0),(1,1),(112,8),(168,0x404),(80,2),(152,2),(160,0x21),(83,0),(1,1),(200,4),(96,4),(39,0),(1,1),(47,0),(1,1),(52,0x40002),(72,2),(35,0),(1,1),(36,8),(204,0x4002),(131,0),(1,1),(208,4),(36,4),(88,8),(44,0x21),(72,0x4000002),(220,8),(176,0x100000040000002),(192,0x800001),(120,0x40000002),(71,0),(1,1),(47,0),(1,1),(40,4),(56,8),(148,4),(84,0x2004),(96,8),(68,0x4008),(88,0x210004),(48,2),(56,4),(88,4),(172,0x41),(144,4),(84,4),(60,2),(104,4),(92,4),(99,0),(1,1),(60,2),(184,8),(556,0x10002),(244,0x12),(180,0x100002),(272,2),(43,0),(1,1),(160,0x400000002),(136,0x40008),(200,0x2000200041),(48,2),(44,8),(124,8),(68,2),(56,8),(55,0),(1,1),(72,0x1004800002),(68,0x4002),(67,0),(1,1),(84,2),(56,4),(256,0x100000028),(48,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1),(3,1)],259470,(_root_.OMAUnpack.u 0 [(32,0x40000004),(268,0x40000002),(240,0x400000024),(204,8),(284,8),(40,4),(108,0x42),(96,8),(220,0x120200008),(84,0x8000802),(39,0),(1,1),(79,0),(1,1),(80,8),(40,8),(228,8),(208,0x202000000082),(112,2),(316,0x1000004000200008),(120,0x80002400002),(152,2),(363,0),(1,1),(88,8),(340,4),(140,8),(96,4),(60,8),(36,2),(124,0x202),(84,2),(156,0x80000008),(168,2),(172,8),(68,0x802),(276,0x401),(36,8),(48,0x4002),(96,2),(80,2),(60,8),(44,8),(196,0x208),(35,0),(1,1),(64,8),(112,0x4400000008000008),(440,0x10010000041),(96,0x80042001),(36,4),(140,2),(44,4),(80,2),(56,0x400004),(124,0x80000041),(40,3),(136,8),(80,8),(80,0x50001),(139,0),(1,1),(56,0x2002),(76,0x28),(176,0x100000008),(64,4),(140,4),(131,0),(1,1),(60,4),(40,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2),(3,1)],260310,(_root_.OMAUnpack.u 0 [(20,0x40002),(288,4),(103,0),(1,1),(48,8),(75,0),(1,1),(120,2),(115,0),(1,1),(340,4),(36,4),(84,0x800000008),(99,0),(1,1),(148,2),(52,4),(167,0),(1,1),(68,0x1000002),(256,4),(72,0x108000001),(168,0x200800000008),(76,2),(48,4),(92,0x2040000006),(108,4),(260,4),(104,0x1000000048),(120,8),(88,0x40001),(159,0),(1,1),(79,0),(1,1),(44,2),(35,0),(1,1),(212,4),(196,8),(44,8),(168,0x400414),(47,0),(1,1),(127,0),(1,1),(40,4),(72,0x400002),(116,4),(144,0x200002),(56,0x84),(208,0x8000000080018),(84,8),(40,4),(48,0x42),(136,0x8008),(207,0),(1,1),(160,0x10200005002004),(156,0x400002),(148,8),(40,2),(44,2),(356,2),(112,4),(140,4),(80,2),(48,0x1002),(264,8),(51,0),(1,1),(140,0x42),(260,0x8001008),(179,0),(1,1),(132,0x20000004),(59,0),(1,1),(36,8),(56,0x11),(56,8),(80,4),(108,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3)],242504,(_root_.OMAUnpack.u 0 [(16,0x4001),(56,0x42),(40,8),(92,4),(227,0),(1,1),(148,4),(40,4),(35,0),(1,1),(68,2),(88,4),(64,8),(68,2),(180,4),(72,8),(36,2),(48,8),(80,4),(508,8),(44,8),(112,2),(51,0),(1,1),(187,0),(1,1),(67,0),(1,1),(68,0x10000004),(120,6),(56,4),(132,0x4004),(95,0),(1,1),(68,2),(108,2),(240,2),(52,4),(131,0),(1,1),(56,4),(52,4),(168,4),(59,0),(1,1),(99,0),(1,1),(112,0x12),(48,8),(48,2),(80,2),(180,8),(388,8),(116,8),(56,4),(103,0),(1,1),(204,8),(152,8),(232,2),(96,0x1080001),(71,0),(1,1),(136,0x40000000204),(95,0),(1,1),(56,8),(128,0x400000400003),(68,4),(240,2),(84,0x808),(336,0x200004),(52,4),(140,0xc0200004),(148,0x200000002),(72,2),(92,2),(80,4),(92,4),(176,0x22),(71,0),(1,1),(148,4),(144,4),(40,8),(60,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,4)],263120,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(92,0x802004),(180,0x10080000042),(60,0x1000001),(264,0x1000800000004000001),(268,0x40000000a004000000200000088),(351,0),(1,1),(200,0x200001),(84,8),(64,0x12000002),(52,0x104),(44,8),(64,4),(104,8),(188,4),(128,8),(140,0x801),(72,0x2000004),(64,0x1040004),(180,0x8001),(120,4),(39,0),(1,1),(348,8),(136,0x200002),(56,8),(160,2),(144,4),(112,0x20000100000008),(55,0),(1,1),(60,0x10404),(108,0x80001),(36,2),(76,4),(84,8),(63,0),(1,1),(56,0x10001),(119,0),(1,1),(208,2),(52,4),(96,0x100100000021008),(576,0x200008),(63,0),(1,1),(111,0),(1,1),(80,8),(108,8),(60,0x804),(139,0),(1,1),(112,2),(104,8),(100,0x20000008),(160,0x202),(52,0x401),(63,0),(1,1),(203,0),(1,1),(44,8),(256,4),(164,4),(48,0x41),(80,0x80008),(96,4),(176,0x80008),(112,0x4002000004),(152,4),(132,8),(72,8)])⟩]

private def primeRows_7 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,2),(2,3),(2,4)],274522,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(35,0),(1,1),(47,0),(1,1),(132,0x200004),(228,2),(100,2),(76,2),(52,4),(360,4),(104,2),(152,2),(68,0x41),(56,4),(52,2),(135,0),(1,1),(52,4),(40,4),(104,0xc0000001802),(64,4),(144,0x8000001),(144,0x804),(44,8),(103,0),(1,1),(95,0),(1,1),(100,4),(224,0x100000800402010000010000000200040000008),(228,0x8000401000008),(91,0),(1,1),(55,0),(1,1),(292,8),(128,8),(80,4),(136,2),(96,0x800004),(44,4),(99,0),(1,1),(64,2),(115,0),(1,1),(143,0),(1,1),(96,4),(63,0),(1,1),(48,8),(68,0x2004),(47,0),(1,1),(119,0),(1,1),(72,2),(136,0x400002),(44,2),(156,0x40008),(167,0),(1,1),(76,2),(244,4),(48,4),(124,0x8040001010002),(80,0x12),(83,0),(1,1),(44,0x20a),(80,4),(52,0x12),(132,2),(120,0x200400000040000021),(252,4),(132,0x100100000004),(160,0x1000000020000008),(72,0x204),(67,0),(1,1),(100,8),(84,2),(236,2),(284,2),(60,4),(36,8),(56,2),(152,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(3,3)],266796,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(79,0),(1,1),(76,2),(52,2),(140,0x2204004),(72,8),(176,4),(92,2),(268,8),(132,4),(96,2),(63,0),(1,1),(96,0x80000001),(100,0x4000200000080001),(180,4),(76,0x1000002),(188,0x80000001),(112,4),(48,2),(96,0x10000801),(60,0x18),(68,4),(100,8),(108,0x800000008),(180,0x4404),(91,0),(1,1),(60,8),(104,0x201),(52,0x80002),(104,0x100001042),(40,2),(380,4),(168,8),(108,0x80000000102),(72,4),(200,2),(71,0),(1,1),(47,0),(1,1),(88,2),(272,2),(84,0x40020000004),(36,8),(92,4),(112,0x10000004),(155,0),(1,1),(60,0x20004),(44,0x84),(248,8),(108,0x400004),(76,8),(224,0x4002),(120,4),(171,0),(1,1),(36,4),(88,8),(96,4),(116,0x800000002),(156,8),(36,4),(56,2),(136,0x1004040000000200000002),(172,0x200000001000000400002),(88,0x808),(116,2),(91,0),(1,1),(40,8),(72,0x2c0000008),(71,0),(1,1),(212,0x400002),(208,0x40020200002),(164,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,2)],262930,(_root_.OMAUnpack.u 0 [(4,4),(180,4),(192,8),(84,8),(52,8),(108,0x200000001),(308,8),(55,0),(1,1),(120,0x201),(48,2),(64,2),(56,2),(48,4),(95,0),(1,1),(96,0x480008),(68,0x1044),(96,0x4002000008),(36,2),(128,2),(112,4),(192,4),(92,0x24),(60,4),(44,4),(52,2),(187,0),(1,1),(140,4),(88,0x2000004),(196,0x20008),(72,8),(80,2),(48,0x1004),(144,0x81),(52,0x201),(44,4),(44,8),(68,0x100000002),(48,2),(40,0x22),(56,0x808),(84,0x102),(136,4),(108,8),(155,0),(1,1),(160,4),(48,2),(188,2),(52,0x4008),(155,0),(1,1),(52,2),(44,4),(96,8),(124,0x201),(96,0x4004008),(188,0x40000040004010002),(240,4),(95,0),(1,1),(92,4),(196,4),(112,4),(155,0),(1,1),(164,4),(216,4),(120,8),(71,0),(1,1),(96,2),(40,8),(44,2),(48,4),(87,0),(1,1),(124,0x800000008),(196,2),(88,2),(128,4),(152,0x2000018000010000000200000002),(148,8),(44,0x102),(88,0)])⟩,
⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,4)],258312,(_root_.OMAUnpack.u 0 [(44,0x20000200002),(156,2),(84,4),(160,4),(284,4),(112,0x40000004000001),(152,4),(347,0),(1,1),(143,0),(1,1),(80,8),(148,0x204000080020000100000008),(88,2),(108,0x400008000400008),(188,0x800004),(108,4),(76,8),(52,0x102),(100,0x20000002),(64,4),(67,0),(1,1),(68,8),(52,2),(164,0x20008),(48,0x404),(120,0x20000002002),(160,0x402),(340,0x201),(112,4),(76,0x100004),(224,0x800001),(99,0),(1,1),(216,8),(68,0x800100004),(132,4),(128,0x40000000200001),(304,8),(76,0x1000004),(43,0),(1,1),(84,0x400000001),(80,4),(268,0x50800002),(56,4),(76,0x8400000002),(64,0x60008),(308,2),(104,4),(72,2),(76,8),(83,0),(1,1),(160,0x40000100000001),(392,0x1000001),(156,2),(283,0),(1,1),(88,0x204000000401),(36,2),(60,4),(92,8),(100,0x20004),(252,0x48),(68,0x200005),(112,0x4000400000020000000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0)],248504,(_root_.OMAUnpack.u 0 [(4,4),(172,4),(120,2),(76,4),(356,2),(152,4),(252,0x18),(76,8),(43,0),(1,1),(116,4),(152,0x40002),(76,2),(39,0),(1,1),(48,10),(72,8),(43,0),(1,1),(164,8),(180,0x8001000008),(44,2),(248,8),(252,0x200000004),(104,2),(60,0x100004),(44,4),(56,2),(268,0x10000008),(80,8),(55,0),(1,1),(64,4),(48,4),(396,8),(48,4),(88,0x808),(251,0),(1,1),(188,0x2000002),(112,0x20008),(116,4),(80,0x88),(147,0),(1,1),(44,0x404),(148,2),(119,0),(1,1),(35,0),(1,1),(152,4),(148,2),(188,2),(68,4),(228,2),(116,2),(40,8),(56,0x4032),(44,8),(64,0x20000001),(155,0),(1,1),(140,4),(72,0x4400000001),(175,0),(1,1),(80,2),(72,2),(208,8),(64,0x101),(368,0x10040000000108),(75,0),(1,1),(104,8),(116,0x80004),(60,0x20000)])⟩]

private def primeRows_8 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,2)],237872,(_root_.OMAUnpack.u 0 [(4,4),(128,4),(96,0x2000008),(36,2),(75,0),(1,1),(44,8),(75,0),(1,1),(56,8),(76,8),(64,2),(64,4),(76,2),(140,2),(103,0),(1,1),(84,8),(88,12),(148,0x4000001),(44,4),(280,0x30000004),(88,2),(144,0x8008),(56,4),(184,2),(52,8),(36,4),(204,0x20008),(152,8),(128,0x1000004),(140,4),(504,2),(248,8),(132,0x104),(132,2),(103,0),(1,1),(40,2),(124,8),(143,0),(1,1),(168,4),(48,8),(44,0x204),(44,4),(108,0x1000004),(131,0),(1,1),(112,4),(68,4),(204,0x800080000000a0000002),(44,4),(92,4),(236,4),(340,8),(87,0),(1,1),(335,0),(1,1),(64,8),(72,0x2000808),(56,2),(120,8),(216,2),(108,2),(135,0),(1,1),(60,0x1001),(79,0),(1,1),(40,8),(40,4),(376,2),(167,0),(1,1),(188,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)],252082,(_root_.OMAUnpack.u 0 [(4,4),(128,4),(96,2),(56,4),(559,0),(1,1),(228,4),(476,2),(112,8),(156,2),(160,4),(500,0x2000004),(72,8),(87,0),(1,1),(300,0x88),(616,8),(368,8),(128,0x12),(360,8),(1548,8),(252,2),(796,8),(556,0x4001),(56,8),(56,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(3,1)],252912,(_root_.OMAUnpack.u 0 [(4,2),(120,0x1000001),(87,0),(1,1),(116,0x900000002001),(336,2),(72,0x400002),(128,0x80000008000004),(132,0x80002),(68,0x2000001),(96,2),(88,4),(52,2),(100,8),(431,0),(1,1),(252,0x200000001),(128,0x1000008),(428,0x241),(72,0x200008),(176,4),(60,2),(64,8),(228,0x81),(59,0),(1,1),(135,0),(1,1),(136,4),(235,0),(1,1),(108,0x2008),(148,0x2100001001),(68,0x8000001),(92,8),(68,8),(64,0x2008),(95,0),(1,1),(195,0),(1,1),(124,0x41003),(212,4),(55,0),(1,1),(76,0x102),(331,0),(1,1),(159,0),(1,1),(180,2),(40,2),(72,2),(56,4),(132,8),(63,0),(1,1),(35,0),(1,1),(256,2),(152,8),(128,2),(164,2),(76,8),(224,0x4000008),(224,4),(104,8),(92,4),(39,0),(1,1),(84,0x80000001),(36,2),(56,4),(120,0x800000004),(72,2),(36,8),(52,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(1,4),(2,3)],258386,(_root_.OMAUnpack.u 0 [(24,0x100004),(116,0x8401),(108,0x8000008),(96,2),(64,0x40004),(152,4),(240,8),(108,4),(120,4),(52,2),(128,2),(160,4),(80,2),(212,0x44),(92,0x40000001),(92,0x1000400001c08),(96,0x4000011),(140,4),(284,2),(116,8),(116,0x1000000110004),(36,4),(104,4),(68,0x800002),(104,8),(304,0x14001),(43,0),(1,1),(487,0),(1,1),(140,8),(52,8),(80,0x2000004),(92,8),(280,0x8000100001),(255,0),(1,1),(148,0x800000800000008),(55,0),(1,1),(292,4),(140,4),(55,0),(1,1),(164,0x21),(260,0x8000004),(180,0x2000200200000802),(52,8),(43,0),(1,1),(64,8),(116,2),(196,4),(120,2),(64,4),(108,0x800000001000002),(44,4),(60,8),(256,0x10000001),(79,0),(1,1),(91,0),(1,1),(108,0x2000000800002),(67,0),(1,1),(204,2),(116,2),(72,0x2001),(84,0x401),(140,0x10004),(32,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0),(2,2)],271656,(_root_.OMAUnpack.u 0 [(36,0x200000002),(92,2),(260,0x44),(40,2),(151,0),(1,1),(52,2),(199,0),(1,1),(92,0x800000008),(35,0),(1,1),(51,0),(1,1),(100,0x80000008),(180,8),(43,0),(1,1),(256,0x202),(39,0),(1,1),(64,8),(96,0x400014000008),(336,4),(60,8),(40,8),(40,8),(108,8),(319,0),(1,1),(75,0),(1,1),(208,0x106),(80,4),(48,0x802),(344,2),(52,2),(163,0),(1,1),(175,0),(1,1),(164,0x1000008),(36,2),(44,4),(268,2),(480,4),(108,2),(256,8),(60,0x40002),(35,0),(1,1),(60,0x20024),(112,4),(160,0x20000000404),(96,0x80000002004),(52,2),(55,0),(1,1),(204,2),(44,2),(48,0x4008),(112,0x10001000004),(128,4),(180,8),(152,0x400010000002),(280,2),(144,2),(164,0x40000001),(172,4),(83,0),(1,1),(119,0),(1,1),(68,2),(60,2),(156,0x4000201),(63,0),(1,1),(108,0x100)])⟩]

private def primeRows_9 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,1),(2,2),(2,3)],270690,(_root_.OMAUnpack.u 0 [(4,2),(60,2),(88,12),(51,0),(1,1),(111,0),(1,1),(72,8),(316,0x80004),(120,0x400020004),(80,2),(56,0x102),(128,0x100002),(84,4),(212,0x10000004),(260,4),(55,0),(1,1),(184,0x20000008),(68,2),(224,4),(123,0),(1,1),(136,0x100000800000020001),(72,0x800080008),(192,0x20008),(100,0x20000004),(96,2),(48,0x4008),(52,2),(88,8),(60,0x2000002),(139,0),(1,1),(36,2),(80,0x400008),(200,2),(164,0x10000001),(56,0x80004),(180,0x18),(72,8),(80,2),(252,8),(200,0x400008),(63,0),(1,1),(216,4),(144,4),(204,8),(47,0),(1,1),(80,8),(268,0x800000008),(324,8),(60,2),(288,0x400100004),(60,0x42),(247,0),(1,1),(60,4),(135,0),(1,1),(128,2),(360,8),(80,2),(240,3),(136,0x200004002),(216,6),(132,0x21),(96,0x2000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3),(3,2)],274596,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(60,2),(124,2),(200,0x8008),(100,4),(44,4),(56,8),(292,0x2000008),(52,0x8002),(140,0x800000001),(328,8),(300,4),(76,2),(52,0x2002),(75,0),(1,1),(64,0x1000008),(56,2),(52,2),(96,4),(172,0x4000001),(96,2),(59,0),(1,1),(96,0x8008),(303,0),(1,1),(128,2),(52,4),(144,8),(104,8),(151,0),(1,1),(104,0x401),(52,4),(76,0x200008),(100,0x80000080000001802),(76,4),(135,0),(1,1),(104,4),(260,0x200002),(51,0),(1,1),(76,0x204),(128,8),(92,4),(260,0x480000012),(108,0x800000002),(60,2),(256,4),(116,0x10002),(132,0x80000004),(104,4),(60,4),(48,8),(36,4),(284,0x18),(48,0x18),(192,0x80008),(104,4),(172,0x41),(68,0x10008),(108,4),(88,0x40000008),(43,0),(1,1),(168,8),(204,2),(36,8),(172,4),(112,2),(80,8),(68,0x4008),(124,8),(56,0x20008),(44,0x11),(68,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,2)],243344,(_root_.OMAUnpack.u 0 [(32,0x40000002),(76,4),(80,8),(80,2),(180,0x402008),(120,0x10001),(124,0x1004),(60,0x8000004),(44,8),(168,0x106),(43,0),(1,1),(208,0x4000000080008),(72,4),(119,0),(1,1),(152,0x200100001000004),(55,0),(1,1),(48,8),(112,8),(88,4),(92,4),(88,0x20000000402),(160,2),(104,0x4000008),(36,8),(71,0),(1,1),(224,8),(64,8),(132,8),(212,2),(36,2),(99,0),(1,1),(35,0),(1,1),(35,0),(1,1),(135,0),(1,1),(288,0x20000008),(168,0x1004),(68,2),(316,0x200000008),(35,0),(1,1),(236,2),(72,2),(276,4),(48,2),(120,0x4002),(196,2),(128,2),(44,4),(88,8),(420,8),(208,4),(204,2),(304,0x200000004),(88,4),(39,0),(1,1),(91,0),(1,1),(52,0x4801),(96,0x80002),(63,0),(1,1),(108,0x80000008),(156,4),(44,8),(156,2),(283,0),(1,1),(148,8),(108,4),(40,2),(60,4),(44,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(1,4),(2,4)],253978,(_root_.OMAUnpack.u 0 [(4,4),(163,0),(1,1),(52,4),(76,0x12),(76,4),(40,4),(84,0x20082),(96,4),(136,8),(132,0x100000008),(132,8),(76,8),(260,8),(59,0),(1,1),(160,0x4000011),(127,0),(1,1),(156,2),(348,0x8000000080000004000080001),(51,0),(1,1),(52,0x41),(76,0x10030001),(68,2),(60,0x20001),(219,0),(1,1),(143,0),(1,1),(80,0x1000008),(76,0x200000008),(172,0x800000400000400000004),(164,2),(268,0x4000800001),(96,8),(220,4),(136,0x400000008),(48,2),(168,0x40000002),(104,0xa00004),(76,0x800008),(96,8),(328,0x20002),(116,0x8020000000108),(72,2),(324,4),(104,2),(72,4),(88,0x100000002),(111,0),(1,1),(184,4),(247,0),(1,1),(48,8),(40,2),(44,0x22),(240,2),(128,0x801),(168,0x40001),(84,0x400001),(279,0),(1,1),(72,0x8000004),(44,2),(64,4),(220,8),(88,4),(88,4),(96,4),(132,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,0),(2,1)],263418,(_root_.OMAUnpack.u 0 [(4,4),(184,4),(328,0x100004),(44,8),(88,4),(288,0x1001),(68,4),(76,0x122c),(96,0x800000001),(99,0),(1,1),(100,2),(124,0x410000004),(100,2),(132,0x208),(107,0),(1,1),(244,8),(92,0x4008),(56,2),(95,0),(1,1),(47,0),(1,1),(140,0x2000200000001),(55,0),(1,1),(160,0x1002),(276,0x400000800000008),(200,0x1000000020000001),(216,0x800000002),(220,2),(96,0x4002001),(44,8),(236,8),(92,2),(80,2),(116,0x4000001),(160,2),(219,0),(1,1),(176,0x41001),(184,0x4004),(203,0),(1,1),(47,0),(1,1),(35,0),(1,1),(92,4),(124,2),(308,2),(192,0x800000004),(55,0),(1,1),(64,0x80000005),(84,8),(200,2),(48,4),(156,0x401),(264,2),(76,0x8000004002),(128,0x20000008),(52,4),(131,0),(1,1),(240,8),(120,0x8000088),(75,0),(1,1),(392,0)])⟩]

private def primeRows_10 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(2,2)],248378,(_root_.OMAUnpack.u 0 [(4,2),(132,0x80801),(171,0),(1,1),(143,0),(1,1),(212,4),(68,0x8001),(344,4),(92,2),(144,0x1008),(92,0x4000004),(195,0),(1,1),(84,4),(96,8),(180,4),(68,0x80008),(108,2),(40,4),(135,0),(1,1),(184,2),(156,8),(68,2),(88,0x2001),(191,0),(1,1),(144,2),(108,8),(259,0),(1,1),(207,0),(1,1),(460,10),(300,0x10001),(72,2),(132,0x20000021),(96,0x800008),(60,0x200001),(80,8),(88,0x1000048),(44,0x101),(212,0x408),(83,0),(1,1),(104,0x22),(204,0x8004),(111,0),(1,1),(123,0),(1,1),(112,2),(224,8),(156,0x1000002),(67,0),(1,1),(84,4),(44,2),(76,8),(156,8),(100,0x800008),(152,4),(152,0x40000001000008),(43,0),(1,1),(135,0),(1,1),(75,0),(1,1),(128,8),(104,4),(136,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1),(3,1)],263544,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(184,2),(80,4),(56,0x4002),(148,4),(60,0x82004),(96,0x10000000100002),(64,8),(104,8),(35,0),(1,1),(104,2),(56,2),(48,2),(228,4),(156,4),(164,0x20002018),(172,2),(107,0),(1,1),(88,8),(320,0x4000200000001000000040000001),(100,0x28001202),(168,2),(124,0x4001),(36,2),(116,0x4000004),(100,2),(196,0x4000000800010000008),(184,0x400000004),(123,0),(1,1),(103,0),(1,1),(124,0x8001),(104,8),(156,0x408),(123,0),(1,1),(464,2),(184,4),(56,8),(160,8),(128,0x2008),(104,0x28),(160,4),(116,0x8000000048),(356,0x808),(55,0),(1,1),(128,2),(80,0x1004),(80,2),(39,0),(1,1),(148,2),(52,0x20002),(47,0),(1,1),(67,0),(1,1),(143,0),(1,1),(116,0x200001),(80,2),(60,2),(440,2),(168,0x100001),(192,8),(92,0x8000002),(52,2),(112,0x20000000400000004),(168,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2),(2,3)],252158,(_root_.OMAUnpack.u 0 [(4,8),(55,0),(1,1),(63,0),(1,1),(108,8),(164,8),(151,0),(1,1),(196,0x200000008),(35,0),(1,1),(120,0x108002),(124,8),(72,8),(499,0),(1,1),(420,0x40000800010000004),(40,4),(72,0x20000002),(340,8),(84,2),(180,4),(120,0x40002),(304,0x40001),(63,0),(1,1),(68,4),(184,2),(39,0),(1,1),(239,0),(1,1),(87,0),(1,1),(48,0x8002),(144,0x100001),(76,8),(80,2),(75,0),(1,1),(199,0),(1,1),(84,2),(160,2),(112,0x10000000200040000001),(320,0x4008),(128,8),(208,8),(200,4),(52,0x2008),(108,8),(144,0x400040000000100200000100004),(104,2),(100,2),(139,0),(1,1),(156,8),(176,4),(72,8),(312,4),(304,0x20002),(76,0x200002),(236,0x410000002),(96,2),(128,0x10080000000200000001),(188,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2),(3,2)],252072,(_root_.OMAUnpack.u 0 [(4,2),(128,2),(36,2),(144,2),(83,0),(1,1),(152,8),(48,4),(120,0x400004),(44,0x88),(60,0x8000002),(132,2),(300,4),(267,0),(1,1),(124,0x1000004001),(48,2),(207,0),(1,1),(148,2),(116,8),(188,9),(176,0x14),(176,0x802),(100,4),(132,0x100001000002),(139,0),(1,1),(304,8),(79,0),(1,1),(192,4),(155,0),(1,1),(176,0x4002),(144,2),(36,4),(96,0x800000001),(160,0x880008),(248,0x100000001),(52,4),(44,4),(60,0x2000008),(52,0x402),(232,0x20010000004),(79,0),(1,1),(159,0),(1,1),(68,8),(48,8),(124,8),(136,4),(64,8),(96,0x204),(91,0),(1,1),(68,4),(108,0x10000001),(36,4),(52,8),(100,4),(424,0x408),(48,8),(36,2),(260,8),(48,8),(84,0x10010044),(200,6),(220,2),(164,0x80000002),(52,0x2002),(172,0x40)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(2,4)],267200,(_root_.OMAUnpack.u 0 [(4,2),(200,2),(71,0),(1,1),(116,0x22000000800400000001),(63,0),(1,1),(44,4),(52,2),(76,8),(139,0),(1,1),(304,0x4001),(152,8),(112,2),(68,8),(40,4),(140,0x10000008),(208,2),(336,8),(144,0x82000402),(259,0),(1,1),(76,4),(148,4),(164,0x200000001),(40,4),(148,4),(96,8),(48,4),(104,0x800000008000041),(164,5),(76,4),(216,2),(68,8),(52,8),(155,0),(1,1),(184,4),(68,0x20000008),(92,0x2002),(212,0x20004),(67,0),(1,1),(47,0),(1,1),(264,0x21),(56,8),(100,2),(56,8),(135,0),(1,1),(108,4),(124,8),(239,0),(1,1),(36,4),(200,0x40001),(196,2),(172,0x2002),(192,2),(208,0x8000040000008004),(92,2),(55,0),(1,1),(112,4),(96,0x1020003),(59,0),(1,1),(255,0),(1,1),(68,0x41),(75,0),(1,1),(231,0),(1,1),(67,0),(1,1),(52,8),(80,4),(60,0)])⟩]

private def primeRows_11 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(3,3)],273682,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(92,8),(44,8),(212,0x10000008),(344,0x40002),(296,2),(188,2),(116,0x400001),(76,0x800001),(68,8),(192,0x10800004),(175,0),(1,1),(408,8),(180,0x10000280004000002004),(184,0x400000008),(344,8),(68,0x102),(35,0),(1,1),(63,0),(1,1),(80,0x1008),(88,0x800000004),(95,0),(1,1),(136,0x2000000040000008),(144,0xa00000a000004),(52,8),(72,2),(48,5),(64,8),(36,4),(68,6),(148,0x4000000020001),(91,0),(1,1),(87,0),(1,1),(67,0),(1,1),(68,8),(92,2),(428,0x20080000004),(120,2),(156,0x10008),(92,0x44),(80,8),(104,0x200001),(55,0),(1,1),(84,0x800400002),(84,4),(495,0),(1,1),(308,8),(44,4),(60,0x808),(60,4),(160,8),(76,0x80000002),(128,2),(80,8),(196,2),(531,0),(1,1),(88,0x18000008000008),(112,8),(116,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(2,4)],270904,(_root_.OMAUnpack.u 0 [(4,2),(76,4),(204,8),(68,4),(68,0x4004),(56,4),(168,0x808),(36,4),(436,0x801),(55,0),(1,1),(104,0x41),(35,0),(1,1),(51,0),(1,1),(84,0x4002010000008),(92,8),(48,8),(64,8),(228,0x200002),(104,0x800428),(132,0x41),(35,0),(1,1),(92,0x100000001),(64,0x44000008),(56,2),(140,0x200002),(448,8),(44,2),(95,0),(1,1),(55,0),(1,1),(164,0x80040000041),(484,0x80000008),(87,0),(1,1),(112,0x10001),(231,0),(1,1),(35,0),(1,1),(80,0x400012),(72,0x10004),(52,2),(160,4),(140,2),(60,4),(112,0x4208000040014),(64,0x44),(256,8),(168,0x20000002),(115,0),(1,1),(44,2),(36,8),(420,0x2008),(68,4),(184,2),(96,3),(112,4),(167,0),(1,1),(152,0x804),(240,8),(104,2),(52,4),(128,2),(160,8),(40,4),(300,0x42),(48,8),(204,8),(80,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3),(3,3)],267670,(_root_.OMAUnpack.u 0 [(4,2),(84,8),(72,0x10012),(203,0),(1,1),(184,0x200420080040000002),(220,0x800000102),(224,2),(159,0),(1,1),(60,4),(76,8),(68,4),(228,0x88),(92,0x102),(36,2),(35,0),(1,1),(112,2),(236,8),(96,2),(240,8),(87,0),(1,1),(36,8),(100,0x40800000001008),(116,0x80004),(52,2),(43,0),(1,1),(44,8),(64,0x1001),(84,0x200008),(52,4),(116,2),(164,4),(256,4),(36,8),(44,4),(48,8),(96,0x42),(152,2),(128,4),(76,8),(52,2),(75,0),(1,1),(124,2),(79,0),(1,1),(164,0x800008000008),(899,0),(1,1),(88,2),(56,8),(116,0x400800004),(180,4),(56,8),(88,8),(123,0),(1,1),(64,2),(88,0x80000008),(68,4),(287,0),(1,1),(180,2),(51,0),(1,1),(128,8),(60,2),(68,2),(168,2),(52,0x1008),(168,8),(152,4),(180,0x40000008),(44,4),(68,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(3,2),(3,3)],263176,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(332,8),(76,2),(128,0x20004),(67,0),(1,1),(44,0x402),(52,4),(120,0x100000100000004),(207,0),(1,1),(60,2),(228,4),(80,2),(120,0x80000000200101000004),(64,0x80000404),(92,2),(64,8),(88,8),(236,2),(283,0),(1,1),(47,0),(1,1),(252,4),(788,0x28),(48,8),(128,4),(72,0x1088),(80,0x40000001),(180,2),(116,0x220001000000082),(56,8),(72,2),(116,0x200040000001),(280,4),(88,2),(248,0x1004000002),(172,0x100000080000008),(108,2),(220,2),(128,0x44),(56,0x208),(112,0x20101),(59,0),(1,1),(64,4),(88,4),(68,2),(60,0x40001),(160,8),(60,0x404),(176,4),(192,2),(92,4),(47,0),(1,1),(64,0x10000002),(79,0),(1,1),(56,2),(80,0x1000001),(96,4),(48,3),(56,0x21),(92,0x10008),(64,8),(188,0x84),(59,0),(1,1),(44,0x42),(240,4),(140,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(3,0)],260184,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(71,0),(1,1),(112,4),(416,4),(60,2),(116,0x884),(80,4),(92,8),(56,8),(244,0x400004),(184,0x880088),(100,0x100000001),(68,8),(128,0x4000008),(48,4),(80,0x200001),(48,4),(36,4),(132,2),(60,0x201),(91,0),(1,1),(92,8),(80,4),(220,0x200000004000000800000004),(236,0x800004),(112,8),(112,8),(144,2),(88,8),(64,0x40000001),(52,2),(96,0x400000008),(308,4),(299,0),(1,1),(100,2),(136,0x10000200000008),(276,8),(68,4),(40,2),(108,0x200001),(80,0x400000008),(36,2),(259,0),(1,1),(40,4),(96,2),(52,0x1001),(80,2),(132,0x400400000001),(76,4),(164,4),(39,0),(1,1),(120,4),(60,2),(124,0x20000001),(64,8),(60,8),(176,0x2000c),(96,0x2000002),(52,8),(304,0x10000804),(52,0x10008),(88,2),(300,4),(152,4),(128,4),(75,0),(1,1),(56,0x22),(56,8),(128,2),(84,0)])⟩]

private def primeRows_12 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,0),(3,1)],252198,(_root_.OMAUnpack.u 0 [(4,8),(71,0),(1,1),(92,4),(231,0),(1,1),(156,8),(56,0x40008),(96,0x80000004),(208,0x82),(228,0x800001),(148,0x2000004010002),(71,0),(1,1),(92,8),(144,4),(119,0),(1,1),(228,0x4010000044),(68,0x18),(40,8),(180,0x2002),(64,0x1000002),(80,4),(176,0x400000002),(51,0),(1,1),(60,0x40011),(176,4),(112,4),(216,8),(112,0x10000080004),(132,0x400002000000600804008),(76,2),(56,4),(56,2),(36,8),(56,2),(324,4),(96,2),(60,8),(252,8),(128,8),(208,4),(83,0),(1,1),(124,0x100000001),(72,4),(96,0x21),(60,0x1002),(224,0x1000010000008),(56,4),(168,0x20000001),(76,4),(200,4),(68,2),(127,0),(1,1),(208,8),(96,0x4002),(208,8),(60,4),(72,2),(295,0),(1,1),(124,0x400800008),(148,0x1000008),(76,4),(164,8),(232,0x4000008),(55,0),(1,1),(68,4),(84,0x1000000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1),(3,2)],256606,(_root_.OMAUnpack.u 0 [(36,0x400000008),(56,4),(64,4),(124,0x400201),(132,4),(80,2),(204,0x1400008),(64,2),(196,0x400000001),(108,2),(188,4),(99,0),(1,1),(39,0),(1,1),(95,0),(1,1),(168,8),(68,0x2000008),(96,0x4008),(132,2),(80,0x40008),(144,4),(148,0x2040000008),(120,4),(108,0x800040000400004),(36,2),(212,4),(112,2),(104,0x20000000102),(55,0),(1,1),(116,8),(264,2),(108,2),(304,4),(172,0x1082),(228,8),(112,8),(139,0),(1,1),(332,0x8002),(172,2),(115,0),(1,1),(88,4),(56,8),(60,2),(64,0x4004),(52,8),(88,0x2000800004),(48,4),(40,2),(64,2),(64,4),(108,8),(172,0x4000100000801),(100,4),(196,4),(76,0x42),(96,0x100000001),(104,0x400000080000004),(51,0),(1,1),(132,0x20000200080001),(124,2),(123,0),(1,1),(184,0x401),(56,2),(280,0x802),(232,2),(83,0),(1,1),(56,4),(44,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1),(4,1)],238236,(_root_.OMAUnpack.u 0 [(4,8),(268,8),(92,0x14000001),(44,2),(143,0),(1,1),(56,4),(216,4),(83,0),(1,1),(276,0x8000000800010000200004000008),(264,4),(52,2),(116,0x80000008001),(236,2),(44,2),(196,0x10008),(44,2),(36,8),(96,8),(48,8),(64,0x201),(212,0x10000008),(131,0),(1,1),(144,8),(76,0x20000008),(108,4),(96,0x200001),(148,4),(40,4),(76,0x10000008),(132,0x401000000400000004),(132,0x2000801),(36,2),(64,0x80000001),(72,8),(39,0),(1,1),(84,0x2004),(84,0x20004),(40,2),(43,0),(1,1),(168,8),(164,2),(96,4),(280,0x20000080000002),(84,0x101),(56,0x401),(63,0),(1,1),(100,0x400009),(216,0x90001),(47,0),(1,1),(104,0x10000080000001),(124,2),(56,2),(72,4),(232,4),(96,0x4000000200080004),(60,0x100004),(52,4),(199,0),(1,1),(255,0),(1,1),(199,0),(1,1),(140,8),(143,0),(1,1),(64,0x201),(212,4),(64,8),(224,2),(80,0x100020000004),(84,0x108),(116,0x80000000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,1)],270816,(_root_.OMAUnpack.u 0 [(28,0x2000008),(35,0),(1,1),(355,0),(1,1),(51,0),(1,1),(260,0x400002),(144,8),(48,0x4004),(156,0x10000002000200000001),(40,4),(51,0),(1,1),(79,0),(1,1),(64,5),(132,8),(184,8),(108,0x120000004),(51,0),(1,1),(51,0),(1,1),(204,0x8000002),(80,0x40004),(104,0x1020000001),(43,0),(1,1),(56,2),(132,0x100000008),(124,0x800000001),(51,0),(1,1),(116,0x2008),(56,0x10002),(56,4),(67,0),(1,1),(115,0),(1,1),(76,2),(131,0),(1,1),(84,0x40008),(112,0x80000008),(116,0x1000001),(152,0x800001),(76,0x28),(164,0x20002),(252,2),(128,4),(136,4),(76,4),(36,4),(83,0),(1,1),(99,0),(1,1),(148,0x400000020000001000000800022),(44,4),(40,4),(108,0x400000004),(55,0),(1,1),(100,0x402),(139,0),(1,1),(136,8),(115,0),(1,1),(112,0x1004),(56,4),(44,4),(80,4),(168,2),(112,2),(36,4),(184,4),(56,8),(44,2),(128,2),(584,2),(56,2),(108,0x400000004),(80,2),(120,2),(124,0x20008),(40,2),(332,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3),(3,3)],281794,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(72,4),(36,4),(47,0),(1,1),(56,0x200011),(144,0x20000004),(76,0x804000001),(40,0x18),(156,0x1004),(83,0),(1,1),(56,8),(108,8),(136,4),(64,0x40000008),(172,4),(35,0),(1,1),(120,0x800004000020002),(43,0),(1,1),(228,0x8002),(184,2),(48,8),(108,0x400001),(108,0x1c),(56,8),(144,0x200004010004),(56,8),(68,4),(112,8),(228,0x18),(376,3),(92,0x80000c),(35,0),(1,1),(112,0x1040000002),(72,0x2008),(35,0),(1,1),(128,0x800000204),(35,0),(1,1),(212,4),(136,0x1000400001),(115,0),(1,1),(84,0x80004),(60,2),(120,4),(63,0),(1,1),(212,8),(128,2),(208,0x40004),(60,4),(95,0),(1,1),(56,4),(60,0x4000002),(144,8),(532,4),(92,4),(143,0),(1,1),(52,2),(40,8),(108,8),(200,0x20000008),(243,0),(1,1),(247,0),(1,1),(192,2),(128,0x200000080000008),(176,8),(84,2),(92,0x22),(300,4),(96,0x40)])⟩]

private def primeRows_13 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(3,2),(3,3)],267584,(_root_.OMAUnpack.u 0 [(4,8),(144,2),(68,0x20002),(40,4),(88,0x400200001),(120,2),(152,6),(232,4),(144,0x40000008),(104,0x1000a),(68,0x2001),(244,0x800001),(287,0),(1,1),(56,2),(40,2),(44,2),(52,2),(292,0x2000008),(88,4),(160,0x100000004),(139,0),(1,1),(156,8),(91,0),(1,1),(71,0),(1,1),(204,2),(104,0x101),(348,8),(100,8),(160,2),(72,4),(148,2),(44,2),(112,0x80000000804),(76,0xa00000002),(88,0x40020000002),(140,0x800000010001),(180,2),(136,6),(112,0x4000010000001),(164,0x101),(92,2),(200,0x40100000202),(84,2),(104,0x401),(36,2),(60,2),(164,4),(148,2),(48,8),(100,0x44),(232,0x2001),(88,8),(128,8),(60,0x40001),(119,0),(1,1),(376,0x8002),(131,0),(1,1),(184,0x200000a),(104,2),(36,2),(80,4),(48,5),(163,0),(1,1),(84,5),(60,4),(152,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1),(4,0)],254734,(_root_.OMAUnpack.u 0 [(4,4),(60,8),(199,0),(1,1),(52,4),(40,8),(40,4),(72,4),(108,8),(119,0),(1,1),(52,2),(80,0x8000000402),(155,0),(1,1),(72,4),(132,6),(64,0x10900082),(52,4),(44,4),(132,4),(72,2),(76,4),(56,8),(144,4),(152,2),(120,0x8000000011),(64,4),(60,8),(116,2),(156,0x200002),(36,8),(80,8),(120,4),(88,0x201),(180,8),(152,8),(92,4),(76,4),(100,2),(36,4),(112,2),(64,0x10000001),(48,8),(152,8),(88,8),(108,2),(40,8),(259,0),(1,1),(108,4),(120,0x801),(92,2),(44,4),(44,8),(104,0x120000000108),(100,0x10000202),(132,0x408),(308,0x20000008),(124,0x2000008008),(144,8),(64,4),(44,8),(52,2),(92,8),(180,4),(212,2),(236,8),(108,0x4000008),(84,4),(92,0x10000002000008),(84,0x40004),(72,4),(40,4),(168,0x220002),(116,8),(76,0x100000004),(64,8),(108,8),(132,8),(108,2),(188,0x10000008),(168,0x100000020)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(3,2),(3,3)],273722,(_root_.OMAUnpack.u 0 [(48,0x100004000001),(144,4),(72,8),(92,8),(56,0x84),(160,0x10000008),(232,0x10004000000044),(188,0x200402),(71,0),(1,1),(80,0x800000008),(255,0),(1,1),(384,4),(128,0x100002),(88,0x40008004000428),(48,2),(68,2),(76,0x2000002),(36,4),(47,0),(1,1),(223,0),(1,1),(40,8),(112,0x84000004000002),(36,2),(116,0x22),(76,8),(156,8),(324,2),(120,0x400008),(100,0x82),(132,0x2000000800000002),(68,2),(127,0),(1,1),(172,0x112),(236,0x4020002),(80,0x2000001),(124,2),(44,2),(147,0),(1,1),(675,0),(1,1),(291,0),(1,1),(44,2),(36,4),(232,0x10000001000000800004),(72,4),(104,8),(120,2),(112,0x4001),(35,0),(1,1),(76,6),(228,0x1002),(136,0x801),(40,2),(104,9),(35,0),(1,1),(116,0x10010081),(88,2),(136,0x400004),(96,0x108),(68,0x80000002),(104,4),(84,8),(60,4),(36,4),(123,0),(1,1),(48,8),(56,0x801),(112,0x600000100)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,0),(4,1)],236364,(_root_.OMAUnpack.u 0 [(4,8),(56,0x402),(43,0),(1,1),(36,8),(120,0x4040000101),(219,0),(1,1),(68,2),(132,8),(56,0x4008),(87,0),(1,1),(48,8),(96,8),(72,9),(128,0x801),(96,0x200000001002),(40,4),(203,0),(1,1),(51,0),(1,1),(83,0),(1,1),(64,8),(108,0x8008),(108,0x800000008),(60,4),(112,0x10000040000004),(43,0),(1,1),(187,0),(1,1),(111,0),(1,1),(56,4),(67,0),(1,1),(108,0x10000002000000c),(232,0x400020000004),(60,0x2004),(76,0x2000001),(92,0x400000008),(131,0),(1,1),(100,8),(192,4),(248,2),(72,4),(180,0x200002),(96,0x108),(72,0x40000001),(120,8),(167,0),(1,1),(76,2),(204,0x20008),(84,0x80001),(132,2),(64,4),(108,0x202),(64,0x2000001),(80,0x42),(140,2),(156,4),(51,0),(1,1),(171,0),(1,1),(92,0x4008),(92,0x24),(107,0),(1,1),(40,2),(108,8),(64,2),(127,0),(1,1),(60,0x102),(96,0x41),(36,8),(88,8),(176,0x40001),(76,8),(76,0x84),(48,0x104),(140,8),(192,8),(144,0x100000c00000004),(84,2),(124,0x40000000202),(68,0x400000008),(32,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1),(5,1)],243248,(_root_.OMAUnpack.u 0 [(36,0x200000008),(112,2),(92,4),(856,2),(56,4),(60,8),(252,0x28),(336,0x809),(264,4),(259,0),(1,1),(283,0),(1,1),(120,0x808),(716,4),(96,8),(76,8),(36,4),(216,2),(692,4),(251,0),(1,1),(36,8),(79,0),(1,1),(71,0),(1,1),(76,0x1001),(63,0),(1,1),(212,8),(60,2),(1292,2),(160,4),(60,8),(624,8),(328,4),(196,0)])⟩]

private def primeRows_14 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,2)],273750,(_root_.OMAUnpack.u 0 [(36,0x400000004),(160,4),(48,2),(104,4),(180,2),(88,0x410028),(52,0x20004),(128,4),(104,0x3004),(152,8),(100,0x800000200400002),(112,0x120000004),(80,0x80000002),(171,0),(1,1),(260,0x20001),(176,4),(260,0x2000000090008),(180,8),(476,0x80001),(36,4),(44,2),(56,4),(179,0),(1,1),(176,0x2000000081),(220,0x8000004000001),(56,0x4004),(200,4),(119,0),(1,1),(52,2),(40,8),(64,0x2008),(48,4),(72,0x40000004),(172,2),(220,8),(116,0x400000002),(64,0x10008),(40,8),(192,8),(304,8),(76,8),(39,0),(1,1),(80,0x108),(59,0),(1,1),(68,4),(96,0x4001),(92,8),(56,4),(188,4),(71,0),(1,1),(48,0x81),(84,0x8000000202),(84,0x1000000204),(111,0),(1,1),(36,2),(55,0),(1,1),(124,2),(156,0x201000028),(68,0x8000002),(51,0),(1,1),(56,4),(56,4),(35,0),(1,1),(60,0x4000008),(59,0),(1,1),(60,2),(52,8),(100,0x20000001),(156,2),(96,0x400200000004),(40,2),(64,4),(51,0),(1,1),(140,0x140000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,4)],263120,(_root_.OMAUnpack.u 0 [(4,8),(100,2),(35,0),(1,1),(72,2),(160,8),(136,0x100002),(128,0x44),(51,0),(1,1),(164,4),(35,0),(1,1),(100,0x80004),(188,0x4000008),(68,8),(188,0x8000001000000a),(240,0x20000008000004),(147,0),(1,1),(76,4),(144,0x4000008000004010000004),(108,0x40004),(140,8),(44,4),(39,0),(1,1),(68,0x1001),(40,4),(76,0x2000008),(172,0x802),(60,2),(36,8),(88,0x200008000004),(36,4),(36,2),(172,0x200004),(39,0),(1,1),(92,0x108),(84,0x10008),(60,2),(176,0x1008002000400000008),(44,8),(84,0x200000004),(64,0x80001),(116,4),(72,8),(56,9),(56,2),(284,0x800000002004),(52,4),(76,2),(327,0),(1,1),(196,4),(168,2),(40,2),(80,8),(316,0x4004),(48,4),(208,8),(88,8),(456,0x14),(271,0),(1,1),(60,8),(99,0),(1,1),(115,0),(1,1),(44,8),(36,2),(67,0),(1,1),(64,8),(268,0x2000100100000008),(203,0),(1,1),(156,8),(104,4),(120,0x4000020008),(112,0x400)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2),(2,4)],272596,(_root_.OMAUnpack.u 0 [(4,2),(184,0x28000000800000002),(72,0x100000004),(196,0x8000002),(64,0x80008),(64,0x28),(284,8),(124,3),(232,0x420202),(40,4),(71,0),(1,1),(228,8),(40,8),(316,9),(116,0x2000004),(148,8),(60,0x20004),(64,0x2000004),(100,0x2008002),(164,2),(107,0),(1,1),(96,0x8004),(167,0),(1,1),(83,0),(1,1),(288,0x808),(164,0x4020000002),(164,0x8000000402),(100,0x1004),(56,9),(128,0x100000001),(200,4),(56,8),(128,0x80000008),(96,0x8000008),(188,4),(68,2),(155,0),(1,1),(59,0),(1,1),(103,0),(1,1),(60,0x1022),(80,0x8000008),(172,4),(84,0x8200000004004),(208,0x10000008),(124,4),(72,0x810000082),(304,0x8002),(179,0),(1,1),(87,0),(1,1),(108,0x4001000001008),(80,0x2000002),(72,0x800000002),(47,0),(1,1),(36,8),(160,2),(104,8),(124,8),(76,4),(35,0),(1,1),(48,8),(184,0x12),(103,0),(1,1),(252,2),(236,2),(136,0x10000000)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,0),(2,1),(2,2)],282162,(_root_.OMAUnpack.u 0 [(4,8),(292,2),(80,0x104),(64,4),(752,8),(647,0),(1,1),(112,8),(56,8),(192,8),(84,8),(56,8),(143,0),(1,1),(311,0),(1,1),(283,0),(1,1),(260,0x10008),(752,8),(196,2),(228,8),(92,8),(272,8),(592,4),(315,0),(1,1),(347,0),(1,1),(323,0),(1,1),(1028,8),(39,0),(1,1),(272,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(3,1)],272572,(_root_.OMAUnpack.u 0 [(4,4),(64,0x1008),(79,0),(1,1),(64,8),(51,0),(1,1),(52,4),(144,6),(48,8),(96,4),(40,8),(108,0x204),(68,2),(72,0x4100020008),(324,0x408),(196,8),(267,0),(1,1),(160,8),(120,4),(296,0x200001),(116,0x2000001),(100,4),(148,0x30001),(36,4),(264,4),(104,8),(76,2),(120,0x108000002),(84,0x2800004),(212,0x80000000200005000001000004),(52,4),(139,0),(1,1),(68,8),(127,0),(1,1),(104,4),(136,4),(112,2),(40,2),(176,4),(315,0),(1,1),(132,8),(112,0x20000004),(44,2),(156,0x10000004),(64,0x4004),(208,4),(212,0x20002),(44,4),(108,8),(428,0x401),(56,0x402),(164,4),(148,0x4000000020000010000001),(35,0),(1,1),(52,4),(51,0),(1,1),(103,0),(1,1),(404,2),(244,4),(84,0x22),(64,0x100004),(112,0x800000002),(36,2),(104,4),(72,0)])⟩]

private def primeRows_15 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2),(3,2)],270796,(_root_.OMAUnpack.u 0 [(16,0x8004),(76,0x84),(100,0x8008),(108,4),(280,4),(216,0x10000004),(36,8),(160,4),(64,8),(212,0x20400001004),(120,2),(99,0),(1,1),(320,0xc08),(35,0),(1,1),(204,2),(208,4),(300,0x100004),(128,8),(119,0),(1,1),(139,0),(1,1),(352,2),(67,0),(1,1),(88,4),(40,4),(108,8),(356,0x800000004),(56,4),(72,0x10002),(75,0),(1,1),(47,0),(1,1),(44,0x28),(48,2),(104,0x88002),(44,0x81),(59,0),(1,1),(40,8),(76,8),(64,0x8000001),(83,0),(1,1),(239,0),(1,1),(280,2),(100,0x209),(112,2),(44,0x24),(92,8),(100,2),(47,0),(1,1),(60,4),(88,8),(140,8),(144,0x4000000020200008),(36,4),(84,2),(180,0x1000001),(419,0),(1,1),(64,8),(128,2),(192,0x808),(147,0),(1,1),(119,0),(1,1),(96,0x10000022),(44,8),(48,4),(340,0x40008000000120000008),(56,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,1),(3,2)],271858,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(124,0x10000200800000002),(52,2),(247,0),(1,1),(124,0x800804),(276,4),(128,2),(116,8),(63,0),(1,1),(220,8),(44,2),(116,0x20002),(179,0),(1,1),(104,2),(160,0x800010008004),(100,8),(204,8),(96,0x400000001),(76,0x14),(144,4),(56,6),(256,4),(188,8),(44,8),(88,0x80020000002001),(92,2),(55,0),(1,1),(280,0x400004),(152,0x200000004),(60,0x24),(75,0),(1,1),(48,8),(52,0x202),(64,0x10004),(188,0x8001),(64,2),(68,2),(40,2),(36,4),(100,0x80001),(52,8),(76,4),(76,0x1004008),(84,8),(80,0x400004),(96,0x200004),(172,0x801),(43,0),(1,1),(204,4),(91,0),(1,1),(96,8),(108,0x40000084),(196,8),(231,0),(1,1),(200,8),(260,8),(72,2),(60,2),(80,0x200001),(172,0x80000001),(88,0x400002000001),(75,0),(1,1),(72,0x100004),(164,0x40002),(64,4),(136,0x801),(164,4),(163,0),(1,1),(56,2),(44,0x40)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(3,3)],273596,(_root_.OMAUnpack.u 0 [(4,8),(92,0x8000001),(236,0x104),(48,4),(116,0x84),(40,4),(176,8),(64,0x104),(88,4),(72,8),(168,8),(39,0),(1,1),(68,2),(80,0x4800001),(52,2),(152,0x40000001),(124,8),(96,2),(56,2),(100,0x800008),(104,0x80008),(136,0x10004000001),(96,0x4000000402),(240,0x400000001),(116,0x108),(88,8),(71,0),(1,1),(44,0x42),(76,8),(216,8),(120,4),(68,4),(96,4),(256,0x202000100040000008),(92,0x100801),(268,2),(92,0x800000021),(124,2),(440,0x4001),(216,4),(332,0x800000002),(128,0x400000008),(44,4),(140,4),(103,0),(1,1),(43,0),(1,1),(148,2),(87,0),(1,1),(44,8),(55,0),(1,1),(128,8),(100,0x808),(200,2),(116,0x4010008),(92,0x800220000008),(107,0),(1,1),(124,0x20008),(68,8),(76,0x1001),(76,2),(72,8),(220,2),(64,8),(324,0x1000080002),(112,4),(72,2),(104,4),(35,0),(1,1),(63,0),(1,1),(36,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2),(4,2)],258438,(_root_.OMAUnpack.u 0 [(4,8),(80,2),(200,2),(156,2),(91,0),(1,1),(84,2),(56,0x1001),(88,4),(72,0x10008),(208,4),(160,0x40080004),(72,0x8001),(244,0x12200100001),(52,2),(128,8),(132,8),(92,0x200000001000008),(72,0x4008),(152,0x2002),(60,0x100001),(192,0x1000040004),(56,4),(92,2),(144,0x200080000200000008),(88,0x8000802),(160,0x12),(91,0),(1,1),(132,0x400001),(368,4),(336,0x400008),(52,2),(91,0),(1,1),(92,8),(48,8),(52,4),(60,2),(180,2),(36,8),(68,0x402),(40,8),(68,0x8000008),(96,0x80000004),(68,0x200000811),(140,0x40002),(96,8),(84,2),(220,2),(83,0),(1,1),(84,0x80000000101),(183,0),(1,1),(64,0x100001),(36,8),(120,2),(48,0x801),(68,0x4001),(404,0x4000002),(104,0x10000002000000804),(192,2),(104,10),(52,0x20008),(72,0xc01),(56,2),(39,0),(1,1),(196,8),(96,8),(120,0x40000002),(444,0x2001),(148,0x801),(44,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,3)],278092,(_root_.OMAUnpack.u 0 [(4,8),(124,4),(196,2),(88,0x4000002),(119,0),(1,1),(112,8),(116,2),(59,0),(1,1),(60,8),(216,4),(76,0x2001),(116,0x22),(219,0),(1,1),(164,0x2000002),(64,2),(76,8),(184,2),(140,0x8001),(80,0x80004),(72,4),(188,8),(112,0x20002),(296,8),(92,0x20008),(128,4),(104,0x200020008),(176,4),(56,0x100408),(88,2),(80,2),(92,0x100000002),(260,0x80800400000020000004),(56,2),(63,0),(1,1),(132,4),(64,8),(100,4),(67,0),(1,1),(271,0),(1,1),(180,2),(80,2),(120,8),(231,0),(1,1),(84,12),(116,8),(71,0),(1,1),(84,4),(156,2),(188,2),(67,0),(1,1),(388,0x41),(195,0),(1,1),(64,8),(56,0x14),(112,0x20000001),(96,0x280000000182),(52,0x2001),(36,8),(36,8),(84,2),(136,0x8000080000000800000008),(79,0),(1,1),(84,0x2008),(40,8),(84,4),(72,2),(140,2),(108,0x20000002),(220,0)])⟩]

private def primeRows_16 : List FactorRow := [

⟨[(0,0),(0,1),(0,2),(1,2),(2,1),(2,2),(2,3),(3,2)],259344,(_root_.OMAUnpack.u 0 [(24,0x400001),(36,2),(128,2),(112,4),(228,0x80011),(80,4),(372,0x40002),(52,2),(128,4),(56,8),(236,4),(116,2),(68,0x84),(36,2),(136,0x808),(43,0),(1,1),(116,4),(96,0x800000010000008),(88,4),(48,8),(128,0x104),(136,0x40000008),(188,2),(204,4),(107,0),(1,1),(107,0),(1,1),(188,4),(64,2),(88,0x800008),(60,0x42),(35,0),(1,1),(220,4),(64,4),(76,0xc02004),(44,4),(200,0x4000004),(136,0x4004),(232,8),(60,0x40004),(72,0x4000088),(164,2),(239,0),(1,1),(243,0),(1,1),(288,4),(92,0x1008),(56,4),(164,4),(48,8),(48,5),(40,8),(200,0x81),(80,2),(248,0x108),(68,2),(120,2),(188,0x8000002),(84,0x8008),(176,4),(60,0x200008),(95,0),(1,1),(143,0),(1,1),(76,8),(172,0x40000000100000002),(184,0x100001),(292,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4),(3,3)],281796,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(148,4),(116,0x81),(115,0),(1,1),(72,0x24),(63,0),(1,1),(95,0),(1,1),(100,0xa0000004),(112,2),(75,0),(1,1),(76,2),(47,0),(1,1),(39,0),(1,1),(188,8),(88,8),(128,4),(128,4),(172,4),(51,0),(1,1),(176,0x10001),(156,0x1002),(40,4),(84,2),(92,0x2008),(67,0),(1,1),(267,0),(1,1),(71,0),(1,1),(136,4),(171,0),(1,1),(108,8),(64,4),(60,8),(80,0xa00000041),(112,0x2000002),(123,0),(1,1),(404,12),(72,8),(287,0),(1,1),(152,0x2001),(151,0),(1,1),(236,0x4000000800008),(108,4),(52,10),(224,8),(104,4),(80,0x4001),(72,0x4000008),(124,0x100002000000020000004),(148,0x100004008),(40,4),(112,2),(36,2),(128,0x1004),(152,4),(352,0x240008),(135,0),(1,1),(248,2),(112,0x10008),(40,0x14),(35,0),(1,1),(120,0x800000004002),(208,4),(84,4),(47,0),(1,1),(40,4),(184,0x20002000000050000008),(104,12),(128,0)])⟩,
⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3),(4,2)],254290,(_root_.OMAUnpack.u 0 [(24,0x240102),(104,0x20200008),(51,0),(1,1),(48,0x1008),(92,2),(56,2),(56,2),(184,6),(148,5),(108,4),(72,8),(103,0),(1,1),(60,4),(88,4),(47,0),(1,1),(216,0x400000001),(112,4),(75,0),(1,1),(39,0),(1,1),(52,8),(180,4),(256,4),(76,0x101),(60,0x4001),(144,8),(84,0x10000004),(40,8),(96,4),(112,2),(68,0x182),(244,0x200000001),(112,0x108),(120,0x60000002004),(136,2),(80,2),(111,0),(1,1),(35,0),(1,1),(72,0x1048000004),(124,4),(44,9),(340,0x800000008),(156,4),(132,2),(132,2),(204,0x40000002),(380,0x20000002),(88,2),(48,4),(172,0x41),(204,0x10000004),(48,8),(164,0x4000004000001008),(80,0x824),(60,0x1008),(99,0),(1,1),(124,4),(100,0x8000000404),(104,2),(167,0),(1,1),(168,2),(83,0),(1,1),(40,0x22),(132,8),(59,0),(1,1),(160,8),(68,0x80002),(44,4),(68,4),(40,2),(76,0x40000004),(48,0x208),(112,0x800000100000002),(39,0),(1,1),(48,2),(224,0)])⟩,
⟨[(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3),(2,2)],252276,(_root_.OMAUnpack.u 0 [(24,0x400002),(452,2),(476,8),(916,2),(80,4),(192,0x8002),(168,4),(272,8),(199,0),(1,1),(132,2),(276,0x20001),(147,0),(1,1),(583,0),(1,1),(139,0),(1,1),(420,4),(180,4),(520,4),(1880,0x8000008),(176,0x4000000200000001),(56,4),(379,0),(1,1),(192,0)])⟩,
⟨[(0,0),(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(2,1)],242406,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(56,4),(76,0x802),(48,2),(148,2),(135,0),(1,1),(211,0),(1,1),(80,0x8002),(116,2),(112,4),(112,4),(67,0),(1,1),(92,0x200003),(228,0x1002000010000080000008),(84,2),(148,2),(143,0),(1,1),(288,0x4088),(232,2),(72,4),(108,8),(80,4),(72,8),(87,0),(1,1),(60,8),(128,4),(92,0x8001),(72,8),(96,8),(96,2),(44,4),(192,8),(144,0x202),(44,4),(272,0x100000001),(55,0),(1,1),(68,0x10000008),(172,2),(64,4),(212,2),(132,0x8000200000010000004),(160,0x802),(112,4),(132,8),(40,4),(51,0),(1,1),(52,4),(199,0),(1,1),(56,2),(208,0x40000004),(48,4),(80,2),(67,0),(1,1),(220,4),(76,0x2002043),(52,12),(272,0x1004),(128,4),(132,4),(128,4),(500,4),(216,0x40000001000001),(120,2),(284,4),(48,0)])⟩]

private def primeRows_17 : List FactorRow := [

⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1)],247878,(_root_.OMAUnpack.u 0 [(16,0x4001),(160,8),(43,0),(1,1),(60,2),(140,0x1000004),(56,0x801),(188,2),(43,0),(1,1),(76,8),(60,4),(212,0x10040000000482),(404,4),(83,0),(1,1),(136,0x1000000080004),(99,0),(1,1),(139,0),(1,1),(268,0x4000008),(79,0),(1,1),(163,0),(1,1),(124,8),(116,4),(112,0x4008),(128,0x204),(152,8),(64,8),(44,8),(92,0x8000c),(136,4),(107,0),(1,1),(36,4),(112,8),(188,2),(36,8),(280,8),(176,0x200000002),(44,4),(44,2),(55,0),(1,1),(72,8),(111,0),(1,1),(48,8),(267,0),(1,1),(88,4),(92,0x80000004),(104,8),(76,2),(44,4),(108,0x100001),(168,2),(55,0),(1,1),(52,4),(500,2),(35,0),(1,1),(48,2),(348,0x800000002),(72,0x2001),(91,0),(1,1),(51,0),(1,1),(100,0x401),(44,4),(64,2),(108,0x400001),(188,0x400001),(56,0x1012),(115,0),(1,1),(48,8),(92,0x48),(132,4),(79,0),(1,1),(80,0x1080000004),(104,0x1000002)])⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2)],246704,(_root_.OMAUnpack.u 0 [(4,2),(64,2),(156,0x10004002),(56,2),(284,0x2000000100601),(96,2),(140,0x8002),(172,8),(92,8),(120,8),(68,0x4000001),(212,0x400020004),(136,0x100000002),(84,0x10200000002),(256,2),(76,0x880000002),(212,0x8000008),(216,0x8008),(128,0x40000004),(132,4),(480,0x208000800001),(108,8),(71,0),(1,1),(56,2),(212,8),(44,8),(84,0x20001),(516,0x4000000020000002),(84,0x2010000008),(80,8),(56,0x802),(40,8),(340,2),(44,2),(68,4),(72,2),(212,0x2104),(36,8),(296,8),(292,0x804),(99,0),(1,1),(244,0x4000001),(168,0x800002),(311,0),(1,1),(115,0),(1,1),(132,0x1000008),(104,0x801),(83,0),(1,1),(80,4),(328,0x2000000800000020001000004),(188,0x4000002),(172,8),(71,0),(1,1),(172,0)])⟩,
⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(1,4),(2,3)],236406,(_root_.OMAUnpack.u 0 [(28,0x4000002),(111,0),(1,1),(355,0),(1,1),(424,4),(56,8),(312,4),(75,0),(1,1),(348,0x800008),(260,0x40000002),(48,4),(132,2),(40,2),(236,0x804),(112,0x400008),(52,0x208),(176,0x100000008004),(52,0x2001),(171,0),(1,1),(136,2),(127,0),(1,1),(80,2),(536,8),(132,5),(99,0),(1,1),(60,0x800008),(92,0x14),(56,0x3008),(35,0),(1,1),(203,0),(1,1),(227,0),(1,1),(56,4),(188,0x20022),(84,0x80100008),(80,0x20004),(276,0x2000008),(83,0),(1,1),(52,0x24),(196,0x800000001),(148,0x22),(36,4),(80,0x4000008),(144,0x8000010200000010008),(144,0x20000008),(60,2),(116,8),(52,8),(72,2),(71,0),(1,1),(51,0),(1,1),(56,2),(179,0),(1,1),(120,0x101),(68,2),(224,2),(104,0x1000001),(136,4),(44,8),(132,0x804),(244,0x20004),(40,0)])⟩,
⟨[(0,0),(0,1),(0,4),(1,1),(1,2),(1,3),(1,4),(2,2)],253340,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(88,4),(40,4),(51,0),(1,1),(76,4),(168,2),(56,8),(92,8),(67,0),(1,1),(75,0),(1,1),(152,0x400000008000000100000002),(68,0x10000002),(80,0x200000002),(104,0x80104),(323,0),(1,1),(76,2),(115,0),(1,1),(124,0x800001),(212,2),(36,2),(163,0),(1,1),(68,8),(35,0),(1,1),(228,0x8000040008),(56,4),(75,0),(1,1),(88,0x8000000021),(100,8),(316,2),(40,4),(132,0x100002),(92,2),(44,8),(56,4),(268,2),(92,0x81),(148,0x210000004),(296,8),(92,8),(80,2),(164,4),(144,2),(148,0x1000000800000002),(115,0),(1,1),(92,2),(76,0x200000002),(108,8),(152,0x100000001),(104,0x24),(92,4),(40,2),(124,0x401),(148,0x40001),(112,4),(76,0x204),(44,4),(52,8),(79,0),(1,1),(36,2),(84,2),(96,4),(167,0),(1,1),(48,8),(88,0x100000001),(72,0x40000088),(44,4),(80,0x201),(512,8),(240,8),(64,2),(76,0xc000000040)])⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],239692,(_root_.OMAUnpack.u 0 [(4,4),(124,8),(95,0),(1,1),(196,0x2104),(188,8),(44,0x12),(52,8),(80,8),(56,2),(76,2),(104,2),(220,4),(196,0x200000040080002008),(232,8),(284,2),(80,8),(144,0x800000004),(120,3),(60,2),(412,0x1000000020000008400002),(188,0x1000001004),(40,4),(92,8),(168,0x40100000004),(68,2),(244,0x84),(60,8),(104,2),(272,4),(51,0),(1,1),(96,0x204),(88,4),(36,8),(75,0),(1,1),(51,0),(1,1),(55,0),(1,1),(80,0x804),(40,2),(236,0x840020000000100000008),(91,0),(1,1),(108,4),(84,4),(60,0x4001),(44,4),(96,0x2002),(144,8),(228,2),(108,8),(112,6),(187,0),(1,1),(103,0),(1,1),(60,4),(144,0x40000004),(56,8),(96,0x400000004),(44,2),(120,0x100000008001),(72,8),(108,8),(127,0),(1,1),(64,2),(288,0x400002),(128,2),(36,2),(172,2),(95,0),(1,1),(247,0),(1,1),(55,0),(1,1),(91,0),(1,1)])⟩]

private def primeRows_18 : List FactorRow := [

⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],243472,(_root_.OMAUnpack.u 0 [(4,4),(56,2),(40,4),(148,2),(184,8),(60,8),(48,0x2008),(60,0x808),(40,0x21),(136,4),(108,0x8100000004),(52,0x1008),(148,0x4008),(128,4),(336,2),(119,0),(1,1),(184,0x30400008),(67,0),(1,1),(72,0x40008),(116,2),(144,2),(264,0x808),(48,8),(444,4),(36,8),(176,8),(76,8),(60,8),(72,4),(112,8),(72,0x10000202),(59,0),(1,1),(68,0x50004),(204,2),(223,0),(1,1),(136,0x100000004),(80,8),(96,0x800000004),(72,0x402),(52,8),(119,0),(1,1),(108,0x802),(48,8),(128,8),(116,0x100000800100100000202),(52,2),(172,8),(99,0),(1,1),(44,4),(35,0),(1,1),(164,2),(136,0x8008),(128,2),(392,2),(36,2),(100,0x20004000004),(136,0x100040004),(87,0),(1,1),(84,2),(52,4),(388,4),(67,0),(1,1),(84,0x84),(107,0),(1,1),(228,0x21),(292,0x200800002),(48,0)])⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,3)],252072,(_root_.OMAUnpack.u 0 [(12,0x104),(112,2),(384,2),(47,0),(1,1),(156,8),(48,8),(80,4),(72,2),(72,2),(52,8),(164,4),(60,0x28),(76,0x4000102),(160,8),(40,2),(68,0x8000001),(68,0x100000008),(172,0x28),(384,0x404),(36,8),(288,0x80000004),(324,0x20012),(52,0x104),(36,8),(192,8),(96,0x200000002),(84,0x10000002),(48,4),(60,8),(92,2),(112,8),(111,0),(1,1),(60,8),(64,0x40002),(132,0x8004),(56,2),(204,0x201),(323,0),(1,1),(60,0x2008),(239,0),(1,1),(144,4),(60,4),(43,0),(1,1),(60,2),(96,0x1002),(72,8),(44,4),(120,0x101),(68,0x800001),(140,2),(48,2),(40,2),(184,0x104),(40,2),(188,4),(127,0),(1,1),(148,0x2001),(60,2),(68,4),(100,0x2000008),(100,2),(48,0x2008),(48,2),(40,8),(264,2),(132,4),(412,8),(212,0)])⟩,
⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],270978,(_root_.OMAUnpack.u 0 [(4,8),(203,0),(1,1),(280,2),(260,8),(140,0x2000100001),(72,8),(96,0x2000800000002),(96,4),(104,2),(52,2),(136,0x20001),(208,8),(144,0x10004),(104,8),(36,2),(148,0x804),(480,4),(56,2),(96,4),(220,4),(48,2),(79,0),(1,1),(372,4),(104,4),(260,0x404002200010000008),(64,0x2004001),(55,0),(1,1),(228,0x420002),(164,0x200000002000008),(92,0x10004),(172,2),(216,0x4004),(56,4),(72,2),(308,0x400008),(136,8),(72,0x10000002),(51,0),(1,1),(92,5),(215,0),(1,1),(80,8),(44,2),(68,2),(132,0x20008),(40,2),(300,0x800004),(48,8),(216,2),(35,0),(1,1),(172,0x800008),(100,2),(60,4),(167,0),(1,1),(196,2),(104,8),(88,4),(104,4),(164,8),(67,0),(1,1),(59,0),(1,1),(64,8),(40,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2)],253454,(_root_.OMAUnpack.u 0 [(20,0x20001),(68,2),(116,0x400000001),(88,4),(36,2),(52,0x804),(144,0x8020000002),(252,0x41),(131,0),(1,1),(96,0x201000088),(52,4),(56,2),(124,0x80002),(167,0),(1,1),(128,8),(40,4),(396,8),(47,0),(1,1),(179,0),(1,1),(68,8),(344,0x2000040000008),(252,0x2000001),(200,2),(136,2),(151,0),(1,1),(51,0),(1,1),(108,0x401),(59,0),(1,1),(64,0x10002),(328,2),(243,0),(1,1),(144,4),(88,2),(64,4),(132,8),(59,0),(1,1),(55,0),(1,1),(216,0x20080000004000001),(84,0x2020020014),(92,0x80202),(67,0),(1,1),(72,0x80002),(76,0x4000012),(47,0),(1,1),(119,0),(1,1),(56,2),(172,4),(64,4),(44,0x404),(180,2),(64,8),(136,8),(104,0x1000001),(96,8),(72,4),(120,0x400000800400000004),(60,2),(72,8),(64,8),(104,0x4000004),(156,8),(163,0),(1,1),(156,0x10000008),(55,0),(1,1),(35,0),(1,1),(144,0x820000008),(67,0),(1,1),(99,0),(1,1),(176,0x40000002),(76,0x1000004001),(64,0x4000000)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(1,5),(2,4)],248836,(_root_.OMAUnpack.u 0 [(4,4),(176,4),(180,2),(68,0x10000008),(152,4),(84,4),(59,0),(1,1),(128,0x80008000000400000008),(68,2),(148,4),(243,0),(1,1),(112,8),(392,0x100008),(312,0x1002),(79,0),(1,1),(88,0x10008),(136,4),(56,4),(44,8),(108,8),(51,0),(1,1),(72,8),(80,4),(59,0),(1,1),(47,0),(1,1),(108,0x204),(280,0x12100002000001),(60,0x408),(184,0x200000009),(192,8),(155,0),(1,1),(124,0x80000002),(84,9),(107,0),(1,1),(291,0),(1,1),(36,4),(124,2),(163,0),(1,1),(71,0),(1,1),(347,0),(1,1),(120,0x4200000800004000004),(35,0),(1,1),(92,0x50010000001004),(164,0x40001),(40,8),(48,2),(104,0x400000008),(44,4),(139,0),(1,1),(140,0x4000004080000040000002001),(76,0x104),(127,0),(1,1),(144,0x800000004),(139,0),(1,1),(60,2),(108,0x804),(99,0),(1,1),(264,0x900808),(64,0x4002),(36,2),(92,8),(123,0),(1,1),(76,8),(100,0x1000100000001),(40,4),(39,0),(1,1),(131,0),(1,1),(60,8),(68,8),(60,0)])⟩]

private def primeRows_19 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1),(2,3)],257544,(_root_.OMAUnpack.u 0 [(4,4),(168,8),(96,0x100000010008),(75,0),(1,1),(71,0),(1,1),(264,8),(64,8),(167,0),(1,1),(76,4),(160,0x100008),(160,8),(79,0),(1,1),(75,0),(1,1),(216,0x42),(112,0x100002),(63,0),(1,1),(204,0x8000041),(140,2),(60,4),(80,4),(288,8),(52,8),(40,4),(36,4),(140,0x80001),(91,0),(1,1),(148,0x80012002000800000008),(236,4),(284,8),(115,0),(1,1),(52,8),(96,0x408),(60,4),(128,2),(83,0),(1,1),(180,0x200002),(95,0),(1,1),(36,8),(60,8),(120,2),(60,4),(87,0),(1,1),(103,0),(1,1),(104,4),(143,0),(1,1),(176,0x10000004000001),(231,0),(1,1),(128,2),(68,0x100000002),(112,0x200000001),(92,4),(56,0x42),(64,4),(104,0x14),(184,0x200002),(108,0x8004),(164,8),(176,0x200008),(71,0),(1,1),(124,8),(72,0x40100012),(52,4),(148,0x108),(104,0x82),(124,8),(52,2),(43,0),(1,1),(252,0x4000000010000002),(164,2),(63,0),(1,1),(44,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2),(2,4)],258386,(_root_.OMAUnpack.u 0 [(4,8),(132,0x404000001),(260,0x2000008),(72,4),(64,4),(36,2),(124,0x401),(144,0x2000004),(48,8),(68,2),(36,4),(124,4),(268,2),(76,4),(100,0x400000100004),(48,0x48),(96,2),(108,4),(100,0x201),(92,8),(124,8),(76,2),(56,0x104),(95,0),(1,1),(43,0),(1,1),(80,2),(56,2),(39,0),(1,1),(36,2),(72,0x80004),(92,0x400000002),(43,0),(1,1),(216,0x100000400008),(100,2),(63,0),(1,1),(56,2),(51,0),(1,1),(60,0x1000001),(104,2),(120,8),(112,4),(56,0x2004),(180,2),(127,0),(1,1),(71,0),(1,1),(336,2),(116,4),(68,6),(184,8),(84,2),(40,2),(104,2),(228,2),(112,2),(256,4),(480,2),(272,0x2000008),(44,4),(88,0x8001),(160,8),(200,4),(68,0x800242),(236,8),(63,0),(1,1),(79,0),(1,1),(136,0x800000020000004),(131,0),(1,1),(52,0x20014),(160,0x801),(96,2),(88,0x201),(76,8),(88,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1),(3,1)],267952,(_root_.OMAUnpack.u 0 [(4,8),(35,0),(1,1),(103,0),(1,1),(172,0x802),(100,4),(116,2),(60,2),(156,0x10000001),(159,0),(1,1),(71,0),(1,1),(76,8),(228,0x2000000800008),(68,8),(104,4),(68,8),(152,0x1001),(112,0x800000008),(100,0x400108),(147,0),(1,1),(104,0x108),(336,0x1000002),(104,2),(43,0),(1,1),(52,8),(56,4),(468,0x400000002),(156,0x808),(68,2),(168,0x4000002),(76,0x10004001),(232,0x20000402),(260,0x800002),(71,0),(1,1),(100,8),(268,4),(76,0x40001),(171,0),(1,1),(48,0x102),(40,0x82),(80,0x10000008),(63,0),(1,1),(60,8),(324,8),(228,0x100408),(128,8),(68,0x2001),(108,4),(131,0),(1,1),(112,2),(140,0x20002),(60,8),(128,0x20002),(107,0),(1,1),(52,0x28),(212,8),(60,8),(92,4),(164,2),(76,0x400000001),(244,0x8000010008),(48,0x101),(132,2),(168,4),(72,0x10000008),(56,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)],257532,(_root_.OMAUnpack.u 0 [(4,2),(88,4),(84,4),(203,0),(1,1),(184,2),(216,4),(160,2),(168,0x1080000008),(144,4),(40,8),(124,4),(76,0x804),(172,0x20000002000010000002),(208,4),(108,2),(40,8),(288,2),(252,0x824),(68,0x200000002),(444,2),(252,0x20000004),(88,8),(80,8),(292,0x101),(152,8),(132,0x1012002),(128,0x10002),(44,2),(180,0x40000000102001),(39,0),(1,1),(52,2),(76,4),(184,4),(87,0),(1,1),(44,4),(36,4),(83,0),(1,1),(184,0x1000008000000400000002000000102),(52,2),(40,4),(291,0),(1,1),(64,4),(116,0x1008),(88,0x4004),(40,8),(324,2),(60,4),(208,0x808000001),(72,6),(36,4),(79,0),(1,1),(108,4),(39,0),(1,1),(272,0x4000001),(152,0x8400000008),(104,8),(96,8),(160,2),(128,4),(44,4),(84,8),(136,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,1),(3,2)],271732,(_root_.OMAUnpack.u 0 [(52,0x2000010002008),(188,0x8000002),(248,0x204),(103,0),(1,1),(92,0x4002),(220,0x84),(128,4),(276,4),(96,4),(140,2),(84,2),(148,2),(52,0x12),(47,0),(1,1),(111,0),(1,1),(71,0),(1,1),(84,0x8000400000021),(40,4),(68,2),(184,0x200000002),(68,8),(116,0x40000002),(111,0),(1,1),(351,0),(1,1),(36,4),(96,4),(143,0),(1,1),(144,2),(80,0x20000008),(80,0x10020001),(152,0x808),(288,8),(56,8),(63,0),(1,1),(164,8),(144,0x1004),(147,0),(1,1),(88,4),(188,0x40000000202),(52,0x8004),(56,8),(36,4),(64,8),(112,8),(152,4),(67,0),(1,1),(84,2),(300,0x600000400000001),(295,0),(1,1),(172,8),(39,0),(1,1),(124,0x22),(72,0x82001),(327,0),(1,1),(72,2),(68,8),(156,8),(92,4),(84,0x22),(72,0x200001004),(96,0x20008002),(116,2),(216,0x100000002004000200000004000000400000001),(216,0)])⟩]

private def primeRows_20 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2),(3,3)],278090,(_root_.OMAUnpack.u 0 [(4,8),(108,8),(48,3),(60,2),(200,8),(88,0x200004),(168,0x181),(92,8),(71,0),(1,1),(176,0x200000002),(304,0x12),(208,4),(88,2),(108,4),(216,0x8000000020804),(160,0x1000040000002000010000000100001),(148,8),(180,8),(84,2),(272,4),(124,2),(35,0),(1,1),(444,8),(52,4),(100,0x8400008010000008),(68,0x404),(276,8),(136,0x200008),(44,8),(135,0),(1,1),(164,0x100001),(59,0),(1,1),(43,0),(1,1),(96,0x80000800000008),(148,8),(55,0),(1,1),(140,0x4000000200000011),(67,0),(1,1),(47,0),(1,1),(76,8),(59,0),(1,1),(44,4),(120,0x400000008000000802),(283,0),(1,1),(132,0x8000002),(111,0),(1,1),(64,8),(52,0x80004),(176,4),(244,0x21),(120,0x10001),(35,0),(1,1),(80,2),(64,0x4000008),(144,2),(124,8),(164,2),(51,0),(1,1),(52,4),(47,0),(1,1),(64,8),(196,2),(148,0x200000004),(72,4),(67,0),(1,1),(92,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2),(4,2)],269018,(_root_.OMAUnpack.u 0 [(4,8),(48,4),(56,2),(64,8),(320,0x4000000040100000018),(96,4),(79,0),(1,1),(76,8),(40,2),(156,4),(63,0),(1,1),(68,0x100002),(36,4),(72,0x80000008),(48,8),(172,0x210000c),(136,2),(52,0x80011),(88,2),(48,0x801),(136,0x408),(104,0x400004),(56,8),(131,0),(1,1),(52,2),(172,0x801),(468,8),(172,8),(72,8),(56,8),(52,2),(215,0),(1,1),(100,0x1000002),(92,0x800002),(48,2),(64,0x200048),(188,0x100000001800040008),(52,4),(44,2),(156,0x1102),(124,0x40000001),(92,0x10004),(115,0),(1,1),(104,4),(52,4),(136,2),(116,8),(36,2),(36,4),(159,0),(1,1),(208,0x8000000088),(52,8),(176,8),(199,0),(1,1),(156,4),(100,2),(76,0x2000001),(204,8),(252,2),(35,0),(1,1),(256,0x201),(211,0),(1,1),(59,0),(1,1),(112,2),(95,0),(1,1),(116,0x42802),(163,0),(1,1),(160,0x40002),(244,2),(40,4),(104,0x400010040)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(3,3)],278092,(_root_.OMAUnpack.u 0 [(4,4),(75,0),(1,1),(120,0x10000000401),(372,0x8040002),(88,8),(356,2),(204,8),(132,0x100004),(104,8),(168,0x400000001004104),(399,0),(1,1),(164,8),(72,4),(40,2),(60,4),(36,2),(76,2),(44,8),(104,0x2000800008),(191,0),(1,1),(296,8),(136,4),(68,8),(112,2),(100,2),(147,0),(1,1),(168,4),(56,0x8008),(232,4),(76,2),(92,8),(44,4),(108,4),(59,0),(1,1),(64,0x82000002),(228,4),(172,4),(136,8),(43,0),(1,1),(84,0x80000002),(36,2),(52,4),(108,0x44),(56,8),(43,0),(1,1),(68,0x108),(56,0x42),(76,0x200001),(68,8),(36,2),(320,8),(428,2),(204,0x1000000080008000002200001),(80,0x100000001),(48,2),(108,2),(36,2),(168,0x8000080002),(40,4),(140,0x20000000100000004),(152,0x1000004),(48,8),(96,0x11000000)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)],242280,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(336,4),(183,0),(1,1),(80,0x80000008),(136,0x81000100008),(132,8),(88,0x1000001000001),(72,0x8000010008),(176,2),(40,2),(76,2),(316,0x200008),(60,0x24),(79,0),(1,1),(531,0),(1,1),(323,0),(1,1),(88,8),(108,8),(152,8),(84,8),(36,4),(316,8),(275,0),(1,1),(120,4),(92,2),(96,0x808),(51,0),(1,1),(188,2),(160,4),(51,0),(1,1),(239,0),(1,1),(92,2),(108,0x100000400004),(100,2),(72,0x18),(212,4),(172,2),(127,0),(1,1),(64,0x20000008),(384,2),(60,0x281),(92,2),(92,8),(132,2),(104,8),(164,0x20000010004),(104,2),(224,8),(80,0x401),(52,8),(71,0),(1,1),(132,0x20000004000002),(76,0x101),(228,2),(112,0x10000001),(236,8),(47,0),(1,1),(76,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(2,3),(3,2)],255726,(_root_.OMAUnpack.u 0 [(8,0x48),(44,8),(79,0),(1,1),(160,0x1000000018),(271,0),(1,1),(167,0),(1,1),(239,0),(1,1),(392,0x404),(35,0),(1,1),(100,0x48),(55,0),(1,1),(36,8),(156,4),(80,0x800002),(104,2),(304,2),(115,0),(1,1),(168,8),(76,2),(187,0),(1,1),(55,0),(1,1),(76,4),(148,4),(60,8),(176,0x201),(160,0x2000000020a000804),(327,0),(1,1),(168,2),(152,0x20002),(171,0),(1,1),(448,4),(416,4),(72,0x208),(52,8),(292,4),(64,0x4008),(55,0),(1,1),(100,0x10104),(68,2),(127,0),(1,1),(136,2),(212,0x10000001),(44,2),(112,0x12),(140,8),(104,4),(204,8),(124,4),(71,0),(1,1),(80,2),(88,0x8000008),(60,4),(151,0),(1,1),(216,2),(208,0x1000020008),(80,0x1001000004),(44,2),(136,0x1000)])⟩]

private def primeRows_21 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1),(4,1)],238214,(_root_.OMAUnpack.u 0 [(4,4),(84,0x100000001),(172,4),(44,2),(52,0x11),(48,8),(36,8),(228,0x40000020000020000004),(275,0),(1,1),(140,4),(104,4),(172,2),(260,0x202),(88,8),(35,0),(1,1),(88,0x40000004),(39,0),(1,1),(56,4),(207,0),(1,1),(35,0),(1,1),(184,0x100000002),(60,2),(124,4),(112,0x80004),(128,0x1008),(68,2),(43,0),(1,1),(76,0x4041),(124,8),(47,0),(1,1),(112,2),(48,4),(44,8),(244,0x1000008),(148,8),(55,0),(1,1),(44,4),(80,2),(184,0x40000002),(168,0x10040000000400000020400000010001),(128,0x2001),(80,0x8000002),(244,0x4000803),(168,0x12008),(124,4),(188,0x80001),(211,0),(1,1),(140,8),(92,0x402),(276,0x80022),(428,8),(203,0),(1,1),(40,2),(156,2),(92,4),(112,0x30000802),(44,8),(92,0x80000010004),(72,0x2001),(36,2),(244,8),(111,0),(1,1),(332,8),(255,0),(1,1),(44,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2),(4,1)],243260,(_root_.OMAUnpack.u 0 [(4,2),(72,2),(72,2),(60,4),(64,8),(128,2),(59,0),(1,1),(192,4),(116,8),(48,4),(112,8),(132,4),(76,0x840004),(39,0),(1,1),(80,4),(220,0x20000002),(128,4),(91,0),(1,1),(152,0x400040008),(275,0),(1,1),(47,0),(1,1),(56,0x40001),(143,0),(1,1),(136,0x408),(136,2),(256,0x200004004),(76,0x100000001),(51,0),(1,1),(40,8),(148,4),(36,2),(96,2),(43,0),(1,1),(120,0x20000800000002),(131,0),(1,1),(148,8),(127,0),(1,1),(132,0x600000010000008),(147,0),(1,1),(91,0),(1,1),(176,0x20001),(280,4),(68,2),(55,0),(1,1),(120,0x21002),(80,0x800002),(64,4),(132,0x400000001),(236,0x2020202000080004),(80,2),(56,2),(128,0x202),(180,0x804),(40,4),(227,0),(1,1),(52,8),(76,0x8000020004),(228,8),(240,0x400000001),(48,2),(84,0x20008),(136,2),(168,0x401),(304,4),(56,0x28),(196,0x801),(344,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,3)],272080,(_root_.OMAUnpack.u 0 [(4,8),(71,0),(1,1),(52,0x20004),(40,4),(96,4),(44,8),(84,2),(312,0x400008),(36,8),(64,0x200002),(56,8),(56,4),(136,2),(52,8),(300,2),(199,0),(1,1),(248,0x1001),(128,8),(76,0x801),(72,8),(67,0),(1,1),(132,0x200000004),(208,4),(99,0),(1,1),(412,8),(172,2),(92,2),(67,0),(1,1),(52,4),(132,0x20008),(59,0),(1,1),(48,8),(64,4),(72,0x80000002),(228,8),(156,0x800000002),(44,8),(36,4),(200,0x1108004),(84,4),(204,8),(144,3),(219,0),(1,1),(36,4),(224,8),(52,2),(52,4),(55,0),(1,1),(64,0x408),(76,0x20004),(188,0x80000002),(40,2),(108,2),(212,4),(35,0),(1,1),(44,8),(168,0x1000008),(123,0),(1,1),(391,0),(1,1),(92,0x1000004),(104,0x804000004),(55,0),(1,1),(304,0x1002008),(56,8),(175,0),(1,1),(100,4),(68,0x2000001),(200,0)])⟩,
⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3),(4,2)],258858,(_root_.OMAUnpack.u 0 [(4,4),(80,0x10000000402),(120,8),(136,0x4000400008),(148,8),(83,0),(1,1),(60,4),(80,0x2008),(52,0x208),(80,0x200000002),(200,0x2000004000200004),(260,4),(76,2),(252,2),(59,0),(1,1),(96,0x10000008),(264,0x200004),(128,0x40008),(63,0),(1,1),(172,8),(160,8),(84,0x100000006),(240,0x200200000008),(140,0x2008),(44,2),(96,4),(88,0x40000001),(128,0x80000020800000004),(168,0x100100000002),(188,0x10000008),(72,4),(131,0),(1,1),(40,8),(96,2),(56,4),(184,2),(39,0),(1,1),(272,0x10001),(55,0),(1,1),(44,9),(156,4),(176,5),(72,8),(160,0x1000002),(139,0),(1,1),(96,4),(60,2),(48,2),(88,2),(84,8),(123,0),(1,1),(88,0x22),(92,8),(76,9),(108,0x8080004),(36,4),(136,0x202),(208,8),(92,4),(220,4),(160,0x20000002),(120,2),(316,0x1002),(291,0),(1,1),(284,8)])⟩,
⟨[(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(2,3),(3,1)],275436,(_root_.OMAUnpack.u 0 [(4,8),(39,0),(1,1),(84,0x10000800a),(48,2),(56,8),(160,0x8000082),(132,0x100000002),(64,4),(59,0),(1,1),(35,0),(1,1),(132,4),(140,0x800000004),(92,0x88),(84,8),(151,0),(1,1),(204,0x100002),(188,8),(104,2),(64,0x80402),(163,0),(1,1),(204,0x4000002),(47,0),(1,1),(120,2),(72,2),(100,8),(67,0),(1,1),(172,8),(108,0x20001),(200,8),(99,0),(1,1),(84,0x22),(140,2),(108,8),(80,0x802),(52,2),(272,0x100000048),(60,0x5000004),(112,0x1000002),(44,2),(60,2),(80,2),(335,0),(1,1),(212,0x200000004),(100,8),(64,0x1002),(168,2),(208,0x10008),(63,0),(1,1),(56,2),(128,2),(124,0x400000001060810000001),(128,0x800000008),(232,2),(64,4),(80,4),(100,8),(183,0),(1,1),(56,0x888),(40,2),(236,2),(83,0),(1,1),(332,4),(112,0x4002),(52,4),(59,0),(1,1),(191,0),(1,1),(159,0),(1,1),(128,2),(92,4),(96,0x4000020000000)])⟩]

private def primeRows_22 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1)],249678,(_root_.OMAUnpack.u 0 [(4,8),(187,0),(1,1),(132,8),(76,2),(155,0),(1,1),(84,2),(52,0x18),(128,2),(36,4),(144,0x1008000080008),(103,0),(1,1),(80,4),(132,0x1004),(47,0),(1,1),(288,0x8001),(60,8),(108,0x400020000021),(60,0x200004),(216,0x88),(88,0x20000008),(68,0x2001),(119,0),(1,1),(212,0x21),(80,2),(172,2),(143,0),(1,1),(127,0),(1,1),(88,0x4000004),(124,4),(100,8),(84,8),(91,0),(1,1),(96,2),(76,0x8000008),(160,0x20000002),(104,0x80001),(52,8),(92,2),(164,4),(112,0x10002),(204,4),(112,0x200000001),(76,8),(144,8),(96,4),(52,8),(44,4),(316,0x100001000004000200004000208),(108,2),(108,0x40808),(340,8),(75,0),(1,1),(180,8),(64,8),(164,0x28),(51,0),(1,1),(48,8),(64,4),(212,0x208008),(72,4),(72,0x1008),(107,0),(1,1),(187,0),(1,1),(504,8),(100,4),(96,4),(80,4),(36,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)],268802,(_root_.OMAUnpack.u 0 [(4,4),(92,8),(67,0),(1,1),(132,8),(68,0x800002),(244,0x20800002),(88,4),(200,0x40000008),(40,4),(116,0x80000040008),(68,0x4040008),(95,0),(1,1),(92,2),(52,2),(112,2),(36,4),(88,2),(92,4),(208,4),(84,0x1001),(144,4),(64,0x104),(39,0),(1,1),(136,0x10010001),(80,0x2000000c),(136,0x200000001),(192,2),(303,0),(1,1),(112,0x80004),(48,0x24),(200,8),(107,0),(1,1),(48,4),(71,0),(1,1),(84,0x80020000004),(83,0),(1,1),(88,8),(52,0x8001),(216,0x22),(220,2),(216,4),(64,0x1000002),(100,4),(79,0),(1,1),(204,8),(184,8),(292,0x400004),(80,4),(36,2),(224,0x1008),(92,4),(272,0x20000010000002300000004),(316,0x100000002),(108,4),(104,0x2002),(63,0),(1,1),(52,8),(68,4),(48,4),(176,0x20000008),(372,0x400001),(244,2),(80,0x4008000002),(196,4)])⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(2,3),(3,3)],271288,(_root_.OMAUnpack.u 0 [(32,0x40000001),(35,0),(1,1),(260,0x200010000000901),(44,8),(124,0x200000004),(124,2),(52,4),(112,2),(168,2),(156,2),(180,0x800001),(60,8),(176,4),(47,0),(1,1),(152,8),(124,8),(120,0x8004),(148,2),(112,0x11),(336,0x200000400000001),(128,0x4000001),(76,2),(164,0x28),(51,0),(1,1),(100,0x100008),(44,4),(112,0x804),(56,8),(136,0x10000040404),(288,0x2400000200000008),(84,8),(64,2),(76,2),(88,8),(56,0x24),(43,0),(1,1),(76,2),(56,4),(172,0x200000400001),(124,2),(172,8),(216,0x20000004000002),(352,4),(108,0x6000001004),(192,2),(172,8),(160,0x40000080000004001),(40,4),(316,0x40000000100002),(64,8),(120,4),(107,0),(1,1),(212,0x840001),(92,0x300000048),(120,0x80060000000400000001),(128,8),(84,0x10002000001),(315,0),(1,1),(108,0x2001),(76,0x4000008002),(160,2),(227,0),(1,1),(48,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1)],237172,(_root_.OMAUnpack.u 0 [(4,8),(40,4),(124,0x21),(108,2),(116,4),(104,4),(151,0),(1,1),(188,0x801000200002),(80,4),(136,4),(67,0),(1,1),(88,0x200008004),(140,8),(80,0x420002),(144,0x208),(59,0),(1,1),(68,4),(64,0x4200002),(196,8),(92,4),(71,0),(1,1),(72,4),(111,0),(1,1),(148,8),(148,8),(115,0),(1,1),(52,2),(96,0x4000000010008),(128,4),(72,4),(56,8),(71,0),(1,1),(84,0x5001),(244,0x2000400400000001),(56,0x12),(104,8),(548,0x8001),(95,0),(1,1),(96,0x2006),(59,0),(1,1),(44,8),(80,0x804),(72,0x82),(44,2),(219,0),(1,1),(112,2),(100,8),(59,0),(1,1),(71,0),(1,1),(64,0x8008),(92,0x2000002),(96,0x1001),(144,0x40000004),(107,0),(1,1),(111,0),(1,1),(104,8),(292,0x1000001),(287,0),(1,1),(59,0),(1,1),(51,0),(1,1),(48,4),(196,0x2004),(84,0x1001),(107,0),(1,1),(220,2),(104,4),(68,2),(219,0),(1,1),(63,0),(1,1),(131,0),(1,1),(100,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(3,1),(3,2),(4,1)],246944,(_root_.OMAUnpack.u 0 [(4,2),(39,0),(1,1),(268,2),(160,0x10004),(84,8),(68,4),(68,0x2000001),(176,2),(76,0x8000002),(84,2),(104,0x80000004),(96,0x41),(219,0),(1,1),(60,8),(116,2),(284,0x804),(160,4),(104,4),(44,2),(88,0x10000002),(132,0x20000002),(68,0xa000008),(40,2),(312,0x400000001),(96,0x84),(152,0x1004),(64,2),(48,8),(68,2),(60,8),(68,8),(144,0x80004),(68,2),(128,0x2008),(40,4),(48,2),(56,4),(48,4),(92,8),(292,2),(64,8),(168,4),(144,2),(159,0),(1,1),(64,0x200008),(112,2),(64,4),(120,2),(88,4),(88,8),(52,2),(220,2),(452,0x1024),(52,2),(44,4),(44,2),(95,0),(1,1),(136,12),(96,0x1004),(156,0x20000001),(219,0),(1,1),(72,2),(192,4),(64,8),(47,0),(1,1),(52,8),(100,0x40020004),(80,0x12002),(104,0x20004),(67,0),(1,1),(80,8),(147,0),(1,1),(112,0x4000004),(36,8)])⟩]

private def primeRows_23 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(3,1),(4,1),(4,2)],239078,(_root_.OMAUnpack.u 0 [(16,0x4004),(172,2),(180,2),(92,0x800000004),(40,8),(47,0),(1,1),(80,2),(40,2),(112,2),(80,4),(164,2),(171,0),(1,1),(128,2),(80,8),(68,0x4000002),(44,2),(140,0x101),(100,0x8000802),(43,0),(1,1),(96,4),(48,2),(100,0x4000001),(192,4),(36,2),(92,0x20040004000004),(40,8),(71,0),(1,1),(127,0),(1,1),(88,4),(132,8),(48,8),(148,0x100000002),(112,0x80000004),(324,8),(75,0),(1,1),(136,2),(56,0x402),(292,0x1000100000001),(144,0x2000001),(39,0),(1,1),(232,0x12),(128,0x200000008),(64,0x10000002),(240,0x402),(43,0),(1,1),(39,0),(1,1),(160,8),(71,0),(1,1),(48,0x804),(204,0x4000021),(160,2),(71,0),(1,1),(116,0x1002),(83,0),(1,1),(100,0x402),(136,0x21),(156,0x4000400008),(136,0x10000004000002000000080008),(155,0),(1,1),(204,0x54),(192,0x1002),(112,0x8000008),(100,8),(44,2),(164,0x20001),(152,8),(144,4),(108,2),(88,0x8000002),(143,0),(1,1),(188,0x400000010)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,1)],270944,(_root_.OMAUnpack.u 0 [(4,8),(100,0x1000000040004),(288,0x8000000010040002),(52,8),(100,0x10000002),(52,8),(83,0),(1,1),(48,2),(35,0),(1,1),(144,0x800000002),(124,0x400000001),(60,8),(44,8),(412,2),(96,0x82),(72,2),(96,4),(128,0x800001000001),(76,8),(116,0x4000001),(256,5),(104,2),(164,0x40004),(64,0x1004),(60,8),(64,0x1002),(96,0x410400000200008),(80,2),(140,0x800001),(71,0),(1,1),(64,0x308),(44,8),(48,4),(64,8),(52,2),(172,4),(124,0x4004),(67,0),(1,1),(68,0x20400004),(36,2),(36,8),(88,2),(95,0),(1,1),(112,2),(88,0x40200004),(116,0x800000001),(80,4),(40,2),(83,0),(1,1),(244,0x49),(124,4),(51,0),(1,1),(120,4),(128,0x404),(56,4),(60,0x1000002),(52,0x14008),(151,0),(1,1),(96,2),(220,0x8000002),(47,0),(1,1),(87,0),(1,1),(200,0x20000040000002),(64,3),(95,0),(1,1),(52,8),(180,0x40008),(436,4),(35,0),(1,1),(276,12),(44,0x108),(152,8),(72,0x1002),(132,8),(48,2),(136,8),(104,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(2,4),(3,3)],271290,(_root_.OMAUnpack.u 0 [(4,9),(200,0x400000001080002),(256,4),(112,0x202),(100,0x80000008),(239,0),(1,1),(40,4),(160,8),(44,8),(75,0),(1,1),(136,4),(40,4),(56,8),(52,8),(92,4),(135,0),(1,1),(71,0),(1,1),(88,0x80000002),(104,8),(340,4),(128,0x11),(136,2),(56,4),(56,8),(152,0x20040000400001),(188,0x4000001),(120,4),(64,2),(152,2),(64,4),(71,0),(1,1),(64,2),(51,0),(1,1),(148,4),(124,4),(228,0x40002),(48,2),(140,2),(36,2),(35,0),(1,1),(35,0),(1,1),(500,8),(88,0x100000002),(60,4),(48,2),(60,8),(172,0x200000020008),(80,4),(288,0x20000001),(72,0x2000004001),(131,0),(1,1),(200,4),(104,0x100008),(79,0),(1,1),(96,0x41),(108,0x800290000800002),(64,0x84),(76,0x8200000001),(36,4),(104,2),(60,4),(128,8),(55,0),(1,1),(43,0),(1,1),(340,0x80002),(55,0),(1,1),(80,0x22),(36,4),(56,0x102),(83,0),(1,1),(136,4),(124,2),(72,4),(68,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,0),(3,1),(4,1)],241898,(_root_.OMAUnpack.u 0 [(4,8),(48,2),(88,4),(39,0),(1,1),(112,4),(56,2),(168,0x1000080001),(144,4),(323,0),(1,1),(176,4),(68,0x10000042),(55,0),(1,1),(91,0),(1,1),(48,2),(52,2),(208,0x240000000200002),(124,0x10400000001),(56,4),(232,0x100040002),(64,0x8004),(139,0),(1,1),(216,8),(60,8),(92,4),(152,8),(100,0x2002),(52,0x14),(99,0),(1,1),(84,2),(60,8),(160,2),(176,4),(40,4),(75,0),(1,1),(83,0),(1,1),(36,2),(60,0x108),(119,0),(1,1),(64,8),(136,8),(48,8),(116,4),(88,0x1000001008),(644,0x80000220004),(168,4),(131,0),(1,1),(144,0x40002),(312,0x1004),(55,0),(1,1),(127,0),(1,1),(164,0x28),(44,4),(72,8),(96,8),(128,0x101),(84,8),(39,0),(1,1),(36,8),(120,0x8000008),(60,8),(60,0x41),(228,8),(95,0),(1,1),(52,0x1001),(35,0),(1,1),(52,8),(132,2),(63,0),(1,1),(155,0),(1,1),(132,2),(104,2),(104,2),(60,2)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,0),(4,1)],243698,(_root_.OMAUnpack.u 0 [(4,8),(184,2),(271,0),(1,1),(216,8),(559,0),(1,1),(140,4),(128,4),(372,8),(47,0),(1,1),(168,0x100000001),(260,8),(40,2),(51,0),(1,1),(227,0),(1,1),(140,8),(188,8),(120,4),(108,2),(516,8),(136,4),(472,0x2000008),(304,4),(76,4),(520,0x800028),(1036,0x20000008),(36,2),(1396,0x8000)])⟩]

private def primeRows_24 : List FactorRow := [

⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,1),(5,1)],243134,(_root_.OMAUnpack.u 0 [(28,0x4000002),(43,0),(1,1),(179,0),(1,1),(48,0x8004),(60,8),(60,8),(116,0x4000100020000000404),(380,4),(168,2),(39,0),(1,1),(39,0),(1,1),(91,0),(1,1),(131,0),(1,1),(35,0),(1,1),(72,0x100002),(88,0x40000002),(83,0),(1,1),(68,2),(108,0x14),(124,2),(56,0x12),(92,8),(52,4),(96,0x4008),(40,8),(151,0),(1,1),(128,0x200040000004),(436,0x10000004),(60,0x800002),(192,0x800004080000004),(180,8),(156,0x80020004),(60,4),(44,8),(56,4),(56,2),(151,0),(1,1),(44,2),(100,0x400020008),(144,2),(104,0x40000001),(172,0x800000002000080000800008),(128,2),(56,4),(68,0x800410008),(56,8),(72,4),(36,8),(127,0),(1,1),(116,0x200800000002),(208,0x200001),(76,0x8000000022),(76,8),(375,0),(1,1),(72,0x840001001),(111,0),(1,1),(36,2),(84,0x80004),(55,0),(1,1),(104,4),(76,0x20008),(232,8),(128,0x802000002),(92,2),(68,8),(183,0),(1,1),(84,0x8000080000008),(108,4),(132,0x40008),(164,4),(40,2),(128,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3),(4,2)],269364,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(72,8),(228,8),(96,4),(128,0x20800000004000004),(68,0x100001),(84,2),(204,8),(92,0x400000008),(80,0x100001),(64,0x44),(52,8),(120,8),(151,0),(1,1),(67,0),(1,1),(44,4),(39,0),(1,1),(124,0x800001),(68,8),(84,4),(200,0x8004),(87,0),(1,1),(84,0x18),(216,2),(108,0x80000200001),(44,4),(79,0),(1,1),(212,0x400010081),(220,8),(520,0x80080000001),(72,8),(128,0x8000004),(36,2),(139,0),(1,1),(120,8),(60,0x24),(56,2),(36,8),(144,0x402),(39,0),(1,1),(179,0),(1,1),(200,0x2000020000005000008),(192,0x88),(168,4),(208,0x80004),(99,0),(1,1),(99,0),(1,1),(180,8),(36,2),(80,8),(80,8),(55,0),(1,1),(168,2),(84,2),(39,0),(1,1),(68,0x400001),(60,0x800004),(112,0x200002),(320,0x100000001),(72,4),(408,4),(60,4),(104,2),(108,0x20001),(92,0x10000802000001),(60,8),(124,2),(180,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,0),(3,1),(3,2),(4,1)],232754,(_root_.OMAUnpack.u 0 [(24,0x100001),(52,2),(64,2),(251,0),(1,1),(72,0x400008002),(55,0),(1,1),(120,0x8000002),(128,8),(52,8),(112,2),(111,0),(1,1),(47,0),(1,1),(51,0),(1,1),(88,8),(48,2),(152,0x40004),(148,0x100000001),(231,0),(1,1),(148,2),(52,0x408),(64,4),(60,8),(112,2),(120,8),(56,2),(123,0),(1,1),(72,2),(280,0x204201),(116,0x200000004),(80,8),(52,4),(84,4),(52,4),(160,0x40000000101),(120,8),(336,0x4020002),(444,9),(55,0),(1,1),(64,8),(80,0x16),(111,0),(1,1),(104,0x40000001),(280,0x808004),(92,2),(80,2),(132,2),(76,4),(76,0x800004),(52,8),(300,0x200002),(76,2),(59,0),(1,1),(76,8),(296,0x100000080000008),(72,0x10008),(244,0x108),(332,0x400000001),(36,8),(35,0),(1,1),(192,2),(84,2),(192,0x1000002),(88,0x201),(35,0),(1,1),(60,2),(44,4),(240,8),(132,0x1800000009),(44,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(3,3),(4,2)],264870,(_root_.OMAUnpack.u 0 [(4,8),(63,0),(1,1),(108,0x20000002002),(180,4),(75,0),(1,1),(107,0),(1,1),(224,8),(132,0x40000004),(92,4),(47,0),(1,1),(96,8),(199,0),(1,1),(44,4),(72,0x1000002),(132,4),(88,0x809),(400,2),(192,0x80002),(56,8),(100,0x82000004),(64,0x12),(80,4),(76,8),(236,2),(124,0x20004800000020000001),(56,8),(208,0x20002),(116,8),(63,0),(1,1),(148,0x8000002000008),(268,2),(88,8),(128,8),(40,2),(96,4),(140,0x2000001),(44,8),(43,0),(1,1),(60,2),(35,0),(1,1),(136,0x20001004),(95,0),(1,1),(148,0x28),(64,0x11),(88,0x200008),(120,2),(136,0x20400000002),(228,8),(64,2),(44,4),(88,0x2002),(87,0),(1,1),(80,0x2004),(72,0x100000004),(71,0),(1,1),(363,0),(1,1),(68,2),(80,8),(463,0),(1,1),(40,2),(147,0),(1,1),(116,0x8400004),(51,0),(1,1),(168,0x10001),(104,2),(47,0),(1,1),(116,0x40000008),(160,0x800000040100008),(112,0x8004),(84,0)])⟩,
⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2),(5,1)],229788,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(52,4),(92,8),(375,0),(1,1),(104,0x800008),(76,0x2000000201),(115,0),(1,1),(312,0x800000001),(52,0x24),(84,4),(35,0),(1,1),(64,0x11),(40,2),(48,0x2001),(51,0),(1,1),(276,0x4020000000800000004),(51,0),(1,1),(64,4),(71,0),(1,1),(88,0x41),(144,2),(84,8),(104,8),(160,2),(184,8),(208,8),(140,0x30000101),(148,0x800008),(60,8),(120,0x10000008),(76,0x1400000008),(272,0x200000002),(44,2),(76,0x202),(128,0x800080018),(196,2),(39,0),(1,1),(188,0x4002),(243,0),(1,1),(64,8),(47,0),(1,1),(156,0x800000008),(40,2),(120,4),(92,0x2001),(72,2),(120,0x8000004),(48,4),(184,0x100000002),(100,4),(52,0x1018),(208,0x20001),(96,0x40080000008),(80,0x24),(132,4),(100,4),(96,0x4000040000004),(112,0x80000004000c),(92,4),(128,3),(164,8),(56,8),(200,0x40000000400002),(72,8),(124,0x800000001000800000008),(48,8),(48,2),(47,0),(1,1),(140,0x1000008),(76,2),(120,4),(200,2),(56,0)])⟩]

private def primeRows_25 : List FactorRow := [

⟨[(0,1),(0,2),(0,3),(1,0),(1,1),(1,3),(1,4),(2,1)],258288,(_root_.OMAUnpack.u 0 [(4,2),(228,0x80080010000004),(56,2),(112,2),(36,2),(188,4),(256,2),(244,8),(119,0),(1,1),(176,2),(44,0x108),(276,4),(112,8),(112,0x200000002),(236,2),(140,4),(156,2),(68,8),(72,0x800000008),(72,4),(84,8),(52,4),(96,8),(120,0x8082),(112,0x60000001),(60,4),(71,0),(1,1),(256,4),(248,4),(195,0),(1,1),(36,8),(76,4),(192,4),(72,0x20000004),(148,5),(168,2),(200,2),(148,0x40002),(136,0x80002002),(52,0x10008),(60,0x18),(100,4),(172,2),(208,4),(196,0x202),(60,0x401),(112,2),(136,0x200010002),(52,2),(132,8),(107,0),(1,1),(108,0x400000008),(72,2),(48,2),(71,0),(1,1),(76,8),(48,0x202),(60,8),(84,8),(88,0x1001),(92,2),(68,0x40001),(88,0x12),(332,4),(84,4),(144,0x42),(87,0),(1,1),(32,0)])⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)],238628,(_root_.OMAUnpack.u 0 [(4,2),(92,8),(112,4),(44,4),(180,0x8004),(104,8),(44,8),(60,4),(80,0x20000008),(188,0x408),(120,0x40000002),(71,0),(1,1),(123,0),(1,1),(64,8),(36,8),(200,8),(124,0x402008),(340,0x400080008),(232,8),(88,4),(75,0),(1,1),(87,0),(1,1),(36,4),(156,8),(43,0),(1,1),(64,2),(139,0),(1,1),(80,2),(100,0x20000002),(128,4),(64,8),(176,8),(188,0x404),(139,0),(1,1),(464,2),(315,0),(1,1),(40,8),(283,0),(1,1),(48,2),(300,0x14),(76,9),(64,8),(88,0x400000001),(44,2),(60,8),(160,0x100000002),(84,0x208),(68,4),(60,4),(116,4),(140,8),(40,2),(112,0x1100000040000004),(184,0x20000008),(68,0xc008),(64,8),(232,4),(75,0),(1,1),(43,0),(1,1),(163,0),(1,1),(60,8),(68,0x8008),(104,0x14),(256,8),(127,0),(1,1),(172,8),(36,4),(96,2),(44,0)])⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)],243248,(_root_.OMAUnpack.u 0 [(4,4),(128,0x100000001),(168,0x1000001),(84,2),(147,0),(1,1),(36,4),(76,4),(124,2),(107,0),(1,1),(251,0),(1,1),(80,0x100004),(108,0x24),(268,2),(228,0x800800000002),(108,8),(104,4),(156,0x48),(176,2),(104,0x1001),(35,0),(1,1),(120,0x80001),(103,0),(1,1),(52,0x82),(227,0),(1,1),(40,2),(112,0x100002),(96,0x1004),(348,0x400881),(60,4),(116,8),(636,2),(99,0),(1,1),(76,2),(51,0),(1,1),(68,8),(64,8),(172,4),(104,0x44),(184,4),(68,4),(84,0x12),(60,4),(132,8),(88,0x10000002),(48,4),(312,0x4002000100002),(92,0x40000008),(152,4),(132,2),(268,0x10000001),(72,0x108),(72,2),(120,0x20001),(156,0x201000020002),(60,4),(148,2),(56,4),(120,0x40000002),(256,0x408),(288,0x100000004),(72,0)])⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)],257532,(_root_.OMAUnpack.u 0 [(44,0x80001000004),(71,0),(1,1),(144,8),(104,4),(44,8),(140,8),(108,8),(39,0),(1,1),(432,4),(84,0x10002),(48,0x1001),(132,0x200000040004),(148,0x8000080000020000004),(96,8),(63,0),(1,1),(128,8),(83,0),(1,1),(140,4),(204,0x402),(252,0x102),(268,0x800080000004),(100,2),(116,4),(111,0),(1,1),(91,0),(1,1),(140,8),(80,2),(255,0),(1,1),(264,0x41),(56,0x2008),(56,2),(52,4),(212,8),(144,8),(284,4),(80,0x1000002),(124,4),(200,0x1000000010000002),(104,4),(59,0),(1,1),(64,2),(56,0x1001),(144,2),(132,0x20001),(100,4),(59,0),(1,1),(160,2),(56,8),(228,0x800000001),(124,0x200001),(164,0x4000004008),(156,4),(243,0),(1,1),(156,4),(272,0x10002),(164,0x800000100002),(44,8),(260,0x40000008),(88,0x40008),(204,0)])⟩,
⟨[(0,1),(0,2),(1,0),(1,1),(2,1),(2,2),(2,3),(3,2)],261940,(_root_.OMAUnpack.u 0 [(36,0x400000004),(112,4),(196,4),(88,0x8001),(60,0x11),(64,8),(40,4),(60,4),(64,0x200001),(144,4),(184,0x8000006),(56,2),(76,8),(383,0),(1,1),(104,0x4000004),(232,2),(108,8),(188,4),(88,0x100001),(160,2),(44,2),(36,2),(187,0),(1,1),(259,0),(1,1),(48,8),(128,4),(72,2),(368,0x100000018),(72,2),(120,4),(324,4),(60,8),(152,8),(176,0x11),(115,0),(1,1),(76,2),(76,2),(120,0x8008),(139,0),(1,1),(100,2),(72,8),(56,8),(40,2),(192,8),(40,2),(144,4),(116,8),(64,4),(112,8),(263,0),(1,1),(56,8),(488,4),(107,0),(1,1),(128,4),(92,0x1000001),(132,4),(72,0x1008),(64,0x81),(80,0x4000002),(83,0),(1,1),(140,2),(56,0x800014),(87,0),(1,1),(56,4),(44,0x101),(68,2),(136,0)])⟩]

private def primeRows_26 : List FactorRow := [

⟨[(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,1)],250518,(_root_.OMAUnpack.u 0 [(4,2),(164,2),(60,0x4400008),(136,2),(164,8),(84,0x4000000040002),(80,0x20004),(128,2),(108,8),(120,0x1001),(260,0x800000002),(36,8),(211,0),(1,1),(44,2),(100,4),(88,0x4001200001),(224,0x8000000010001002),(80,8),(76,0x4002),(68,2),(156,0x8008),(60,8),(168,0x108),(100,0x10000001),(44,4),(140,0x8000002),(215,0),(1,1),(176,4),(384,2),(380,0x40001008),(43,0),(1,1),(87,0),(1,1),(48,4),(72,0x10002),(56,0x24),(144,0x402),(92,0x200008),(135,0),(1,1),(148,0x1001),(67,0),(1,1),(276,2),(108,4),(63,0),(1,1),(76,4),(180,0x40004),(148,4),(80,0x4000000082),(116,2),(56,0x82),(140,8),(36,2),(39,0),(1,1),(104,4),(44,8),(140,0x401),(216,0x40000002),(43,0),(1,1),(196,0x20000002),(148,2),(308,2),(271,0),(1,1),(55,0),(1,1),(136,8),(156,0)])⟩,
⟨[(0,1),(0,2),(1,1),(2,0),(2,1),(2,2),(2,3),(3,2)],259976,(_root_.OMAUnpack.u 0 [(4,8),(120,4),(43,0),(1,1),(64,0xa002),(164,0x8002),(40,8),(284,8),(40,4),(172,0x4000040000004),(176,2),(67,0),(1,1),(80,2),(112,0x800000008),(87,0),(1,1),(79,0),(1,1),(84,2),(92,0x10000002),(75,0),(1,1),(48,2),(80,0x82),(36,4),(180,0x12000800006),(104,2),(132,0x10044),(179,0),(1,1),(124,8),(84,0x80040001),(236,0x20000000400001),(103,0),(1,1),(64,8),(36,2),(204,12),(247,0),(1,1),(207,0),(1,1),(104,4),(103,0),(1,1),(128,8),(152,2),(56,2),(72,4),(52,4),(220,0x808),(440,4),(100,0x8002),(324,0x400004002),(119,0),(1,1),(240,0x40000002005),(144,0x808),(148,0x10000000100002),(80,0x800000002),(200,2),(112,8),(152,8),(88,2),(208,2),(156,4),(120,0x2001),(36,4),(87,0),(1,1),(208,0x88),(112,2),(228,0x10000002)])⟩,
⟨[(0,1),(0,3),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)],243036,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(1348,8),(76,8),(396,0x400002),(436,4),(308,2),(208,8),(456,4),(96,4),(48,2),(443,0),(1,1),(204,4),(40,4),(96,2),(648,0x20001),(160,2),(276,2),(72,2),(460,4),(228,2),(184,0x800001),(99,0),(1,1),(827,0),(1,1),(867,0),(1,1),(140,0)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,1)],214644,(_root_.OMAUnpack.u 0 [(4,8),(467,0),(1,1),(79,0),(1,1),(40,4),(111,0),(1,1),(40,8),(344,0x40000004),(104,4),(368,0x100004),(219,0),(1,1),(444,2),(256,4),(52,8),(72,4),(76,8),(100,2),(564,2),(172,4),(744,8),(83,0),(1,1),(299,0),(1,1),(308,8),(332,0x800002),(344,2),(280,0x800000004),(480,2),(992,0x84),(732,0)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2)],233670,(_root_.OMAUnpack.u 0 [(4,2),(76,0x800008),(108,0x800000004),(152,0x100000008001),(44,2),(72,4),(220,0x40022),(60,0x400003),(119,0),(1,1),(52,10),(115,0),(1,1),(36,2),(44,0x82),(72,0x800002),(84,2),(88,8),(119,0),(1,1),(100,0x11),(144,0x200804),(180,2),(124,0x400008100000002),(72,0x84),(140,2),(216,0x100002),(92,0x80000400001),(92,0x80000008),(180,0x803),(47,0),(1,1),(116,2),(72,0x101),(60,4),(92,0x108),(88,8),(112,2),(132,8),(192,4),(80,2),(76,0x808),(52,4),(40,4),(167,0),(1,1),(340,0x400000100008),(68,2),(204,2),(112,0x80000004),(232,8),(316,0x100008),(455,0),(1,1),(44,3),(160,4),(96,0x200000200000004),(120,8),(92,0x80000004),(60,2),(232,0x808000000202),(100,2),(40,8),(40,8),(59,0),(1,1),(452,2),(140,0x84),(264,8),(96,2),(68,0x10004),(35,0),(1,1),(88,0x4000008),(92,0)])⟩]

private def primeRows_27 : List FactorRow := [

⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,3)],228832,(_root_.OMAUnpack.u 0 [(116,0x10000100000100004000000800002),(43,0),(1,1),(124,0x44),(96,0x101),(131,0),(1,1),(92,0x1000000200008),(128,2),(112,8),(40,2),(84,0x24),(44,0x204),(152,0x1000014),(76,0x20000108002),(72,4),(119,0),(1,1),(72,0x8004),(36,4),(64,0x801),(84,4),(112,0x10000004),(204,4),(48,8),(76,4),(112,2),(55,0),(1,1),(52,8),(180,8),(67,0),(1,1),(140,0x10000002),(296,4),(68,0x11),(43,0),(1,1),(72,2),(88,8),(180,0x20000004000001),(299,0),(1,1),(248,0x42),(212,8),(128,0x11),(76,0x200000004),(228,0x8001000000408),(76,0x80000008),(172,0x1400001),(144,4),(168,0x10000004),(64,4),(244,4),(88,4),(228,0x10004),(67,0),(1,1),(40,2),(95,0),(1,1),(64,8),(180,8),(92,0x400000008),(103,0),(1,1),(76,0x41),(96,4),(176,8),(159,0),(1,1),(160,0x44),(48,2),(44,0x12),(55,0),(1,1),(152,4),(72,0x401),(212,4),(83,0),(1,1),(268,4),(80,0x2000008000)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(3,1)],246026,(_root_.OMAUnpack.u 0 [(4,8),(256,8),(92,2),(40,0x48),(244,8),(152,0x80000004),(108,8),(168,4),(64,8),(91,0),(1,1),(96,0x400000002),(156,4),(88,4),(36,2),(255,0),(1,1),(56,4),(88,0x8000800001),(88,8),(88,0x200001),(156,0x248),(59,0),(1,1),(48,5),(108,0x8001),(100,0x22),(124,0x8000100000002),(67,0),(1,1),(75,0),(1,1),(112,4),(120,0x1000002),(64,4),(76,0x100004),(64,0x80001008),(252,0x20000400000002),(140,2),(48,2),(84,4),(144,4),(203,0),(1,1),(100,2),(52,0x82),(43,0),(1,1),(72,2),(48,2),(208,2),(236,4),(72,4),(84,4),(356,4),(84,4),(160,0x10004),(56,4),(56,2),(156,0x10000008),(104,0x204),(96,0x8000004),(48,8),(76,0x4000040004),(56,2),(88,4),(340,0x40000008),(72,8),(52,8),(160,2),(124,0x40000001),(48,4),(116,0x48000040800001),(56,4),(152,0x80000000200020000002),(212,2),(47,0),(1,1),(92,4),(240,0)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2),(3,2)],261992,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(328,2),(92,0x100004),(80,2),(76,0x81),(68,0x10000001),(68,0x22),(60,2),(48,8),(72,8),(208,0x2000800400004),(183,0),(1,1),(196,8),(120,4),(184,0x400000010001001),(68,0x20808),(100,0x802),(123,0),(1,1),(115,0),(1,1),(116,0x8000800000008),(36,8),(124,0x1200021),(43,0),(1,1),(60,2),(83,0),(1,1),(72,0x400000002),(196,8),(208,0x4004),(100,0x20000001),(88,0x4040000008),(52,8),(84,2),(95,0),(1,1),(128,4),(51,0),(1,1),(531,0),(1,1),(84,8),(84,8),(124,4),(204,4),(388,8),(136,2),(364,0x100048),(192,0x11),(92,0x800000020000004),(96,2),(359,0),(1,1),(72,8),(84,0x40800000001),(92,0x10000001),(44,2),(132,0x400000202),(140,0x80002),(51,0),(1,1),(292,0x20801),(112,0x100001),(223,0),(1,1),(103,0),(1,1),(88,0x10008),(144,0x81),(76,2),(84,0x50000001),(56,0x400)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3),(3,3)],260312,(_root_.OMAUnpack.u 0 [(3,0),(1,1),(64,0x80001),(120,0x200004),(128,0x21),(35,0),(1,1),(128,0x200000002),(176,4),(56,8),(280,0x100004),(92,4),(68,0x20000001),(104,0x8000004),(188,0x1000020000000101),(36,8),(67,0),(1,1),(84,0x40004),(100,8),(148,0x100001),(180,0x10000001),(71,0),(1,1),(136,8),(256,4),(184,8),(100,2),(120,8),(148,0x40080004000300000001),(64,4),(147,0),(1,1),(92,2),(112,2),(71,0),(1,1),(260,4),(348,4),(556,0xc0000000100000200008),(103,0),(1,1),(52,8),(88,0x20001),(180,0x285),(136,4),(76,4),(51,0),(1,1),(96,0x802),(56,4),(84,4),(80,8),(44,0x22),(40,8),(220,8),(432,8),(48,0x4004),(52,0x204),(200,2),(72,2),(68,0x2002),(48,2),(60,0x1008),(216,0x80000002),(92,8),(67,0),(1,1),(72,4),(68,2),(192,0x2001),(88,0x202),(136,0x100020002),(36,8),(108,0x80002000000800004),(44,0x800)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)],235458,(_root_.OMAUnpack.u 0 [(4,8),(1244,0x22),(379,0),(1,1),(772,4),(48,2),(87,0),(1,1),(76,4),(212,4),(35,0),(1,1),(376,2),(64,2),(540,0x18),(124,8),(1143,0),(1,1),(952,0x2000009),(624,4),(224,2),(48,8),(52,4),(208,2),(356,0)])⟩]

private def primeRows_28 : List FactorRow := [

⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(3,2)],242280,(_root_.OMAUnpack.u 0 [(24,0x100001),(175,0),(1,1),(100,4),(216,2),(168,0x10000002),(151,0),(1,1),(40,2),(76,0x11),(104,0x100000004),(112,8),(219,0),(1,1),(107,0),(1,1),(184,0x200000002008),(44,0x83),(136,0x2000002),(88,0x404),(72,8),(83,0),(1,1),(264,8),(43,0),(1,1),(51,0),(1,1),(179,0),(1,1),(56,8),(128,4),(160,4),(192,8),(468,8),(43,0),(1,1),(72,2),(96,0x808),(184,0x8000002),(48,4),(100,0x208),(64,4),(263,0),(1,1),(75,0),(1,1),(179,0),(1,1),(100,8),(148,0x2000800000004),(200,2),(204,4),(267,0),(1,1),(80,0x20008),(44,2),(300,4),(83,0),(1,1),(176,0x4200400000008),(188,0x800000004001000002),(572,0x4004000404),(104,0x12),(80,2),(540,0x200001),(212,0x1000001),(84,0x800000)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2),(4,2)],261354,(_root_.OMAUnpack.u 0 [(4,8),(260,4),(104,0x20000010000000102),(112,2),(55,0),(1,1),(71,0),(1,1),(100,0x1000004),(256,0x100002),(52,8),(68,4),(100,0x80002),(44,4),(156,0x11),(96,4),(148,0x20004),(183,0),(1,1),(44,4),(88,0x1001),(88,0x804),(47,0),(1,1),(236,0x200008),(39,0),(1,1),(148,8),(48,4),(92,4),(44,0x208),(143,0),(1,1),(55,0),(1,1),(36,8),(83,0),(1,1),(124,0x1000001),(40,4),(64,0x40020004),(112,4),(48,8),(39,0),(1,1),(260,4),(72,2),(35,0),(1,1),(120,2),(116,4),(88,0x408),(216,0x10001),(47,0),(1,1),(132,0x8000008),(144,0x10000002),(120,2),(156,0x32),(88,8),(43,0),(1,1),(76,0x402),(96,8),(87,0),(1,1),(56,4),(96,8),(99,0),(1,1),(72,0x4000008),(88,2),(128,8),(308,3),(256,0x802),(272,8),(136,4),(76,0x41),(64,0x22000808),(120,0xa4),(64,2),(148,4),(84,8),(36,4),(56,0x100001),(232,8),(132,2),(116,4),(76,0)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(2,4),(3,2)],272670,(_root_.OMAUnpack.u 0 [(44,0x80000004008),(56,8),(88,0x204),(52,4),(212,8),(192,0x10002),(60,4),(368,8),(72,4),(104,4),(75,0),(1,1),(51,0),(1,1),(212,0x2004),(267,0),(1,1),(64,6),(116,0x1000800000008),(144,0x800000020000001),(136,0x10000001),(96,8),(40,4),(152,0x20001),(55,0),(1,1),(68,4),(88,4),(276,4),(92,8),(132,0x200000200000001),(84,8),(48,8),(87,0),(1,1),(156,0x2008),(151,0),(1,1),(196,0x8004),(280,0x500084),(172,4),(44,8),(231,0),(1,1),(176,0x402000002),(35,0),(1,1),(108,0x6000008),(244,0x200000002),(84,4),(112,8),(51,0),(1,1),(120,2),(80,0x800000008),(51,0),(1,1),(47,0),(1,1),(240,8),(300,0x48),(108,0x800000040000004),(55,0),(1,1),(216,0x40000008),(88,0x10002),(259,0),(1,1),(80,2),(56,0x200001),(304,0x24),(180,0x80000000400000008000000024),(204,0x400002),(47,0),(1,1),(40,0)])⟩,
⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2),(4,2)],262164,(_root_.OMAUnpack.u 0 [(4,2),(132,8),(128,0x10001),(136,4),(60,4),(47,0),(1,1),(99,0),(1,1),(71,0),(1,1),(88,0x808),(80,8),(88,4),(168,0x2000400002),(148,4),(84,0x40000004),(140,2),(44,4),(340,0x10000104),(123,0),(1,1),(80,0x20001),(36,2),(104,2),(192,2),(348,0x40000802),(163,0),(1,1),(60,2),(84,8),(88,0x800002),(40,8),(72,2),(152,2),(36,8),(52,8),(196,8),(160,12),(96,0x10000001000008),(200,4),(67,0),(1,1),(168,0x8000001),(36,8),(135,0),(1,1),(136,0x500000004),(356,4),(92,8),(84,0x1000004),(36,2),(120,0x12),(316,0x40004),(108,0x20002),(176,2),(51,0),(1,1),(80,8),(72,2),(72,2),(52,2),(95,0),(1,1),(144,0x10040008000001),(68,0x40004),(184,0x4000004),(63,0),(1,1),(76,0x202001),(188,0x88000002),(104,4),(168,8),(152,8),(364,0x4000008),(48,0)])⟩,
⟨[(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1),(5,1)],233780,(_root_.OMAUnpack.u 0 [(4,4),(348,4),(200,4),(248,8),(131,0),(1,1),(323,0),(1,1),(816,4),(284,4),(400,4),(1112,8),(180,2),(36,4),(87,0),(1,1),(84,4),(88,8),(304,8),(172,4),(163,0),(1,1),(252,8),(556,2),(296,2),(36,4),(60,8),(184,0x100008),(720,4),(96,0x80004),(116,0x200004),(320,0x80002),(360,0)])⟩]

private def primeRows : List FactorRow := primeRows_0 ++ primeRows_1 ++ primeRows_2 ++ primeRows_3 ++ primeRows_4 ++ primeRows_5 ++ primeRows_6 ++ primeRows_7 ++ primeRows_8 ++ primeRows_9 ++ primeRows_10 ++ primeRows_11 ++ primeRows_12 ++ primeRows_13 ++ primeRows_14 ++ primeRows_15 ++ primeRows_16 ++ primeRows_17 ++ primeRows_18 ++ primeRows_19 ++ primeRows_20 ++ primeRows_21 ++ primeRows_22 ++ primeRows_23 ++ primeRows_24 ++ primeRows_25 ++ primeRows_26 ++ primeRows_27 ++ primeRows_28

private def allOctShapes : List (List Cell) := primeRows.map FactorRow.shape ++ octDomCerts.map Prod.fst ++ octT4Certs.map Prod.fst

private lemma all_append_of {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp [ha, hb]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows0_ok : growth0.all (growthEntryCheck (growth1.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows1_ok : growth1.all (growthEntryCheck (growth2.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows2_ok : growth2.all (growthEntryCheck (growth3.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows3_ok : growth3.all (growthEntryCheck (growth4.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows4_ok : growth4.all (growthEntryCheck (growth5.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows5_ok : growth5.all (growthEntryCheck (growth6.map GrowthEntry.shape)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_0_ok : growth6_0.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_1_ok : growth6_1.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_2_ok : growth6_2.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_3_ok : growth6_3.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_4_ok : growth6_4.all (growthEntryCheck allOctShapes) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem grows6_5_ok : growth6_5.all (growthEntryCheck allOctShapes) = true := by decide +kernel

private theorem grows6_ok : growth6.all (growthEntryCheck allOctShapes) = true :=
  all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (grows6_0_ok) grows6_1_ok) grows6_2_ok) grows6_3_ok) grows6_4_ok) grows6_5_ok

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem tetCerts_ok :
    (growth3.map GrowthEntry.shape).all (fun s =>
      (s == t4List) || tetDomCerts.any (fun p => (p.1 == s) && !p.2.isEmpty && checkDominoCert s p.2)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem octDom_ok :
    octDomCerts.all (fun p => !p.2.isEmpty && checkDominoCert p.1 p.2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem octT4_ok :
    octT4Certs.all (fun p => checkT4Cert p.1 p.2) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_0_ok :
    primeRows_0.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_1_ok :
    primeRows_1.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_2_ok :
    primeRows_2.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_3_ok :
    primeRows_3.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_4_ok :
    primeRows_4.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_5_ok :
    primeRows_5.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_6_ok :
    primeRows_6.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_7_ok :
    primeRows_7.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_8_ok :
    primeRows_8.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_9_ok :
    primeRows_9.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_10_ok :
    primeRows_10.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_11_ok :
    primeRows_11.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_12_ok :
    primeRows_12.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_13_ok :
    primeRows_13.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_14_ok :
    primeRows_14.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_15_ok :
    primeRows_15.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_16_ok :
    primeRows_16.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_17_ok :
    primeRows_17.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_18_ok :
    primeRows_18.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_19_ok :
    primeRows_19.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_20_ok :
    primeRows_20.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_21_ok :
    primeRows_21.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_22_ok :
    primeRows_22.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_23_ok :
    primeRows_23.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_24_ok :
    primeRows_24.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_25_ok :
    primeRows_25.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_26_ok :
    primeRows_26.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_27_ok :
    primeRows_27.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows_28_ok :
    primeRows_28.all (fun r => factorCheck r.shape r.mass r.mask) = true := by decide +kernel

private theorem primeRows_ok :
    primeRows.all (fun r => factorCheck r.shape r.mass r.mask) = true :=
  all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (primeRows_0_ok) primeRows_1_ok) primeRows_2_ok) primeRows_3_ok) primeRows_4_ok) primeRows_5_ok) primeRows_6_ok) primeRows_7_ok) primeRows_8_ok) primeRows_9_ok) primeRows_10_ok) primeRows_11_ok) primeRows_12_ok) primeRows_13_ok) primeRows_14_ok) primeRows_15_ok) primeRows_16_ok) primeRows_17_ok) primeRows_18_ok) primeRows_19_ok) primeRows_20_ok) primeRows_21_ok) primeRows_22_ok) primeRows_23_ok) primeRows_24_ok) primeRows_25_ok) primeRows_26_ok) primeRows_27_ok) primeRows_28_ok

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem tally_ok :
    let t := tally13 (primeRows.map FactorRow.mask)
    t.getD 10 0 = (1 <<< 2923) ∧ t.getD 12 0 = 0 := by decide +kernel

-- Cover theorems for sizes 2, 4, 8
private lemma cover_size2 (s : Shape) (hs : polyomino s) (hc : s.card = 2) :
    congruent s dominoList.toFinset := by
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide : 0 < 1) (by omega : 1 < s.card) grows0_ok t0
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t1
  have h1 : growth1.map GrowthEntry.shape = [dominoList] := by decide
  rw [h1, List.mem_singleton] at hcm; subst hcm; exact hcongr

private lemma cover_prime4 (s : Shape) (hp : primeShape s) (hc : s.card = 4) :
    congruent s t4List.toFinset := by
  have hs := hp.1
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide) (by omega) grows0_ok t0
  have t2 := grow_partial hs (by decide) (by omega) grows1_ok t1
  have t3 := grow_partial hs (by decide) (by omega) grows2_ok t2
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t3
  have hok := List.all_eq_true.mp tetCerts_ok c hcm
  rw [Bool.or_eq_true] at hok
  rcases hok with h_eq | h_dom
  · rw [beq_iff_eq.mp h_eq] at hcongr; exact hcongr
  · obtain ⟨p, _, hp_ok⟩ := List.any_eq_true.mp h_dom
    simp only [Bool.and_eq_true] at hp_ok
    obtain ⟨⟨_, hpne_b⟩, hcert⟩ := hp_ok
    have hpne : p.2 ≠ [] := by cases h2 : p.2 with | nil => simp [h2] at hpne_b | cons _ _ => simp
    have ht : tiles dominoList.toFinset c.toFinset := checkDominoCert_sound hpne hcert
    have ht_s : tiles dominoList.toFinset s := tiles_congr_right (congruent_symm hcongr) ht
    exact absurd hp (not_prime_of_domino (by omega) ht_s)

private lemma cover_prime8 (s : Shape) (hp : primeShape s) (hc : s.card = 8) :
    ∃ r ∈ primeRows, congruent s r.shape.toFinset := by
  have hs := hp.1
  have t0 : PartialCover s (growth0.map GrowthEntry.shape) 1 := partial_singleton hs
  have t1 := grow_partial hs (by decide) (by omega) grows0_ok t0
  have t2 := grow_partial hs (by decide) (by omega) grows1_ok t1
  have t3 := grow_partial hs (by decide) (by omega) grows2_ok t2
  have t4 := grow_partial hs (by decide) (by omega) grows3_ok t3
  have t5 := grow_partial hs (by decide) (by omega) grows4_ok t4
  have t6 := grow_partial hs (by decide) (by omega) grows5_ok t5
  have t7 := grow_partial hs (by decide) (by omega) grows6_ok t6
  obtain ⟨c, hcm, hcongr⟩ := finish_partial hc t7
  simp only [allOctShapes, List.mem_append, List.mem_map] at hcm
  rcases hcm with (⟨r, hr, rfl⟩ | ⟨p, hp_mem, rfl⟩) | ⟨p, hp_mem, rfl⟩
  · exact ⟨r, hr, hcongr⟩
  · have hcert := List.all_eq_true.mp octDom_ok p hp_mem
    simp only [Bool.and_eq_true] at hcert
    have hpne : p.2 ≠ [] := by cases h2 : p.2 with | nil => simp [h2] at hcert | cons _ _ => simp
    have ht : tiles dominoList.toFinset p.1.toFinset := checkDominoCert_sound hpne hcert.2
    exact absurd hp (not_prime_of_domino (by omega) (tiles_congr_right (congruent_symm hcongr) ht))
  · have hcert := List.all_eq_true.mp octT4_ok p hp_mem
    have ht : tiles t4List.toFinset p.1.toFinset := checkT4Cert_sound hcert
    exact absurd hp (not_prime_of_t4 (by omega) (tiles_congr_right (congruent_symm hcongr) ht))

-- Final assembly
theorem H3_proof : OMA.R_oeis_a380455_R1.H3 := by
  intro j hreal
  by_contra hgt
  have hj13 : 13 ≤ j := by omega
  obtain ⟨board, factors, hpoly, hcard, hfcard, hfac, huniq⟩ := hreal
  -- Since j >= 2, no factor has size 16 (otherwise board is prime, forcing all factors to have size 16 -> j <= 1)
  have hno16 : ∀ t ∈ factors, t.card ≠ 16 := by
    intro t ht htc
    have h16_all : ∀ s ∈ factors, s = t := by
      intro s hs
      have ⟨hsp, hst⟩ := hfac s hs
      have ⟨htp, htt⟩ := hfac t ht
      have hcongr_tb : congruent t board := by
        obtain ⟨parts, _, hcov, hsame, hdisj⟩ := htt
        have hp1 : parts.card = 1 := by
          have := parts_card hcov hsame hdisj; rw [hcard, htc] at this; omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hp1
        simp only [Finset.singleton_biUnion, id_eq] at hcov
        exact hcov ▸ hsame q (Finset.mem_singleton_self q)
      have hsc : s.card = 16 := by
        have hst_t : tiles s t := tiles_congr_right (congruent_symm hcongr_tb) hst
        have := htp.2.2 s hsp.1 hsp.2.1 hst_t
        omega
      have hcongr_sb : congruent s board := by
        obtain ⟨parts, _, hcov, hsame, hdisj⟩ := hst
        have hp1 : parts.card = 1 := by
          have := parts_card hcov hsame hdisj; rw [hcard, hsc] at this; omega
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hp1
        simp only [Finset.singleton_biUnion, id_eq] at hcov
        exact hcov ▸ hsame q (Finset.mem_singleton_self q)
      exact huniq s hs t ht (congruent_trans hcongr_sb (congruent_symm hcongr_tb))
    have hsub : factors ⊆ {t} := fun s hs => Finset.mem_singleton.mpr (h16_all s hs)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  -- Every factor has card in {2, 4, 8}
  have hsizes : ∀ t ∈ factors, t.card = 2 ∨ t.card = 4 ∨ t.card = 8 := by
    intro t ht
    have ⟨htp, htt⟩ := hfac t ht
    have hdvd : t.card ∣ 16 := hcard ▸ tile_card htt
    have hgt1 : 1 < t.card := htp.2.1
    have hne16 : t.card ≠ 16 := hno16 t ht
    have hle16 : t.card ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    have hfin : ∀ d ≤ 16, 1 < d → d ≠ 16 → d ∣ 16 → d = 2 ∨ d = 4 ∨ d = 8 := by decide
    exact hfin t.card hle16 hgt1 hne16 hdvd
  set f2 := factors.filter (fun t => t.card = 2)
  set f4 := factors.filter (fun t => t.card = 4)
  set f8 := factors.filter (fun t => t.card = 8)
  have hf2_le : f2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hca := cover_size2 a (hfac a ha.1).1.1 ha.2
    have hcb := cover_size2 b (hfac b hb.1).1.1 hb.2
    exact huniq a ha.1 b hb.1 (congruent_trans hca (congruent_symm hcb))
  have hf4_le : f4.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hca := cover_prime4 a (hfac a ha.1).1 ha.2
    have hcb := cover_prime4 b (hfac b hb.1).1 hb.2
    exact huniq a ha.1 b hb.1 (congruent_trans hca (congruent_symm hcb))
  have hsum : factors.card = f2.card + f4.card + f8.card := by
    have hu : factors = f2 ∪ f4 ∪ f8 := by
      ext t; simp only [f2, f4, f8, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht; rcases hsizes t ht with h | h | h
        · exact Or.inl (Or.inl ⟨ht, h⟩)
        · exact Or.inl (Or.inr ⟨ht, h⟩)
        · exact Or.inr ⟨ht, h⟩
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hd1 : Disjoint f2 f4 := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [f2, f4, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (f2 ∪ f4) f8 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [f2, f4, f8, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hf8_ge11 : 11 ≤ f8.card := by omega
  -- Map f8 injectively into primeRows indices whose mask has bit (signature board) set
  have hmatch : ∀ t ∈ f8, ∃ i : Fin primeRows.length,
      congruent t (primeRows[i]).shape.toFinset ∧
      (primeRows[i]).mask.testBit (signature board) = true ∧
      (signature board = 2923 → congruent board bd0List.toFinset) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨r, hr, hcongr⟩ := cover_prime8 t (hfac t ht.1).1 ht.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hr_ok := List.all_eq_true.mp primeRows_ok primeRows[i] (List.getElem_mem hi)
    have ht_r : tiles primeRows[i].shape.toFinset board :=
      tiles_congr_left hcongr (hfac t ht.1).2
    have ⟨hbit, hbd0⟩ := factorCheck_sound hr_ok board hpoly hcard ht_r
    exact ⟨⟨i, hi⟩, hcongr, hbit, hbd0⟩
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < f8.card)
  choose idx hidx using hmatch
  have hidx_inj : Set.InjOn (fun t => if ht : t ∈ f8 then idx t ht else idx t0 ht0) (f8 : Set Shape) := by
    intro a ha b hb heq
    have ha' : a ∈ f8 := ha; have hb' : b ∈ f8 := hb
    simp only [dif_pos ha', dif_pos hb'] at heq
    have hca := (hidx a ha').1
    have hcb := (hidx b hb').1
    rw [heq] at hca
    exact huniq a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1
      (congruent_trans hca (congruent_symm hcb))
  set goodIdx : Finset (Fin primeRows.length) :=
    Finset.univ.filter fun i => (primeRows[i]).mask.testBit (signature board) = true
  have himg_sub : f8.image (fun t => if ht : t ∈ f8 then idx t ht else idx t0 ht0) ⊆ goodIdx := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    simp only [dif_pos ht, goodIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hidx t ht).2.1
  have hgood_ge : f8.card ≤ goodIdx.card := by
    rw [← Finset.card_image_of_injOn hidx_inj]
    exact Finset.card_le_card himg_sub
  have hcountP : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) = goodIdx.card := by
    have haux : ∀ (l : List FactorRow) (p : ℕ → Bool),
        (l.map FactorRow.mask).countP p = (Finset.univ.filter fun i : Fin l.length => p l[i].mask).card := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.countP_cons, ih, Finset.card_filter, List.length_cons]
        rw [Fin.sum_univ_succ]
        cases hpx : p x.mask <;> simp [hpx, Nat.add_comm]
    exact haux primeRows (fun m => m.testBit (signature board))
  -- 13th tally bit is 0, so f8.card <= 12
  have hf8_le12 : f8.card ≤ 12 := by
    by_contra h13
    have hge13 : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) ≥ 12 + 1 := by
      omega
    have hbit := (tally13_bit (signature board) (primeRows.map FactorRow.mask) 12 (by omega)).mp hge13
    rw [tally_ok.2] at hbit; simp at hbit
  -- 11th tally bit is (1 <<< 2923), so signature board = 2923!
  have hsig2923 : signature board = 2923 := by
    have hge11 : (primeRows.map FactorRow.mask).countP (fun m => m.testBit (signature board)) ≥ 10 + 1 := by
      omega
    have hbit := (tally13_bit (signature board) (primeRows.map FactorRow.mask) 10 (by omega)).mp hge11
    rw [tally_ok.1, Nat.testBit_shiftLeft] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have h1 : (1 : ℕ).testBit (signature board - 2923) = true := hbit.2
    have hz : signature board - 2923 = 0 := by
      cases hk : signature board - 2923 with
      | zero => rfl
      | succ k => rw [hk] at h1; simp [Nat.testBit_succ] at h1
    omega
  -- Pick one factor in f8 to deduce congruent board bd0
  have hbd0 : congruent board bd0List.toFinset := (hidx t0 ht0).2.2 hsig2923
  -- Since f8.card <= 12 and f2 + f4 + f8 >= 13, either f2 or f4 is nonempty!
  have h24 : 0 < f2.card ∨ 0 < f4.card := by omega
  rcases h24 with h2 | h4
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp h2
    rw [Finset.mem_filter] at ht
    have hcd := cover_size2 t (hfac t ht.1).1.1 ht.2
    have htd : tiles dominoList.toFinset board := tiles_congr_left hcd (hfac t ht.1).2
    exact bd0_not_domino (tiles_congr_right hbd0 htd)
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp h4
    rw [Finset.mem_filter] at ht
    have hct := cover_prime4 t (hfac t ht.1).1 ht.2
    have htt : tiles t4List.toFinset board := tiles_congr_left hct (hfac t ht.1).2
    exact bd0_not_t4 (tiles_congr_right hbd0 htt)

end OMA.P_oeis_a380455_R1_H3

theorem OMA.solution : OMA.R_oeis_a380455_R1.H3 :=
  OMA.P_oeis_a380455_R1_H3.H3_proof
