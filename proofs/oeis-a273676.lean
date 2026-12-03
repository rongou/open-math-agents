import OMAStatements.S_oeis_a273676
namespace Adapt273676



def applyRule (r : ℕ) (c n s w e : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (n.toNat + s.toNat + w.toNat + e.toNat))


def getCell (t : ℕ) (c : Bool × List (List Bool)) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then
    (c.2.getD (y + ↑t).toNat []).getD (x + ↑t).toNat c.1
  else c.1


def stepCfg (r t : ℕ) (c : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let g := getCell t c
  (applyRule r c.1 c.1 c.1 c.1 c.1,
   (List.range (2 * (t + 1) + 1)).map fun iy =>
     (List.range (2 * (t + 1) + 1)).map fun ix =>
       let x : ℤ := (ix : ℤ) - ↑(t + 1)
       let y : ℤ := (iy : ℤ) - ↑(t + 1)
       applyRule r (g x y) (g x (y - 1)) (g x (y + 1)) (g (x - 1) y) (g (x + 1) y))


def stageCfg (r : ℕ) : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => stepCfg r t (stageCfg r t)


def countOn (r t : ℕ) : ℕ :=
  ((stageCfg r t).2.map fun row => row.count true).sum


def a (n : ℕ) : ℕ := countOn 833 (2 ^ n - 1)


def a270222 (n : ℕ) : ℕ := countOn 131 (2 ^ n - 1)




open Adapt273676

namespace Scale833

def transitions : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[5, 6, 6, 3, 5, 7, 7, 6], #[3, 4, 4, 4, 6, 3, 3, 4], #[4, 4, 4, 4, 4, 4, 4, 4], #[7, 5, 5, 7, 5, 7, 7, 5], #[7, 6, 6, 3, 5, 7, 7, 6], #[7, 5, 5, 7, 5, 7, 7, 5]]]

def outputs : Array Bool := #[true, false, false, false, true, true, true, false]

def lit (q : ℕ) := outputs[q]?.getD false

def code (t x y : Bool) := 4 * t.toNat + 2 * x.toNat + y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (((transitions[q / 16]?.getD #[])[q % 16]?.getD #[])[code t x y]?).getD 0

def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + b.toNat

def prev (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

lemma digit_half (n : ℕ) (b : Bool) : digit n b / 2 = n := by
  cases b <;> simp [digit] <;> omega

lemma digit_parity (n : ℕ) (b : Bool) : (digit n b % 2 == 1) = b := by
  cases b <;> simp [digit] <;> omega

lemma digit_zero (n : ℕ) (b : Bool) : (digit n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [digit]

lemma digit_next (n : ℕ) (b : Bool) :
    digit n b + 1 = digit (if b then n + 1 else n) (!b) := by
  cases b <;> simp [digit] <;> omega

lemma digit_prev (n : ℕ) (b : Bool) :
    prev (digit n b) = digit (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [digit, prev] <;> omega

def address : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w + 1, t, x, y => go (address w (t / 2) (x / 2) (y / 2)) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)

lemma address_digit (w t x y : ℕ) (bt bx by' : Bool) :
    address (w + 1) (digit t bt) (digit x bx) (digit y by') =
      go (address w t x y) bt bx by' := by
  simp only [address, digit_half, digit_parity]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def position (w t x y : ℕ) : Local :=
  ⟨address (w + 1) t x y, address (w + 1) (t + 1) x y,
   address (w + 1) t (prev x) y, address (w + 1) t (x + 1) y,
   address (w + 1) t x (prev y), address (w + 1) t x (y + 1), x == 0, y == 0, t == 0⟩

def descend (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma position_digit (w t x y : ℕ) (bt bx by' : Bool) :
    position (w + 1) (digit t bt) (digit x bx) (digit y by') =
      descend (position w t x y) bt bx by' := by
  simp only [position, descend, digit_next, digit_prev, digit_zero, address_digit]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy]

def localRule (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (l.toNat + h.toNat + d.toNat + u.toNat))

def valid (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = localRule 833 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up) ∧
  lit s.next = localRule 849 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (valid s) := by unfold valid; infer_instance

def wk (n : ℕ) : Local :=
  ⟨n &&& 63, n >>> 6 &&& 63, n >>> 12 &&& 63, n >>> 18 &&& 63, n >>> 24 &&& 63, n >>> 30 &&& 63,
   n.testBit 36, n.testBit 37, n.testBit 38⟩

def windows : Array (Array Local) := #[
  #[wk 0x7041041080, wk 0x50400410c1, wk 0x60410400c1, wk 0x4041041101, wk 0x30c30c3142, wk 0x1102104183, wk 0x2104102183, wk 0x01031030c4, wk 0x5041041101, wk 0x11031040c4, wk 0x1104104104, wk 0x0104104104, wk 0x6041041101, wk 0x21041030c4, wk 0x2104104104, wk 0x3186186145],
  #[wk 0x10c50c31c6, wk 0x20c30c51c6, wk 0x0106106183, wk 0x31c71c71c5, wk 0x1185186147, wk 0x2186185147, wk 0x00c70c71c6, wk 0x1106104183, wk 0x10c70c31c6, wk 0x2104106183, wk 0x20c30c71c6, wk 0x3145145147, wk 0x11c71c71c5, wk 0x21c71c71c5, wk 0x0185185147, wk 0x1145145147],
  #[wk 0x2145145147, wk 0x01c71c71c5, wk 0x0145145147]]

def links : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 2, 3, 4, 5, 6, 7], #[8, 8, 3, 3, 9, 10, 11, 11], #[12, 3, 12, 3, 13, 11, 14, 11], #[3, 3, 3, 3, 11, 11, 11, 11], #[15, 16, 17, 18, 19, 20, 21, 22], #[23, 9, 7, 11, 24, 23, 18, 7], #[25, 7, 13, 11, 26, 18, 25, 7], #[11, 11, 11, 11, 7, 11, 11, 11], #[8, 8, 3, 3, 10, 10, 11, 11], #[10, 10, 11, 11, 9, 10, 11, 11], #[10, 10, 11, 11, 10, 10, 11, 11], #[11, 11, 11, 11, 11, 11, 11, 11], #[12, 3, 12, 3, 14, 11, 14, 11], #[14, 11, 14, 11, 13, 11, 14, 11], #[14, 11, 14, 11, 14, 11, 14, 11], #[27, 28, 29, 30, 19, 31, 32, 33]],
  #[#[20, 24, 22, 18, 28, 20, 30, 22], #[21, 22, 26, 18, 29, 30, 21, 22], #[18, 7, 7, 11, 22, 18, 18, 7], #[27, 28, 29, 34, 19, 31, 32, 33], #[31, 28, 33, 30, 28, 31, 34, 33], #[32, 33, 29, 30, 29, 34, 32, 33], #[30, 22, 22, 18, 33, 30, 30, 22], #[23, 9, 7, 11, 24, 23, 18, 7], #[20, 24, 22, 18, 28, 20, 30, 22], #[25, 7, 13, 11, 26, 18, 25, 7], #[21, 22, 26, 18, 29, 30, 21, 22], #[27, 28, 29, 34, 19, 31, 32, 33], #[31, 28, 33, 34, 28, 31, 34, 33], #[32, 33, 29, 34, 29, 34, 32, 33], #[34, 33, 33, 30, 33, 34, 34, 33], #[31, 28, 33, 34, 28, 31, 34, 33]],
  #[#[32, 33, 29, 34, 29, 34, 32, 33], #[34, 33, 33, 34, 33, 34, 34, 33], #[34, 33, 33, 34, 33, 34, 34, 33]]]

abbrev Index := Fin 35

def window (i : Index) : Local := ((windows[i.val / 16]?.getD #[])[i.val % 16]?).getD default

def link (i : Index) (t x y : Bool) : Index :=
  ⟨((((links[i.val / 16]?.getD #[])[i.val % 16]?.getD #[])[code t x y]?).getD 0) % 35,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certificate : ∀ i : Index, valid (window i) ∧
    ∀ t x y : Bool, window (link i t x y) = descend (window i) t x y := by
  decide +kernel

lemma at_origin : position 0 0 0 0 = window 0 := by decide

lemma decomposes (n : ℕ) : digit (n / 2) (n % 2 == 1) = n := by
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [digit, h] <;> omega

lemma covered (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∃ i, position w t x y = window i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t = 0 := by omega
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨0, at_origin⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i, hi⟩ := ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)
    refine ⟨link i (t % 2 == 1) (x % 2 == 1) (y % 2 == 1), ?_⟩
    have h := position_digit w (t / 2) (x / 2) (y / 2) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)
    rw [decomposes, decomposes, decomposes, hi, ← (certificate i).2] at h
    exact h

lemma address_stable (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    address (w + 1) t x y = address w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t = 0 := by omega
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (address (w + 1) (t / 2) (x / 2) (y / 2)) _ _ _ = go (address w _ _ _) _ _ _
    rw [ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)]

lemma address_wider (w u t x y : ℕ) (hu : w ≤ u) (ht : t < 2 ^ w) (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) : address u t x y = address w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) hu
    rw [address_stable u t x y (by omega) (by omega) (by omega), ih]

def value (t x y : ℕ) := lit (address (t + x + y + 1) t x y)

lemma at_width (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    value t x y = lit (address w t x y) := by
  unfold value
  by_cases h : w ≤ t + x + y + 1
  · rw [address_wider w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t + x + y + 1)
    rw [address_wider (t + x + y + 1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma natural_law (r t x y : ℕ) (hr : r = 833 ∨ r = 849) :
    (t = 0 → value t x y = decide (x = 0 ∧ y = 0)) ∧
    value (t + 1) x y = localRule r (value t x y) (value t (prev x) y) (value t (x + 1) y)
      (value t x (prev y)) (value t x (y + 1)) := by
  let w := t + x + y + 2
  have hw : t + x + y + 2 < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := covered w t x y (by omega) (by omega) (by omega)
  have h := (certificate i).1
  rw [← hi] at h
  simp only [valid, position] at h
  have hpow : t + x + y + 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x + 1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y + 1 := by unfold prev; split <;> omega
  rw [at_width (w + 1) t x y (by omega) (by omega) (by omega),
    at_width (w + 1) (t + 1) x y (by omega) (by omega) (by omega),
    at_width (w + 1) t (prev x) y (by omega) (by omega) (by omega),
    at_width (w + 1) t (x + 1) y (by omega) (by omega) (by omega),
    at_width (w + 1) t x (prev y) (by omega) (by omega) (by omega),
    at_width (w + 1) t x (y + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2

def plane (t : ℕ) (x y : ℤ) := value t x.natAbs y.natAbs

lemma plane_zero (x y : ℤ) : plane 0 x y = decide (x = 0 ∧ y = 0) := by
  simpa [plane] using (natural_law 833 0 x.natAbs y.natAbs (Or.inl rfl : 833 = 833 ∨ 833 = 849)).1 rfl

lemma neighbors (x : ℤ) :
    ((x - 1).natAbs = prev x.natAbs ∧ (x + 1).natAbs = x.natAbs + 1) ∨
    ((x + 1).natAbs = prev x.natAbs ∧ (x - 1).natAbs = x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    unfold prev; split <;> omega

lemma plane_step (r t : ℕ) (x y : ℤ) (hr : r = 833 ∨ r = 849) :
    plane (t + 1) x y = localRule r (plane t x y) (plane t (x - 1) y) (plane t (x + 1) y)
      (plane t x (y - 1)) (plane t x (y + 1)) := by
  unfold plane
  rw [(natural_law r t x.natAbs y.natAbs hr).2]
  unfold localRule
  rcases neighbors x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases neighbors y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> ac_rfl

def gridRows (t : ℕ) (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (j : ℕ) =>
    (List.range (2 * t + 1)).map fun (i : ℕ) => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)

def background (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => applyRule r (background r t) (background r t) (background r t)
      (background r t) (background r t)

lemma applyRule_eq_localRule (r : ℕ) (c n s w e : Bool) :
    applyRule r c n s w e = localRule r c w e n s := by
  unfold applyRule localRule; congr 1; omega

lemma outside (r t : ℕ) (hr : r = 833 ∨ r = 849) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    plane t x y = background r t := by
  induction t generalizing x y with
  | zero => rw [plane_zero]; simp [background]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [plane_step r t x y hr, ih x y (by omega), ih (x - 1) y (by omega),
      ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rw [background]
    exact (applyRule_eq_localRule r _ _ _ _ _).symm

lemma getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma getCell_gridRows (t : ℕ) (bg : Bool) (f : ℤ → ℤ → Bool)
    (hout : ∀ u v : ℤ, u < -(t : ℤ) ∨ (t : ℤ) < u ∨ v < -(t : ℤ) ∨ (t : ℤ) < v → f u v = bg)
    (x y : ℤ) :
    getCell t (bg, gridRows t f) x y = f x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold gridRows
    rw [getD_map_range _ _ _ _ hiy, getD_map_range _ _ _ _ hix, hix_eq, hiy_eq]
  · symm; apply hout; omega

lemma flatMap_pure_map {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma stages (r t : ℕ) (hr : r = 833 ∨ r = 849) :
    stageCfg r t = (background r t, gridRows t (plane t)) := by
  induction t with
  | zero =>
    simp [stageCfg, background, gridRows, plane_zero]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (background r t, gridRows t (plane t)) = plane t := by
      funext x y; exact getCell_gridRows t (background r t) (plane t) (outside r t hr) x y
    dsimp only [stepCfg]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [List.bind_eq_flatMap, List.pure_def, flatMap_pure_map, gridRows]
    apply List.map_congr_left; intro iy _
    apply List.map_congr_left; intro ix _
    rw [plane_step r t _ _ hr]
    exact applyRule_eq_localRule r _ _ _ _ _

lemma count_map_range (n : ℕ) (g : ℕ → Bool) :
    (((List.range n).map g).count true : ℤ) = ∑ i ∈ Finset.range n, ((g i).toNat : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil]
    push_cast
    rw [ih]
    cases g n <;> simp

lemma sum_map_range (n : ℕ) (g : ℕ → ℕ) :
    (Nat.cast (((List.range n).map g).sum) : ℤ) = ∑ i ∈ Finset.range n, (g i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

lemma sum_gridRows (t : ℕ) (f : ℤ → ℤ → Bool) :
    (Nat.cast (((gridRows t f).map fun row => row.count true).sum) : ℤ) =
      ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
        ((f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)).toNat : ℤ) := by
  unfold gridRows
  simp only [List.map_map, Function.comp_def]
  rw [sum_map_range]
  apply Finset.sum_congr rfl
  intro j _
  exact count_map_range (2 * t + 1) (fun i => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t))

lemma reflect_sum (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) =
      2 * (∑ i ∈ Finset.range (t + 1), f i) - f 0 := by
  rw [show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t + 1), f (((i : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.sum_range_reflect f (t + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i : ℤ) - ↑t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t + 1 + i : ℕ) : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range t, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t : ℤ) + 1 + i - ↑t = ↑(i + 1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def span (b : Bool) (n : ℕ) := if b then 2 ^ n else 1

def pick (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  pick v fun y => pick u fun x => f (go q true x y)

def total (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
    f (address n (2 ^ n - 1) i j)

def weight (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := total n u v weight

lemma paired (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma span_split (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (span b (n + 1)), f i =
      ∑ i ∈ Finset.range (span b n), pick b (fun bit => f (digit i bit)) := by
  cases b
  · simp [span, pick, digit]
  · simp only [span, ↓reduceIte, pick, digit, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, paired]

lemma total_step (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    total (n + 1) u v f = total n u v (mix u v f) := by
  have ht : 2 ^ (n + 1) - 1 = digit (2 ^ n - 1) true := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    simp [digit, pow_succ]; omega
  unfold total
  rw [span_split v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, pick, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    span_split u n, ht, address_digit]
  all_goals first | rfl | rw [Finset.sum_add_distrib]

lemma small_go : ∀ q : Fin 8, ∀ t x y : Bool, go q.val t x y < 8 := by decide +kernel

lemma small_address (w t x y : ℕ) : address w t x y < 8 := by
  induction w generalizing t x y with
  | zero => change 0 < 8; decide
  | succ w ih => exact small_go ⟨_, ih (t / 2) (x / 2) (y / 2)⟩ _ _ _

def iterate (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => weight
  | k + 1 => mix u v (iterate k u v)

def iterVec (k : ℕ) (u v : Bool) : List ℤ :=
  match k with
  | 0 => (List.range 8).map weight
  | k + 1 =>
    let prev := iterVec k u v
    (List.range 8).map (fun q => mix u v (fun s => prev.getD s 0) q)

lemma iterVec_eq (k : ℕ) (u v : Bool) :
    ∀ q < 8, (iterVec k u v).getD q 0 = iterate k u v q := by
  induction k with
  | zero =>
    intro q hq
    exact getD_map_range 8 weight q 0 hq
  | succ k ih =>
    intro q hq
    unfold iterVec iterate
    dsimp only
    rw [getD_map_range 8 _ q 0 hq]
    unfold mix
    congr 1; funext y; congr 1; funext x
    exact ih (go q true x y) (small_go ⟨q, hq⟩ true x y)

lemma shift_total (n k : ℕ) (u v : Bool) :
    count (n + k) u v = total n u v (iterate k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih, total_step]
    rfl

set_option maxHeartbeats 4000000 in
lemma iter_vec_rec : ∀ u v : Bool,
    let v2 := iterVec 2 u v
    let v3 := iterVec 3 u v
    let v4 := iterVec 4 u v
    let v5 := iterVec 5 u v
    ∀ q : Fin 8, v5.getD q.val 0 = 7 * v4.getD q.val 0 - 14 * v3.getD q.val 0 + 8 * v2.getD q.val 0 := by
  decide +kernel

lemma iter_rec (u v : Bool) (q : Fin 8) :
    iterate 5 u v q.val = 7 * iterate 4 u v q.val - 14 * iterate 3 u v q.val + 8 * iterate 2 u v q.val := by
  simpa only [iterVec_eq _ u v q.val q.isLt] using iter_vec_rec u v q

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n + 5) u v = 7 * count (n + 4) u v - 14 * count (n + 3) u v + 8 * count (n + 2) u v := by
  simp only [shift_total, total, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact iter_rec u v ⟨_, small_address n _ x y⟩

lemma reflect_square (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
      f (((i : ℤ) - ↑t).natAbs) (((j : ℤ) - ↑t).natAbs) =
    4 * (∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1), f i j) -
      2 * (∑ j ∈ Finset.range (t + 1), f 0 j) - 2 * (∑ i ∈ Finset.range (t + 1), f i 0) + f 0 0 := by
  rw [reflect_sum t (fun y => ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) y)]
  have inner (y : ℕ) := reflect_sum t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma count_eq (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
      ((value (2 ^ n - 1) i j).toNat : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold count total weight
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : span b n ≤ 2 ^ n := by cases b <;> simp [span, Nat.one_le_two_pow]
  rw [at_width n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma count_eq_iterVec (k : ℕ) (u v : Bool) :
    count k u v = (iterVec k u v).getD 0 0 := by
  have h := shift_total 0 k u v
  rw [Nat.zero_add] at h
  rw [h]
  have su : span u 0 = 1 := by cases u <;> rfl
  have sv : span v 0 = 1 := by cases v <;> rfl
  unfold total
  rw [su, sv]
  simp only [Finset.sum_range_one, address]
  exact (iterVec_eq k u v 0 (by decide)).symm

lemma sampled_eq (n r : ℕ) (hr : r = 833 ∨ r = 849) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * count n true true - 2 * count n false true - 2 * count n true false + count n false false := by
  have h : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold countOn
  rw [stages r _ hr]
  dsimp only
  rw [sum_gridRows]
  unfold plane
  rw [reflect_square (2 ^ n - 1) (fun i j => ((value (2 ^ n - 1) i j).toNat : ℤ))]
  simp only [count_eq, span, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2 : ℕ) ^ n - 1 + 1 = 2 ^ n by omega]

lemma sampled_fast (n r : ℕ) (hr : r = 833 ∨ r = 849) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * (iterVec n true true).getD 0 0 - 2 * (iterVec n false true).getD 0 0 -
      2 * (iterVec n true false).getD 0 0 + (iterVec n false false).getD 0 0 := by
  rw [sampled_eq n r hr]
  simp only [count_eq_iterVec]

end Scale833


namespace Scale131

def transitions : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[5, 6, 7, 1, 5, 8, 9, 10], #[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[5, 11, 11, 5, 5, 11, 11, 5], #[5, 6, 12, 1, 5, 8, 12, 13], #[5, 12, 7, 1, 5, 12, 9, 14], #[5, 11, 12, 15, 5, 11, 16, 17], #[5, 12, 11, 18, 5, 16, 11, 19], #[1, 20, 21, 1, 10, 22, 23, 10], #[5, 11, 11, 5, 5, 11, 11, 5], #[5, 12, 12, 1, 5, 12, 12, 4], #[1, 20, 1, 1, 13, 22, 4, 13], #[1, 1, 21, 1, 14, 4, 23, 14], #[24, 11, 1, 15, 25, 11, 26, 17]],
  #[#[5, 12, 12, 27, 5, 16, 16, 28], #[24, 11, 29, 30, 31, 11, 32, 33], #[34, 1, 11, 18, 35, 26, 11, 19], #[34, 36, 11, 30, 37, 38, 11, 33], #[1, 20, 1, 1, 13, 22, 4, 13], #[1, 1, 21, 1, 14, 4, 23, 14], #[39, 11, 1, 15, 40, 11, 41, 17], #[42, 1, 11, 18, 43, 41, 11, 19], #[24, 11, 1, 24, 25, 11, 4, 25], #[24, 11, 1, 24, 25, 11, 4, 25], #[1, 1, 1, 27, 4, 26, 26, 28], #[1, 1, 1, 27, 4, 26, 26, 28], #[1, 36, 29, 30, 10, 38, 32, 33], #[1, 44, 29, 30, 14, 45, 32, 33], #[30, 11, 11, 5, 33, 11, 11, 5], #[24, 11, 21, 24, 31, 11, 23, 31]],
  #[#[42, 44, 11, 30, 43, 46, 11, 33], #[30, 11, 11, 5, 33, 11, 11, 5], #[34, 1, 11, 34, 35, 4, 11, 35], #[34, 1, 11, 34, 35, 4, 11, 35], #[1, 36, 44, 30, 13, 38, 45, 33], #[34, 20, 11, 34, 37, 22, 11, 37], #[39, 11, 44, 30, 40, 11, 46, 33], #[39, 11, 1, 24, 40, 11, 3, 25], #[5, 11, 7, 24, 5, 11, 9, 31], #[0, 1, 1, 27, 2, 41, 41, 28], #[42, 1, 11, 34, 43, 3, 11, 35], #[5, 6, 11, 34, 5, 8, 11, 37], #[1, 44, 44, 30, 4, 45, 45, 33], #[1, 44, 44, 30, 4, 45, 45, 33], #[0, 44, 44, 30, 2, 46, 46, 33]]]

def outputs : Array Bool := #[true, false, true, false, true, true, false, false, false, false, true, false, false, true, true, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false]

def lit (q : ℕ) := outputs[q]?.getD false

def code (t x y : Bool) := 4 * t.toNat + 2 * x.toNat + y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (((transitions[q / 16]?.getD #[])[q % 16]?.getD #[])[code t x y]?).getD 0

def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + b.toNat

def prev (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

lemma digit_half (n : ℕ) (b : Bool) : digit n b / 2 = n := by
  cases b <;> simp [digit] <;> omega

lemma digit_parity (n : ℕ) (b : Bool) : (digit n b % 2 == 1) = b := by
  cases b <;> simp [digit] <;> omega

lemma digit_zero (n : ℕ) (b : Bool) : (digit n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [digit]

lemma digit_next (n : ℕ) (b : Bool) :
    digit n b + 1 = digit (if b then n + 1 else n) (!b) := by
  cases b <;> simp [digit] <;> omega

lemma digit_prev (n : ℕ) (b : Bool) :
    prev (digit n b) = digit (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [digit, prev] <;> omega

def address : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w + 1, t, x, y => go (address w (t / 2) (x / 2) (y / 2)) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)

lemma address_digit (w t x y : ℕ) (bt bx by' : Bool) :
    address (w + 1) (digit t bt) (digit x bx) (digit y by') =
      go (address w t x y) bt bx by' := by
  simp only [address, digit_half, digit_parity]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def position (w t x y : ℕ) : Local :=
  ⟨address (w + 1) t x y, address (w + 1) (t + 1) x y,
   address (w + 1) t (prev x) y, address (w + 1) t (x + 1) y,
   address (w + 1) t x (prev y), address (w + 1) t x (y + 1), x == 0, y == 0, t == 0⟩

def descend (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma position_digit (w t x y : ℕ) (bt bx by' : Bool) :
    position (w + 1) (digit t bt) (digit x bx) (digit y by') =
      descend (position w t x y) bt bx by' := by
  simp only [position, descend, digit_next, digit_prev, digit_zero, address_digit]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy]

def localRule (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (l.toNat + h.toNat + d.toNat + u.toNat))

def valid (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = localRule 131 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (valid s) := by unfold valid; infer_instance

def wk (n : ℕ) : Local :=
  ⟨n &&& 63, n >>> 6 &&& 63, n >>> 12 &&& 63, n >>> 18 &&& 63, n >>> 24 &&& 63, n >>> 30 &&& 63,
   n.testBit 36, n.testBit 37, n.testBit 38⟩

def windows : Array (Array Local) := #[
  #[wk 0x7041041080, wk 0x50400410c1, wk 0x60410400c1, wk 0x4041041101, wk 0x30c30c3142, wk 0x1102104183, wk 0x21041021c3, wk 0x0103103044, wk 0x5041041101, wk 0x1103104004, wk 0x1104104044, wk 0x0104104044, wk 0x6041041101, wk 0x2104103004, wk 0x2104104044, wk 0x31861c7145],
  #[wk 0x1005041206, wk 0x2041005247, wk 0x0047046281, wk 0x3208249145, wk 0x108528a2c8, wk 0x228a0852c9, wk 0x00c90c814a, wk 0x1046041080, wk 0x10400410c1, wk 0x00410400c1, wk 0x0041041101, wk 0x10c80c3142, wk 0x010a102303, wk 0x2041047080, wk 0x00400410c1, wk 0x20410400c1],
  #[wk 0x20c30c9142, wk 0x010210a303, wk 0x1041041101, wk 0x2041041101, wk 0x32cb2cb145, wk 0x11451452cb, wk 0x21451452cb, wk 0x030b30b145, wk 0x118b30c145, wk 0x004504530c, wk 0x004c046341, wk 0x120b30c145, wk 0x108534d2c8, wk 0x034510530c, wk 0x00cc1083cd, wk 0x230c1cb145],
  #[wk 0x004704c381, wk 0x230c24b145, wk 0x010538530c, wk 0x238e0852c9, wk 0x01090cc48e, wk 0x004c04c101, wk 0x010c10c044, wk 0x010410d504, wk 0x010e104544, wk 0x040b40b145, wk 0x12cb30c145, wk 0x11453cf2cb, wk 0x03c504540c, wk 0x01cc50b44f, wk 0x12cb410145, wk 0x11454512cb],
  #[wk 0x04452852d0, wk 0x025058b151, wk 0x230c2cb145, wk 0x004548540c, wk 0x24921452cb, wk 0x054b18c4d2, wk 0x24102cb145, wk 0x02854c52d0, wk 0x24d31452cb, wk 0x05cb210153, wk 0x050c54c281, wk 0x000104f594, wk 0x00520015d5, wk 0x0055054281, wk 0x05905d014a, wk 0x008a2912d6],
  #[wk 0x029308a2d7, wk 0x00d70d614a, wk 0x010d1021c3, wk 0x0104103004, wk 0x118b1c7145, wk 0x004f005247, wk 0x120b249145, wk 0x02910852c9, wk 0x0054047080, wk 0x00d60c9142, wk 0x010210e183, wk 0x0103104004, wk 0x21861cb145, wk 0x0005052206, wk 0x220824b145, wk 0x00852932c8],
  #[wk 0x0046055080, wk 0x00c80d7142, wk 0x02cb2cb145, wk 0x12cb2cb145, wk 0x01451452cb, wk 0x22cb2cb145, wk 0x010510530c, wk 0x040b30b145, wk 0x04453452d0, wk 0x050c04c341, wk 0x0041054341, wk 0x058c11060d, wk 0x008d3512d6, wk 0x034410d044, wk 0x00c41163cd, wk 0x030b40b145],
  #[wk 0x03854c52d0, wk 0x004c54c381, wk 0x0055041381, wk 0x01105cc88e, wk 0x010e384044, wk 0x039308e2d7, wk 0x01170c448e, wk 0x02cb30b145, wk 0x01456052cb, wk 0x01456452cb, wk 0x060504530c, wk 0x064510530c, wk 0x068c10c6c4, wk 0x02cc04b658, wk 0x01583c52cb, wk 0x03c1058681],
  #[wk 0x01c150b44f, wk 0x02cc68b619, wk 0x01594452cb, wk 0x044435975a, wk 0x025a58b791, wk 0x02cb40b145, wk 0x01457c52cb, wk 0x06056c540c, wk 0x06c504540c, wk 0x074c50c71b, wk 0x07c57052d0, wk 0x07052852d0, wk 0x081059015c, wk 0x02cc74b7d8, wk 0x01587852cb, wk 0x079b9d881d],
  #[wk 0x02dd2cb85e, wk 0x02d080b15f, wk 0x015f8452cb, wk 0x085ca1f2e0, wk 0x02e02cb161, wk 0x030b2cb145, wk 0x004588530c, wk 0x01058c530c, wk 0x010c68c6c4, wk 0x08851452cb, wk 0x08c51452cb, wk 0x004b2cc8e2, wk 0x0062481681, wk 0x04851622cb, wk 0x054b1814d2, wk 0x068b2cc8a3],
  #[wk 0x03a34c491a, wk 0x04c51632cb, wk 0x05cb21a793, wk 0x040b2cb145, wk 0x00456c540c, wk 0x06c588540c, wk 0x054c90c71b, wk 0x02857052d0, wk 0x07059452d0, wk 0x05d099015c, wk 0x09451452cb, wk 0x090b2cc962, wk 0x0aa279b9a4, wk 0x07851622cb, wk 0x02cb2e485e, wk 0x098b2d0165],
  #[wk 0x0ae585c2e6, wk 0x08451652cb, wk 0x02cb2e6161, wk 0x0344104504, wk 0x0104384544, wk 0x0501041341, wk 0x058411a9cd, wk 0x0041541381, wk 0x011a5c4a8e, wk 0x09c105b594, wk 0x005ba815d5, wk 0x0a0a29c2d6, wk 0x029caca2d7, wk 0x0a57a5614a, wk 0x02d405da27, wk 0x01673de2cb],
  #[wk 0x03c1067a41, wk 0x02d6a60168, wk 0x01684612cb, wk 0x044a2a82e9, wk 0x026958b151, wk 0x00642d5aea, wk 0x006a481a41, wk 0x049e16a2cb, wk 0x0a662d716b, wk 0x02ab4ca2e9, wk 0x04e116b2cb, wk 0x05cb229153, wk 0x0501541281, wk 0x05a95e914a, wk 0x030b1cb145, wk 0x030b24b145],
  #[wk 0x03910852c9, wk 0x049e1452cb, wk 0x04e11452cb, wk 0x018b1cb145, wk 0x020b24b145, wk 0x018b30b145, wk 0x020b30b145, wk 0x00853532c8, wk 0x01453de2cb, wk 0x01454612cb, wk 0x07053452d0, wk 0x0a0d35c2d6, wk 0x0a4411660d, wk 0x044d3682e9, wk 0x058412960d, wk 0x03857052d0],
  #[wk 0x039cace2d7, wk 0x0117a4488e, wk 0x03ab4ce2e9, wk 0x01295c488e, wk 0x06841046c4, wk 0x01586052cb, wk 0x0601058101, wk 0x02c104b658, wk 0x02cc10b619, wk 0x01596452cb, wk 0x0644119044, wk 0x02c410b619, wk 0x02c468b619, wk 0x01597c52cb, wk 0x06016d8681, wk 0x06c1041681],
  #[wk 0x074150171b, wk 0x0684684044, wk 0x07c4719b1a, wk 0x070434475a, wk 0x081a59a79c, wk 0x02c174b7d8, wk 0x02da80b79f, wk 0x00416c1681, wk 0x068c68c044, wk 0x038470491a, wk 0x090c74c281, wk 0x0a8179b9a4, wk 0x079b9c181d, wk 0x02dd2e485e, wk 0x099081014a, wk 0x0aca85c2e6],
  #[wk 0x085ca0a2e0, wk 0x02e02e6161, wk 0x02c1b0b658, wk 0x0644399544, wk 0x02c4b4b619, wk 0x01598452cb, wk 0x0b01741381, wk 0x0781798b6c, wk 0x02dd2ec85e, wk 0x0b5a804a8e, wk 0x084e859b2d, wk 0x085ca0e2e0, wk 0x02e02ed7a1, wk 0x02ec2cb85e, wk 0x015e1452cb, wk 0x015e15e2cb],
  #[wk 0x02ed2cb7a1, wk 0x01611452cb, wk 0x01611612cb, wk 0x02cc54b7d8, wk 0x061ba985d5, wk 0x02d5b0b7d8, wk 0x02d05cb15f, wk 0x015f7c52cb, wk 0x07dcadf2d7, wk 0x02d7b8b15f, wk 0x0b242d5aea, wk 0x07aa798bac, wk 0x079e16a2cb, wk 0x02cb2ec85e, wk 0x0ba62d716b, wk 0x086b85f2ee],
  #[wk 0x086116b2cb, wk 0x02cb2ee161, wk 0x02ee2cb161, wk 0x01046846c4, wk 0x0062881101, wk 0x08851622cb, wk 0x004b2c18e2, wk 0x010b2cc8a3, wk 0x01238c4044, wk 0x08c51632cb, wk 0x010b2c48a3, wk 0x068b2c48a3, wk 0x06e2881681, wk 0x054190171b, wk 0x0723944b1a, wk 0x05da99a79c],
  #[wk 0x09451632cb, wk 0x090b2c1962, wk 0x098b2da7a5, wk 0x0b0b2c18e2, wk 0x03638c4504, wk 0x0b4b2c48a3, wk 0x0901b01341, wk 0x07a2781b6c, wk 0x02ec2e485e, wk 0x0984b5a9cd, wk 0x0acd85c2e6, wk 0x086384db2d, wk 0x02ed2e67a1, wk 0x08451632cb, wk 0x014515e2cb, wk 0x02cb2ed7a1],
  #[wk 0x01451612cb, wk 0x050b2cc962, wk 0x09e289b594, wk 0x0b0b2d4962, wk 0x058b2d0165, wk 0x0a2595c2d6, wk 0x09451652cb, wk 0x0b8b2d6165, wk 0x02d4b1da27, wk 0x016779e2cb, wk 0x07a27a7bac, wk 0x02d6ba0168, wk 0x01688612cb, wk 0x08658682ee, wk 0x016761e2cb, wk 0x06010670c1],
  #[wk 0x02d60e0168, wk 0x01686612cb, wk 0x064d1281c3, wk 0x02c310b619, wk 0x02cb1cb145, wk 0x014561e2cb, wk 0x060f005247, wk 0x02c704b7d8, wk 0x02cb24b145, wk 0x01457e12cb, wk 0x07d10852c9, wk 0x02c9a4b15f, wk 0x06006d8a41, wk 0x06c1040a41, wk 0x0a56a49142, wk 0x07c271f2e9],
  #[wk 0x070a2822e9, wk 0x08295a915c, wk 0x02e980b15f, wk 0x006a8810c1, wk 0x089e16a2cb, wk 0x00e62d716b, wk 0x012b8ce183, wk 0x08e116b2cb, wk 0x010b2c38a3, wk 0x018b2cb145, wk 0x0005892206, wk 0x089e1452cb, wk 0x004b2c6962, wk 0x020b2cb145, wk 0x00859532c8, wk 0x09611452cb],
  #[wk 0x0a4b2c8165, wk 0x00406c1a41, wk 0x06e2880a41, wk 0x0a48a57142, wk 0x028270a2e9, wk 0x07259422e9, wk 0x05e99a915c, wk 0x098b2e9165, wk 0x070d3422e9, wk 0x038270e2e9, wk 0x0704284b1a, wk 0x0284704b1a, wk 0x0901741281, wk 0x099a81a78a, wk 0x02c154b7d8, wk 0x02da5cb79f],
  #[wk 0x0b01b01101, wk 0x0b44b44044, wk 0x0781781b6c, wk 0x084484db2d, wk 0x084e844b2d, wk 0x02ec2ec85e, wk 0x02ed2ed7a1, wk 0x0b15b14281, wk 0x0b97b9614a, wk 0x07817a7bac, wk 0x084a8682ee, wk 0x07aa781bac, wk 0x086b84a2ee, wk 0x02ee2ee161, wk 0x0844859b2d, wk 0x0844844b2d],
  #[wk 0x0b15b01381, wk 0x0b57b8488e, wk 0x086b84e2ee, wk 0x02ee2ed7a1, wk 0x064e399044, wk 0x064e119544, wk 0x02d504b7d8, wk 0x02d7a4b15f, wk 0x062a498a41, wk 0x07eb4df2e9, wk 0x06120185d5, wk 0x02e95cb15f, wk 0x07d309f2d7, wk 0x0b4b2c38a3, wk 0x0b43b44004, wk 0x0863844b2d],
  #[wk 0x0b0b2c6962, wk 0x0b8b2c8165, wk 0x0b06b15080, wk 0x0780798bac, wk 0x07a2780bac, wk 0x0b88b97142, wk 0x084285f2ee, wk 0x08658422ee, wk 0x050b2c1962, wk 0x058b2da7a5, wk 0x0b01b14341, wk 0x0b84b5660d, wk 0x084d8682ee, wk 0x02ed2ee7a1, wk 0x03638cd044, wk 0x01238cd504],
  #[wk 0x004b2d4962, wk 0x0a4b2d6165, wk 0x03e28a7a41, wk 0x04659682e9, wk 0x002288f594, wk 0x058b2e9165, wk 0x00a59512d6, wk 0x02c3b4b619, wk 0x0b44b43004, wk 0x02c7b0b7d8, wk 0x02c9b8b15f, wk 0x0b14b07080, wk 0x0b96b89142, wk 0x02c90cb15f, wk 0x015f6452cb, wk 0x06000580c1],
  #[wk 0x064211f303, wk 0x064538530c, wk 0x060548540c, wk 0x07c54c52d0, wk 0x0a49a4814a, wk 0x09a982914a, wk 0x00cb2c8165, wk 0x00628800c1, wk 0x01258c2303, wk 0x08c51652cb, wk 0x03458c530c, wk 0x03c588540c, wk 0x04459452d0, wk 0x059a5da78a, wk 0x0781780bac, wk 0x084a8422ee],
  #[wk 0x0780781bac, wk 0x084284a2ee, wk 0x084284e2ee, wk 0x0b43b43044, wk 0x0b07b06281, wk 0x0b89b8814a, wk 0x084d8422ee, wk 0x02d70cb15f, wk 0x00cb2d6165]]

def links : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 2, 3, 4, 5, 6, 7], #[8, 8, 3, 3, 9, 10, 11, 11], #[12, 3, 12, 3, 13, 11, 14, 11], #[3, 3, 3, 3, 11, 11, 11, 11], #[15, 16, 17, 18, 19, 20, 21, 22], #[23, 24, 25, 26, 27, 5, 28, 7], #[29, 30, 31, 26, 32, 33, 6, 7], #[26, 26, 26, 26, 7, 11, 11, 11], #[8, 8, 3, 3, 10, 10, 11, 11], #[34, 34, 26, 26, 9, 10, 11, 11], #[34, 34, 26, 26, 10, 10, 11, 11], #[26, 26, 26, 26, 11, 11, 11, 11], #[12, 3, 12, 3, 14, 11, 14, 11], #[35, 26, 35, 26, 13, 11, 14, 11], #[35, 26, 35, 26, 14, 11, 14, 11], #[36, 37, 38, 39, 36, 37, 38, 39]],
  #[#[40, 16, 41, 42, 43, 44, 45, 46], #[47, 41, 17, 48, 49, 50, 51, 52], #[53, 26, 26, 26, 54, 55, 56, 11], #[36, 37, 38, 39, 36, 37, 38, 57], #[58, 59, 60, 61, 62, 63, 64, 65], #[66, 67, 68, 69, 70, 71, 72, 73], #[74, 75, 76, 77, 78, 79, 80, 81], #[23, 24, 25, 26, 27, 5, 82, 7], #[34, 34, 26, 26, 9, 10, 11, 11], #[26, 26, 26, 26, 83, 11, 11, 11], #[26, 26, 26, 26, 11, 11, 11, 11], #[84, 16, 85, 18, 86, 20, 87, 22], #[88, 30, 25, 26, 89, 33, 28, 7], #[29, 30, 31, 26, 32, 90, 6, 7], #[26, 26, 26, 26, 91, 11, 11, 11], #[35, 26, 35, 26, 13, 11, 14, 11]],
  #[#[92, 93, 17, 18, 94, 95, 21, 22], #[96, 30, 25, 26, 97, 33, 28, 7], #[34, 34, 26, 26, 10, 10, 11, 11], #[35, 26, 35, 26, 14, 11, 14, 11], #[36, 37, 38, 98, 36, 37, 38, 98], #[99, 37, 100, 98, 99, 37, 100, 98], #[101, 100, 38, 98, 101, 100, 38, 98], #[98, 100, 100, 39, 98, 100, 100, 39], #[99, 37, 100, 39, 99, 37, 100, 39], #[39, 41, 41, 53, 39, 102, 102, 54], #[53, 26, 26, 26, 54, 55, 11, 11], #[99, 37, 100, 39, 99, 37, 100, 103], #[58, 59, 60, 61, 62, 63, 104, 65], #[39, 41, 41, 53, 39, 45, 102, 54], #[105, 75, 26, 106, 107, 108, 109, 110], #[101, 100, 38, 39, 101, 100, 38, 39]],
  #[#[53, 26, 26, 26, 54, 11, 56, 11], #[101, 100, 38, 39, 101, 100, 38, 111], #[39, 41, 41, 53, 39, 102, 50, 54], #[66, 67, 68, 69, 70, 112, 72, 73], #[113, 26, 76, 114, 115, 116, 117, 118], #[53, 26, 26, 26, 54, 11, 11, 11], #[53, 26, 26, 26, 54, 11, 11, 11], #[26, 26, 26, 26, 11, 55, 11, 11], #[26, 26, 26, 26, 11, 11, 56, 11], #[98, 100, 100, 39, 98, 100, 100, 57], #[99, 37, 100, 119, 99, 37, 100, 119], #[99, 37, 120, 98, 99, 37, 121, 98], #[39, 122, 41, 53, 39, 123, 102, 124], #[125, 126, 127, 128, 129, 130, 131, 132], #[99, 37, 100, 119, 99, 37, 100, 133], #[99, 37, 120, 98, 99, 37, 134, 98]],
  #[#[39, 135, 136, 137, 57, 138, 139, 140], #[141, 142, 143, 144, 145, 146, 147, 148], #[101, 100, 38, 149, 101, 100, 38, 149], #[39, 41, 150, 53, 39, 102, 151, 152], #[101, 153, 38, 98, 101, 154, 38, 98], #[155, 156, 157, 158, 159, 160, 161, 162], #[101, 100, 38, 149, 101, 100, 38, 163], #[39, 164, 165, 166, 57, 167, 168, 169], #[101, 153, 38, 98, 101, 170, 38, 98], #[171, 172, 173, 174, 175, 176, 177, 178], #[53, 26, 26, 26, 54, 179, 180, 11], #[181, 75, 26, 106, 182, 108, 109, 110], #[183, 26, 76, 114, 184, 116, 117, 118], #[26, 26, 26, 26, 11, 55, 56, 11], #[74, 185, 186, 77, 78, 187, 188, 189], #[190, 191, 192, 128, 193, 194, 195, 196]],
  #[#[197, 198, 199, 158, 200, 201, 202, 203], #[204, 75, 76, 77, 205, 79, 80, 81], #[88, 30, 25, 26, 89, 33, 82, 7], #[26, 26, 26, 26, 83, 11, 11, 11], #[99, 37, 100, 39, 99, 37, 100, 39], #[206, 41, 85, 48, 207, 50, 208, 52], #[99, 37, 100, 39, 99, 37, 100, 57], #[149, 67, 209, 69, 163, 71, 210, 73], #[88, 30, 25, 26, 89, 90, 82, 7], #[211, 93, 85, 18, 212, 95, 87, 22], #[96, 30, 25, 26, 97, 90, 28, 7], #[26, 26, 26, 26, 91, 11, 11, 11], #[101, 100, 38, 39, 101, 100, 38, 39], #[213, 93, 41, 42, 214, 215, 45, 46], #[101, 100, 38, 39, 101, 100, 38, 57], #[119, 216, 60, 61, 133, 217, 64, 65]],
  #[#[96, 30, 25, 26, 97, 90, 82, 7], #[211, 93, 85, 18, 212, 95, 87, 22], #[98, 100, 100, 98, 98, 100, 100, 98], #[99, 37, 100, 98, 99, 37, 100, 98], #[98, 100, 100, 98, 98, 100, 100, 98], #[101, 100, 38, 98, 101, 100, 38, 98], #[39, 41, 41, 53, 39, 102, 102, 54], #[98, 100, 100, 39, 98, 100, 100, 103], #[39, 135, 136, 137, 57, 138, 218, 140], #[53, 26, 26, 26, 54, 179, 11, 11], #[26, 26, 26, 26, 11, 55, 11, 11], #[105, 185, 26, 106, 107, 219, 109, 220], #[190, 191, 192, 128, 193, 194, 221, 196], #[26, 26, 26, 26, 11, 109, 11, 11], #[181, 75, 26, 106, 222, 108, 109, 110], #[98, 100, 100, 39, 98, 100, 100, 111]],
  #[#[39, 164, 165, 166, 57, 223, 168, 169], #[53, 26, 26, 26, 54, 11, 180, 11], #[26, 26, 26, 26, 11, 11, 56, 11], #[113, 26, 186, 114, 115, 116, 224, 225], #[26, 26, 26, 26, 11, 11, 116, 11], #[197, 198, 199, 158, 200, 226, 202, 203], #[183, 26, 76, 114, 227, 116, 117, 118], #[98, 100, 100, 119, 98, 100, 100, 119], #[98, 100, 120, 98, 98, 100, 121, 98], #[98, 100, 120, 98, 98, 100, 121, 98], #[39, 122, 41, 53, 39, 123, 102, 54], #[39, 122, 41, 53, 39, 123, 102, 54], #[53, 26, 26, 26, 54, 11, 11, 228], #[125, 229, 230, 231, 232, 233, 234, 235], #[98, 100, 229, 98, 98, 100, 233, 98], #[26, 230, 26, 26, 11, 234, 11, 228]],
  #[#[231, 126, 127, 128, 236, 130, 131, 132], #[125, 229, 230, 231, 232, 233, 234, 236], #[98, 100, 229, 98, 98, 100, 237, 98], #[26, 238, 239, 240, 241, 242, 243, 244], #[245, 142, 143, 144, 246, 146, 147, 148], #[98, 100, 100, 119, 98, 100, 100, 133], #[98, 100, 120, 98, 98, 100, 134, 98], #[39, 122, 41, 53, 39, 123, 102, 152], #[39, 41, 41, 53, 39, 102, 102, 124], #[53, 247, 239, 240, 248, 249, 243, 244], #[39, 135, 136, 166, 57, 138, 139, 169], #[39, 164, 136, 137, 57, 167, 139, 140], #[250, 251, 252, 253, 254, 255, 256, 257], #[125, 229, 230, 258, 232, 233, 259, 260], #[98, 100, 142, 98, 98, 100, 261, 98], #[262, 263, 252, 264, 265, 266, 267, 268]],
  #[#[269, 270, 271, 98, 272, 273, 274, 98], #[275, 229, 276, 277, 278, 279, 280, 281], #[98, 100, 142, 98, 98, 100, 146, 98], #[282, 283, 284, 285, 286, 287, 288, 289], #[269, 270, 271, 98, 290, 273, 274, 98], #[98, 100, 100, 149, 98, 100, 100, 149], #[39, 41, 150, 53, 39, 102, 151, 54], #[39, 41, 150, 53, 39, 102, 151, 54], #[53, 26, 26, 26, 54, 11, 11, 291], #[98, 153, 100, 98, 98, 154, 100, 98], #[98, 153, 100, 98, 98, 154, 100, 98], #[155, 292, 293, 294, 295, 296, 297, 298], #[26, 26, 292, 26, 11, 11, 296, 291], #[98, 293, 100, 98, 98, 297, 100, 98], #[294, 156, 157, 158, 299, 160, 161, 162], #[155, 292, 293, 294, 295, 296, 297, 299]],
  #[#[26, 247, 300, 301, 241, 249, 302, 303], #[98, 293, 100, 98, 98, 304, 100, 98], #[305, 172, 173, 174, 306, 176, 177, 178], #[98, 100, 100, 149, 98, 100, 100, 163], #[39, 41, 41, 53, 39, 102, 102, 152], #[39, 41, 150, 53, 39, 102, 151, 124], #[53, 247, 239, 301, 248, 249, 243, 303], #[39, 164, 136, 166, 57, 167, 139, 169], #[39, 164, 165, 137, 57, 167, 168, 140], #[250, 251, 252, 253, 254, 255, 256, 257], #[98, 153, 100, 98, 98, 170, 100, 98], #[155, 292, 293, 307, 295, 308, 297, 309], #[310, 251, 311, 312, 313, 314, 315, 316], #[98, 173, 100, 98, 98, 317, 100, 98], #[285, 271, 318, 98, 319, 274, 320, 98], #[321, 322, 293, 323, 324, 325, 326, 327]],
  #[#[328, 329, 330, 269, 331, 332, 333, 290], #[98, 173, 100, 98, 98, 177, 100, 98], #[285, 271, 318, 98, 289, 274, 320, 98], #[26, 26, 26, 26, 11, 179, 11, 11], #[26, 26, 26, 26, 11, 11, 180, 11], #[26, 26, 26, 26, 11, 179, 11, 11], #[181, 185, 26, 106, 182, 219, 109, 220], #[26, 26, 26, 26, 11, 11, 180, 11], #[183, 26, 186, 114, 184, 116, 224, 225], #[181, 185, 26, 106, 182, 219, 109, 110], #[183, 26, 186, 114, 184, 116, 224, 118], #[190, 191, 192, 128, 193, 194, 195, 196], #[197, 198, 199, 158, 200, 201, 202, 203], #[204, 75, 76, 77, 205, 79, 80, 189], #[190, 334, 335, 231, 336, 337, 338, 339], #[98, 100, 229, 98, 98, 100, 233, 98]],
  #[#[26, 230, 26, 26, 83, 234, 11, 228], #[340, 341, 342, 343, 344, 345, 346, 347], #[98, 100, 229, 98, 98, 100, 279, 98], #[88, 348, 349, 240, 350, 351, 352, 353], #[245, 142, 143, 144, 354, 146, 147, 148], #[197, 355, 356, 294, 357, 358, 359, 360], #[26, 26, 292, 26, 91, 11, 296, 291], #[98, 293, 100, 98, 98, 297, 100, 98], #[361, 362, 363, 364, 365, 366, 367, 368], #[96, 369, 370, 301, 371, 372, 373, 374], #[98, 293, 100, 98, 98, 326, 100, 98], #[305, 172, 173, 174, 375, 176, 177, 178], #[26, 26, 26, 26, 11, 179, 180, 11], #[204, 185, 186, 77, 205, 187, 188, 189], #[98, 100, 100, 39, 98, 100, 100, 39], #[98, 100, 100, 39, 98, 100, 100, 111]],
  #[#[149, 67, 209, 69, 163, 112, 210, 73], #[98, 153, 100, 98, 98, 154, 100, 98], #[98, 153, 100, 98, 98, 170, 100, 98], #[98, 100, 100, 39, 98, 100, 100, 39], #[98, 100, 100, 39, 98, 100, 100, 57], #[98, 100, 100, 39, 98, 100, 100, 39], #[98, 100, 100, 39, 98, 100, 100, 103], #[119, 216, 60, 61, 133, 217, 104, 65], #[98, 100, 120, 98, 98, 100, 121, 98], #[98, 100, 120, 98, 98, 100, 134, 98], #[39, 164, 136, 137, 57, 167, 218, 140], #[190, 191, 192, 128, 193, 194, 221, 196], #[181, 75, 26, 106, 222, 108, 109, 220], #[88, 348, 349, 240, 350, 351, 376, 353], #[181, 185, 26, 106, 222, 219, 109, 220], #[39, 164, 136, 166, 57, 223, 139, 169]],
  #[#[197, 198, 199, 158, 200, 226, 202, 203], #[183, 26, 76, 114, 227, 116, 117, 225], #[96, 369, 370, 301, 371, 377, 373, 374], #[183, 26, 186, 114, 227, 116, 224, 225], #[26, 26, 26, 26, 11, 11, 11, 228], #[98, 100, 229, 98, 98, 100, 233, 98], #[26, 230, 26, 26, 11, 234, 11, 11], #[231, 229, 230, 231, 235, 233, 234, 235], #[125, 229, 230, 231, 232, 233, 234, 235], #[98, 100, 229, 98, 98, 100, 233, 98], #[26, 230, 26, 26, 11, 234, 11, 11], #[231, 229, 230, 231, 235, 233, 234, 235], #[231, 229, 230, 231, 235, 233, 234, 236], #[98, 100, 229, 98, 98, 100, 237, 98], #[26, 230, 26, 26, 11, 234, 11, 291], #[26, 26, 26, 26, 11, 11, 11, 228]],
  #[#[26, 247, 239, 240, 241, 249, 243, 244], #[26, 26, 26, 26, 11, 11, 11, 241], #[26, 238, 239, 301, 241, 242, 378, 303], #[26, 247, 239, 240, 241, 379, 243, 244], #[380, 251, 252, 253, 381, 255, 256, 257], #[231, 229, 230, 258, 235, 233, 259, 260], #[382, 229, 276, 277, 383, 279, 280, 281], #[26, 26, 26, 26, 11, 11, 11, 291], #[53, 26, 26, 26, 54, 11, 11, 241], #[26, 247, 239, 301, 241, 249, 378, 303], #[53, 26, 26, 384, 54, 179, 180, 385], #[310, 251, 386, 312, 313, 314, 387, 316], #[262, 386, 252, 264, 265, 388, 267, 268], #[389, 271, 271, 98, 390, 274, 274, 98], #[74, 185, 186, 391, 78, 187, 188, 392], #[328, 329, 393, 269, 331, 332, 394, 290]],
  #[#[282, 395, 284, 285, 286, 396, 288, 289], #[389, 271, 271, 98, 397, 274, 274, 98], #[231, 229, 230, 258, 235, 233, 234, 260], #[26, 230, 26, 26, 11, 234, 180, 11], #[231, 229, 230, 258, 235, 233, 234, 260], #[98, 100, 142, 98, 98, 100, 261, 98], #[26, 26, 26, 384, 11, 11, 180, 385], #[384, 263, 386, 389, 385, 398, 399, 390], #[389, 271, 271, 98, 390, 274, 274, 98], #[183, 26, 186, 400, 184, 116, 224, 401], #[384, 263, 386, 389, 385, 398, 388, 390], #[282, 395, 284, 285, 286, 402, 288, 289], #[389, 271, 271, 98, 403, 274, 274, 98], #[269, 270, 271, 98, 272, 273, 274, 98], #[98, 100, 100, 98, 98, 100, 100, 98], #[98, 100, 100, 98, 98, 100, 100, 98]],
  #[#[269, 270, 271, 98, 272, 273, 274, 98], #[98, 100, 100, 98, 98, 100, 100, 98], #[98, 100, 100, 98, 98, 100, 100, 98], #[125, 229, 230, 231, 232, 233, 259, 235], #[183, 230, 186, 114, 184, 404, 224, 118], #[231, 229, 230, 258, 235, 233, 405, 260], #[275, 229, 276, 406, 278, 279, 280, 407], #[98, 100, 229, 98, 98, 100, 279, 98], #[197, 408, 199, 158, 200, 409, 202, 203], #[382, 229, 410, 277, 411, 279, 412, 281], #[197, 355, 356, 307, 357, 358, 359, 413], #[384, 263, 311, 389, 414, 398, 415, 390], #[98, 173, 100, 98, 98, 317, 100, 98], #[285, 271, 318, 98, 319, 274, 320, 98], #[361, 362, 363, 416, 365, 366, 367, 417], #[418, 419, 420, 389, 421, 422, 423, 397]],
  #[#[98, 173, 100, 98, 98, 177, 100, 98], #[285, 271, 318, 98, 289, 274, 320, 98], #[269, 270, 271, 98, 290, 273, 274, 98], #[26, 26, 26, 26, 11, 11, 11, 291], #[26, 26, 292, 26, 11, 11, 296, 11], #[98, 293, 100, 98, 98, 297, 100, 98], #[294, 292, 293, 294, 298, 296, 297, 298], #[155, 292, 293, 294, 295, 296, 297, 298], #[26, 26, 292, 26, 11, 11, 296, 11], #[98, 293, 100, 98, 98, 297, 100, 98], #[294, 292, 293, 294, 298, 296, 297, 298], #[294, 292, 293, 294, 298, 296, 297, 299], #[26, 26, 292, 26, 11, 11, 296, 228], #[26, 247, 239, 301, 241, 249, 243, 303], #[26, 247, 300, 240, 241, 379, 302, 244], #[380, 251, 252, 253, 381, 255, 256, 257]],
  #[#[98, 293, 100, 98, 98, 304, 100, 98], #[294, 292, 293, 307, 298, 308, 297, 309], #[424, 322, 293, 323, 425, 325, 326, 327], #[294, 292, 293, 307, 298, 296, 297, 309], #[26, 26, 292, 26, 11, 179, 296, 11], #[294, 292, 293, 307, 298, 296, 297, 309], #[26, 26, 26, 384, 11, 179, 11, 385], #[384, 386, 311, 389, 385, 399, 415, 390], #[389, 271, 271, 98, 390, 274, 274, 98], #[181, 185, 26, 426, 182, 219, 109, 427], #[328, 329, 393, 269, 331, 332, 428, 290], #[384, 386, 311, 389, 385, 387, 415, 390], #[389, 271, 271, 98, 429, 274, 274, 98], #[98, 173, 100, 98, 98, 317, 100, 98], #[98, 100, 100, 98, 98, 100, 100, 98], #[285, 271, 318, 98, 319, 274, 320, 98]],
  #[#[98, 100, 100, 98, 98, 100, 100, 98], #[155, 292, 293, 294, 295, 308, 297, 298], #[181, 185, 292, 106, 182, 219, 430, 110], #[294, 292, 293, 307, 298, 431, 297, 309], #[321, 322, 293, 432, 324, 325, 326, 433], #[190, 191, 434, 128, 193, 194, 435, 196], #[98, 293, 100, 98, 98, 326, 100, 98], #[424, 436, 293, 323, 437, 438, 326, 327], #[190, 334, 335, 258, 336, 337, 338, 439], #[98, 100, 142, 98, 98, 100, 261, 98], #[384, 263, 311, 389, 440, 398, 415, 390], #[340, 341, 342, 441, 344, 345, 346, 442], #[98, 100, 142, 98, 98, 100, 146, 98], #[443, 419, 420, 389, 444, 422, 423, 397], #[98, 100, 229, 98, 98, 100, 233, 98], #[26, 230, 26, 26, 83, 234, 11, 11]],
  #[#[340, 341, 342, 343, 344, 345, 346, 445], #[98, 100, 229, 98, 98, 100, 446, 98], #[88, 447, 25, 26, 89, 448, 82, 7], #[231, 229, 230, 231, 339, 233, 234, 235], #[98, 100, 100, 119, 98, 100, 100, 119], #[98, 100, 120, 98, 98, 100, 121, 98], #[206, 122, 85, 48, 207, 449, 208, 52], #[125, 229, 230, 231, 232, 233, 405, 235], #[98, 100, 100, 119, 98, 100, 100, 133], #[98, 100, 120, 98, 98, 100, 134, 98], #[149, 450, 209, 69, 163, 451, 210, 73], #[275, 229, 410, 406, 278, 279, 412, 407], #[26, 230, 26, 26, 91, 234, 11, 291], #[26, 26, 26, 26, 83, 11, 11, 228], #[211, 93, 85, 18, 212, 95, 87, 452], #[96, 348, 349, 301, 371, 351, 352, 374]],
  #[#[88, 369, 349, 240, 350, 372, 352, 353], #[380, 251, 252, 253, 453, 255, 256, 257], #[382, 229, 276, 277, 411, 279, 280, 281], #[26, 26, 292, 26, 91, 11, 296, 11], #[98, 293, 100, 98, 98, 297, 100, 98], #[361, 362, 363, 364, 365, 366, 367, 454], #[96, 30, 455, 26, 97, 90, 456, 7], #[98, 293, 100, 98, 98, 457, 100, 98], #[294, 292, 293, 294, 360, 296, 297, 298], #[98, 100, 100, 149, 98, 100, 100, 149], #[213, 93, 150, 42, 214, 215, 458, 46], #[98, 153, 100, 98, 98, 154, 100, 98], #[155, 292, 293, 294, 295, 431, 297, 298], #[98, 100, 100, 149, 98, 100, 100, 163], #[119, 216, 459, 61, 133, 217, 460, 65], #[98, 153, 100, 98, 98, 170, 100, 98]],
  #[#[321, 436, 293, 432, 324, 438, 326, 433], #[26, 26, 26, 26, 91, 11, 11, 291], #[26, 26, 292, 26, 83, 11, 296, 228], #[211, 93, 85, 18, 212, 95, 87, 452], #[96, 369, 349, 301, 371, 372, 352, 374], #[88, 369, 370, 240, 350, 372, 373, 353], #[380, 251, 252, 253, 453, 255, 256, 257], #[424, 322, 293, 323, 437, 325, 326, 327], #[88, 369, 349, 240, 350, 372, 376, 353], #[96, 369, 349, 301, 371, 377, 352, 374], #[26, 247, 239, 240, 241, 379, 378, 244], #[26, 247, 239, 301, 241, 379, 378, 303], #[26, 26, 26, 384, 11, 179, 180, 385], #[204, 185, 186, 391, 461, 187, 188, 392], #[231, 229, 230, 231, 235, 233, 259, 235], #[382, 229, 276, 406, 383, 279, 280, 407]],
  #[#[26, 26, 26, 384, 11, 11, 11, 385], #[26, 26, 26, 384, 11, 11, 11, 385], #[384, 386, 386, 389, 385, 399, 399, 390], #[384, 386, 386, 389, 385, 387, 399, 390], #[384, 386, 386, 389, 385, 399, 388, 390], #[389, 271, 271, 98, 390, 274, 274, 98], #[389, 271, 271, 98, 390, 274, 274, 98], #[26, 26, 26, 384, 11, 55, 56, 385], #[204, 75, 76, 391, 205, 79, 80, 392], #[384, 263, 386, 389, 440, 398, 399, 390], #[443, 419, 462, 389, 444, 422, 463, 397], #[384, 386, 311, 389, 414, 399, 415, 390], #[418, 464, 420, 389, 421, 465, 423, 397], #[389, 271, 271, 98, 397, 274, 274, 98], #[384, 263, 386, 389, 385, 398, 399, 390], #[384, 386, 386, 389, 385, 399, 399, 390]],
  #[#[26, 26, 26, 384, 11, 11, 56, 385], #[183, 26, 76, 400, 227, 116, 117, 401], #[418, 464, 420, 389, 421, 466, 423, 397], #[389, 271, 271, 98, 403, 274, 274, 98], #[26, 230, 26, 26, 11, 234, 116, 11], #[26, 230, 26, 26, 11, 234, 56, 11], #[231, 229, 230, 231, 235, 233, 405, 235], #[382, 229, 410, 406, 411, 279, 412, 407], #[26, 230, 292, 26, 91, 234, 296, 291], #[96, 348, 370, 301, 371, 351, 373, 374], #[183, 230, 76, 114, 184, 404, 117, 118], #[382, 229, 276, 406, 411, 279, 280, 407], #[197, 408, 199, 158, 200, 409, 202, 203], #[294, 292, 293, 307, 360, 296, 297, 309], #[26, 26, 26, 384, 91, 11, 11, 385], #[384, 386, 311, 389, 385, 399, 415, 390]],
  #[#[155, 292, 293, 307, 295, 431, 297, 309], #[321, 436, 293, 323, 324, 438, 326, 327], #[96, 30, 25, 384, 97, 90, 82, 467], #[384, 263, 386, 389, 414, 398, 399, 390], #[384, 386, 311, 389, 440, 399, 415, 390], #[211, 93, 85, 468, 212, 95, 87, 469], #[418, 419, 462, 389, 421, 422, 463, 397], #[443, 464, 420, 389, 444, 465, 423, 397], #[294, 292, 293, 294, 298, 308, 297, 298], #[424, 322, 293, 432, 425, 325, 326, 433], #[26, 26, 26, 384, 11, 55, 11, 385], #[181, 75, 26, 426, 222, 108, 109, 427], #[443, 419, 462, 389, 444, 422, 470, 397], #[389, 271, 271, 98, 429, 274, 274, 98], #[26, 26, 292, 26, 11, 109, 296, 11], #[26, 26, 292, 26, 11, 55, 296, 11]],
  #[#[294, 292, 293, 294, 298, 431, 297, 298], #[424, 436, 293, 432, 437, 438, 326, 433], #[26, 230, 292, 26, 83, 234, 296, 228], #[88, 348, 370, 240, 350, 351, 373, 353], #[181, 75, 292, 106, 182, 108, 430, 110], #[424, 322, 293, 432, 437, 325, 326, 433], #[190, 191, 434, 128, 193, 194, 435, 196], #[231, 229, 230, 258, 339, 233, 234, 260], #[26, 26, 26, 384, 83, 11, 11, 385], #[125, 229, 230, 258, 232, 233, 405, 260], #[275, 229, 410, 277, 278, 279, 412, 281], #[88, 30, 25, 384, 89, 90, 82, 467], #[211, 93, 85, 468, 212, 95, 87, 469], #[275, 229, 410, 406, 278, 279, 412, 471], #[98, 100, 229, 98, 98, 100, 446, 98], #[26, 230, 26, 26, 91, 234, 11, 11]],
  #[#[96, 447, 25, 26, 97, 448, 28, 7], #[39, 122, 41, 53, 39, 123, 50, 54], #[39, 122, 150, 53, 39, 123, 151, 152], #[39, 135, 165, 166, 57, 138, 168, 169], #[74, 75, 76, 77, 78, 79, 80, 189], #[204, 185, 186, 391, 205, 187, 188, 392], #[321, 436, 293, 432, 324, 438, 326, 472], #[26, 26, 292, 26, 83, 11, 296, 11], #[88, 30, 455, 26, 89, 33, 456, 7], #[98, 293, 100, 98, 98, 457, 100, 98], #[39, 41, 150, 53, 39, 45, 151, 54], #[39, 122, 150, 53, 39, 123, 151, 124], #[39, 135, 165, 137, 57, 138, 168, 140], #[204, 185, 186, 77, 461, 187, 188, 189], #[384, 386, 386, 389, 440, 399, 399, 390], #[443, 464, 462, 389, 444, 465, 463, 397]],
  #[#[384, 386, 386, 389, 414, 399, 399, 390], #[418, 464, 462, 389, 421, 465, 463, 397], #[418, 464, 462, 389, 421, 466, 463, 397], #[26, 26, 26, 384, 7, 11, 11, 385], #[53, 26, 26, 384, 54, 55, 56, 385], #[74, 75, 76, 391, 78, 79, 80, 392], #[443, 464, 462, 389, 444, 465, 470, 397], #[382, 229, 410, 406, 411, 279, 412, 471], #[424, 436, 293, 432, 437, 438, 326, 472]]]

abbrev Index := Fin 473

def window (i : Index) : Local := ((windows[i.val / 16]?.getD #[])[i.val % 16]?).getD default

def link (i : Index) (t x y : Bool) : Index :=
  ⟨((((links[i.val / 16]?.getD #[])[i.val % 16]?.getD #[])[code t x y]?).getD 0) % 473,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certificate : ∀ i : Index, valid (window i) ∧
    ∀ t x y : Bool, window (link i t x y) = descend (window i) t x y := by
  decide +kernel

lemma at_origin : position 0 0 0 0 = window 0 := by decide

lemma decomposes (n : ℕ) : digit (n / 2) (n % 2 == 1) = n := by
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [digit, h] <;> omega

lemma covered (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∃ i, position w t x y = window i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t = 0 := by omega
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨0, at_origin⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i, hi⟩ := ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)
    refine ⟨link i (t % 2 == 1) (x % 2 == 1) (y % 2 == 1), ?_⟩
    have h := position_digit w (t / 2) (x / 2) (y / 2) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)
    rw [decomposes, decomposes, decomposes, hi, ← (certificate i).2] at h
    exact h

lemma address_stable (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    address (w + 1) t x y = address w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t = 0 := by omega
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (address (w + 1) (t / 2) (x / 2) (y / 2)) _ _ _ = go (address w _ _ _) _ _ _
    rw [ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)]

lemma address_wider (w u t x y : ℕ) (hu : w ≤ u) (ht : t < 2 ^ w) (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) : address u t x y = address w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) hu
    rw [address_stable u t x y (by omega) (by omega) (by omega), ih]

def value (t x y : ℕ) := lit (address (t + x + y + 1) t x y)

lemma at_width (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    value t x y = lit (address w t x y) := by
  unfold value
  by_cases h : w ≤ t + x + y + 1
  · rw [address_wider w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t + x + y + 1)
    rw [address_wider (t + x + y + 1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma natural_law (r t x y : ℕ) (hr : r = 131) :
    (t = 0 → value t x y = decide (x = 0 ∧ y = 0)) ∧
    value (t + 1) x y = localRule r (value t x y) (value t (prev x) y) (value t (x + 1) y)
      (value t x (prev y)) (value t x (y + 1)) := by
  let w := t + x + y + 2
  have hw : t + x + y + 2 < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := covered w t x y (by omega) (by omega) (by omega)
  have h := (certificate i).1
  rw [← hi] at h
  simp only [valid, position] at h
  have hpow : t + x + y + 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x + 1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y + 1 := by unfold prev; split <;> omega
  rw [at_width (w + 1) t x y (by omega) (by omega) (by omega),
    at_width (w + 1) (t + 1) x y (by omega) (by omega) (by omega),
    at_width (w + 1) t (prev x) y (by omega) (by omega) (by omega),
    at_width (w + 1) t (x + 1) y (by omega) (by omega) (by omega),
    at_width (w + 1) t x (prev y) (by omega) (by omega) (by omega),
    at_width (w + 1) t x (y + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · subst hr; exact h.2

def plane (t : ℕ) (x y : ℤ) := value t x.natAbs y.natAbs

lemma plane_zero (x y : ℤ) : plane 0 x y = decide (x = 0 ∧ y = 0) := by
  simpa [plane] using (natural_law 131 0 x.natAbs y.natAbs (rfl : 131 = 131)).1 rfl

lemma neighbors (x : ℤ) :
    ((x - 1).natAbs = prev x.natAbs ∧ (x + 1).natAbs = x.natAbs + 1) ∨
    ((x + 1).natAbs = prev x.natAbs ∧ (x - 1).natAbs = x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    unfold prev; split <;> omega

lemma plane_step (r t : ℕ) (x y : ℤ) (hr : r = 131) :
    plane (t + 1) x y = localRule r (plane t x y) (plane t (x - 1) y) (plane t (x + 1) y)
      (plane t x (y - 1)) (plane t x (y + 1)) := by
  unfold plane
  rw [(natural_law r t x.natAbs y.natAbs hr).2]
  unfold localRule
  rcases neighbors x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases neighbors y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> ac_rfl

def gridRows (t : ℕ) (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (j : ℕ) =>
    (List.range (2 * t + 1)).map fun (i : ℕ) => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)

def background (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => applyRule r (background r t) (background r t) (background r t)
      (background r t) (background r t)

lemma applyRule_eq_localRule (r : ℕ) (c n s w e : Bool) :
    applyRule r c n s w e = localRule r c w e n s := by
  unfold applyRule localRule; congr 1; omega

lemma outside (r t : ℕ) (hr : r = 131) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    plane t x y = background r t := by
  induction t generalizing x y with
  | zero => rw [plane_zero]; simp [background]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [plane_step r t x y hr, ih x y (by omega), ih (x - 1) y (by omega),
      ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rw [background]
    exact (applyRule_eq_localRule r _ _ _ _ _).symm

lemma getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma getCell_gridRows (t : ℕ) (bg : Bool) (f : ℤ → ℤ → Bool)
    (hout : ∀ u v : ℤ, u < -(t : ℤ) ∨ (t : ℤ) < u ∨ v < -(t : ℤ) ∨ (t : ℤ) < v → f u v = bg)
    (x y : ℤ) :
    getCell t (bg, gridRows t f) x y = f x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold gridRows
    rw [getD_map_range _ _ _ _ hiy, getD_map_range _ _ _ _ hix, hix_eq, hiy_eq]
  · symm; apply hout; omega

lemma flatMap_pure_map {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma stages (r t : ℕ) (hr : r = 131) :
    stageCfg r t = (background r t, gridRows t (plane t)) := by
  induction t with
  | zero =>
    simp [stageCfg, background, gridRows, plane_zero]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (background r t, gridRows t (plane t)) = plane t := by
      funext x y; exact getCell_gridRows t (background r t) (plane t) (outside r t hr) x y
    dsimp only [stepCfg]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [List.bind_eq_flatMap, List.pure_def, flatMap_pure_map, gridRows]
    apply List.map_congr_left; intro iy _
    apply List.map_congr_left; intro ix _
    rw [plane_step r t _ _ hr]
    exact applyRule_eq_localRule r _ _ _ _ _

lemma count_map_range (n : ℕ) (g : ℕ → Bool) :
    (((List.range n).map g).count true : ℤ) = ∑ i ∈ Finset.range n, ((g i).toNat : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil]
    push_cast
    rw [ih]
    cases g n <;> simp

lemma sum_map_range (n : ℕ) (g : ℕ → ℕ) :
    (Nat.cast (((List.range n).map g).sum) : ℤ) = ∑ i ∈ Finset.range n, (g i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

lemma sum_gridRows (t : ℕ) (f : ℤ → ℤ → Bool) :
    (Nat.cast (((gridRows t f).map fun row => row.count true).sum) : ℤ) =
      ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
        ((f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)).toNat : ℤ) := by
  unfold gridRows
  simp only [List.map_map, Function.comp_def]
  rw [sum_map_range]
  apply Finset.sum_congr rfl
  intro j _
  exact count_map_range (2 * t + 1) (fun i => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t))

lemma reflect_sum (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) =
      2 * (∑ i ∈ Finset.range (t + 1), f i) - f 0 := by
  rw [show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t + 1), f (((i : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.sum_range_reflect f (t + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i : ℤ) - ↑t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t + 1 + i : ℕ) : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range t, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t : ℤ) + 1 + i - ↑t = ↑(i + 1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def span (b : Bool) (n : ℕ) := if b then 2 ^ n else 1

def pick (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  pick v fun y => pick u fun x => f (go q true x y)

def total (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
    f (address n (2 ^ n - 1) i j)

def weight (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := total n u v weight

lemma paired (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma span_split (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (span b (n + 1)), f i =
      ∑ i ∈ Finset.range (span b n), pick b (fun bit => f (digit i bit)) := by
  cases b
  · simp [span, pick, digit]
  · simp only [span, ↓reduceIte, pick, digit, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, paired]

lemma total_step (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    total (n + 1) u v f = total n u v (mix u v f) := by
  have ht : 2 ^ (n + 1) - 1 = digit (2 ^ n - 1) true := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    simp [digit, pow_succ]; omega
  unfold total
  rw [span_split v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, pick, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    span_split u n, ht, address_digit]
  all_goals first | rfl | rw [Finset.sum_add_distrib]

lemma small_go : ∀ q : Fin 47, ∀ t x y : Bool, go q.val t x y < 47 := by decide +kernel

lemma small_address (w t x y : ℕ) : address w t x y < 47 := by
  induction w generalizing t x y with
  | zero => change 0 < 47; decide
  | succ w ih => exact small_go ⟨_, ih (t / 2) (x / 2) (y / 2)⟩ _ _ _

def iterate (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => weight
  | k + 1 => mix u v (iterate k u v)

def iterVec (k : ℕ) (u v : Bool) : List ℤ :=
  match k with
  | 0 => (List.range 47).map weight
  | k + 1 =>
    let prev := iterVec k u v
    (List.range 47).map (fun q => mix u v (fun s => prev.getD s 0) q)

lemma iterVec_eq (k : ℕ) (u v : Bool) :
    ∀ q < 47, (iterVec k u v).getD q 0 = iterate k u v q := by
  induction k with
  | zero =>
    intro q hq
    exact getD_map_range 47 weight q 0 hq
  | succ k ih =>
    intro q hq
    unfold iterVec iterate
    dsimp only
    rw [getD_map_range 47 _ q 0 hq]
    unfold mix
    congr 1; funext y; congr 1; funext x
    exact ih (go q true x y) (small_go ⟨q, hq⟩ true x y)

lemma shift_total (n k : ℕ) (u v : Bool) :
    count (n + k) u v = total n u v (iterate k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih, total_step]
    rfl

set_option maxHeartbeats 4000000 in
lemma iter_vec_rec : ∀ u v : Bool,
    let v1 := iterVec 1 u v
    let v2 := iterVec 2 u v
    let v3 := iterVec 3 u v
    let v4 := iterVec 4 u v
    ∀ q : Fin 47, v4.getD q.val 0 = 7 * v3.getD q.val 0 - 14 * v2.getD q.val 0 + 8 * v1.getD q.val 0 := by
  decide +kernel

lemma iter_rec (u v : Bool) (q : Fin 47) :
    iterate 4 u v q.val = 7 * iterate 3 u v q.val - 14 * iterate 2 u v q.val + 8 * iterate 1 u v q.val := by
  simpa only [iterVec_eq _ u v q.val q.isLt] using iter_vec_rec u v q

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n + 4) u v = 7 * count (n + 3) u v - 14 * count (n + 2) u v + 8 * count (n + 1) u v := by
  simp only [shift_total, total, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact iter_rec u v ⟨_, small_address n _ x y⟩

lemma reflect_square (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
      f (((i : ℤ) - ↑t).natAbs) (((j : ℤ) - ↑t).natAbs) =
    4 * (∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1), f i j) -
      2 * (∑ j ∈ Finset.range (t + 1), f 0 j) - 2 * (∑ i ∈ Finset.range (t + 1), f i 0) + f 0 0 := by
  rw [reflect_sum t (fun y => ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) y)]
  have inner (y : ℕ) := reflect_sum t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma count_eq (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
      ((value (2 ^ n - 1) i j).toNat : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold count total weight
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : span b n ≤ 2 ^ n := by cases b <;> simp [span, Nat.one_le_two_pow]
  rw [at_width n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma count_eq_iterVec (k : ℕ) (u v : Bool) :
    count k u v = (iterVec k u v).getD 0 0 := by
  have h := shift_total 0 k u v
  rw [Nat.zero_add] at h
  rw [h]
  have su : span u 0 = 1 := by cases u <;> rfl
  have sv : span v 0 = 1 := by cases v <;> rfl
  unfold total
  rw [su, sv]
  simp only [Finset.sum_range_one, address]
  exact (iterVec_eq k u v 0 (by decide)).symm

lemma sampled_eq (n r : ℕ) (hr : r = 131) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * count n true true - 2 * count n false true - 2 * count n true false + count n false false := by
  have h : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold countOn
  rw [stages r _ hr]
  dsimp only
  rw [sum_gridRows]
  unfold plane
  rw [reflect_square (2 ^ n - 1) (fun i j => ((value (2 ^ n - 1) i j).toNat : ℤ))]
  simp only [count_eq, span, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2 : ℕ) ^ n - 1 + 1 = 2 ^ n by omega]

lemma sampled_fast (n r : ℕ) (hr : r = 131) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * (iterVec n true true).getD 0 0 - 2 * (iterVec n false true).getD 0 0 -
      2 * (iterVec n true false).getD 0 0 + (iterVec n false false).getD 0 0 := by
  rw [sampled_eq n r hr]
  simp only [count_eq_iterVec]

end Scale131


section Proof_a273676

lemma a_rec833 (n : ℕ) : (a (n + 5) : ℤ) = 7 * a (n + 4) - 14 * a (n + 3) + 8 * a (n + 2) := by
  simp only [a, Scale833.sampled_eq _ 833 (Or.inl rfl), Scale833.count_rec n]
  ring

lemma a_init833 : (a 2 : ℤ) = 33 ∧ (a 3 : ℤ) = 161 ∧ (a 4 : ℤ) = 705 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a, Scale833.sampled_fast 2 833 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale833.sampled_fast 3 833 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale833.sampled_fast 4 833 (Or.inl rfl)]; decide +kernel

lemma closed_a_aux (F : ℕ → ℤ)
    (v2 : F 2 = 33) (v3 : F 3 = 161) (v4 : F 4 = 705)
    (hrec : ∀ k, F (k + 5) = 7 * F (k + 4) - 14 * F (k + 3) + 8 * F (k + 2))
    (n : ℕ) (hn : 1 < n) : F n = 3 * 4 ^ n - 4 * 2 ^ n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> norm_num [v2, v3, v4]
    · let k := n - 5
      have hk : n = k + 5 := by dsimp [k]; omega
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      have h3 := ih (k + 4) (by omega) (by omega)
      rw [hk, hrec k, h1, h2, h3]
      simp only [pow_add]
      ring

lemma closed_a (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 3 * 4 ^ n - 4 * 2 ^ n + 1 :=
  closed_a_aux (fun m => (a m : ℤ)) a_init833.1 a_init833.2.1 a_init833.2.2 a_rec833 n hn

lemma a_rec131 (n : ℕ) :
    (a270222 (n + 4) : ℤ) = 7 * a270222 (n + 3) - 14 * a270222 (n + 2) + 8 * a270222 (n + 1) := by
  simp only [a270222, Scale131.sampled_eq _ 131 rfl, Scale131.count_rec n]
  ring

lemma a_init131 : (a270222 2 : ℤ) = 33 ∧ (a270222 3 : ℤ) = 161 ∧ (a270222 4 : ℤ) = 705 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a270222, Scale131.sampled_fast 2 131 rfl]; decide +kernel
  · rw [a270222, Scale131.sampled_fast 3 131 rfl]; decide +kernel
  · rw [a270222, Scale131.sampled_fast 4 131 rfl]; decide +kernel

lemma closed_131_aux (F : ℕ → ℤ)
    (v2 : F 2 = 33) (v3 : F 3 = 161) (v4 : F 4 = 705)
    (hrec : ∀ k, F (k + 4) = 7 * F (k + 3) - 14 * F (k + 2) + 8 * F (k + 1))
    (n : ℕ) (hn : 1 < n) : F n = 3 * 4 ^ n - 4 * 2 ^ n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> norm_num [v2, v3, v4]
    · let k := n - 4
      have hk : n = k + 4 := by dsimp [k]; omega
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      have h3 := ih (k + 3) (by omega) (by omega)
      rw [hk, hrec k, h1, h2, h3]
      simp only [pow_add]
      ring

lemma closed_131 (n : ℕ) (hn : 1 < n) : (a270222 n : ℤ) = 3 * 4 ^ n - 4 * 2 ^ n + 1 :=
  closed_131_aux (fun m => (a270222 m : ℤ)) a_init131.1 a_init131.2.1 a_init131.2.2 a_rec131 n hn

end Proof_a273676


lemma interval_range (t : ℕ) (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Icc (-(t:ℤ)) t, f x =
      ∑ i ∈ Finset.range (2*t+1), f ((i:ℤ)-t) := by
  apply Finset.sum_bij' (fun (x : ℤ) _ => (x+t).toNat) (fun (i : ℕ) _ => (i:ℤ)-t)
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    apply Finset.mem_range.mpr
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro i hi
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    congr 1
    omega

lemma count_sum (r t : ℕ) :
    (OMA.S_oeis_a273676.count r t : ℤ) = ∑ j ∈ Finset.range (2*t+1),
      ∑ i ∈ Finset.range (2*t+1),
        ((OMA.S_oeis_a273676.state r t ((i:ℤ)-t) ((j:ℤ)-t)).toNat : ℤ) := by
  unfold OMA.S_oeis_a273676.count
  rw [Finset.card_filter, Finset.sum_product_right]
  push_cast
  rw [interval_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [interval_range]
  apply Finset.sum_congr rfl
  intro i _
  cases OMA.S_oeis_a273676.state r t ((i:ℤ)-t) ((j:ℤ)-t) <;> simp

lemma state_plane833 (r t : ℕ) (hr : r = 833 ∨ r = 849) (x y : ℤ) :
    OMA.S_oeis_a273676.state r t x y = Scale833.plane t x y := by
  induction t generalizing x y with
  | zero => rw [Scale833.plane_zero]; rfl
  | succ t ih =>
    rw [Scale833.plane_step r t x y hr]
    simp only [OMA.S_oeis_a273676.state, Scale833.localRule, ih]

lemma count_eq833 (r t : ℕ) (hr : r = 833 ∨ r = 849) :
    OMA.S_oeis_a273676.count r t = countOn r t := by
  apply Int.ofNat.inj
  change (OMA.S_oeis_a273676.count r t : ℤ) = (countOn r t : ℤ)
  unfold countOn
  rw [Scale833.stages r t hr]
  rw [count_sum, Scale833.sum_gridRows]
  simp only [state_plane833 r t hr]

lemma state_plane131 (r t : ℕ) (hr : r = 131) (x y : ℤ) :
    OMA.S_oeis_a273676.state r t x y = Scale131.plane t x y := by
  induction t generalizing x y with
  | zero => rw [Scale131.plane_zero]; rfl
  | succ t ih =>
    rw [Scale131.plane_step r t x y hr]
    simp only [OMA.S_oeis_a273676.state, Scale131.localRule, ih]

lemma count_eq131 (r t : ℕ) (hr : r = 131) :
    OMA.S_oeis_a273676.count r t = countOn r t := by
  apply Int.ofNat.inj
  change (OMA.S_oeis_a273676.count r t : ℤ) = (countOn r t : ℤ)
  unfold countOn
  rw [Scale131.stages r t hr]
  rw [count_sum, Scale131.sum_gridRows]
  simp only [state_plane131 r t hr]

lemma series : PowerSeries.mk (fun n => (a n : ℤ)) *
    ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
    1 - 3 * PowerSeries.X + 19 * PowerSeries.X ^ 2 - 22 * PowerSeries.X ^ 3 +
      8 * PowerSeries.X ^ 4 := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  let X : PowerSeries ℤ := PowerSeries.X
  change F * ((1-X)*(1-2*X)*(1-4*X)) = _
  have h : F * ((1-X)*(1-2*X)*(1-4*X)) =
      F - (7:ℤ) • (F*X^1) + (14:ℤ) • (F*X^2) - (8:ℤ) • (F*X^3) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have p : (1 - 3*X + 19*X^2 - 22*X^3 + 8*X^4 : PowerSeries ℤ) =
      X^0 - (3:ℤ) • X^1 + (19:ℤ) • X^2 - (22:ℤ) • X^3 + (8:ℤ) • X^4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [h, p]
  ext n
  simp only [X, map_add, map_sub, map_zsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]
  simp only [zsmul_eq_mul]
  by_cases hn : n < 5
  · have h0 : (a 0 : ℤ) = 1 := by decide
    have h1 : (a 1 : ℤ) = 4 := by decide
    rcases a_init833 with ⟨h2,h3,h4⟩
    generalize a = g at h0 h1 h2 h3 h4 ⊢
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
    simp
    linarith [a_rec833 m]

end Adapt273676

theorem OMA.solution : type_of% @OMA.S_oeis_a273676.main := by
  unfold OMA.S_oeis_a273676.a
  simp only [Adapt273676.count_eq833 833 _ (Or.inl rfl),
    Adapt273676.count_eq833 849 _ (Or.inr rfl), Adapt273676.count_eq131 131 _ rfl]
  refine ⟨?_, ?_, Adapt273676.closed_a, ?_, Adapt273676.series⟩
  · intro n
    apply Int.ofNat.inj
    exact (Adapt273676.Scale833.sampled_eq n 849 (Or.inr rfl)).trans
      (Adapt273676.Scale833.sampled_eq n 833 (Or.inl rfl)).symm
  · intro n hn
    apply Int.ofNat.inj
    exact (Adapt273676.closed_a n hn).trans (Adapt273676.closed_131 n hn).symm
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
    exact_mod_cast Adapt273676.a_rec833 m
