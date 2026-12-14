import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

/-! Universal containment for Brandt-Brinkmann-Harmuth templates (Erdos 1182 small values).
Each template gets a vertex-extension certificate in the format of `BBHFinite.covers` (R2 reduction).
Every parent graph is checked for all 2^k neighbourhoods at once with bit masks (`E1182BP.ok`,
proved sound by `E1182BP.sound`): computed masks for the first two cases, packed candidate
placements for the third and packed isomorphisms for the fourth. -/

/-! ## Bit-parallel extension checks

A mask over the `2^k` neighbourhoods `s < 2^k` is a natural number whose bit `s` records a property of `s`.
`ind k t` has bit `s` equal to bit `t` of `s`; Boolean combinations of these masks then decide a property
for every neighbourhood at once. -/

namespace E1182BP

def full (k : ℕ) : ℕ := 2 ^ (2 ^ k) - 1

theorem testBit_full (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  simp [full, Nat.testBit_two_pow_sub_one]

def ind : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => if t = k then full k <<< 2 ^ k else ind k t ||| (ind k t <<< 2 ^ k)

theorem ind_lt : ∀ k t, ind k t < 2 ^ (2 ^ k)
  | 0, t => by simp [ind]
  | k + 1, t => by
    have ih := ind_lt k t
    have hp : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [pow_succ, pow_mul, sq]
    unfold ind
    split
    · rw [Nat.shiftLeft_eq, hp]
      have : full k < 2 ^ (2 ^ k) := by unfold full; have := Nat.one_le_two_pow (n := 2 ^ k); omega
      exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
    · have hle : 2 ^ 2 ^ k ≤ 2 ^ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : ind k t <<< 2 ^ k < 2 ^ 2 ^ (k + 1) := by
        rw [Nat.shiftLeft_eq, hp]
        exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
      exact Nat.or_lt_two_pow (lt_of_lt_of_le ih hle) h2

theorem testBit_ind : ∀ k t s, s < 2 ^ k → t < k → (ind k t).testBit s = s.testBit t
  | 0, t, s, _, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, t, s, hs, ht => by
    unfold ind
    by_cases hlow : s < 2 ^ k
    · split
      · subst t
        rw [Nat.testBit_shiftLeft]
        simp only [ge_iff_le]
        have : ¬ 2 ^ k ≤ s := by omega
        simp only [this, decide_false, Bool.false_and]
        exact (Nat.testBit_lt_two_pow hlow).symm
      · rename_i htk
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_ind k t s hlow (by omega)]
        have : ¬ 2 ^ k ≤ s := by omega
        simp [this]
    · have hge : 2 ^ k ≤ s := by omega
      obtain ⟨r, rfl⟩ : ∃ r, s = 2 ^ k + r := ⟨s - 2 ^ k, by omega⟩
      have hr : r < 2 ^ k := by rw [pow_succ] at hs; omega
      split
      · subst t
        rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_add_eq]
        simp [testBit_full, hr, Nat.testBit_lt_two_pow hr]
      · rename_i htk
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_add_gt (by omega)]
        have h1 : (ind k t).testBit (2 ^ k + r) = false := by
          apply Nat.testBit_lt_two_pow
          calc ind k t < 2 ^ 2 ^ k := ind_lt k t
            _ ≤ 2 ^ (2 ^ k + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [h1, testBit_ind k t r hr (by omega)]

/-- Edge `i j` of the graph coded by `p` (triangular bit positions). -/
def edge (p i j : ℕ) : Bool := i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

/-- Adjacency in the extension by `s`: vertex `0` is new and adjacent to `s`; old vertex `i` is `i+1`;
old edges inside `s` are removed. -/
def ebit (p s x y : ℕ) : Bool :=
  if x = y then false else if x = 0 then s.testBit (y - 1) else if y = 0 then s.testBit (x - 1)
  else edge p (x - 1) (y - 1) && !(s.testBit (x - 1) && s.testBit (y - 1))

/-- The mask of `ebit p s x y` over all `s`. -/
def adjE (p k x y : ℕ) : ℕ :=
  if x = y then 0 else if x = 0 then ind k (y - 1) else if y = 0 then ind k (x - 1)
  else if edge p (x - 1) (y - 1) then full k ^^^ (ind k (x - 1) &&& ind k (y - 1)) else 0

theorem testBit_adjE (p k x y s : ℕ) (hs : s < 2 ^ k) (hx : x ≤ k) (hy : y ≤ k) :
    (adjE p k x y).testBit s = ebit p s x y := by
  unfold adjE ebit
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hx0 : x = 0
  · subst hx0
    have hy1 : y - 1 < k := by omega
    simp [hxy, testBit_ind k (y - 1) s hs hy1]
  by_cases hy0 : y = 0
  · subst hy0
    have hx1 : x - 1 < k := by omega
    simp [hxy, hx0, testBit_ind k (x - 1) s hs hx1]
  have hx1 : x - 1 < k := by omega
  have hy1 : y - 1 < k := by omega
  simp only [hxy, hx0, hy0, if_false]
  cases he : edge p (x - 1) (y - 1)
  · simp
  · simp [Nat.testBit_xor, Nat.testBit_and, testBit_full, hs, testBit_ind k _ s hs hx1,
      testBit_ind k _ s hs hy1]

theorem testBit_foldr_or {α : Type*} (l : List α) (f : α → ℕ) (s : ℕ) :
    (l.foldr (fun a acc => f a ||| acc) 0).testBit s = true ↔ ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

theorem testBit_foldr_and {α : Type*} (l : List α) (f : α → ℕ) (s m : ℕ) :
    (l.foldr (fun a acc => f a &&& acc) m).testBit s = true ↔
      (∀ a ∈ l, (f a).testBit s = true) ∧ m.testBit s = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_and, ih, and_assoc]

/-- Case 0: some old vertex `v` outside `s` with no neighbour in `s`. -/
def c0 (p k : ℕ) : ℕ :=
  (List.range k).foldr (fun v acc =>
    (full k ^^^ (ind k v ||| (List.range k).foldr (fun u a => (if edge p u v then ind k u else 0) ||| a) 0))
      ||| acc) 0

/-- Case 1: two distinct non-adjacent vertices with no common neighbour. -/
def c1pair (p k x y : ℕ) : ℕ :=
  if x < y ∧ y ≤ k then (full k ^^^ adjE p k x y) &&&
    (List.range (k + 1)).foldr (fun z a => (full k ^^^ (adjE p k x z &&& adjE p k y z)) &&& a) (full k)
  else 0

/-- Case 1 over the supplied pairs. -/
def c1 (p k : ℕ) (ps : List (ℕ × ℕ)) : ℕ := ps.foldr (fun e a => c1pair p k e.1 e.2 ||| a) 0

/-- Case 2: the candidate placement `f` (template vertex `i` to `f[i]`) avoids every extension edge on the
template edges `es`. -/
def c2one (p k : ℕ) (es : List (ℕ × ℕ)) (f : List ℕ) : ℕ :=
  es.foldr (fun e a => (full k ^^^ adjE p k (f.getD e.1 0) (f.getD e.2 0)) &&& a) (full k)

def okPlace (k n : ℕ) (f : List ℕ) : Bool := f.length == n && f.Nodup && f.all (· < k + 1)

def c2 (p k n : ℕ) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) : ℕ :=
  fs.foldr (fun f a => (if okPlace k n f then c2one p k es f else 0) ||| a) 0




/-! ### Fast isomorphism check: adjacency matrices packed in one number -/

def prow (p k i : ℕ) : ℕ := (List.range k).foldr (fun j a => (if edge p i j then 2 ^ j else 0) ||| a) 0

theorem testBit_prow (p k i j : ℕ) : (prow p k i).testBit j = (decide (j < k) && edge p i j) := by
  unfold prow
  cases h : (decide (j < k) && edge p i j)
  · rw [Bool.eq_false_iff]; intro hb
    obtain ⟨j', hj', hb'⟩ := (testBit_foldr_or _ _ _).mp hb
    by_cases he : edge p i j' = true
    · simp only [he, if_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      subst hb'; simp [List.mem_range.mp hj', he] at h
    · simp [he] at hb'
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (testBit_foldr_or _ _ _).mpr ⟨j, List.mem_range.mpr h.1, by simp [h.2]⟩

/-- Row `x` of the extension by `s`, as a bitmask over vertices `0..k`. -/
def erow (p k s x : ℕ) : ℕ :=
  if x = 0 then (s % 2 ^ k) <<< 1 else
    if s.testBit (x - 1) then ((prow p k (x - 1) ^^^ (prow p k (x - 1) &&& s)) <<< 1) ||| 1
    else prow p k (x - 1) <<< 1

theorem testBit_erow (p k s x y : ℕ) (hx : x ≤ k) (hy : y ≤ k) :
    (erow p k s x).testBit y = ebit p s x y := by
  unfold erow ebit
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; simp [Nat.testBit_shiftLeft]
    · have h1 : y - 1 < k := by omega
      simp [Nat.testBit_shiftLeft, hy0, Nat.testBit_mod_two_pow, h1, show 1 ≤ y by omega, Ne.symm hy0]
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hs : s.testBit (x - 1) <;> simp [hx0, hs, Nat.testBit_shiftLeft]
  have hy1 : y - 1 < k := by omega
  have h1y : (1 : ℕ).testBit y = false := by
    have h : (2 ^ 0 : ℕ).testBit y = decide (0 = y) := Nat.testBit_two_pow
    simpa [show (0 : ℕ) ≠ y by omega] using h
  by_cases hs : s.testBit (x - 1)
  · simp only [hx0, if_false, hs, if_true, hy0]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_and, testBit_prow, h1y]
    by_cases hxy : x = y
    · subst hxy; simp [edge, show 1 ≤ x by omega]
    · simp [hxy, show 1 ≤ y by omega, hy1, hs]
      cases edge p (x - 1) (y - 1) <;> cases s.testBit (y - 1) <;> simp
  · have hs' : s.testBit (x - 1) = false := by simpa using hs
    simp only [hx0, if_false, hs', hy0, Bool.false_eq_true]
    rw [Nat.testBit_shiftLeft, testBit_prow]
    by_cases hxy : x = y
    · subst hxy; simp [edge, show 1 ≤ x by omega]
    · simp [hxy, show 1 ≤ y by omega, hy1]

/-- Rows `F x` (low `m` bits) placed at row `h x` of an `m`-column matrix. -/
def rowsum (m : ℕ) (F h : ℕ → ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun x a => ((F x % 2 ^ m) <<< (m * h x)) ||| a) 0

theorem testBit_row_term (m : ℕ) (z r y c : ℕ) (hy : y < m) :
    ((z % 2 ^ m) <<< (m * r)).testBit (m * c + y) = (decide (r = c) && z.testBit y) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hrc : r = c
  · subst hrc; simp [Nat.testBit_mod_two_pow, hy]
  · simp only [hrc, decide_false, Bool.false_and]
    rcases Nat.lt_or_gt_of_ne hrc with h | h
    · have : m * r + m ≤ m * c := by
        have := Nat.mul_le_mul_left m (show r + 1 ≤ c by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
      simp [Nat.testBit_mod_two_pow, show ¬ (m * c + y - m * r < m) by omega]
    · have : m * c + m ≤ m * r := by
        have := Nat.mul_le_mul_left m (show c + 1 ≤ r by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
      simp [show ¬ (m * r ≤ m * c + y) by omega]

theorem testBit_rowsum (m : ℕ) (F h : ℕ → ℕ) (l : List ℕ) (y c : ℕ) (hy : y < m) :
    (rowsum m F h l).testBit (m * c + y) = true ↔ ∃ x ∈ l, h x = c ∧ (F x).testBit y = true := by
  unfold rowsum
  rw [testBit_foldr_or]
  simp only [testBit_row_term m _ _ _ _ hy, Bool.and_eq_true, decide_eq_true_eq]

/-- Column mask: bits `m * x + y` for `x < m`. -/
def colm (m y : ℕ) : ℕ := (List.range m).foldr (fun x a => 2 ^ (m * x + y) ||| a) 0

theorem testBit_colm (m y q : ℕ) : (colm m y).testBit q = true ↔ ∃ x < m, q = m * x + y := by
  unfold colm
  rw [testBit_foldr_or]
  simp only [List.mem_range, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

def mv (z a b : ℕ) : ℕ := if a ≤ b then z <<< (b - a) else z >>> (a - b)

theorem div_mod_eq {m x c x' c' : ℕ} (hc : c < m) (hc' : c' < m) (e : m * x + c = m * x' + c') :
    x = x' ∧ c = c' := by
  have hm : 0 < m := by omega
  have h1 := congrArg (· / m) e
  have h2 := congrArg (· % m) e
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc', Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h1 h2
  exact ⟨h1, h2⟩

theorem testBit_mvcol (m M y g x c : ℕ) (hx : x < m) (hy : y < m) (hg : g < m) (hc : c < m) :
    (mv (M &&& colm m y) y g).testBit (m * x + c) = true ↔ c = g ∧ M.testBit (m * x + y) = true := by
  have key : ∀ q, (M &&& colm m y).testBit q = true ↔ M.testBit q = true ∧ ∃ x' < m, q = m * x' + y := by
    intro q; rw [Nat.testBit_and, Bool.and_eq_true, testBit_colm]
  unfold mv
  split
  · rename_i hle
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, key]
    constructor
    · rintro ⟨hge, hM, x', hx', e⟩
      have e2 : m * x + c = m * x' + g := by omega
      obtain ⟨rfl, rfl⟩ := div_mod_eq hc hg e2
      refine ⟨rfl, ?_⟩
      have : m * x + c - (c - y) = m * x + y := by omega
      rwa [this] at hM
    · rintro ⟨rfl, hM⟩
      have : m * x + c - (c - y) = m * x + y := by omega
      exact ⟨by omega, by rw [this]; exact hM, x, hx, by omega⟩
  · rename_i hlt
    rw [Nat.testBit_shiftRight, key]
    constructor
    · rintro ⟨hM, x', hx', e⟩
      have e2 : m * x + c = m * x' + g := by omega
      obtain ⟨rfl, rfl⟩ := div_mod_eq hc hg e2
      refine ⟨rfl, ?_⟩
      have : y - c + (m * x + c) = m * x + y := by omega
      rwa [this] at hM
    · rintro ⟨rfl, hM⟩
      have : y - c + (m * x + c) = m * x + y := by omega
      exact ⟨by rw [this]; exact hM, x, hx, by omega⟩

/-- Permute the columns, then the rows, of an `m × m` matrix by `gg`. -/
def perm2 (m : ℕ) (gg : ℕ → ℕ) (M : ℕ) : ℕ :=
  let M1 := (List.range m).foldr (fun y a => mv (M &&& colm m y) y (gg y) ||| a) 0
  rowsum m (fun x => M1 >>> (m * x)) gg (List.range m)

theorem testBit_perm2 (m : ℕ) (gg : ℕ → ℕ) (M : ℕ) (hb : ∀ x < m, gg x < m)
    (hi : ∀ x < m, ∀ y < m, gg x = gg y → x = y) (x y : ℕ) (hx : x < m) (hy : y < m) :
    (perm2 m gg M).testBit (m * gg x + gg y) = M.testBit (m * x + y) := by
  apply Bool.eq_iff_iff.mpr
  unfold perm2
  simp only
  rw [testBit_rowsum m _ _ _ _ _ (hb y hy)]
  constructor
  · rintro ⟨x', hx', e, hbit⟩
    have hx'm := List.mem_range.mp hx'
    obtain rfl := hi x' hx'm x hx e
    rw [Nat.testBit_shiftRight, testBit_foldr_or] at hbit
    obtain ⟨y', hy', hbit⟩ := hbit
    have hy'm := List.mem_range.mp hy'
    rw [testBit_mvcol m M y' (gg y') x' (gg y) hx hy'm (hb y' hy'm) (hb y hy)] at hbit
    obtain ⟨e', hM⟩ := hbit
    obtain rfl := hi y hy y' hy'm e'
    exact hM
  · intro hM
    refine ⟨x, List.mem_range.mpr hx, rfl, ?_⟩
    rw [Nat.testBit_shiftRight, testBit_foldr_or]
    exact ⟨y, List.mem_range.mpr hy, (testBit_mvcol m M y (gg y) x (gg y) hx hy (hb y hy) (hb y hy)).mpr ⟨rfl, hM⟩⟩

def emat (p k s : ℕ) : ℕ := rowsum (k + 1) (erow p k s) id (List.range (k + 1))
def bmat (b m : ℕ) : ℕ := rowsum m (prow b m) id (List.range m)
def dig (c x : ℕ) : ℕ := (c >>> (4 * x)) % 16

/-- `c` packs a permutation of `0..k` that maps the extension by `s` onto `b`. -/
def iso3 (p s b k c : ℕ) : Bool :=
  (List.range (k + 1)).foldr (fun x a => 2 ^ dig c x ||| a) 0 == 2 ^ (k + 1) - 1 &&
  perm2 (k + 1) (dig c) (emat p k s) == bmat b (k + 1)

theorem iso3_sound {p s b k c : ℕ} (hs : s < 2 ^ k) (h : iso3 p s b k c = true) :
    (∀ x < k + 1, dig c x < k + 1) ∧ (∀ x < k + 1, ∀ y < k + 1, dig c x = dig c y → x = y) ∧
    ∀ x < k + 1, ∀ y < k + 1, ebit p s x y = edge b (dig c x) (dig c y) := by
  unfold iso3 at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hmask, hperm⟩ := h
  have hmb : ∀ q, ((List.range (k + 1)).foldr (fun x a => 2 ^ dig c x ||| a) 0).testBit q = true ↔ q < k + 1 := by
    intro q; rw [hmask, Nat.testBit_two_pow_sub_one]; simp
  have hb : ∀ x < k + 1, dig c x < k + 1 := by
    intro x hx
    apply (hmb _).mp
    rw [testBit_foldr_or]
    exact ⟨x, List.mem_range.mpr hx, by simp⟩
  have hsurj : ∀ q < k + 1, ∃ x < k + 1, dig c x = q := by
    intro q hq
    obtain ⟨x, hx, hbit⟩ := (testBit_foldr_or _ _ _).mp ((hmb q).mpr hq)
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    exact ⟨x, List.mem_range.mp hx, hbit⟩
  have hi : ∀ x < k + 1, ∀ y < k + 1, dig c x = dig c y → x = y := by
    let f : Fin (k + 1) → Fin (k + 1) := fun x => ⟨dig c x.val, hb x.val x.isLt⟩
    have fs : Function.Surjective f := by
      intro q
      obtain ⟨x, hx, e⟩ := hsurj q.val q.isLt
      exact ⟨⟨x, hx⟩, Fin.ext e⟩
    have fi := Finite.injective_iff_surjective.mpr fs
    intro x hx y hy e
    have := @fi ⟨x, hx⟩ ⟨y, hy⟩ (Fin.ext e)
    exact congrArg Fin.val this
  refine ⟨hb, hi, fun x hx y hy => ?_⟩
  have h1 := congrArg (fun M => M.testBit ((k + 1) * dig c x + dig c y)) hperm
  rw [testBit_perm2 (k + 1) (dig c) _ hb hi x y hx hy] at h1
  have e1 : (emat p k s).testBit ((k + 1) * x + y) = ebit p s x y := by
    apply Bool.eq_iff_iff.mpr
    unfold emat
    rw [testBit_rowsum _ _ _ _ _ _ hy, ← testBit_erow p k s x y (by omega) (by omega)]
    constructor
    · rintro ⟨x', hx', e, hbit⟩; simp only [id] at e; subst e; exact hbit
    · intro hbit; exact ⟨x, List.mem_range.mpr hx, rfl, hbit⟩
  have e2 : (bmat b (k + 1)).testBit ((k + 1) * dig c x + dig c y) = edge b (dig c x) (dig c y) := by
    apply Bool.eq_iff_iff.mpr
    unfold bmat
    rw [testBit_rowsum _ _ _ _ _ _ (hb y hy)]
    constructor
    · rintro ⟨x', _, e, hbit⟩
      simp only [id] at e; subst e
      rw [testBit_prow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      exact hbit.2
    · intro hbit
      exact ⟨dig c x, List.mem_range.mpr (hb x hx), rfl, by rw [testBit_prow]; simp [hb y hy, hbit]⟩
  rw [← e1, ← e2, h1]

/-- Case 3: listed neighbourhoods `s` with an index into the next row and a packed permutation. -/
def c3 (p k : ℕ) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) : ℕ :=
  ents.foldr (fun e a =>
    (if e.1 < 2 ^ k && e.2.1 < B.length && iso3 p e.1 (B.getD e.2.1 0) k e.2.2 then 2 ^ e.1 else 0) ||| a) 0

def allc (p k n : ℕ) (ps : List (ℕ × ℕ)) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ)
    (ents : List (ℕ × ℕ × ℕ)) : ℕ :=
  c0 p k ||| c1 p k ps ||| c2 p k n es fs ||| c3 p k B ents

/-- Every neighbourhood `s` with `lo ≤ s < hi` is covered. -/
def okR (p k n : ℕ) (ps : List (ℕ × ℕ)) (es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ)
    (ents : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (allc p k n ps es fs B ents >>> lo) % 2 ^ (hi - lo) == 2 ^ (hi - lo) - 1

theorem edge_symm (p i j : ℕ) : edge p i j = edge p j i := by
  simp [edge, max_comm, min_comm, bne_comm]

theorem ebit_symm (p s x y : ℕ) : ebit p s x y = ebit p s y x := by
  unfold ebit
  by_cases hxy : x = y
  · simp [hxy]
  have hyx : ¬ y = x := fun h => hxy h.symm
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hxy, hyx, hx, hy, edge_symm p (x - 1), Bool.and_comm] <;> omega

theorem edge_iff (p i j : ℕ) :
    edge p i j = true ↔ (i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true) := by
  simp [edge]

/-- The soundness of `ok`: every neighbourhood falls under one of the four cases of `BBHFinite.covers`. -/
theorem sound_bit {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (s : Fin (2 ^ k))
    (ps : List (ℕ × ℕ)) (hX : (allc p k n ps es fs B ents).testBit s.val = true) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  intro edgeP S E
  have hs := s.isLt
  have hE : ∀ x y : Fin (k+1), E x y ↔ ebit p s.val x.val y.val = true := by
    intro x y
    simp only [E, S, edgeP]
    unfold ebit
    by_cases hxy : x.val = y.val
    · have := Fin.ext hxy
      subst this
      by_cases hx : x.val = 0 <;> simp [hx]
    by_cases hx : x.val = 0
    · have : y.val ≠ 0 := by omega
      simp [hx, hxy, this]
      intro _ h; exact this h.symm
    by_cases hy : y.val = 0
    · simp [hx, hy, hxy]
    have hne : x.val - 1 ≠ y.val - 1 := by omega
    simp only [hx, hy, hxy, if_false, Bool.and_eq_true, edge_iff, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases a : (s.val).testBit (x.val - 1) <;> by_cases b : (s.val).testBit (y.val - 1) <;> simp_all
  have hbit := hX
  unfold allc at hbit
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ((h0 | h1) | h2) | h3
  · -- case 0
    left
    obtain ⟨v, hv, hb⟩ := (testBit_foldr_or _ _ _).mp h0
    have hvk : v < k := List.mem_range.mp hv
    simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Nat.testBit_or, Bool.true_xor,
      Bool.not_eq_true', Bool.or_eq_false_iff] at hb
    obtain ⟨hnv, hnu⟩ := hb
    refine ⟨⟨v, hvk⟩, ?_, ?_⟩
    · simp only [S]; rw [testBit_ind k v s.val hs hvk] at hnv; simp [hnv]
    · intro u hu he
      have : Nat.testBit ((List.range k).foldr (fun u a => (if edge p u v then ind k u else 0) ||| a) 0)
          s.val = true := by
        apply (testBit_foldr_or _ _ _).mpr
        refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
        have he' : edge p u.val v = true := (edge_iff p u.val v).mpr he
        simp only [he', if_true]
        rw [testBit_ind k u.val s.val hs u.isLt]; exact hu
      rw [hnu] at this; exact absurd this (by simp)
  · -- case 1
    right; left
    obtain ⟨e, _, hb⟩ := (testBit_foldr_or _ _ _).mp h1
    unfold c1pair at hb
    split at hb
    · rename_i hxy
      obtain ⟨hlt, hyk⟩ := hxy
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨hn, hz⟩ := hb
      have hz' := (testBit_foldr_and _ _ _ _).mp hz
      refine ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega, ?_, ?_⟩
      · rw [hE]
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true'] at hn
        rw [testBit_adjE p k _ _ s.val hs (by omega) hyk] at hn
        simp [hn]
      · intro z ⟨hz1, hz2⟩
        have := hz'.1 z.val (List.mem_range.mpr z.isLt)
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true',
          Nat.testBit_and] at this
        rw [testBit_adjE p k _ z s.val hs (by omega) (by omega),
          testBit_adjE p k _ z s.val hs hyk (by omega)] at this
        rw [hE] at hz1 hz2
        simp [hz1, hz2] at this
    · simp at hb
  · -- case 2
    right; right; left
    obtain ⟨f, hf, hb⟩ := (testBit_foldr_or _ _ _).mp h2
    by_cases hok : okPlace k n f
    · simp only [hok, if_true] at hb
      simp only [okPlace, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hlen, hnd⟩, hall⟩ := hok
      have hget : ∀ i : Fin n, f.getD i.val 0 < k + 1 := by
        intro i
        have hi : i.val < f.length := by omega
        rw [List.getD_eq_getElem _ _ hi]
        exact hall _ (List.getElem_mem hi)
      let F : Fin n → Fin (k+1) := fun i => ⟨f.getD i.val 0, hget i⟩
      have hinj : Function.Injective F := by
        intro i j hij
        simp only [F, Fin.mk.injEq] at hij
        have hi : i.val < f.length := by omega
        have hj : j.val < f.length := by omega
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      refine ⟨⟨F, hinj⟩, fun x y hxy => ?_⟩
      have hb' := (testBit_foldr_and _ _ _ _).mp hb
      have hgetAll : ∀ i : ℕ, f.getD i 0 < k + 1 := by
        intro i
        by_cases hi : i < f.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hall _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; omega
      have key : ∀ e ∈ es, ebit p s.val (f.getD e.1 0) (f.getD e.2 0) = false := by
        intro e he
        have := hb'.1 e he
        simp only [Nat.testBit_xor, testBit_full, hs, decide_true, Bool.true_xor, Bool.not_eq_true'] at this
        rwa [testBit_adjE p k _ _ s.val hs (by have := hgetAll e.1; omega) (by have := hgetAll e.2; omega)] at this
      intro hEx
      rw [hE] at hEx
      change ebit p s.val (f.getD x.val 0) (f.getD y.val 0) = true at hEx
      rcases hes x y hxy with he | he
      · have := key _ he; simp only at this; rw [this] at hEx; exact absurd hEx (by simp)
      · have := key _ he; simp only at this; rw [ebit_symm, this] at hEx; exact absurd hEx (by simp)
    · simp [hok] at hb
  · -- case 3
    right; right; right
    obtain ⟨e, he, hb⟩ := (testBit_foldr_or _ _ _).mp h3
    split at hb
    · rename_i hc
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hlt, hbi⟩, hiso⟩ := hc
      rw [hb] at hiso hlt
      obtain ⟨hgb, hgi, hrel⟩ := iso3_sound hlt hiso
      let g : Fin (k+1) → Fin (k+1) := fun i => ⟨dig e.2.2 i.val, hgb i.val i.isLt⟩
      have hinj : Function.Injective g := by
        intro i j hij
        simp only [g, Fin.mk.injEq] at hij
        exact Fin.ext (hgi i.val i.isLt j.val j.isLt hij)
      refine ⟨B.getD e.2.1 0, by rw [List.getD_eq_getElem _ _ hbi]; exact List.getElem_mem hbi,
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), fun x y => ?_⟩
      rw [hE, hrel x.val x.isLt y.val y.isLt]
      exact edge_iff _ _ _
    · simp at hb

theorem soundR {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (lo hi : ℕ)
    (h : okR p k n ps es fs B ents lo hi = true) (s : Fin (2 ^ k)) (h1 : lo ≤ s.val) (h2 : s.val < hi) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  apply sound_bit G es hes fs B ents s ps
  have h3 := congrArg (fun m => m.testBit (s.val - lo)) (beq_iff_eq.mp h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show s.val - lo < hi - lo by omega, decide_true, Bool.true_and] at h3
  rwa [show lo + (s.val - lo) = s.val by omega] at h3

end E1182BP

/-! ### Swapping two index bits of a mask over neighbourhoods -/

namespace E1182BP

theorem add_two_pow_of_testBit_false {x a : ℕ} (h : x.testBit a = false) : x + 2 ^ a = x ||| 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.add_comm]
  rcases Nat.lt_trichotomy j a with hj | rfl | hj
  · rw [Nat.testBit_two_pow_add_gt hj]; simp [Nat.ne_of_gt hj]
  · rw [Nat.testBit_two_pow_add_eq, h]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, j = a + 1 + m := ⟨j - a - 1, by omega⟩
    have hne : a ≠ a + 1 + m := by omega
    simp only [hne, decide_false, Bool.or_false]
    rw [show a + 1 + m = (m + 1) + a by omega, Nat.testBit_add (2 ^ a + x) (m + 1) a,
      Nat.testBit_add x (m + 1) a]
    have hdiv : (2 ^ a + x) / 2 ^ a = 1 + x / 2 ^ a := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos a), Nat.add_comm]
    rw [hdiv, Nat.testBit_add_one, Nat.testBit_add_one]
    have hev : (x / 2 ^ a) % 2 = 0 := by
      have := Nat.testBit_div_two_pow (x := x) (n := a) 0
      rw [Nat.zero_add, h] at this
      simpa [Nat.testBit_zero] using this
    congr 1
    omega

theorem xor_add_two_pow {t a : ℕ} (h : t.testBit a = true) : (t ^^^ 2 ^ a) + 2 ^ a = t := by
  have h0 : (t ^^^ 2 ^ a).testBit a = false := by simp [Nat.testBit_xor, h]
  rw [add_two_pow_of_testBit_false h0]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : a = j
  · subst hj; simp [h]
  · simp [hj]

/-- Swap bits `a` and `b` of `s`. -/
def swapBits (a b s : ℕ) : ℕ := if s.testBit a = s.testBit b then s else s ^^^ (2 ^ a ||| 2 ^ b)

def tsw (a b i : ℕ) : ℕ := if i = a then b else if i = b then a else i

theorem testBit_swapBits (a b s i : ℕ) : (swapBits a b s).testBit i = s.testBit (tsw a b i) := by
  unfold swapBits tsw
  split
  · rename_i heq
    by_cases hia : i = a
    · subst hia; simp [heq]
    · by_cases hib : i = b
      · subst hib; simp [hia, heq]
      · simp [hia, hib]
  · rename_i hne
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hia : i = a
    · subst hia
      by_cases hab : i = b
      · subst hab; exact absurd rfl hne
      · simp only [decide_true, Bool.true_or, Bool.xor_true, if_true]
        cases h1 : s.testBit i <;> cases h2 : s.testBit b <;> simp_all
    · by_cases hib : i = b
      · subst hib
        simp only [hia, if_false, if_true, decide_true, Bool.or_true, Bool.xor_true, Ne.symm hia, decide_false]
        cases h1 : s.testBit i <;> cases h2 : s.testBit a <;> simp_all
      · simp [hia, hib, Ne.symm hia, Ne.symm hib]

theorem swapBits_lt {a b k s : ℕ} (ha : a < k) (hb : b < k) (hs : s < 2 ^ k) : swapBits a b s < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_swapBits]
  unfold tsw
  have : i ≠ a := by omega
  have : i ≠ b := by omega
  simp only [*, if_false]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hi))

theorem swapBits_invol (a b s : ℕ) : swapBits a b (swapBits a b s) = s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_swapBits, testBit_swapBits]
  unfold tsw
  split_ifs <;> simp_all

/-- Shifting up by `2^b - 2^a` swaps bits `a` and `b` of an index with bit `a` set and bit `b` clear. -/
theorem up_eq_swap {a b t : ℕ} (hab : a < b) (ha : t.testBit a = true) (hb : t.testBit b = false) :
    t + (2 ^ b - 2 ^ a) = swapBits a b t := by
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have e1 := xor_add_two_pow ha
  have hub : (t ^^^ 2 ^ a).testBit b = false := by simp [Nat.testBit_xor, hb, Nat.ne_of_lt hab]
  have e2 := add_two_pow_of_testBit_false hub
  have : swapBits a b t = (t ^^^ 2 ^ a) ||| 2 ^ b := by
    unfold swapBits; rw [ha, hb]; simp only [Bool.true_eq_false, if_false]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hib : b = i
    · subst hib; simp [hb, Nat.ne_of_lt hab]
    · simp [hib]
  rw [this, ← e2]; omega

theorem swapBits_bits {a b t : ℕ} (hab : a < b) (ha : t.testBit a = true) (hb : t.testBit b = false) :
    (swapBits a b t).testBit a = false ∧ (swapBits a b t).testBit b = true := by
  rw [testBit_swapBits, testBit_swapBits]; unfold tsw
  simp [Nat.ne_of_gt hab, ha, hb]

theorem down_eq_swap {a b s : ℕ} (hab : a < b) (ha : s.testBit a = false) (hb : s.testBit b = true) :
    2 ^ b - 2 ^ a ≤ s ∧ s - (2 ^ b - 2 ^ a) = swapBits a b s := by
  have h1 : (swapBits a b s).testBit a = true ∧ (swapBits a b s).testBit b = false := by
    rw [testBit_swapBits, testBit_swapBits]; unfold tsw
    simp [Nat.ne_of_gt hab, ha, hb]
  have e := up_eq_swap hab h1.1 h1.2
  rw [swapBits_invol] at e
  omega

/-- Swap index bits `a < b` of a mask over the neighbourhoods `s < 2^k`. -/
def swapIdx (k a b M : ℕ) : ℕ :=
  let P := ind k a &&& (full k ^^^ ind k b)
  let Q := ind k b &&& (full k ^^^ ind k a)
  (M &&& (full k ^^^ (P ||| Q))) ||| ((M &&& P) <<< (2 ^ b - 2 ^ a)) ||| ((M &&& Q) >>> (2 ^ b - 2 ^ a))

theorem swap_core {k a b M P Q s : ℕ} (hab : a < b) (hbk : b < k) (hs : s < 2 ^ k)
    (hP : ∀ t, P.testBit t = true ↔ t < 2 ^ k ∧ t.testBit a = true ∧ t.testBit b = false)
    (hQ : ∀ t, Q.testBit t = true ↔ t < 2 ^ k ∧ t.testBit b = true ∧ t.testBit a = false) :
    ((M &&& (full k ^^^ (P ||| Q))) ||| ((M &&& P) <<< (2 ^ b - 2 ^ a)) |||
      ((M &&& Q) >>> (2 ^ b - 2 ^ a))).testBit s = M.testBit (swapBits a b s) := by
  have hak : a < k := by omega
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_full, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and]
  simp only [hs, decide_true, Bool.true_xor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  -- the three parts
  have noP : ∀ t, P.testBit t = true → t + (2 ^ b - 2 ^ a) = swapBits a b t ∧
      (swapBits a b t).testBit a = false ∧ (swapBits a b t).testBit b = true := by
    intro t ht
    obtain ⟨_, h1, h2⟩ := (hP t).mp ht
    exact ⟨up_eq_swap hab h1 h2, swapBits_bits hab h1 h2⟩
  have noQ : ∀ t, Q.testBit t = true → 2 ^ b - 2 ^ a ≤ t ∧ t - (2 ^ b - 2 ^ a) = swapBits a b t ∧
      (swapBits a b t).testBit a = true ∧ (swapBits a b t).testBit b = false := by
    intro t ht
    obtain ⟨_, h1, h2⟩ := (hQ t).mp ht
    obtain ⟨hle, e⟩ := down_eq_swap hab h2 h1
    refine ⟨hle, e, ?_⟩
    rw [testBit_swapBits, testBit_swapBits]; unfold tsw
    simp [Nat.ne_of_gt hab, h1, h2]
  cases ha' : s.testBit a <;> cases hb' : s.testBit b
  · have hPs : P.testBit s = false := by
      cases h : P.testBit s; rfl; exact absurd ((hP s).mp h).2.1 (by simp [ha'])
    have hQs : Q.testBit s = false := by
      cases h : Q.testBit s; rfl; exact absurd ((hQ s).mp h).2.1 (by simp [hb'])
    have hsw : swapBits a b s = s := by simp [swapBits, ha', hb']
    rw [hsw]
    constructor
    · rintro ((⟨hM, _⟩ | ⟨hle, _, hp⟩) | ⟨_, hq⟩)
      · exact hM
      · obtain ⟨e, _, h2⟩ := noP _ hp
        rw [← e, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
      · obtain ⟨_, e, h1, _⟩ := noQ _ hq
        rw [← e, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
    · intro hM; exact Or.inl (Or.inl ⟨hM, hPs, hQs⟩)
  · -- a clear, b set: from the left-shifted part
    have hQs : Q.testBit s = true := (hQ s).mpr ⟨hs, hb', ha'⟩
    obtain ⟨hle, e⟩ := down_eq_swap hab ha' hb'
    have hbits : (swapBits a b s).testBit a = true ∧ (swapBits a b s).testBit b = false := by
      rw [testBit_swapBits, testBit_swapBits]; unfold tsw; simp [Nat.ne_of_gt hab, ha', hb']
    have hPt : P.testBit (swapBits a b s) = true :=
      (hP _).mpr ⟨swapBits_lt hak hbk hs, hbits.1, hbits.2⟩
    constructor
    · rintro ((⟨_, _, hq⟩ | ⟨_, hM, _⟩) | ⟨_, hq⟩)
      · rw [hQs] at hq; simp at hq
      · rwa [e] at hM
      · obtain ⟨_, e2, h1, _⟩ := noQ _ hq
        rw [← e2, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
    · intro hM; exact Or.inl (Or.inr ⟨hle, by rw [e]; exact hM, by rw [e]; exact hPt⟩)
  · -- a set, b clear: from the right-shifted part
    have hPs : P.testBit s = true := (hP s).mpr ⟨hs, ha', hb'⟩
    have e := up_eq_swap hab ha' hb'
    have hbits := swapBits_bits hab ha' hb'
    have hQt : Q.testBit (swapBits a b s) = true :=
      (hQ _).mpr ⟨swapBits_lt hak hbk hs, hbits.2, hbits.1⟩
    constructor
    · rintro ((⟨_, hp, _⟩ | ⟨hle, _, hp⟩) | ⟨hM, _⟩)
      · rw [hPs] at hp; simp at hp
      · obtain ⟨e2, _, h2⟩ := noP _ hp
        rw [← e2, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
      · rwa [Nat.add_comm, e] at hM
    · intro hM; exact Or.inr ⟨by rw [Nat.add_comm, e]; exact hM, by rw [Nat.add_comm, e]; exact hQt⟩
  · have hPs : P.testBit s = false := by
      cases h : P.testBit s; rfl; exact absurd ((hP s).mp h).2.2 (by simp [hb'])
    have hQs : Q.testBit s = false := by
      cases h : Q.testBit s; rfl; exact absurd ((hQ s).mp h).2.2 (by simp [ha'])
    have hsw : swapBits a b s = s := by simp [swapBits, ha', hb']
    rw [hsw]
    constructor
    · rintro ((⟨hM, _⟩ | ⟨hle, _, hp⟩) | ⟨_, hq⟩)
      · exact hM
      · obtain ⟨e, h1, _⟩ := noP _ hp
        rw [← e, show s - (2 ^ b - 2 ^ a) + (2 ^ b - 2 ^ a) = s by omega] at h1
        rw [h1] at ha'; simp at ha'
      · obtain ⟨_, e, _, h2⟩ := noQ _ hq
        rw [← e, show 2 ^ b - 2 ^ a + s - (2 ^ b - 2 ^ a) = s by omega] at h2
        rw [h2] at hb'; simp at hb'
    · intro hM; exact Or.inl (Or.inl ⟨hM, hPs, hQs⟩)

theorem testBit_swapIdx {k a b M s : ℕ} (hab : a < b) (hbk : b < k) (hs : s < 2 ^ k) :
    (swapIdx k a b M).testBit s = M.testBit (swapBits a b s) := by
  have hak : a < k := by omega
  unfold swapIdx
  apply swap_core hab hbk hs
  · intro t
    by_cases ht : t < 2 ^ k
    · simp [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, testBit_ind k _ t ht hak,
        testBit_ind k _ t ht hbk]
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, decide_false, Bool.false_xor,
        Bool.and_eq_true, Bool.not_eq_true', false_and, iff_false, not_and]
      intro h; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (ind_lt k a)
        (Nat.pow_le_pow_right (by norm_num) (show 2 ^ k ≤ t by omega))); rw [this] at h; simp at h
  · intro t
    by_cases ht : t < 2 ^ k
    · simp [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, testBit_ind k _ t ht hak,
        testBit_ind k _ t ht hbk]
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_full, ht, decide_false, Bool.false_xor,
        Bool.and_eq_true, Bool.not_eq_true', false_and, iff_false, not_and]
      intro h; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (ind_lt k b)
        (Nat.pow_le_pow_right (by norm_num) (show 2 ^ k ≤ t by omega))); rw [this] at h; simp at h

end E1182BP

/-! ### Closure under automorphisms of the parent -/

namespace E1182BP

def applyTs (k : ℕ) (ts : List (ℕ × ℕ)) (M : ℕ) : ℕ := ts.foldl (fun M t => swapIdx k t.1 t.2 M) M
def chainS (ts : List (ℕ × ℕ)) (s : ℕ) : ℕ := ts.foldr (fun t s => swapBits t.1 t.2 s) s
def vmap (ts : List (ℕ × ℕ)) (i : ℕ) : ℕ := ts.foldl (fun i t => tsw t.1 t.2 i) i
def validTs (k : ℕ) (ts : List (ℕ × ℕ)) : Bool := ts.all (fun t => t.1 < t.2 && t.2 < k)

theorem chainS_lt {k : ℕ} : ∀ (ts : List (ℕ × ℕ)), validTs k ts = true → ∀ s < 2 ^ k, chainS ts s < 2 ^ k
  | [], _, s, hs => hs
  | t :: ts, hv, s, hs => by
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact swapBits_lt (by omega) hv.1.2 (chainS_lt ts hv.2 s hs)

theorem testBit_applyTs {k : ℕ} : ∀ (ts : List (ℕ × ℕ)) (M : ℕ), validTs k ts = true → ∀ s < 2 ^ k,
    (applyTs k ts M).testBit s = M.testBit (chainS ts s)
  | [], M, _, s, _ => rfl
  | t :: ts, M, hv, s, hs => by
    have hv' := hv
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [applyTs, List.foldl_cons] at *
    rw [show List.foldl (fun M t => swapIdx k t.1 t.2 M) (swapIdx k t.1 t.2 M) ts =
      applyTs k ts (swapIdx k t.1 t.2 M) from rfl]
    rw [testBit_applyTs ts _ hv.2 s hs, testBit_swapIdx hv.1.1 hv.1.2 (chainS_lt ts hv.2 s hs)]
    rfl

theorem testBit_chainS : ∀ (ts : List (ℕ × ℕ)) (s i : ℕ), (chainS ts s).testBit i = s.testBit (vmap ts i)
  | [], s, i => rfl
  | t :: ts, s, i => by
    simp only [chainS, List.foldr_cons]
    rw [testBit_swapBits]
    exact testBit_chainS ts s (tsw t.1 t.2 i)

theorem vmap_lt {k : ℕ} : ∀ (ts : List (ℕ × ℕ)), validTs k ts = true → ∀ i < k, vmap ts i < k
  | [], _, i, hi => hi
  | t :: ts, hv, i, hi => by
    simp only [validTs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [vmap, List.foldl_cons]
    apply vmap_lt ts hv.2
    unfold tsw; split_ifs <;> omega

theorem tsw_inj (a b : ℕ) {i j : ℕ} (h : tsw a b i = tsw a b j) : i = j := by
  unfold tsw at h; split_ifs at h <;> omega

theorem vmap_inj : ∀ (ts : List (ℕ × ℕ)) {i j : ℕ}, vmap ts i = vmap ts j → i = j
  | [], _, _, h => h
  | t :: ts, i, j, h => tsw_inj t.1 t.2 (vmap_inj ts h)

/-- `ts` (a list of transpositions) induces an automorphism of the graph `p` on `k` vertices. -/
def isAut (p k : ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  validTs k ts && (List.range k).all (fun i => (List.range k).all (fun j =>
    edge p i j == edge p (vmap ts i) (vmap ts j)))

/-- The vertex map of the extension induced by `ts`: `0 ↦ 0`, `i + 1 ↦ vmap ts i + 1`. -/
def evmap (ts : List (ℕ × ℕ)) (x : ℕ) : ℕ := if x = 0 then 0 else vmap ts (x - 1) + 1

theorem ebit_chain {p k : ℕ} {ts : List (ℕ × ℕ)} (ha : isAut p k ts = true) (s x y : ℕ)
    (hx : x ≤ k) (hy : y ≤ k) : ebit p (chainS ts s) x y = ebit p s (evmap ts x) (evmap ts y) := by
  simp only [isAut, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ha
  obtain ⟨hv, he⟩ := ha
  unfold ebit evmap
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y ≠ 0 := fun h => hxy h.symm
    simp [hy0, testBit_chainS, Nat.succ_ne_zero]
    intro _ h; exact hy0 h.symm
  by_cases hy0 : y = 0
  · subst hy0; simp [hx0, testBit_chainS]
  have hne : vmap ts (x - 1) + 1 ≠ vmap ts (y - 1) + 1 := by
    intro h; have := vmap_inj ts (by omega : vmap ts (x - 1) = vmap ts (y - 1)); omega
  simp only [hxy, hx0, hy0, if_false, hne, Nat.add_one_ne_zero, Nat.add_sub_cancel, testBit_chainS]
  rw [he (x - 1) (by omega) (y - 1) (by omega)]

end E1182BP

namespace E1182BP
open SimpleGraph

/-- The extension by `s` as a relation on `Fin (k+1)`. -/
def Ep (p k s : ℕ) (x y : Fin (k+1)) : Prop := ebit p s x.val y.val = true

/-- An extension is good if it falls under case 1, 2 or 3; this is invariant under isomorphism. -/
def Good (n k : ℕ) (G : SimpleGraph (Fin n)) (B : List ℕ) (E : Fin (k+1) → Fin (k+1) → Prop) : Prop :=
  (∃ x y, x ≠ y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
  (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
  ∃ b ∈ B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val = true

theorem good_iso {n k : ℕ} {G : SimpleGraph (Fin n)} {B : List ℕ} {E E' : Fin (k+1) → Fin (k+1) → Prop}
    (φ : Fin (k+1) ≃ Fin (k+1)) (h : ∀ x y, E' x y ↔ E (φ x) (φ y)) (g : Good n k G B E') :
    Good n k G B E := by
  rcases g with ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · refine Or.inl ⟨φ x, φ y, φ.injective.ne hxy, by rwa [← h], fun z ⟨h1, h2⟩ => hz (φ.symm z) ?_⟩
    rw [h, h]; simpa using And.intro h1 h2
  · refine Or.inr (Or.inl ⟨f.trans φ.toEmbedding, fun x y hxy => ?_⟩)
    have := hf x y hxy; rw [h] at this; simpa using this
  · refine Or.inr (Or.inr ⟨b, hb, φ.symm.trans f, fun x y => ?_⟩)
    have := h (φ.symm x) (φ.symm y); simp only [Equiv.apply_symm_apply] at this
    rw [← this, hf]; rfl

/-- The covering relation used by `BBHFinite.covers`, unfolded. -/
theorem E_iff (p k : ℕ) (s : ℕ) (x y : Fin (k+1)) :
    (if x.val=0 then y.val≠0 ∧ s.testBit (y.val-1) = true else if y.val=0 then s.testBit (x.val-1) = true
      else ((x.val-1 ≠ y.val-1 ∧ p.testBit (max (x.val-1) (y.val-1) * (max (x.val-1) (y.val-1)-1)/2 +
        min (x.val-1) (y.val-1)) = true) ∧ ¬(s.testBit (x.val-1) = true ∧ s.testBit (y.val-1) = true)))
    ↔ ebit p s x.val y.val = true := by
  unfold ebit
  by_cases hxy : x.val = y.val
  · have := Fin.ext hxy
    subst this
    by_cases hx : x.val = 0 <;> simp [hx]
  by_cases hx : x.val = 0
  · have : y.val ≠ 0 := by omega
    simp [hx, hxy, this]
    intro _ h; exact this h.symm
  by_cases hy : y.val = 0
  · simp [hx, hy, hxy]
  have hne : x.val - 1 ≠ y.val - 1 := by omega
  simp only [hx, hy, hxy, if_false, Bool.and_eq_true, edge_iff, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases a : s.testBit (x.val - 1) <;> by_cases b : s.testBit (y.val - 1) <;> simp_all

def mask123 (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) :
    ℕ := c1 p k ps ||| c2 p k n es fs ||| c3 p k B ents

theorem goodBit {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ)) (s : Fin (2 ^ k))
    (hX : (mask123 p k n ps es fs B ents).testBit s.val = true) : Good n k G B (Ep p k s.val) := by
  have hA : (allc p k n ps es fs B ents).testBit s.val = true := by
    unfold mask123 at hX; unfold allc
    simp only [Nat.testBit_or, Bool.or_eq_true] at hX ⊢
    rcases hX with (h | h) | h <;> simp [h]
  have d := sound_bit G es hes fs B ents s ps hA
  simp only at d
  rcases d with ⟨v, hv, hu⟩ | ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · -- case 0 is case 1 with the pair (0, v+1)
    refine Or.inl ⟨0, ⟨v.val + 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, ?_, ?_⟩
    · simp only [Ep, ebit]; simp [hv]
    · intro z ⟨h1, h2⟩
      simp only [Ep, ebit] at h1 h2
      by_cases hz0 : z.val = 0
      · simp [hz0] at h1
      have hzs : s.val.testBit (z.val - 1) = true := by
        have h1' : ¬ (0:ℕ) = z.val ∧ s.val.testBit (z.val - 1) = true := by simpa [hz0] using h1
        exact h1'.2
      have hvz : v.val + 1 ≠ z.val := by
        intro e; rw [← e] at hzs; simp at hzs; exact hv hzs
      simp only [hvz, if_false, Nat.add_one_ne_zero, hz0, Nat.add_sub_cancel, Bool.and_eq_true,
        Bool.not_eq_true'] at h2
      have := hu ⟨z.val - 1, by omega⟩ hzs
      rw [← edge_iff, edge_symm] at this
      exact this h2.1
  · refine Or.inl ⟨x, y, hxy, fun h => hn ((E_iff p k s.val x y).mpr h), fun z ⟨h1, h2⟩ =>
      hz z ⟨(E_iff p k s.val x z).mpr h1, (E_iff p k s.val y z).mpr h2⟩⟩
  · exact Or.inr (Or.inl ⟨f, fun x y h e => hf x y h ((E_iff p k s.val _ _).mpr e)⟩)
  · refine Or.inr (Or.inr ⟨b, hb, f, fun x y => ?_⟩)
    simp only [Ep]
    rw [← E_iff p k s.val x y, hf x y, edge_iff]

def closeR (k : ℕ) (gens : List (List (ℕ × ℕ))) : ℕ → ℕ → ℕ
  | 0, M => M
  | r + 1, M => closeR k gens r (M ||| gens.foldr (fun ts a => applyTs k ts M ||| a) 0)

theorem evmap_bound {k : ℕ} {ts : List (ℕ × ℕ)} (hv : validTs k ts = true) (x : Fin (k+1)) :
    evmap ts x.val < k + 1 := by
  unfold evmap
  split
  · omega
  · have := vmap_lt ts hv (x.val - 1) (by omega); omega

theorem close_good {n k p : ℕ} (G : SimpleGraph (Fin n)) (B : List ℕ) (gens : List (List (ℕ × ℕ)))
    (hg : ∀ ts ∈ gens, isAut p k ts = true) :
    ∀ (r M : ℕ), (∀ s < 2 ^ k, M.testBit s = true → Good n k G B (Ep p k s)) →
      ∀ s < 2 ^ k, (closeR k gens r M).testBit s = true → Good n k G B (Ep p k s)
  | 0, M, hM => hM
  | r + 1, M, hM => by
    apply close_good G B gens hg r
    intro s hs hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · exact hM s hs h
    obtain ⟨ts, hts, hb⟩ := (testBit_foldr_or _ _ _).mp h
    have ha := hg ts hts
    have hv : validTs k ts = true := by simp only [isAut, Bool.and_eq_true] at ha; exact ha.1
    rw [testBit_applyTs ts M hv s hs] at hb
    have g := hM _ (chainS_lt ts hv s hs) hb
    let φf : Fin (k+1) → Fin (k+1) := fun x => ⟨evmap ts x.val, evmap_bound hv x⟩
    have hinj : Function.Injective φf := by
      intro x y e
      simp only [φf, Fin.mk.injEq, evmap] at e
      apply Fin.ext
      split_ifs at e <;> first | omega |
        (have := vmap_inj ts (by omega : vmap ts (x.val - 1) = vmap ts (y.val - 1)); omega)
    refine good_iso (Equiv.ofBijective φf (Finite.injective_iff_bijective.mp hinj)) (fun x y => ?_) g
    simp only [Ep, Equiv.ofBijective_apply, φf]
    rw [ebit_chain ha s x.val y.val (by omega) (by omega)]

/-- The covered neighbourhoods, closed under the given automorphisms, are all of them. -/
def okC (p k n : ℕ) (ps es : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (gens : List (List (ℕ × ℕ))) (R : ℕ) : Bool :=
  gens.all (isAut p k) && (closeR k gens R (mask123 p k n ps es fs B ents) &&& full k == full k)

theorem soundC {n k p : ℕ} (G : SimpleGraph (Fin n)) (es : List (ℕ × ℕ))
    (hes : ∀ i j : Fin n, G.Adj i j → (i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)
    (ps : List (ℕ × ℕ)) (fs : List (List ℕ)) (B : List ℕ) (ents : List (ℕ × ℕ × ℕ))
    (gens : List (List (ℕ × ℕ))) (R : ℕ)
    (h : okC p k n ps es fs B ents gens R = true) (s : Fin (2 ^ k)) :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
    ∃ b∈B, ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val := by
  intro edgeP S E
  simp only [okC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hg, hc⟩ := h
  have hs := s.isLt
  have hbit : (closeR k gens R (mask123 p k n ps es fs B ents)).testBit s.val = true := by
    have := congrArg (fun m => m.testBit s.val) hc
    simp only [Nat.testBit_and, testBit_full, hs, decide_true, Bool.and_true] at this
    exact this
  have g := close_good G B gens hg R _ (fun t ht hb => goodBit G es hes ps fs B ents ⟨t, ht⟩ hb) s.val hs hbit
  have hE : ∀ x y, E x y ↔ Ep p k s.val x y := fun x y => E_iff p k s.val x y
  rcases g with ⟨x, y, hxy, hn, hz⟩ | ⟨f, hf⟩ | ⟨b, hb, f, hf⟩
  · exact Or.inr (Or.inl ⟨x, y, hxy, fun e => hn ((hE x y).mp e),
      fun z ⟨h1, h2⟩ => hz z ⟨(hE x z).mp h1, (hE y z).mp h2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, fun x y hxy e => hf x y hxy ((hE _ _).mp e)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hb, f, fun x y => by rw [hE, hf x y, edge_iff]⟩))

end E1182BP

namespace E1182BP

/-- Placement or permutation packed with four bits per vertex. -/
def dec (m c : ℕ) : List ℕ := (List.range m).map (fun i => (c >>> (4 * i)) % 16)

def unpackF (n cnt N : ℕ) : List (List ℕ) :=
  (List.range cnt).map (fun t => dec n ((N >>> (4 * n * t)) % 2 ^ (4 * n)))

def unpackP (cnt N : ℕ) : List (ℕ × ℕ) :=
  (List.range cnt).map (fun t => ((N >>> (8 * t)) % 16, (N >>> (8 * t + 4)) % 16))

def unpackR (k cnt N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range cnt).map (fun t =>
    let w := k + 6 + 4 * (k + 1)
    let e := (N >>> (w * t)) % 2 ^ w
    (e % 2 ^ k, (e >>> k) % 64, e >>> (k + 6)))

end E1182BP

namespace E1182BP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_0_0 : okC 0 0 7 (unpackP 0 0x0) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [0] (unpackR 0 1 0x0)
    [] 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_1_1 : okC 0 1 7 (unpackP 1 0x10) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [1] (unpackR 1 1 0x801)
    [] 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_2_2 : okC 1 2 7 (unpackP 1 0x10) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [6] (unpackR 2 2 0x1020312001)
    [(unpackP 1 0x10)] 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_3_3 : okC 6 3 7 (unpackP 2 0x2110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [51, 56] (unpackR 3 3 0x108183cc84018642003)
    [(unpackP 1 0x10)] 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_4_4 : okC 51 4 7 (unpackP 2 0x4110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [787, 504, 960] (unpackR 4 3 0xc84102f243100590c84003)
    [(unpackP 1 0x21), (unpackP 2 0x3210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_4_5 : okC 56 4 7 (unpackP 2 0x2110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [787, 504, 960] (unpackR 4 3 0xc84102f432100a10840c17)
    [(unpackP 1 0x21), (unpackP 1 0x10)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_5_6 : okC 787 5 7 (unpackP 2 0x1041) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [15169, 31744, 15243, 16320] (unpackR 5 2 0x10c84141f882a19006)
    [(unpackP 2 0x4321), (unpackP 2 0x3210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_5_7 : okC 504 5 7 (unpackP 4 0x54402110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [15169, 31744, 15243, 16320] (unpackR 5 5 0x21908283f5432100f082064a02d50c84004aa1908047)
    [(unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_5_8 : okC 960 5 7 (unpackP 2 0x2110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [15169, 31744, 15243, 16320] (unpackR 5 3 0x86420a0fd50c8401829908206f)
    [(unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_6_9 : okC 15169 6 7 (unpackP 4 0x10613031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [946323, 514624, 1012737, 2064384, 1047552, 507840] (unpackR 6 4 0x54321060ff65431020b05621430052246501300d)
    [(unpackP 1 0x32), (unpackP 2 0x5410)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_6_10 : okC 31744 6 7 (unpackP 2 0x2110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [946323, 514624, 1012737, 2064384, 1047552, 507840] (unpackR 6 3 0x54321060ff65432100e0643210511f)
    [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_6_11 : okC 15243 6 7 (unpackP 2 0x5110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [946323, 514624, 1012737, 2064384, 1047552, 507840] (unpackR 6 5 0x54321060ff5342106057326541014e65243010076543210003)
    [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 3 0x534210)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_6_12 : okC 16320 6 7 (unpackP 4 0x65502110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 0 0x0) [946323, 514624, 1012737, 2064384, 1047552, 507840] (unpackR 6 6 0x54321060ff6543210130510432609765213040536543210091653210414f)
    [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_13 : okC 946323 7 7 (unpackP 4 0x10406241) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 4 0x425176300d4a1bb2881047151d84c0813286a4ec20006)
    [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 3 0x645321)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_14 : okC 514624 7 7 (unpackP 5 0x5075211061) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 3 0x3ab208190941d5850c0802ce206a84c08f)
    [(unpackP 1 0x21), (unpackP 3 0x543210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_15 : okC 1012737 7 7 (unpackP 4 0x10713031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 3 0x3b2a18810b819d0c9440444ae86402c11d)
    [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x6510)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_16 : okC 2064384 7 7 (unpackP 2 0x2110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x32564104367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 1 0xea86420c33f)
    [(unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_17 : okC 1047552 7 7 (unpackP 4 0x76602110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 6 0x1d950c8406c0c20a864e2af75104326113bb219082888dd950c840542ec86420a39f)
    [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_7_18 : okC 507840 7 7 (unpackP 4 0x65502110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] (unpackR 7 8 0x765432101f83082a19388dd90d4841c066aec864021317601432508bbb0aa190024dd950c840222eca8642040f)
    [(unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_19 : okC 57925920 8 7 (unpackP 4 0x30831031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 4 0x8765432100f01e1194c408258583762104046d9c40c952000f)
    [(unpackP 1 0x43), (unpackP 1 0x10), (unpackP 3 0x765432)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_20 : okC 127797387 8 7 (unpackP 6 0x705330107151) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 5 0x21d50c81846c18632107451551e1508580c04643876510210f1d8c95204010e)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 3 0x534210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_21 : okC 63927297 8 7 (unpackP 7 0x70763032107131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 7 0x21d950c4088e08763215041b05860d5009c04d86754231001159610c9c402225428761031c7a1d90c841441d)
    [(unpackP 1 0x76), (unpackP 1 0x43), (unpackP 1 0x32)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_22 : okC 60117131 8 7 (unpackP 2 0x1051) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 3 0x19c84d502053926385714014648c421d95000e)
    [(unpackP 3 0x765421), (unpackP 4 0x75634210)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_23 : okC 66980864 8 7 (unpackP 7 0x60861071306331) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x436752143526103257410) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 3 0x21d884150c34386743210508f2180c8551c61f)
    [(unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_24 : okC 132022273 8 7 (unpackP 4 0x10813031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x43675215462103) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 1 0x1a150c805c83d)
    [(unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 2 0x7610)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_25 : okC 134184960 8 7 (unpackP 4 0x87702110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x43650213467521) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 1 0x21d50c841893f)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_26 : okC 66059264 8 7 (unpackP 4 0x76602110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x5472631) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 9 0x21d950c8409e07546321080d9e1950c841c26368754320121861c0550c9882f870543216189e1d8c8550062387654321020861d90c8414a1f)
    [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_8_27 : okC 63928395 8 7 (unpackP 2 0x6110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x2847361) [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] (unpackR 8 6 0x65174320808bdd8550c820127432876510287a1d8950c0470f432876510101e1d950c840703)
    [(unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 4 0x74635210)] 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_28 : okC 16221241363 9 7 (unpackP 9 0x907043305010739151) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 4 0x6420135631240551386046249315) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 7 0x2cea80653024c5a1d50c842446643b2a0c811884c68932075410c8c6f2a90c20410f1d650c1a04811b4c3aa189030033)
    [(unpackP 1 0x54), (unpackP 3 0x763210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_29 : okC 4154330304 9 7 (unpackP 6 0x905031109571) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4738521) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 6 0x2619d4c90403a83b2cc219080f30687915432010a2ecb306420830f210e5d4805810ecc3b2a19080a0f)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x10), (unpackP 4 0x75643120)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_30 : okC 8530063360 9 7 (unpackP 7 0x60963083106131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x325641043528103647521) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 4 0x98765431022138ed3042086a398e5da0c81054313cb9932a0840c1f)
    [(unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_31 : okC 14931206656 9 7 (unpackP 4 0x40941041) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x327541016382503457621) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 1 0x4ba32990840e37)
    [(unpackP 1 0x54), (unpackP 1 0x21), (unpackP 1 0x10), (unpackP 3 0x876543)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_32 : okC 8116958209 9 7 (unpackP 6 0x863060103181) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 7 0x130eca8620457820dca5504184564bc32a099000a4329865471018c4a901264e2c10b90da149e44011310b2cc381a121d)
    [(unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 3 0x867510)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_33 : okC 4086633664 9 7 (unpackP 5 0x4110955071) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x436752134725103749150) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 3 0x50ae9262c05c1a5441a1cc9040e289904c3b2000f)
    [(unpackP 3 0x765421), (unpackP 3 0x653210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_34 : okC 16773514304 9 7 (unpackP 10 0x70878050108120527521) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x361504245169325461023) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 4 0x96532041870d0f30eca4208639c260c859501c91f4c18832a390c0f)
    [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x21)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_35 : okC 16233924755 9 7 (unpackP 4 0x40721041) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x4367521) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 6 0x1cca105942436ca183a94b0c025954832796010892a8730ec20460f195261cc80491caa1bb14c081006)
    [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 4 0x85746321)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_36 : okC 16775020545 9 7 (unpackP 7 0x80873032108131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x546120345692134560123) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 2 0x261950c841cc1f4c3aa19083143d)
    [(unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_37 : okC 17045618688 9 7 (unpackP 4 0x87702110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x43650213469521) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 1 0x4c3aa190831a3f)
    [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_9_38 : okC 8387558400 9 7 (unpackP 4 0x76602110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x63847214395821) [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] (unpackR 9 11 0x130eca864206f82150dd88424871b4c3aa190098e198436521071ccf3064ca820e318e61d950c840a30cc380aa193182f9870216543244f30e6ca8420488e61d950c840c10cc3b2a19081c1f)
    [(unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_39 : okC 4000346439713 10 7 (unpackP 6 0xa75070511091) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x53462105469210792a4808376a206439215) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 0 0x0)
    [(unpackP 1 0x54), (unpackP 3 0x987632), (unpackP 3 0x978610), (unpackP 3 0x873120)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_40 : okC 1866082771232 10 7 (unpackP 8 0x9070a71030a37131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 6 0x6810a2351927045729104427350159187247402915) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 3 0x98a03542167086562418a97305041ba9876521430000f)
    [(unpackP 1 0x43), (unpackP 5 0x9876543210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_41 : okC 20963438015233 10 7 (unpackP 6 0x837010a73031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x69201754a1280354682134285a138a12034) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 2 0xa89754321060bc03a9276541800d81)
    [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 5 0x9876534210), (unpackP 3 0x978610)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_42 : okC 2176647089152 10 7 (unpackP 9 0xa0801060a820328172) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 4 0x295a170239851035471024285613) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 2 0x93a581760240c8da2310687549041f)
    [(unpackP 1 0x32), (unpackP 4 0x87654321)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_43 : okC 27226439286803 10 7 (unpackP 11 0x71a1801087503093534151) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 7 0x53a862098137404367521a576210974a81053684206124a05) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 1 0x69a35487102083c)
    [(unpackP 1 0x54), (unpackP 3 0x873210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_44 : okC 2094048417867 10 7 (unpackP 2 0x1061) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 1 0x9a26871) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 3 0x68721a93054043a62130a98754101e654329a8710080b)
    [(unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 4 0x86754231), (unpackP 4 0x64539210)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_45 : okC 7933641765632 10 7 (unpackP 10 0x90805093309810855131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 4 0x6791825527360154736217502816) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 5 0xa89354761020db098a7654310218f0764a98321051473a93874126500417a9365487210100f)
    [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x32), (unpackP 1 0x10)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_46 : okC 7105820778496 10 7 (unpackP 10 0x80909860864094106141) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x1539240357462163047214356a213465021) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 2 0x76a981043251867a9821306547101f)
    [(unpackP 1 0x98), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x21), (unpackP 1 0x10)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_47 : okC 4107987063072 10 7 (unpackP 4 0x30a31031) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x7382a1032847105843621) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 2 0x9a437652108183ba97654321080c0f)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x10), (unpackP 4 0x98756432)] 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_48 : okC 8140821373451 10 7 (unpackP 10 0x40208480525010814251) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x637450275831267502136) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 5 0xa76310854290db1a914650872304b1a98432165071c76a98765132401471765432a9810180e)
    [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x21)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_49 : okC 4277380481025 10 7 (unpackP 6 0x977030103191) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x46581234560213) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 1 0x6543a9870121c3d)
    [(unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 3 0x978610)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_50 : okC 20072748419211 10 7 (unpackP 2 0x1051) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x436752143a8520186a950) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 0 0x0)
    [(unpackP 4 0x98765432), (unpackP 3 0x978632), (unpackP 4 0x87956421), (unpackP 4 0x98534210)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_51 : okC 4277382578177 10 7 (unpackP 7 0x80873032108131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x546120354682134650123) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 2 0x6542a987103203e4326a9871051c3d)
    [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_52 : okC 4346372653056 10 7 (unpackP 4 0x87702110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x4365021246a531) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 1 0xa9875432106243f)
    [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_10_53 : okC 4277382612043 10 7 (unpackP 2 0x7110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x76938425467312) [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] (unpackR 10 7 0x7651984320a184fa981765320414475432a987610243ea9872654301201fa98765432011c0fa98743265101c07a98765432102003)
    [(unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 5 0x9584736210)] 14 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_54 : okC 2117293422282827 11 7 (unpackP 2 0x1061) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x97a5b619a76b01) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 0 0x0)
    [(unpackP 5 0xa987654321), (unpackP 5 0xa694735210)] 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_55 : okC 17485535040021746 11 7 (unpackP 9 0x50a03010866053a381) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 6 0x2ab4310b429a01725a603879251687925069643805) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 0 0x0)
    [(unpackP 1 0xa9), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 4 0x86753210)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_56 : okC 3983689165845249 11 7 (unpackP 9 0xa8a380717030109131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 6 0x735421037b54204367521a945b10412a703a394b10) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 0 0x0)
    [(unpackP 1 0x54), (unpackP 1 0x32), (unpackP 3 0xa98710), (unpackP 5 0xa897534210)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_57 : okC 2089557274923264 11 7 (unpackP 9 0xa09031301050b39551) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 6 0x73948215a6b4905462a10348502152674012748631) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 1 0x156ea8c730420000f)
    [(unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x10), (unpackP 4 0xa9756432)] 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_58 : okC 4159897539182643 11 7 (unpackP 6 0x80a85010a151) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 4 0x65742105978632547b6014672135) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 1 0xed74a86330040876)
    [(unpackP 1 0xa9), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x21), (unpackP 4 0xa8973210)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_59 : okC 8319792966635456 11 7 (unpackP 6 0x506010319165) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 4 0x3b497212ab5109a2b390193b4a21) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 2 0x295248618dc2c06e0a86ec4375300080f)
    [(unpackP 1 0xa9), (unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x32), (unpackP 1 0x10), (unpackP 5 0xa796853120)] 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_60 : okC 1106375850487808 11 7 (unpackP 10 0xb09060b69330b9106131) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x7682b1095a1034374652132475015491a23) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 1 0x1374a86ec4210081f)
    [(unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x10)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_61 : okC 4371416900207765 11 7 (unpackP 10 0x60206380823010816231) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x6571043a9b120854617039ba42189ba0128) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 0 0x0)
    [(unpackP 1 0xa9), (unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x43), (unpackP 1 0x32)] 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_62 : okC 4371416900241555 11 7 (unpackP 4 0x40821041) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x657130487a49515760134) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 0 0x0)
    [(unpackP 1 0xa9), (unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 5 0xa695847321)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_11_63 : okC 2220961814249472 11 7 (unpackP 4 0x87702110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x4365021265b431) [11189698072728314371, 2127788630785921312, 4544070348013864011] (unpackR 11 1 0x17530eca86420103f)
    [(unpackP 1 0xa9), (unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 1 0x10)] 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_12_64 : okC 11189698072728314371 12 7 (unpackP 4 0x90a91041) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 3 0x4875c01c807b4186c7b41) [] (unpackR 12 0 0x0)
    [(unpackP 1 0x54), (unpackP 1 0x21), (unpackP 4 0xba986543), (unpackP 4 0xb9a87210), (unpackP 5 0xa976524130)] 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_12_65 : okC 2127788630785921312 12 7 (unpackP 6 0x9010b930b331) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 5 0x7384b12327480196a1054156a2045843621) [] (unpackR 12 0 0x0)
    [(unpackP 1 0xba), (unpackP 1 0x98), (unpackP 1 0x76), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x10), (unpackP 5 0xb9a8756432)] 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok_7_8757838336_12_66 : okC 4544070348013864011 12 7 (unpackP 2 0x8110) [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]
    (unpackF 7 2 0x54670233768452) [] (unpackR 12 0 0x0)
    [(unpackP 1 0xba), (unpackP 1 0xa9), (unpackP 1 0x98), (unpackP 1 0x87), (unpackP 1 0x65), (unpackP 1 0x54), (unpackP 1 0x43), (unpackP 1 0x32), (unpackP 1 0x21), (unpackP 6 0xb6a594837210)] 6 = true := by
  decide +kernel

end E1182BP

namespace E1182BP
open SimpleGraph

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem univ_7_8757838336 (C : SimpleGraph (Fin 13)) (hC : C.CliqueFree 3) :
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun i j => i ≠ j ∧ (8757838336 : ℕ).testBit ((min i j).val*7+(max i j).val) = false
        symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ := by
  intro G
  have hes : ∀ i j : Fin 7, G.Adj i j → (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)] : List (ℕ × ℕ)) ∨
      (j.val, i.val) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)] : List (ℕ × ℕ)) := by
    have key : ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val*7+(max i j).val) = false →
        (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)] : List (ℕ × ℕ)) ∨ (j.val, i.val) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)] : List (ℕ × ℕ)) := by decide
    exact fun i j h => key i j h.1 h.2
  let A := fun k => ([[0], [0], [1], [6], [51, 56], [787, 504, 960], [15169, 31744, 15243, 16320], [946323, 514624, 1012737, 2064384, 1047552, 507840], [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395], [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400], [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043], [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472], [11189698072728314371, 2127788630785921312, 4544070348013864011], []] : List (List ℕ)).getD k []
  refine BBHFinite.covers G 13 ⟨A, by decide, by decide, ?_⟩ C hC
  intro k hk p hp s
  interval_cases k
  · change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_0_0 s
  · change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_1_1 s
  · change p ∈ [1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_2_2 s
  · change p ∈ [6] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_3_3 s
  · change p ∈ [51, 56] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_4_4 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_4_5 s
  · change p ∈ [787, 504, 960] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_5_6 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_5_7 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_5_8 s
  · change p ∈ [15169, 31744, 15243, 16320] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_6_9 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_6_10 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_6_11 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_6_12 s
  · change p ∈ [946323, 514624, 1012737, 2064384, 1047552, 507840] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_13 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_14 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_15 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_16 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_17 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_7_18 s
  · change p ∈ [57925920, 127797387, 63927297, 60117131, 66980864, 132022273, 134184960, 66059264, 63928395] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_19 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_20 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_21 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_22 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_23 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_24 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_25 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_26 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_8_27 s
  · change p ∈ [16221241363, 4154330304, 8530063360, 14931206656, 8116958209, 4086633664, 16773514304, 16233924755, 16775020545, 17045618688, 8387558400] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_28 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_29 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_30 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_31 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_32 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_33 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_34 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_35 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_36 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_37 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_9_38 s
  · change p ∈ [4000346439713, 1866082771232, 20963438015233, 2176647089152, 27226439286803, 2094048417867, 7933641765632, 7105820778496, 4107987063072, 8140821373451, 4277380481025, 20072748419211, 4277382578177, 4346372653056, 4277382612043] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_39 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_40 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_41 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_42 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_43 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_44 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_45 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_46 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_47 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_48 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_49 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_50 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_51 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_52 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_10_53 s
  · change p ∈ [2117293422282827, 17485535040021746, 3983689165845249, 2089557274923264, 4159897539182643, 8319792966635456, 1106375850487808, 4371416900207765, 4371416900241555, 2220961814249472] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_54 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_55 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_56 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_57 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_58 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_59 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_60 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_61 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_62 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_11_63 s
  · change p ∈ [11189698072728314371, 2127788630785921312, 4544070348013864011] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_12_64 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_12_65 s
    · exact soundC G _ hes _ _ _ _ _ _ ok_7_8757838336_12_66 s

end E1182BP

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H1 :=
  fun C hC => E1182BP.univ_7_8757838336 C hC
